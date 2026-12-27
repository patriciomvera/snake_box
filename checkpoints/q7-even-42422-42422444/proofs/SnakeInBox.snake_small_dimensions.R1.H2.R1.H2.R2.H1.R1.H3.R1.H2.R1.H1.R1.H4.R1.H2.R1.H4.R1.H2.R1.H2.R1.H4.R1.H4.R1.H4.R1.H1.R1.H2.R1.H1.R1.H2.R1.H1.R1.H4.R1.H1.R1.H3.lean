import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s11609 : Store4 := (node (node (node (node (node (lf 155653) (lf 6376087579) (lf 112162266251316) (lf 1130511270018580522)) (node (lf 152837887811590) (lf 66527500509225) (lf 126458870415456) (lf 152837887811590)) (node (lf 62126769446957) (lf 8523817079) (lf 1008923970718318650) (lf 62126769446957)) (node (lf 99740291233317385788735498) (lf 3359079) (lf 131949851967578) (lf 99740291233317385788735498))) (node (node (lf 10000375941) (lf 1843297) (lf 589888) (lf 1130514570432561222)) (node (lf 11476983971) (lf 9224435015574619766954) (lf 16644030584) (lf 11476983971)) (node (lf 134152566751380) (lf 1121531563521933528) (lf 117656200593472) (lf 134152566751380)) (node (lf 7449731147) (lf 3375481) (lf 137998105296908) (lf 7449731147))) (node (node (lf 352267) (lf 1603338648727339076) (lf 15033172040) (lf 1044953867785797664)) (node (lf 97318121824393) (lf 69826438324303) (lf 1116978477548650524) (lf 97318121824393)) (node (lf 1613893) (lf 3211535) (lf 8634085144969901506636) (lf 1613893)) (node (lf 14295916739) (lf 98966515908636) (lf 16845094934) (lf 14295916739))) (node (node (lf 5435957257) (lf 9076870068535266394310) (lf 136353669906516) (lf 5435957257)) (node (lf 11544125602) (lf 2056437) (lf 1053936877918961708) (lf 11544125602)) (node (lf 98531217785703672605851654) (lf 3473717) (lf 1053958869493825620) (lf 98531217785703672605851654)) (node (lf 66526426882133) (lf 125355600674856) (lf 138000520839200) (lf 66526426882133)))) (node (node (node (lf 77978150488493595035746308) (lf 745549) (lf 123157382692916) (lf 1130534359763107882)) (node (lf 50031738724379) (lf 132506789404841) (lf 126459138850916) (lf 50031738724379)) (node (lf 11879678120) (lf 8523800663) (lf 131948912263226) (lf 11879678120)) (node (lf 128656552321218) (lf 3391851) (lf 137997836353544) (lf 128656552321218))) (node (node (lf 188423) (lf 6913040483) (lf 737344) (lf 1130534361642156102)) (node (lf 88255274378863047984037892) (lf 15906726061) (lf 7895981168451274506268) (lf 88255274378863047984037892)) (node (lf 8120606761) (lf 1720444884563640414) (lf 1117004865827602504) (lf 8120606761)) (node (lf 1712209) (lf 3473785) (lf 1130514567077117972) (lf 1712209))) (node (node (lf 112711552966797) (lf 9003074085041039229124) (lf 16107044936) (lf 7969930297422576746566)) (node (lf 127555161366694) (lf 16040935654) (lf 774711500924616744) (lf 127555161366694)) (node (lf 117111747289283) (lf 3211543) (lf 8265105231896812109908) (lf 117111747289283)) (node (lf 1098997070630109332) (lf 10469720092) (lf 16844619802) (lf 1098997070630109332))) (node (node (lf 1812127763) (lf 1908841) (lf 126458199326806) (lf 1812127763)) (node (lf 26941055131685) (lf 2023635) (lf 963869282075672628) (lf 26941055131685)) (node (lf 126458200121538) (lf 3227975) (lf 9150593984532266614870) (lf 126458200121538)) (node (lf 53332287332425) (lf 136350717116456) (lf 16845094944) (lf 53332287332425)))) (node (node (node (lf 1089541) (lf 794653) (lf 131953475846196) (lf 1130517867491098672)) (node (lf 1286173) (lf 136904835899561) (lf 131956831289446) (lf 1286173)) (node (lf 1482931) (lf 2040055) (lf 117653516124224) (lf 1482931)) (node (lf 114912724082829) (lf 3375473) (lf 1130534357481406472) (lf 114912724082829))) (node (node (lf 9740205138888510980100) (lf 15772459235) (lf 15704342592) (lf 1130531063778312272)) (node (lf 126455112851618) (lf 15906676941) (lf 1008892084880932892) (lf 126455112851618)) (node (lf 1597507) (lf 3195139) (lf 1008923970718318664) (lf 1597507)) (node (lf 62128917192777) (lf 3359103) (lf 16844587030) (lf 62128917192777))) (node (node (lf 112161730035853) (lf 1892455) (lf 117661435084876) (lf 8560262142076933308496)) (node (lf 32438747504683) (lf 1657386792259289136) (lf 963862685005905960) (lf 32438747504683)) (node (lf 117111747289221) (lf 3195163) (lf 1080980466318393428) (lf 117111747289221)) (node (lf 52232641372183) (lf 94569274638376) (lf 138001997414426) (lf 52232641372183))) (node (node (lf 117110136283283) (lf 66528037642343) (lf 14362329174) (lf 117110136283283)) (node (lf 1062946280693907596) (lf 1859795) (lf 1116991671687970868) (lf 1062946280693907596)) (node (lf 48933703852103) (lf 3195211) (lf 1080987063388209242) (lf 48933703852103)) (node (lf 123709622509781) (lf 11543314476) (lf 138000118136868) (lf 123709622509781)))) (node (node (node (lf 4630814725) (lf 53332690034775) (lf 15435874362) (lf 138001863393348)) (node (lf 10537304204) (lf 61030076604459) (lf 136355146301546) (lf 10537304204)) (node (lf 1466515) (lf 2039929) (lf 1008923970718318656) (lf 1466515)) (node (lf 5436465223) (lf 3482023) (lf 1130496974353940492) (lf 5436465223))) (node (node (lf 11275411588) (lf 15772442819) (lf 13690830920) (lf 138004279394398)) (node (lf 2751766537) (lf 62129856929895) (lf 954848888949997596) (lf 2751766537)) (node (lf 13624713411) (lf 3178761) (lf 1117024657037197384) (lf 13624713411)) (node (lf 16107962577) (lf 3473791) (lf 138001863180310) (lf 16107962577))) (node (node (lf 2214731789) (lf 108203214782563847118798886) (lf 123159530176596) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 1085498367919390896) (lf 963864884029161516) (lf 90067113590792198824411146)) (node (lf 1026932878448541828) (lf 3162411) (lf 8634112170965712289876) (lf 1026932878448541828)) (node (lf 135254360342726) (lf 116559507521576) (lf 138004279394330) (lf 135254360342726))) (node (node (lf 954862087519248530) (lf 66527500738633) (lf 16107044954) (lf 954862087519248530)) (node (lf 7449485359) (lf 2040053) (lf 1008905279020679220) (lf 7449485359)) (node (lf 57729796874249) (lf 3375461) (lf 1080990361923141722) (lf 57729796874249)) (node (lf 123159866687700) (lf 11543756844) (lf 138002265882660) (lf 123159866687700))))) (node (node (node (node (lf 548869) (lf 52232909840411) (lf 116560312827956) (lf 1130512369530224682)) (node (lf 1252047976952643590) (lf 132506789404901) (lf 131956428636256) (lf 1252047976952643590)) (node (lf 91880723694654925561987088) (lf 8121147495) (lf 123151745499194) (lf 91880723694654925561987088)) (node (lf 129206375243971) (lf 3424615) (lf 9150666047623862812768) (lf 129206375243971))) (node (node (lf 13221601413) (lf 53332689952801) (lf 13690830912) (lf 1130517868967493702)) (node (lf 1017911383730471075) (lf 16175177963) (lf 6346436651858344083484) (lf 1017911383730471075)) (node (lf 16510238886) (lf 2056427) (lf 123151745499200) (lf 16510238886)) (node (lf 6375989319) (lf 3408249) (lf 1130534357749841932) (lf 6375989319))) (node (node (lf 42334217805837) (lf 1603338648727339044) (lf 15301640264) (lf 972868785286086694)) (node (lf 128104984289447) (lf 69826438324271) (lf 774711499179786280) (lf 128104984289447)) (node (lf 55530505183301) (lf 3244303) (lf 9150593979034708475980) (lf 55530505183301)) (node (lf 14430134419) (lf 10469507100) (lf 138004279394326) (lf 14430134419))) (node (node (lf 3288604689) (lf 9076870068535266394278) (lf 14228111444) (lf 3288604689)) (node (lf 15704883371) (lf 2007267) (lf 1116987273641672748) (lf 15704883371)) (node (lf 98531217821735768226848774) (lf 3359035) (lf 1080980467258097748) (lf 98531217821735768226848774)) (node (lf 53332287348809) (lf 126455112319016) (lf 138001997414432) (lf 53332287348809)))) (node (node (node (lf 1204357) (lf 745501) (lf 125356405981236) (lf 1130511270421233712)) (node (lf 50031738707987) (lf 136904835915945) (lf 131956697071716) (lf 50031738707987)) (node (lf 16107577516) (lf 7986798679) (lf 8456454202) (lf 16107577516)) (node (lf 15705137346) (lf 3441003) (lf 137997836386312) (lf 15705137346))) (node (node (lf 1122313) (lf 7181475939) (lf 15033172032) (lf 138002266046538)) (node (lf 1368103) (lf 16175177957) (lf 810733700873879580) (lf 1368103)) (node (lf 8120705065) (lf 210015244697710) (lf 116554273030216) (lf 8120705065)) (node (lf 53331750395977) (lf 3187075) (lf 137998642167828) (lf 53331750395977))) (node (node (lf 94568470126724) (lf 1099008067021611234) (lf 16643981384) (lf 972886377472131142)) (node (lf 127554691580040) (lf 1974385) (lf 8633850937998068514856) (lf 127554691580040)) (node (lf 125907840311491) (lf 3227927) (lf 1008922871206723668) (lf 125907840311491)) (node (lf 1098995421161226388) (lf 125354795368476) (lf 138000118136858) (lf 1098995421161226388))) (node (node (lf 1220629) (lf 62129454243941) (lf 128657222615126) (lf 1220629)) (node (lf 26941055131661) (lf 2056419) (lf 1035926877187342388) (lf 26941055131661)) (node (lf 15436792007) (lf 3260743) (lf 9150621006130030886998) (lf 15436792007)) (node (lf 66526963769429) (lf 11275321384) (lf 138004279394336) (lf 66526963769429)))) (node (node (node (lf 2483101701) (lf 696397) (lf 136351522422836) (lf 138000521216048)) (node (lf 18143888236565) (lf 136905372803241) (lf 136354877866086) (lf 18143888236565)) (node (lf 12148170915) (lf 16577781975) (lf 123151745351744) (lf 12148170915)) (node (lf 114912724033677) (lf 3408241) (lf 137998104707084) (lf 114912724033677))) (node (node (lf 79791760605864921497911300) (lf 15369789635) (lf 16107044928) (lf 1130534362313244752)) (node (lf 1384489) (lf 15906676909) (lf 918820090991411228) (lf 1384489)) (node (lf 5033730115) (lf 3219847) (lf 1117010363385823304) (lf 5033730115)) (node (lf 101553901350691461298454544) (lf 3383707) (lf 16844619798) (lf 101553901350691461298454544))) (node (node (lf 139271) (lf 57731273252903) (lf 136353133035596) (lf 139271)) (node (lf 58827026571307) (lf 132507191877809) (lf 1053934678895706152) (lf 58827026571307)) (node (lf 125907840311429) (lf 3277083) (lf 1117009263874228308) (lf 125907840311429)) (node (lf 103367511432038939215151174) (lf 98967321215016) (lf 138002265882650) (lf 103367511432038939215151174))) (node (node (lf 117108525670533) (lf 62129454243913) (lf 15033172058) (lf 117108525670533)) (node (lf 129753983303820) (lf 1859763) (lf 98964502741044) (lf 129753983303820)) (node (lf 44535120453641) (lf 3260747) (lf 1117015860944044122) (lf 44535120453641)) (node (lf 136903762043093) (lf 117659287601196) (lf 138000520839204) (lf 136903762043093)))) (node (node (node (lf 9463472261) (lf 69825498701915) (lf 16107044922) (lf 1103509465208782916)) (node (lf 53330676293661) (lf 1630363545429098570) (lf 15704506474) (lf 53330676293661)) (node (lf 3557072917) (lf 1693419988264484952) (lf 1035945568885194816) (lf 3557072917)) (node (lf 6376005711) (lf 3359091) (lf 1130500272888872972) (lf 6376005711))) (node (node (lf 11275411588) (lf 15772442787) (lf 14227767368) (lf 138004682096734)) (node (lf 3288670217) (lf 69826572574827) (lf 8265096193911231774748) (lf 3288670217)) (node (lf 13624729795) (lf 3227913) (lf 8486457149184428113996) (lf 13624729795)) (node (lf 5839167571) (lf 774711497837576199) (lf 138001997414422) (lf 5839167571))) (node (node (lf 3288473613) (lf 108203214755541699262988326) (lf 125358553464916) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 1085497268139327664) (lf 94564040310828) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 3195179) (lf 8855473099850629562452) (lf 1630279)) (node (lf 1777753) (lf 117659019165736) (lf 138004682096666) (lf 1777753))) (node (node (lf 954862087519248516) (lf 66527500738601) (lf 16643981402) (lf 954862087519248516)) (node (lf 7449468971) (lf 2007269) (lf 6040387642) (lf 7449468971)) (node (lf 99135754527527676485877828) (lf 3391845) (lf 1080992560946430042) (lf 99135754527527676485877828)) (node (lf 136354006221012) (lf 12080070708) (lf 16845094948) (lf 136354006221012))))) (node (node (node (node (lf 286739) (lf 794715) (lf 117659824472116) (lf 1130514568553513002)) (node (lf 32437539397651) (lf 136904835916005) (lf 136354475212896) (lf 32437539397651)) (node (lf 91882494582086001678942224) (lf 8121147479) (lf 126450683035706) (lf 91882494582086001678942224)) (node (lf 13691871426) (lf 3457383) (lf 1117019159881777254) (lf 13691871426))) (node (node (lf 13221666949) (lf 1843408) (lf 14227767360) (lf 138001997611078)) (node (lf 55528894341157) (lf 15906726117) (lf 774704902110019612) (lf 55528894341157)) (node (lf 4362510377) (lf 2056429) (lf 136347495645248) (lf 4362510377)) (node (lf 7449731143) (lf 3424633) (lf 137998641610772) (lf 7449731143))) (node (node (lf 80999653353768227677749252) (lf 1603336999258325028) (lf 15435874376) (lf 8560226106682844512324)) (node (lf 128104447402121) (lf 131957436268774) (lf 7822194198753371848744) (lf 128104447402121)) (node (lf 55531042054213) (lf 3326223) (lf 9150666036628746534988) (lf 55531042054213)) (node (lf 1744981) (lf 116558702215196) (lf 138004682096662) (lf 1744981))) (node (node (lf 5436088337) (lf 9076843046387410583718) (lf 14362034262) (lf 5436088337)) (node (lf 15704875170) (lf 2056439) (lf 98960878862388) (lf 15704875170)) (node (lf 14362927298) (lf 3350935) (lf 1053959967663145046) (lf 14362927298)) (node (lf 66526963769431) (lf 128654135607336) (lf 138002265882656) (lf 66526963769431)))) (node (node (node (lf 1597603) (lf 794709) (lf 126455917625396) (lf 1130512369932877872)) (node (lf 10404224881745549475850) (lf 136905372803301) (lf 136354743648356) (lf 10404224881745549475850)) (node (lf 1466419) (lf 16712130791) (lf 123153758814266) (lf 1466419)) (node (lf 1679437) (lf 3457387) (lf 1130500272620437512) (lf 1679437))) (node (node (lf 40134926016521) (lf 7181492323) (lf 15301640256) (lf 1130534361910591562)) (node (lf 11342766243) (lf 16175177933) (lf 8264952078723155656732) (lf 11342766243)) (node (lf 172627285327898) (lf 210015244697694) (lf 1008922871206674504) (lf 172627285327898)) (node (lf 62127843418185) (lf 3219847) (lf 1130534358286712852) (lf 62127843418185))) (node (node (lf 112160656171140) (lf 1099008066820260036) (lf 1032264) (lf 8560262136579375169606)) (node (lf 127555161366664) (lf 1657386792662138960) (lf 774711503340535848) (lf 127555161366664)) (node (lf 125908377182403) (lf 3277079) (lf 1026937269984641108) (lf 125908377182403)) (node (lf 1098997070629994644) (lf 126454307012636) (lf 138000520839194) (lf 1098997070629994644))) (node (node (lf 46732801187861) (lf 66527500755045) (lf 131955757547606) (lf 46732801187861)) (node (lf 97318390292621) (lf 2056403) (lf 1053941275965259828) (lf 97318390292621)) (node (lf 44535120453701) (lf 3342663) (lf 1026943867054456922) (lf 44535120453701)) (node (lf 66526426865737) (lf 98967589650476) (lf 138004682096672) (lf 66526426865737)))) (node (node (node (lf 4630585349) (lf 696349) (lf 12080627764) (lf 1130531061630828592)) (node (lf 18143888236557) (lf 1117024664621465828) (lf 15436071014) (lf 18143888236557)) (node (lf 12148170899) (lf 2023655) (lf 963882476215304256) (lf 12148170899)) (node (lf 1062963875027697860) (lf 3441009) (lf 137998104739852) (lf 1062963875027697860))) (node (node (lf 9740205152083120300038) (lf 15369789603) (lf 16643981376) (lf 1103509466550960216)) (node (lf 3288670247) (lf 15906480301) (lf 954848888547246108) (lf 3288670247)) (node (lf 5033746499) (lf 3252619) (lf 128649974726728) (lf 5033746499)) (node (lf 132506252353741) (lf 3408255) (lf 138000118136854) (lf 132506252353741))) (node (node (lf 9961593105863934033926) (lf 61029808136231) (lf 117661971955796) (lf 9961593105863934033926)) (node (lf 58827831877675) (lf 132506789224625) (lf 8634085125178692206632) (lf 58827831877675)) (node (lf 125908377182341) (lf 3178785) (lf 8412724220483030745172) (lf 125908377182341)) (node (lf 1108004270019068102) (lf 11274813480) (lf 138002668584986) (lf 1108004270019068102))) (node (node (lf 117110136348821) (lf 66527500755017) (lf 15301640282) (lf 117110136348821)) (node (lf 129754184654988) (lf 1728691) (lf 1080962874132201524) (lf 129754184654988)) (node (lf 57729259986953) (lf 3244369) (lf 123153758814298) (lf 57729259986953)) (node (lf 136904298930391) (lf 11543461932) (lf 138001863180324) (lf 136904298930391)))) (node (node (node (lf 10000343173) (lf 69825498701911) (lf 16643981370) (lf 1130531062973005892)) (node (lf 1297089471455658000) (lf 1630363545429098538) (lf 136355548954736) (lf 1297089471455658000)) (node (lf 1387137825643986964) (lf 136905708437736) (lf 1053959967663112256) (lf 1387137825643986964)) (node (lf 5302214727) (lf 3391859) (lf 1130512367516958732) (lf 5302214727))) (node (node (lf 106507) (lf 1876069) (lf 14362001480) (lf 972858889278324756)) (node (lf 7046832169) (lf 69826572574823) (lf 1008892084881145884) (lf 7046832169)) (node (lf 14161600707) (lf 3178765) (lf 1026932871938129996) (lf 14161600707)) (node (lf 6107619411) (lf 774711497837576203) (lf 138002265882646) (lf 6107619411))) (node (node (lf 2214731785) (lf 131407277777063) (lf 126458065109076) (lf 2214731785)) (node (lf 90068884532267570048622602) (lf 811059) (lf 94566456229932) (lf 90068884532267570048622602)) (node (lf 56630687899719) (lf 3178801) (lf 1035944470984310868) (lf 56630687899719)) (node (lf 53332287348821) (lf 11275026472) (lf 16844619808) (lf 53332287348821))) (node (node (lf 152833659912198) (lf 66528037642313) (lf 1032282) (lf 152833659912198)) (node (lf 1450033) (lf 2007253) (lf 112156226453562) (lf 1450033)) (node (lf 1663051) (lf 3424613) (lf 1117021358502264922) (lf 1663051)) (node (lf 136354476007638) (lf 12080119860) (lf 138004682096676) (lf 136354476007638))))) (node (node (node (node (lf 548883) (lf 745557) (lf 12080332852) (lf 138000118562858)) (node (lf 50029725442067) (lf 128108608659625) (lf 15033417824) (lf 50029725442067)) (node (lf 132503030833321) (lf 8523800679) (lf 128649974726714) (lf 132503030833321)) (node (lf 15705145547) (lf 3359083) (lf 137997836304392) (lf 15705145547))) (node (node (lf 73735) (lf 15101264080) (lf 14362001472) (lf 1130531063107223622)) (node (lf 88253503491431971867082756) (lf 15906726093) (lf 774704902646890524) (lf 88253503491431971867082756)) (node (lf 8120705077) (lf 16779215084) (lf 954875276826345544) (lf 8120705077)) (node (lf 7449862223) (lf 3449251) (lf 137998641692692) (lf 7449862223))) (node (node (lf 112711552835717) (lf 1603338648727093284) (lf 15704342600) (lf 8560262135479863541828)) (node (lf 96768366002312) (lf 16108085482) (lf 7895981175048344272936) (lf 96768366002312)) (node (lf 55531042086981) (lf 3162391) (lf 963886874530332756) (lf 55531042086981)) (node (lf 1098997070630109380) (lf 117658213859356) (lf 16844587034) (lf 1098997070630109380))) (node (node (lf 5436219409) (lf 9076870067985174806694) (lf 123159664394326) (lf 5436219409)) (node (lf 1417261) (lf 2023651) (lf 918833285130879028) (lf 1417261)) (node (lf 15436669122) (lf 3162439) (lf 117656200626262) (lf 15436669122)) (node (lf 66526426882121) (lf 131952670539816) (lf 138002668584992) (lf 66526426882121)))) (node (node (node (lf 106663500726404) (lf 794701) (lf 128654940913716) (lf 1130514568956166192)) (node (lf 10404368996933625331722) (lf 132506789388457) (lf 128658296356966) (lf 10404368996933625331722)) (node (lf 3959857203) (lf 16712130775) (lf 128651317035066) (lf 3959857203)) (node (lf 114912724082885) (lf 3285391) (lf 1130531058946473992) (lf 114912724082885))) (node (node (lf 9740061023700435124228) (lf 15504023779) (lf 15435874368) (lf 138002668699728)) (node (lf 15503532199) (lf 16175177901) (lf 85767947288604) (lf 15503532199)) (node (lf 4362477601) (lf 3187075) (lf 117653784674376) (lf 4362477601)) (node (lf 62128917192781) (lf 3416479) (lf 16844537878) (lf 62128917192781))) (node (node (lf 112161729912964) (lf 1099008067021611204) (lf 116561923440716) (lf 8781623065464292442182)) (node (lf 1400875) (lf 1657386792662138928) (lf 1008898681950650408) (lf 1400875)) (node (lf 125908377247941) (lf 3162395) (lf 1035944469373599828) (lf 125908377247941)) (node (lf 1761367) (lf 136349911810076) (lf 138001863180314) (lf 1761367))) (node (node (lf 117108525670547) (lf 57731273498697) (lf 136353804124246) (lf 117108525670547)) (node (lf 129754184655018) (lf 2056371) (lf 1080962874132135988) (lf 129754184655018)) (node (lf 40136939708425) (lf 3457353) (lf 1053965465221333082) (lf 40136939708425)) (node (lf 66526963769417) (lf 11543248940) (lf 137999849668644) (lf 66526963769417)))) (node (node (node (lf 2483134469) (lf 630813) (lf 524346) (lf 1130512371275055172)) (node (lf 1286284) (lf 1117020816129425576) (lf 131957099724906) (lf 1286284)) (node (lf 1466531) (lf 2023639) (lf 1117004865827602496) (lf 1466531)) (node (lf 1062962225558880396) (lf 3457393) (lf 137998104789004) (lf 1062962225558880396))) (node (node (lf 1122436) (lf 15772475619) (lf 1032256) (lf 1130531064315183192)) (node (lf 3288670245) (lf 1957999) (lf 918820091930968092) (lf 3288670245)) (node (lf 13356277955) (lf 3482023) (lf 1117015860944044104) (lf 13356277955)) (node (lf 131956429430988) (lf 3441023) (lf 138000520839190) (lf 131956429430988))) (node (node (lf 1140957193) (lf 108203214782563847118798918) (lf 14227816532) (lf 1140957193)) (node (lf 58827831894059) (lf 1085498367919587536) (lf 810742496966901804) (lf 58827831894059)) (node (lf 954875284410613892) (lf 3178789) (lf 9150593983432754987092) (lf 954875284410613892)) (node (lf 135254427492562) (lf 11274879016) (lf 16845094938) (lf 135254427492562))) (node (node (lf 117110136283269) (lf 62129454227529) (lf 15435874394) (lf 117110136283269)) (node (lf 3288719403) (lf 9224480056518695862450) (lf 963869284760207412) (lf 3288719403)) (node (lf 57729259970569) (lf 3424599) (lf 1053967664244621402) (lf 57729259970569)) (node (lf 136904298930389) (lf 136350985551916) (lf 138001997414436) (lf 136904298930389)))) (node (node (node (lf 13221568645) (lf 69825364451415) (lf 1032250) (lf 1130534361507938372)) (node (lf 2885984291) (lf 9224444023324234498250) (lf 16107159664) (lf 2885984291)) (node (lf 16376045746) (lf 136905708437720) (lf 1080981565829988416) (lf 16376045746)) (node (lf 6375989323) (lf 3252619) (lf 1130514566540247052) (lf 6375989323))) (node (node (lf 221195) (lf 57731139018789) (lf 737352) (lf 972858889681436692)) (node (lf 7046766601) (lf 69826438324327) (lf 1026906483659063324) (lf 7046766601)) (node (lf 15235342531) (lf 3162383) (lf 1053954470105006156) (lf 15235342531)) (node (lf 14430150867) (lf 94562295316487) (lf 138002668584982) (lf 14430150867))) (node (node (lf 3288473609) (lf 131407143297191) (lf 131955623329876) (lf 3288473609)) (node (lf 129204227498147) (lf 1666396739890462770) (lf 8265105209906579554348) (lf 129204227498147)) (node (lf 98530627489893313900199942) (lf 3391797) (lf 8855491114249139077204) (lf 98530627489893313900199942)) (node (lf 48934106603593) (lf 123156577386536) (lf 138000118136864) (lf 48934106603593))) (node (node (lf 1252047976952643590) (lf 66528037642281) (lf 125359358771296) (lf 1252047976952643590)) (node (lf 62125695672361) (lf 2007221) (lf 1008918473160097850) (lf 62125695672361)) (node (lf 99739700883462732043010058) (lf 3457381) (lf 128651317035098) (lf 99739700883462732043010058)) (node (lf 136354476007636) (lf 12080185396) (lf 1130500274902138922) (lf 136354476007636))))))
set_option maxRecDepth 524288 in
private def p11609 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc0cd81a7033e068c05483b1014e0b2405e825f05b618843138029030a019404b80f10c2e02540758177094d000e335800505da19ac19182c904be0b940ec80bd0056005c062800301ee16d430181d1025e1342001c66b002e00fc0138055067e0d0c1d5839f06720da40468002805700ac0224103844605e40d940a98646067c0d180a881f3017c03085e105a6179a068c0d10c3103b61d7839d05bd03a600980b9005d038e191819d0342189431d80db84be0b22069c027002a05dc0184019804e00ac19185f90cba062c2fb81310272074400c815e81a305bc0b040c184a202c2001c02706460b2412f80bd04a216ec2e18175000502f6191825d059102ee0d383b080fb0d140b1836506d9018e034807c807702ec2d28063016600ec2c380630172172205dc06b017602f408d85c8817b0c8c20740bb85c20bbc09040b785a60b1a05ac3a70749018e19183e500c603442e6406385de0b9409185d70b5e171c06080bb002e17242c380090b9600fc0d380fb00a5006e00d8036809f0af4004404b8326013a01cc32301a2012c00480f9016a133426583bd07760aec160803900b6017c03185888133172c14c85d280730b841768039003a006c00f81cb0132131410a84a2816b03f40258005016a02dc2f7404b81a20b9419182ed059219ac12f825d03b2034c02580bd099a132410f84c6817b02f409785ea81a7137426184db09b2087c05e863881a319ac07e80c5804202ee057831e8077007401d40a78646181432e860281430e7c19d408187660d8a032c3230cba061c2ce81910c45016e33a810480b30b7c33b837880830af415c857e807b015419f8343065e0cd419c83690007000c01940298646137a010c66b000b008406880e3001200142cc85ff00b600f407c85df0b6a181c03285ca800b002401080d1008203ec02c8097014e03ac04081a700b603ac00285b10b5e04bc01440818bd2175c0258029812a1292002c02901f6010402a8343066a0d2c03e800500d2175a002c029064601f4040800500d2074405080a98ba219742e940a78b2e164c2d080a70b290236014805f0176015419f8343065e0cd419c834b005e000403e4059801200842cd80fb0082178402c85b70c261734032c1a7012a019a025c12f0bd1011605d80bd0b1d000e0018160807f00fc02085ca80430c9400b80ef001202a402080fb00420114059867b011900862f985b30b9217742fd8063034e019c0488093009600842d340458012005c05480fb00820c94077832305d60b8402285e10b9a16dc30981a700a6163400d804f0096024403380650c2206440c9860f049a182c14c820309a615dc062823f0c29019e014867880a700a4009805d005e01543398338808b002400b80a9013e0c9407780e9008a0c8c029806300ce02842f384df0bc9011607d8041064601142e385b10bd201a401481a7014201542f283430cba0cd42f1834b01070744041404581f60104022835d065e0cfc1ac80db025e0efc26e82c100a9011607d8044815317fc2e585b50c0e177c07c803f014f01a401481a700c601541a18335069601f2050c0fb00820c8c0d0829909c2036c1ad83330682015403185c7040617a2046c0b70172163200cc5f50b1605bc2fb40178646005a004c32506460234335800901de005e05080e48013034c33585ed0bfa1714014810300fa0d1c1978339001203042c8801300ba00ba004c08d01ce005c2fe80ed0c12027c06985c50052040c03e8347065e0d5c053834906660cc4020817f0c660064004801300721642004c3230152002411e8131031218b409981590c3d029e0088021014e046c2d64019813e01040c981910c3e18b400c8133001105fe2e280290bda040c03e834b066a0d0c069808d002e03b43048041064606a4032863b044a0ec4111805509aa035c267410380d2176a069c5fd002e02cc05c867b0b2101160978102802f023419280f30b4602342f68059007a039c19180e50bfa003400b85db012a011419e832f069e062c31d85c50c5a01a4101808e81a30c9407a408d87ea038c30480410bda18ec2e285db076219c4034808d00b2017403285a30b2218cc00d804f031a06440c9862d0c3e080c099808f02fe0d4c1c78372811b01a40148041064612a402a80d101a6143c0468507069e086c1978355013912a60348029095119ee00d80388cf301a402a84a9867e0d041a1832f06660cd41aa835106960274047821900fd0fe61a383ab06710fd61fa84a907f119de1d9839a81c70c8c07144df8322061a254c32305da0b9431d85db0bda087c10d82030ce218b432e818703b212a426f8097032208921c4c3af071119d602a835d0ce70eac19f46718122024c04a85ad0b4618a6010804a87630c8c0d1819f0c521974316439787620caa19bc337072d19be180832b0cdb195418d466b85de0b94091431f86460b220f9c2fd03e60c7a334c2fd064d199e181827506351996180832c86bf0ebc1af41d3861605740e946638622198617c831e8cbf0ca41d8c2cd07620ecc1c8465d8276062a08fc2ff023d196e1b5838f0699063e17f824e830b04e40c24167826e059a0c2c18f030919661d1837b875e0dea32bc2b5064d19561d0865387660ec228cc10105a1144e28c81e503ce144a28cc51103de14622a1c1ad0362150a0bdc15d02f5) (ReplayFast.packedGroup 6 0x256178803081270a8c1934091861e1982047c323064d023618b81d881170bac1934035837e00d2044c14f0059021e0398026810b08d4119800e81070a3400a407f816a0e2a026c023009901f615a8196800f08ec0034069827e04f417b4067837e00a2032c111023d00ce153803280c70be41934061803a00da02fc3a7070501761d3837680b70e9c1be405787320e3202ac3990709014e1cc836e808b0e641bf403d876600f2020c3b3070d00fe1d98380807b0e6c16f403b861e07ca01cc2fb049500d617e81c880670c8c150403185f60922017c2fb049d00b617d824c80570bf40e6402985fa071a013c2fd03950086191829e80330bfc090401585f20c72009c2f90641004609d8164800300042c840078472003a002c4d709c6049c26d400380820c8c2c0857b057e15e2000c3230002017c02b8061000617342ca85d5005202dc01940038002018402b805f00ba19ac00b82e105d60b9419283230bc2177c2cb85e70052179400185ed053217a41018535005a134c06185eb063a092c2be82790aed000e000805d064603e416340018cd60c8c00080030ba2197401c8032800719ac00b8003002a002407d85b5004e17c400980b9005e0ce41d5834700c5000e00a866b0006000400880090cd6005c01f802700aa0d041d68371000a0c8c00c80210cba00c40038069005616f2018c3230042197400c866b002e00fc013805506860e7c1a58341075a0dc400280350b621794015807f039e00c201ac3230cba19ac00b803f004e01541a1839f06960d041d68371067e0eac19c800500b600ec0e780310056014c2fc403182620592010c0010cd6005c01f85e30b76014c2fb40198cd6005c01f85df0b6a014c2f840058002000c3358017007e009c0028011002a002407d805506860e7c1a5801900c6170200cc0190cd6005c0008005002a002407d8003002200fc1918203004219742f280670b790086000866b002e00fc2f180670b7500663358017007e000c0008011004e001400a800901f601541a083ad06b60c8c0488089003200843124019811202443358017007e000c0008011004e001400a800901f601541a1839f06960da41a083ad06b60c8c10180310cba17942de8093012a16a42cf862901ce0062018c203010e02242f185bb0c4200ec04a80650432087c0d482250a190056001866b000200440138323058e02f401c801505a6189c1ba8623017e0e7c0bc833b00690046191803101761894071801080630c8c163803905a618940cd8622804317a432e8093012a18ac2d585a1053218a407380dc802b0004001866b06460b1c05e803905960b4c31285e30c4e040c3114005814e080c30340018cd6005c01f8027000a008400085db0b9600f407d80548003000419180150a0e142c002815b00060bac1728009057e0aec2828509008a098403482d509f605cc2df4015804200143358017007e009c004801500aa03ec04280690b6900060418021000a19ac00b803f004e022c000805502b60b9419182ed03b201f40044001800619ac00b803f004e0cfc1a083ab075a0ce41aa8351011e000403485b10b8202740188221044605d42df81b905aa170a045c021000a19ac00b803f004e022c00a8055010b19ac00b80270646002407d85b50c0e0744101803b0c0a0d340c5838f026204e41b5815f02de180200ac343073e0d2c0138063004219ac19185c1040616f40c58015027216e2041c089010a0116002800902b619ac00b82e506460bb40ec804500fb03ec2da860703a215941618566808b19ac0108017007e009c02a833f06860eac1cf83390696011402d803b03a217ec029c0b900a5016e01380e90b65011601385e9010616c200cc66b002e00fc06c80dd013e17f42fd8299003100f601080050cd60c8c019818b002a04e42e7403b804e01fa019c66b002e00ec04c85da80570a640c0401586860e7c1b4833f07560ce4098800d004e00540b7803302c202cc0604021800a0694004400580060c8c16382d3000a068c0cc862e800b000c19182c705a60b24128866b017a056c00b803f05ca0bb4002803b0b9617642ea81750b8e08940ec85af0bae02fc11181d10042035c280400580060c8c16382d30592094433580bd005618c40b985c3000a18e2015c02b0bd205d401385b1017e01a40e8803507f201fa015c17506460b241288027007a02fc01a833907560d9c0b08135005500f60ba83230592094401e800580d2001201ec00306460b1c16982cb004e16fc11180bf036600d40508374800b009c01e40038cd6009c19180030b9a00142db8613059202f401c806904a218543068175034600f60e8807f0cb6058a01cc32301b50086013803c8007008433583230592097c12880bd0006005c01f80270bbe17ac2f185e901ee05d40d185b100aa074403e402b804e0c8c315865d03161894098813901a1004632e862a8007000c3358323058e0012001c66b000a000c3358017007e009c1928323059202f412f82db0072039c02280f701d618e401585a1002200a419c862b0756038c19f80548023009c01a80d3005e05d430b801100961672022c66b0006005c30340398cd6000c00b8607064a19ac05e82db002e00e4078802900060b2c07b866b06460b2412f80bd002e00fc013802b0c4a18ac0ce805a800719ac00b83250646)) (q (ReplayFast.packedGroup 6 0xa6e135829a834f0aac0d341dd85fa0772034c2e300d108be191822e804b06fc01241198232048a0f0c1e1051901a617382f305d601a214fc2b70469095e114826f04ad0a7611682bf04b10a6e114817703d603da053c2bb014e034a02dc2bd00b5090e15281e8823b02941bd835f023a090a070c3cd08ba01b420640d581aa091a034c06902d1003600680e082cb06fc0e0816481270c8c049415182a2009a145c2b501e902fe17d80be80b709ac114805a84cf06fc12a41d1856600b20e3c1c703a10946159819e83d308c4016407583d201d412881ef08b1075e18b81d68437114c2008127084507760df81dc83eb07d4108820b0a45008613380110041064e09483e080b30164120404d8326013210cc21b0432121a02bc0fd00ad03c615980f084c3049c2154255829e00a2045c08b001d05861398160804b00d40f880250051093613582bd060e197a125c143048109160fb8662845f0aa4031409b884e026c1e3419f845e067a02dc2cd00b6090211fc0af019107ae02a83b883a706b411241cd8ca602a20cfc2870071066614880e280af015c0cc410584aa041201ec10f0079066613080cf01dd03e615980f9005901f6024807c82ff07340e94153856a054a0b7c2b302fd0226158808882af00940ab40b1815e048a045c08f0161000600082fb05560a3c0454165862a02bc0b240a3815a028a084c30102110006000809681cb0394079412b84960306060824d025504b606a812c8227044c281820909fd044e102820f09f90426090828a818309341fe400180020aac17d832705d600b2000c2ab0332000205ac315011e0bda011c245047d00060008109004502c618b816e809702d401c402380020aac17d804b00460b6204ec301013a0312047c117011d012e18f83268047008c025408f8232003a03ac43b03d61102000c08f00460a6c33d82ab05f602c40a68327000201d4125824d0256067a03ac075018102c6011804905560bec0ab800d016219ac19340c181820064089800e833f067c276408f8556023a14dc2930591022e045803883870c5c0e1811905ed0a6621b84a1024e1052132c407043e10120bdc1ad02f5086e10d826508e5086623e821908e1092e209824b086904ae09583d2852f049421b408f85f6023a149c2fb0552023a0f0c1e1040e10ec0f3845483c30a4c0f681e10a5d0a4e2a381e70a550a3623d820708c1066e062831b024e066a145c3070ad504de09b816882f308ac14d40a185760284062416185720582053c37b02f101160528045014d0a0e103842884ef081c2b640b981720e42138c473040e1162132c21f08cd098e102820d08ad087610284748437086c10e846484c308ac14e4249841a092212fc20d040a15320cac2050a9d03fe07f82ce82fb05f40a0819482030404167425d8752015412c425385560662017c2ab005d09460f581ed0881093e08a844a849b049c09483d483d3121422581e908c1092e09283e8849308142a841df84fa0f9a09cc1df0272091423041df849609240ef424b8a92155c0f3852c849307840f6853083bf14dc0ef8568848f08b415c829c813f06b404f41e588120794202424583ca07bc21e423f8882079c23342398a4a082428b40b385f602ca11ac315015e08bc1438262844b0af413882cc82cb0594132422382ba03da110c2210ade08242a04221841e081429f411d85ba0472101c203095a082c27c4203840a084425541f5895e081425841f3846a00e20eec31305ed07660a0806b004d07562a782090a75074e0e98205041612ea0e9c54b042212e20e8c553040a155a0e6c2150399073e10382130a790736103820d0979072e103840683930afc1838328838f083410385728373081c1068574836708b415f8160834f0a3c16d41a1862206820d2c1b505ad067e0cf84f28347026c20441a185260052022c0450239067e15f84ea833b090432c80c483370c142904199845e0a0c01c419185b2041c14b408782a2021a0c6c1270849062e09384328313049c218404180820e420c3c27101b5061613e831a83030af4138866e82ff0a44017417987260b320bbc307057a0ca20bac55f057a15620b9c2bb057e156a0b7c1c305ed02360e1808c82c70ae42ae416182ba095a0afc0c506360c1427b4159824e14720a9c153005904fe07e80f4820b094c082413d84ee035a09dc06d013618f209cc1e903d6077429940f7860e03da06cc2fd01b104d6135808282670c1418d40bb851602ea097c207025d04c609383fa825f085410984b682430c2c18283090b09047e22b820b0789046e1388444822b108409383fe820b0c043368328820704dc0b240fb854e08e40c1802081f30bc4013409f813e0b3207bc2bd04ad02a615e80a881e308bc01c40eb84520902074c0a5048d039e0dd81d281c70c4400a40dd879e0f0c09383c081b70c0c18d40d9837e0c5c17b40d7828a034e115824081a3050c13c824080130c8c1628008818b0c0418d40c3862e0752060c11500e2006205fc2b3064d016e02d8394817b06b416640bb861a0052048c1f5012102e6329832a816f0adc19540b585e6047a022c04506c100d60f8803481670aac19340a9860e0caa053c22b04890286167809f866e0ea204ec6550659020e114824280f700fc1bc40798622020a005c07b001601e204cc2bb0655) (ReplayFast.packedGroup 6 0xa640468097023d0236180801903e20094014808f03ba026406a407380ca0c6410d821300af01c401c400f80ca003c023c0a702fd003e03982b50042019400c8319049e05fc0f780570512041c04a829903a208a418183a900aa03d4023801b018e02ac056829d04b6096406a815b056e03ec046800e80af019418c8073056a093c0bf81ef00320b5c14c80c502ea0ea402b80d4816f083c10d40218042025c05b40a7841a00e2010c0650632086c0328319049e050c0a5801900420a2404a82df053100860328319049e050c0a58019047a0a5416b8315015e06b414c8301014e027c06a82b705520082039c31900ca01cc10d415f820e0a2a05bc06500320c64127814b02f60a2405782d703ca0ad414c815f07460ea41d083370ca6062405b80d483130aec0e140b786020c5405b802082f7019418c824f029608f414a82af03ce05ec0ab82b7045a0a620bdc06502d9041610c864b020a190a0afc19b02bd05b60fa81270405056608b80ad0245025e024809681330aec04c81df03520ed20abc1b5032206920aac2dd01b505360a5824e828f085c06e40b5846e02d207bc22502da03da09cc2290445044e0ab814680530704014410b85f204e2029c2bd01790016032800500a609440604053800a019418c812b0097094c08581ea800b019418c81e704660014000821b012a0b5c07c83030096045406a82b900a6027a06ac189081d00160f3806500320c6410d8095060600040028243022a0b5c089814b0636027c1d482b900aa0cdc06a8430822708cc03280050632086c0338073841e05fa002c31903ce08cc032800100320454025800500a7063c038814a800b04540a0809506060c6410d831b0752014c02a8337000a0354039817b02b1035609382d502aa05842074005812a0c0c18d83a307120c6410d807104120014110820f022603542b8404b80ca08cc08a81410632079c000809500320c8c0258299029603141d08653029a02a416a414d822a052c06283a9066e014c04a8319043605640a6817b82f6062a119c065063200e4109821a82b313a40ac84e483cf01940f2c31903a7037410b821a831f019408a81ef02ff0984204414b83ce052c093840480e701cc28f851b0a2a063c28840858a26049c0f2404b8486012c042415989de139c0bd84ea82ab11b41f9817f08a1053628f851b03a61452039c159081d009e1788073004d02160aa814d010907ae143823e83a3031406d849481f3074403980f8804308dc010400d840a10a2003c007001a003a0e1c2cd035306a40bc4175854e070a0b9c20508f5051e21d81470885058e0b1817302e900ce0f580a8801b003401941638ac6058c2b041af8a8606ba116c0190cdd0846105847a83870c8c334411f8386047a019c183006507ce245814508bd0776191823703b906be29c8529035e14da0f1c441040a10fa011c0230475075e10283dc8047008c0eb41ab835611820efc2bb072d075e24281e308dd075615886688387085410383c88357085410384c081b306ac2a24085810a023c06c417d88020824203417986f60e24069817d02f101fe0f6807e834706c41d4833705b5046e08d825f04ed01ce039806f0109067e0d183c0831f0ae405e418d8416101a026c28f00990586185816082ff06b428c4157828a050c227414b83ce109a097c479040a120a08dc25f0aa9044623f821107950386125845a805f053c017404d855e013200cc26d00320384088812f04fa046a097c0e104da0064088849104ea1122094c2490905044611a819f054a0b1a070c06501c20a0413f801909ea04a4070c01903be0f5a045c14b011500e60c68402803309b400c8269055600e4175866880e306fc0f881d6803309b400c83190002094c03882fb04d2024c13d4071845a04bc13a81d480970bec19182310385006613682ab0096038413481f30222063c01c8019046601c40ab40e1822a0b2413a8095881a049c217404b84da09a4155804b04da0aac13482c902fe0c6400082e3012a008c005827901c209d408a4095829e025412a417f86320b8c136800104da099c0bf42e3863209b4155826903fe053c01882eb055619a2164c25304d909ee16481a484db09ec136848904ea110a13cc2190c7d09b61368279088909ee1718065032609e413d83d68327064c2054077803a009a038c07700e1069615681a485c70b94057831505c50b9618c824f04f20a82171c1110245069e19181a680e301c4007424b842a081c25f422d845a092a161c2ad0585019e0f8806680af0aec02b4185884206141ff42e1814a0fc201bc0370195007e065801f006d059617881648497092c2934147828e10e2116c215042612ca0c2c12507ad03ce15a804901e5015e19b8057059d00a60a48028813f061413e809e82c308b40b042df8452067216ec65901d50a2e024828a80c70acc03142db85720b32135c22904d6090209cc2fd027218d20cac20d032907a615481e885b3127416bc43305ab049c208407f830e01fc123424b842e084c25a423b8046112a06fc26f0452092a051c0df0476028a169c25505e202220d3c08f001e08ec06c404d820e00bc0d3804d01e904c6098841c80db11841e7806d08250b06160842c859710cc1f3812508210b0e0da82da85830f84092840a85471234150c40b024e10b214ec3070539))) (q (q (ReplayFast.packedGroup 6 0x82c01e4015805e003c00a80910255005601f802f001e04ac00e801b0622198400a824500f2076c1348285004a0b2c0c2803300aa015c10f802080af0f6c2028125084d015615e8177076e0ee402e833701ce03fc08084d080670f8c2178125081900be01f804b001e00fc0cc802f0066086c028c04304261182021c1f100ce06fc0b380c280670a34018c1f104cd00be01f8199051a00fc00782450066094c14782ab005e00c4237824f07ee124c10d815d0002037402880430b3a02ca019c03f0096003c122846f049e0a6424e83f70926048415e82730066003c122803f00aa009c11c40558422037201fc03f0006011622d820708e900fe001800f048a1232007c03f02fe003a01fc00f040a00f2016c07503fe118406e800b027610d2007c00f005a121201ec429024e101a016c00f02e5009e0a78027056200b2018c069026e00c2012c02507b1003e01b800f040a008201bc199006b000c10e847e8037006c1e8402b8006046a006c111000701940068003025500360328003001a081c010400d801a0c44330802b03ee0092015c003001a0c4433081f700ca008410383d8804b100c092842480430f742038125085100761f5829708290036032800c80370fbc09283ec801b000c007801b001a049400e401b8006075c007c3df085604942044007822e028a001c0070006024401d826304e1002602f81608007006c0038311004219840fb81a101760c4400a826905f20194007800902c6081c001847680130684004400f804a003c01b802b08d2016c22a402b847a0c2401e802b006a0ffc09a826b014a044c32b83f0807b08ac222845d081a04f40dd8379007a106201bc46b091e00ac223400f889211b422f8497001e1242012c49b089a127c2318495027a0de401a803f09360584238401b800e068401b8091017600ec0228025025206e400d8145041a1102022c195090100de00383110342019401b8015017609a4022805500ae016c02c802b07fd016e21e8035028a09aa02cc02b006a04d411782e080af08a4226841508e205140dd830b04d60de401e841e80ab08a40e2823d089207cc24f841108da0c1c0dd8059021e106a022c20708ed00de0038311034200843308015017607dc134843b08ba115422f802b08c5008600380bb034200dc0f1812f0432008414d824d02ba06c423340378902081423b400f861609bc06b807b0365001e007828d000e01c401b401b806a09aa003c00f00ca11bc01b8299000e124c0228499057e006c23d821f0412072410d83b5036a0ab4127826f02f1006e007806509260a64237801b0939011600782fd008a024c24e404580ca0a64007801b88f6087c14d815d049d001e057800705120152003c00f00ca001c24c822b062a02bc23782990612127415d847b043e06f419483b501da04340914007862a056405782fd00ca048c08c82f508f6082c10480dd0436021c00d80070292060c03e4037801e05cc2424035839a0de2019c0b9020100ae0198138802300440818196805306bc2c180d90a71009622b820508b1008623e8205090d003e032800e803f0c6406e821500ad003e00f8319001e03741058428803f049c18c800f031a0372007c00f00720084141400f8056008400f831903e2009401a806700d601bc0a08429001e082410d400f801e0fbc01481a701aa0ff420b810f008900ae010802b050600e2015c319029a00841fe800f07de00640158427074604ca015c37b063204ac00c80a50056020c17482f501620252015c37b023a07640744021804200e409381ca8043003c09383ed003e006418c8021006a019c0378299028200ac06a80d3080e0de43298081026204b41008664805700940f881a7005205f2010c319029a0c6414c81270032099404e401f82fe00340bf8127003b0814203400f80ca003a00dc3230169003e0078019063204ac010801d003602bc08a8037004a00e400f81450c36187432b80728037007401083190256006404a811500360b5c015803903da05140aa402b86060c64033829902820af40c080eb00b60de40b8803f04ad007618c812b001e05fc03080af006e032c00e820d007205940a8802a806f02bc01b402b80c20c64095800f022a05fc00c80af00560b5c0d8821b036e050c00f864480c30c6408a809502fe07bc33383a306f6037c10d82b507520cdc095801902da0124030815f05ad01860d8813f05a1008618c812b001e006401080af022a052c030803903f6051400f864680c3003c18c812b004202bc02ac165003e032c03b80368043008404a8229022a052c02a83190256003c00c81070586086c0a1819d0531015608a814b012a08a418c801905ae061c1d183a906f6015419b826b01ee0a62010c3190256003c00c817f010a0084057802b05ae07f408a810b0c6e06c43288657036d00ae18c812b020e0322010c00f0032011c18c817f012a021406d83a306f608a408a80d1043607f41d48337025600a40b4864d02ba008416b81070516026c3204021845206c412082d1028203f406680610055003e03280c1001e0084144801b820e0abc0328019063208f404a8229060602340da8157056e03d4113801b03b6031c18d80ab04b902360328319020e0abc10d80ef01ea006c0638213002e19a401c4021847a0c6414a800f0042019416b8073056a) (ReplayFast.packedGroup 4 0xc1518009007600aa004c0090342005400980010099004e00481a1001b000c1514009802a003412881990012001414c824f00220b6410d846f02120af40d682730cbe087c23d4009801a066400a8251049e004416c8273001205ac145829901fa0af400981e103f60a4c162864f02ba11bc05080d48027053c07c4009801a06641278009004e06aa004c19905b200541288011029e0b4c0f481db053202a40c083b708de002424c4011812a124a006c00d00060a8c122845b039e000c151831102b2005415a8011045e0124072401180060034151824501c1003600a8035001a001401b8251005206dc0fe8023049e11bc249815d02d61922006c037002a00d41598251001a0124079801103fa008c1698299038e02fc04a801702090036009800d0332074a009c015001a004c0fe802305a6011c005c00b090a01b4016863d033e13c2009c311052205bc009814f03f1005600a831900060a8400d8001002a0b5c00a83190256000c150802100960254012821b05320af4180800f049e027c0f680430071008600d80150632000c1508001002a0c64012821b0532006401080c507520cdc16b811500060a8418c812b0032014c05e829f0129009600a8025004f00e4103803c804b005400182a1004e006a010c14b0229006e00a831901ba)) (q (ReplayFast.packedGroup 3 0x160048015001602440098011001a094400282d7012a00c400380f30072093c06a80cf00fd0046005800901220b6400a800b00120244008821b001a094402840118012002c0488015001a0944009801105320af4003828b01e6093c24c80fd019e09cc1678041048d004e0058009003e004c004800b0122086c048814680270034004800b012200c406e821508c10036004800b01220032005c00b002a0024009800504a20064003817f05ae045404a80d503de068c3334007800e0bec191823103d2054c045400b8026002c0cc80b70909002e00a8013002e006c03a81ff012e002a00dc08905d6075200bc1990027) (ReplayFast.packedGroup 2 0xca001c00080150006002407180f10009002600380010256003c1428003048a0112003c00102560054003800100f208bc03182c500660b2c027801c800f000400182c0800b064c2464001800600140d0800700020a8a003c015000a0684001804d0545))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11609 : (runProg 5 (evenMask 217) (s11609,get4 s11609 0) p11609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h91 h94 h95 h100 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u91 (R u79 Z1585 79) 91) 95)
  have u93 := (R u95 (R u91 (R u79 Z1591 79) 91) 95)
  have u127 := (R u95 (R u91 (R u79 Z1598 79) 91) 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s11609 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u46 Z2299 46),(R (R Z4788 u12 12) u76 76),Z6464⟩,⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z2686,(R (R Z4884 u12 12) u76 76),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨Z1197,(R u57 Z3019 57),(R Z5552 u93 93),Z1197⟩,⟨Z1897,Z3784,(R (R Z5836 u109 109) u127 127),Z1897⟩⟩,⟨⟨(R u65 Z66 65),Z2454,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z6632⟩,⟨(R u65 Z849 65),Z2770,(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z849 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z3121 u92 92),(R (R Z5624 u96 96) u127 127),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u7 Z1993 7),Z3858,(R Z6092 u111 111),(R u7 Z1993 7)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2581 u54 54) u58 58),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z7484 u80 80)⟩,⟨Z1002,Z2839,(R Z5034 u109 109),Z1002⟩,⟨Z1712,Z3384,Z5734,Z1712⟩,⟨(R u121 Z2117 121),(R (R Z4735 u12 12) u76 76),(R (R Z6224 u75 75) u111 111),(R u121 Z2117 121)⟩⟩,⟨⟨(R u7 Z341 7),Z2660,(R (R Z4866 u12 12) u76 76),(R u7 Z341 7)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R u121 Z2950 121),(R Z5288 u109 109),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1788,Z3568,(R Z5785 u127 127),Z1788⟩,⟨Z2245,(R (R Z4762 u12 12) u76 76),(R Z6308 u80 80),Z2245⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u62 (R u46 Z2356 46) 62),(R (R Z4792 u12 12) u76 76),Z6492⟩,⟨Z609,Z2699,(R (R Z4889 u12 12) u76 76),Z609⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R u57 Z3030 57),(R (R Z5563 u93 93) u109 109),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R Z1922 u69 69) u109 109),Z3803,(R Z5972 u80 80),(R (R Z1922 u69 69) u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2509 57),(R (R (R (R Z4830 u12 12) u76 76) u96 96) u109 109),Z6652⟩,⟨Z887,(R u126 Z2807 126),Z4928,Z887⟩,⟨(R u28 Z1409 28),(R (R Z3232 u61 61) u64 64),(R Z5661 u100 100),(R u28 Z1409 28)⟩,⟨Z2030,Z3862,Z6148,Z2030⟩⟩,⟨⟨Z293,Z2607,(R (R (R Z4846 u12 12) u76 76) u100 100),Z7823⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z5065 u109 109),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1743,Z3424,Z5754,Z1743⟩,⟨(R Z2185 u110 110),(R (R (R Z4743 u12 12) u76 76) u109 109),(R (R Z6240 u77 77) u82 82),(R Z2185 u110 110)⟩⟩,⟨⟨(R u1 Z398 1),Z2666,(R (R Z4871 u12 12) u76 76),(R u1 Z398 1)⟩,⟨Z1077,(R u121 Z2956 121),(R Z5343 u96 96),Z1077⟩,⟨(R (R Z1815 u67 67) u100 100),Z3645,Z5800,(R (R Z1815 u67 67) u100 100)⟩,⟨Z2253,(R (R Z4766 u12 12) u76 76),(R (R Z6340 u80 80) u111 111),Z2253⟩⟩⟩,⟨⟨⟨Z35,(R u62 (R u46 Z2364 46) 62),(R (R Z4796 u12 12) u76 76),Z6516⟩,⟨Z652,Z2707,(R (R Z4895 u12 12) u76 76),Z652⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z3048 91) 121),(R (R Z5589 u96 96) u100 100),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1954,Z3826,Z6028,Z1954⟩⟩,⟨⟨(R Z163 u12 12),(R u121 Z2538 121),(R (R (R Z4834 u12 12) u76 76) u96 96),Z6684⟩,⟨(R (R Z966 u67 67) u87 87),(R u126 Z2815 126),(R Z4984 u96 96),(R (R Z966 u67 67) u87 87)⟩,⟨Z1659,Z3319,(R Z5673 u100 100),Z1659⟩,⟨Z2047,Z3880,(R (R Z6176 u75 75) u80 80),Z2047⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z2613,(R (R Z4850 u12 12) u76 76),Z7844⟩,⟨Z1025,(R (R Z2904 u54 54) u64 64),(R Z5118 u96 96),Z1025⟩,⟨Z1756,Z3443,(R Z5765 u109 109),Z1756⟩,⟨Z2207,(R (R Z4751 u12 12) u76 76),(R Z6268 u77 77),Z2207⟩⟩,⟨⟨Z476,Z2671,(R (R (R Z4875 u12 12) u76 76) u127 127),Z476⟩,⟨(R Z1126 u94 94),(R u121 Z2961 121),(R Z5350 u96 96),(R Z1126 u94 94)⟩,⟨Z1823,Z3663,(R Z5820 u109 109),Z1823⟩,⟨Z2269,(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z6356 u82 82),Z2269⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2402,(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z6620 u111 111)⟩,⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z2735,(R (R Z4899 u12 12) u76 76),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3071,(R Z5618 u96 96),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u7 Z1984 7),Z3830,Z6056,(R u7 Z1984 7)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R u121 Z2550 121),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z6704 u111 111)⟩,⟨(R u28 Z984 28),Z2826,(R Z5013 u109 109),(R u28 Z984 28)⟩,⟨(R u65 Z1692 65),Z3351,(R Z5705 u100 100),(R u65 Z1692 65)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z3884,(R Z6204 u75 75),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩⟩,⟨⟨(R u7 Z336 7),Z2635,(R (R Z4861 u12 12) u76 76),(R u7 Z336 7)⟩,⟨Z1044,(R Z2928 u128 128),(R Z5238 u96 96),Z1044⟩,⟨(R Z1761 u100 100),Z3517,Z5779,(R Z1761 u100 100)⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z4758 u12 12) u76 76),(R Z6288 u77 77),(R (R Z2241 u75 75) u111 111)⟩⟩,⟨⟨(R Z489 u76 76),Z2680,(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z489 u76 76)⟩,⟨(R u7 Z1139 7),(R u126 (R u121 Z2992 121) 126),(R Z5390 u109 109),(R u7 Z1139 7)⟩,⟨Z1837,Z3775,(R Z5829 u109 109),Z1837⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z6380 u82 82),(R (R Z2290 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2310,(R (R Z4789 u12 12) u76 76),Z6468⟩,⟨(R (R Z519 u15 15) u27 27),Z2693,(R (R Z4886 u12 12) u76 76),(R (R Z519 u15 15) u27 27)⟩,⟨Z1203,(R u57 Z3020 57),(R (R Z5559 u93 93) u109 109),Z1203⟩,⟨Z1903,Z3787,Z5850,Z1903⟩⟩,⟨⟨(R u65 Z68 65),Z2463,(R (R (R Z4827 u12 12) u76 76) u96 96),Z6636⟩,⟨(R Z859 u82 82),(R u126 Z2800 126),Z4904,(R Z859 u82 82)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u126 (R u121 Z3155 121) 126),(R (R Z5625 u96 96) u109 109),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩,⟨(R u7 Z1995 7),Z3859,Z6100,(R u7 Z1995 7)⟩⟩,⟨⟨Z267,(R (R Z2582 u54 54) u58 58),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z7627 u111 111)⟩,⟨Z1003,Z2840,(R Z5060 u96 96),Z1003⟩,⟨Z1724,Z3385,Z5736,Z1724⟩,⟨(R u121 Z2125 121),(R (R (R Z4738 u12 12) u76 76) u96 96),(R Z6228 u75 75),(R u121 Z2125 121)⟩⟩,⟨⟨(R u7 Z342 7),Z2661,(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z342 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R u121 Z2951 121),(R Z5290 u109 109),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z1790,Z3589,(R Z5787 u127 127),Z1790⟩,⟨Z2247,(R (R Z4763 u12 12) u76 76),(R Z6324 u80 80),Z2247⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u62 (R u46 Z2358 46) 62),(R (R Z4793 u12 12) u76 76),Z6504⟩,⟨Z618,Z2701,(R (R Z4891 u12 12) u76 76),Z618⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R u57 Z3032 57),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z3805,(R Z5976 u82 82),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩⟩,⟨⟨Z141,(R u57 Z2512 57),(R (R (R Z4831 u12 12) u76 76) u96 96),(R Z6664 u111 111)⟩,⟨Z917,(R u126 Z2809 126),(R Z4944 u109 109),Z917⟩,⟨(R u28 Z1412 28),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5664 u100 100) u109 109),(R u28 Z1412 28)⟩,⟨Z2041,Z3866,(R Z6160 u111 111),Z2041⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z2608 u82 82),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z7827 u111 111)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2878,Z5069,(R (R Z1020 u82 82) u92 92)⟩,⟨Z1744,Z3425,(R Z5761 u109 109),Z1744⟩,⟨(R Z2187 u110 110),(R (R Z4745 u12 12) u76 76),(R Z6248 u77 77),(R Z2187 u110 110)⟩⟩,⟨⟨Z440,Z2667,(R (R Z4872 u12 12) u76 76),Z440⟩,⟨Z1079,(R u121 Z2958 121),(R Z5347 u96 96),Z1079⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3647,Z5809,(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2254,(R (R (R Z4767 u12 12) u76 76) u127 127),(R Z6344 u80 80),Z2254⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 (R u46 Z2365 46) 62),(R (R Z4797 u12 12) u76 76),(R Z6524 u111 111)⟩,⟨Z653,Z2710,(R (R Z4896 u12 12) u76 76),Z653⟩,⟨(R u121 Z1270 121),(R u121 Z3058 121),(R (R Z5591 u96 96) u100 100),(R u121 Z1270 121)⟩,⟨Z1963,Z3827,(R Z6036 u75 75),Z1963⟩⟩,⟨⟨Z164,(R u121 Z2541 121),(R (R (R Z4835 u12 12) u76 76) u96 96),Z6688⟩,⟨Z970,(R u126 Z2816 126),(R Z4991 u100 100),Z970⟩,⟨(R u1 Z1666 1),Z3320,(R Z5678 u100 100),(R u1 Z1666 1)⟩,⟨Z2055,Z3881,(R (R Z6180 u75 75) u82 82),Z2055⟩⟩,⟨⟨(R u7 Z303 7),Z2623,(R (R Z4857 u12 12) u76 76),(R u7 Z303 7)⟩,⟨Z1027,Z2914,(R Z5168 u109 109),Z1027⟩,⟨Z1757,Z3446,(R Z5766 u109 109),Z1757⟩,⟨Z2210,(R (R Z4752 u12 12) u76 76),(R Z6272 u77 77),Z2210⟩⟩,⟨⟨Z484,Z2672,(R (R (R Z4876 u12 12) u76 76) u109 109),Z484⟩,⟨(R (R Z1127 u82 82) u94 94),(R u121 Z2962 121),(R (R Z5351 u96 96) u127 127),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1825,Z3666,(R Z5821 u109 109),Z1825⟩,⟨Z2271,(R (R Z4775 u12 12) u76 76),(R Z6360 u82 82),Z2271⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2404,(R (R (R Z4823 u12 12) u76 76) u93 93),Z6622⟩,⟨Z774,(R (R Z2740 u54 54) u61 61),(R (R (R Z4900 u12 12) u76 76) u127 127),Z774⟩,⟨(R u28 Z1302 28),(R (R Z3092 u58 58) u64 64),(R Z5620 u96 96),(R u28 Z1302 28)⟩,⟨(R u7 Z1986 7),Z3833,Z6060,(R u7 Z1986 7)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R u121 Z2551 121),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z6708 u111 111)⟩,⟨(R u28 Z987 28),Z2827,Z5014,(R u28 Z987 28)⟩,⟨(R u65 Z1698 65),Z3353,Z5712,(R u65 Z1698 65)⟩,⟨(R u57 Z2086 57),Z4121,(R Z6208 u75 75),(R u57 Z2086 57)⟩⟩,⟨⟨(R u7 Z337 7),Z2637,(R (R Z4862 u12 12) u76 76),(R u7 Z337 7)⟩,⟨Z1046,(R Z2930 u128 128),(R (R Z5239 u96 96) u109 109),Z1046⟩,⟨Z1765,Z3519,Z5780,Z1765⟩,⟨Z2242,(R (R Z4759 u12 12) u76 76),(R Z6292 u77 77),Z2242⟩⟩,⟨⟨(R Z492 u76 76),Z2681,(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z492 u76 76)⟩,⟨(R u7 Z1145 7),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u7 Z1145 7)⟩,⟨Z1839,Z3776,(R Z5832 u109 109),Z1839⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R (R Z4785 u12 12) u76 76) u93 93),(R (R Z6392 u82 82) u111 111),(R (R Z2292 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R u46 Z2351 46) 62),(R (R Z4790 u12 12) u76 76),Z6472⟩,⟨Z605,Z2694,(R (R Z4887 u12 12) u76 76),Z605⟩,⟨Z1205,(R u57 Z3021 57),(R (R Z5561 u93 93) u109 109),Z1205⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z3789,(R Z5868 u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R (R (R Z4828 u12 12) u76 76) u96 96),(R Z6644 u111 111)⟩,⟨Z882,(R u126 Z2803 126),(R Z4924 u96 96),Z882⟩,⟨(R u28 Z1405 28),(R u126 Z3197 126),(R (R Z5630 u96 96) u109 109),(R u28 Z1405 28)⟩,⟨(R u7 Z1996 7),Z3860,(R Z6108 u77 77),(R u7 Z1996 7)⟩⟩,⟨⟨Z268,(R (R Z2585 u54 54) u58 58),(R (R (R Z4844 u12 12) u76 76) u100 100),Z7810⟩,⟨Z1006,(R (R Z2873 u87 87) u127 127),Z5063,Z1006⟩,⟨Z1726,Z3390,Z5750,Z1726⟩,⟨Z2136,(R (R Z4741 u12 12) u76 76),(R Z6232 u75 75),Z2136⟩⟩,⟨⟨(R u7 Z343 7),Z2663,(R (R (R Z4868 u12 12) u76 76) u109 109),(R u7 Z343 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R u121 Z2954 121),(R (R Z5340 u96 96) u100 100),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z3613,(R Z5792 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2248,(R (R Z4764 u12 12) u76 76),(R Z6328 u80 80),Z2248⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u62 (R u46 Z2360 46) 62),(R (R Z4794 u12 12) u76 76),Z6508⟩,⟨(R Z620 u15 15),Z2703,(R (R Z4892 u12 12) u76 76),(R Z620 u15 15)⟩,⟨Z1235,(R u121 Z3046 121),(R (R Z5571 u93 93) u127 127),Z1235⟩,⟨Z1924,Z3806,Z5988,Z1924⟩⟩,⟨⟨Z160,(R u57 Z2518 57),(R (R (R Z4832 u12 12) u76 76) u96 96),Z6672⟩,⟨(R u91 Z945 91),(R u126 Z2812 126),Z4945,(R u91 Z945 91)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5665 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2042,Z3868,Z6168,Z2042⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z2611 u82 82),(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z7828⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z2899 u54 54) u64 64),(R Z5072 u127 127),(R (R Z1022 u82 82) u92 92)⟩,⟨Z1746,Z3427,(R Z5762 u109 109),Z1746⟩,⟨(R Z2188 u110 110),(R (R Z4746 u12 12) u76 76),(R Z6252 u77 77),(R Z2188 u110 110)⟩⟩,⟨⟨Z459,Z2668,(R (R Z4873 u12 12) u76 76),Z459⟩,⟨Z1105,(R u121 Z2959 121),(R Z5348 u96 96),Z1105⟩,⟨Z1819,Z3651,(R Z5817 u109 109),Z1819⟩,⟨Z2256,(R (R Z4768 u12 12) u76 76),(R Z6348 u80 80),Z2256⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 (R u46 Z2367 46) 62),(R (R (R Z4798 u12 12) u76 76) u127 127),Z6528⟩,⟨Z654,(R Z2713 u100 100),(R (R (R Z4897 u12 12) u76 76) u127 127),Z654⟩,⟨(R u121 Z1271 121),(R u121 (R u91 Z3059 91) 121),(R Z5599 u96 96),(R u121 Z1271 121)⟩,⟨(R Z1971 u110 110),Z3828,(R Z6040 u77 77),(R Z1971 u110 110)⟩⟩,⟨⟨(R Z166 u12 12),(R u121 Z2542 121),(R (R (R Z4836 u12 12) u76 76) u96 96),Z6694⟩,⟨(R u28 Z975 28),(R u126 Z2818 126),(R Z4992 u100 100),(R u28 Z975 28)⟩,⟨(R u1 Z1672 1),Z3322,(R (R Z5683 u100 100) u109 109),(R u1 Z1672 1)⟩,⟨Z2070,Z3882,(R Z6188 u75 75),Z2070⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z2632,(R (R Z4859 u12 12) u76 76),(R (R u7 Z317 7) u15 15)⟩,⟨Z1032,Z2923,Z5174,Z1032⟩,⟨Z1758,Z3469,Z5768,Z1758⟩,⟨(R Z2236 u111 111),(R (R (R Z4755 u12 12) u76 76) u96 96),(R Z6276 u77 77),(R Z2236 u111 111)⟩⟩,⟨⟨Z485,Z2674,(R (R (R Z4877 u12 12) u76 76) u109 109),Z485⟩,⟨(R (R Z1128 u82 82) u94 94),(R u121 Z2963 121),(R Z5360 u100 100),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1828,Z3691,(R (R Z5822 u109 109) u127 127),Z1828⟩,⟨Z2274,(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z6372 u82 82),Z2274⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2407,(R (R (R Z4824 u12 12) u76 76) u93 93),Z6624⟩,⟨(R (R Z780 u12 12) u15 15),(R (R Z2741 u54 54) u61 61),(R (R Z4901 u12 12) u76 76),(R (R Z780 u12 12) u15 15)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z3119 u92 92) u128 128),(R Z5621 u96 96),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1990 7),Z3835,Z6076,(R u7 Z1990 7)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2560,(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z7078 u80 80)⟩,⟨(R u28 Z988 28),Z2830,(R Z5029 u109 109),(R u28 Z988 28)⟩,⟨(R u65 Z1700 65),Z3372,(R Z5726 u109 109),(R u65 Z1700 65)⟩,⟨(R u57 Z2095 57),Z4123,(R Z6212 u75 75),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z339 7),Z2646,(R (R Z4863 u12 12) u76 76),(R u7 Z339 7)⟩,⟨Z1047,(R u57 Z2946 57),(R (R Z5246 u96 96) u127 127),Z1047⟩,⟨Z1773,Z3545,(R Z5782 u127 127),Z1773⟩,⟨Z2243,(R (R (R Z4760 u12 12) u76 76) u109 109),(R (R Z6296 u80 80) u82 82),Z2243⟩⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z2683,(R (R (R (R Z4882 u12 12) u76 76) u109 109) u127 127),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1182,(R u126 (R u121 Z2997 121) 126),(R (R Z5534 u93 93) u109 109),Z1182⟩,⟨Z1871,Z3778,(R Z5833 u109 109),Z1871⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R (R Z4786 u12 12) u76 76) u96 96),(R Z6400 u82 82),(R (R Z2293 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 (R u46 Z2354 46) 62),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z6484 u111 111)⟩,⟨Z606,Z2696,(R (R (R Z4888 u12 12) u76 76) u127 127),Z606⟩,⟨Z1221,(R u57 Z3029 57),(R (R Z5562 u93 93) u109 109),Z1221⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z3801,(R Z5968 u77 77),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z4829 u12 12) u76 76) u96 96),Z6648⟩,⟨Z885,(R u126 Z2806 126),(R Z4925 u100 100),Z885⟩,⟨(R u28 Z1407 28),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z5653 u100 100),(R u28 Z1407 28)⟩,⟨(R u7 Z1997 7),Z3861,(R Z6116 u82 82),(R u7 Z1997 7)⟩⟩,⟨⟨Z292,(R (R Z2586 u54 54) u58 58),(R (R (R Z4845 u12 12) u76 76) u100 100),Z7813⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R (R Z2875 u87 87) u103 103) u127 127),Z5064,(R (R Z1017 u82 82) u92 92)⟩,⟨Z1729,Z3422,(R Z5753 u109 109),Z1729⟩,⟨(R Z2183 u110 110),(R (R Z4742 u12 12) u76 76),(R (R Z6236 u77 77) u80 80),(R Z2183 u110 110)⟩⟩,⟨⟨(R u7 Z344 7),Z2665,(R (R Z4869 u12 12) u76 76),(R u7 Z344 7)⟩,⟨Z1076,(R u121 Z2955 121),(R Z5341 u96 96),Z1076⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z3642,(R (R Z5795 u109 109) u127 127),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2250,(R (R Z4765 u12 12) u76 76),(R Z6332 u80 80),Z2250⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u62 (R u46 Z2362 46) 62),(R (R Z4795 u12 12) u76 76),Z6512⟩,⟨(R Z621 u15 15),Z2705,(R (R Z4894 u12 12) u76 76),(R Z621 u15 15)⟩,⟨(R u57 Z1242 57),(R u121 Z3047 121),(R (R Z5583 u93 93) u127 127),(R u57 Z1242 57)⟩,⟨Z1951,Z3823,Z6024,Z1951⟩⟩,⟨⟨(R Z162 u12 12),(R u121 Z2535 121),(R (R (R Z4833 u12 12) u76 76) u96 96),(R Z6680 u111 111)⟩,⟨(R u91 Z952 91),(R u126 Z2813 126),(R (R Z4983 u96 96) u109 109),(R u91 Z952 91)⟩,⟨(R u28 Z1623 28),Z3318,(R (R Z5672 u100 100) u109 109),(R u28 Z1623 28)⟩,⟨Z2044,Z3875,(R (R Z6172 u75 75) u77 77),Z2044⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z2612 u82 82),(R (R Z4849 u12 12) u76 76),Z7829⟩,⟨Z1023,(R (R Z2900 u54 54) u64 64),(R Z5108 u93 93),Z1023⟩,⟨Z1755,Z3441,(R Z5763 u109 109),Z1755⟩,⟨Z2189,(R (R Z4749 u12 12) u76 76),(R Z6264 u77 77),Z2189⟩⟩,⟨⟨Z473,Z2669,(R (R Z4874 u12 12) u76 76),Z473⟩,⟨(R (R Z1124 u82 82) u94 94),(R u121 Z2960 121),(R Z5349 u96 96),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1822,Z3656,(R Z5819 u109 109),Z1822⟩,⟨Z2259,(R (R (R Z4771 u12 12) u76 76) u96 96),(R Z6352 u82 82),Z2259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u62 (R u46 Z2368 46) 62),(R (R (R (R Z4813 u12 12) u76 76) u93 93) u96 96),Z6604⟩,⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R Z2716 u100 100),(R (R Z4898 u12 12) u76 76),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z3060 91) 121),(R Z5606 u96 96),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z1975 u110 110),Z3829,(R Z6044 u80 80),(R Z1975 u110 110)⟩⟩,⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R u121 Z2544 121),(R (R (R (R Z4837 u12 12) u76 76) u96 96) u127 127),Z6696⟩,⟨(R u28 Z981 28),Z2825,(R Z5004 u109 109),(R u28 Z981 28)⟩,⟨(R u65 Z1689 65),Z3335,(R Z5691 u100 100),(R u65 Z1689 65)⟩,⟨(R (R Z2077 u100 100) u103 103),Z3883,(R Z6192 u75 75),(R (R Z2077 u100 100) u103 103)⟩⟩,⟨⟨(R u7 Z335 7),Z2634,(R (R (R Z4860 u12 12) u76 76) u109 109),(R u7 Z335 7)⟩,⟨Z1038,(R Z2925 u128 128),(R Z5200 u109 109),Z1038⟩,⟨(R Z1760 u100 100),Z3488,Z5772,(R Z1760 u100 100)⟩,⟨(R (R Z2238 u75 75) u111 111),(R (R (R Z4756 u12 12) u76 76) u100 100),(R (R Z6284 u77 77) u111 111),(R (R Z2238 u75 75) u111 111)⟩⟩,⟨⟨Z486,Z2678,(R (R (R Z4878 u12 12) u76 76) u109 109),Z486⟩,⟨(R u7 Z1132 7),(R u121 Z2964 121),(R Z5389 u127 127),(R u7 Z1132 7)⟩,⟨Z1834,Z3719,(R Z5824 u109 109),Z1834⟩,⟨Z2280,(R (R Z4782 u12 12) u76 76),(R Z6376 u82 82),Z2280⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2413,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),Z6628⟩,⟨(R u1 Z817 1),Z2766,(R (R (R Z4902 u12 12) u76 76) u127 127),(R u1 Z817 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z3120 u92 92) u128 128),(R Z5622 u96 96),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u7 Z1992 7),Z3854,Z6080,(R u7 Z1992 7)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2576,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R Z7167 u111 111)⟩,⟨(R u28 Z990 28),Z2836,(R Z5030 u109 109),(R u28 Z990 28)⟩,⟨(R u65 Z1701 65),Z3382,(R Z5728 u109 109),(R u65 Z1701 65)⟩,⟨(R u121 Z2112 121),(R Z4201 u96 96),(R Z6216 u75 75),(R u121 Z2112 121)⟩⟩,⟨⟨(R u7 Z340 7),Z2658,(R (R Z4865 u12 12) u76 76),(R u7 Z340 7)⟩,⟨Z1056,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5278,Z1056⟩,⟨Z1787,Z3564,Z5783,Z1787⟩,⟨Z2244,(R (R Z4761 u12 12) u76 76),(R Z6304 u80 80),Z2244⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z2684,(R (R Z4883 u12 12) u76 76),(R (R Z515 u12 12) u15 15)⟩,⟨Z1195,(R u126 (R u121 Z2998 121) 126),(R Z5535 u93 93),Z1195⟩,⟨Z1893,Z3780,(R (R Z5834 u109 109) u127 127),Z1893⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z4787 u12 12) u76 76) u100 100),Z6452,(R (R Z2294 u76 76) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11609 ok11609)
