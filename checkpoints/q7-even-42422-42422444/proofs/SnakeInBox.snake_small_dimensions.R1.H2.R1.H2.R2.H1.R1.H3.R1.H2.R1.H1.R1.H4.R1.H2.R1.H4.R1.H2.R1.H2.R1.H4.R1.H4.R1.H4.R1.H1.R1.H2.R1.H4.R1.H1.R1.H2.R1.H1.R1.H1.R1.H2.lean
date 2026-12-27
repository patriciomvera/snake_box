import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s10157 : Store4 := (node (node (node (node (node (lf 1216014783430770704) (lf 2023669) (lf 8781650082664010203198) (lf 1216014783430770704)) (node (lf 319511) (lf 3424597) (lf 319511) (lf 319511)) (node (lf 1098997070629994644) (lf 119858847760436) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7181492323) (lf 128657491050586) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214797333) (lf 2007269) (lf 2214797333) (lf 2214797333)) (node (lf 4094074925) (lf 3359083) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 116558433779736) (lf 14564384981) (lf 14564384981)) (node (lf 1108013067185963206) (lf 8486457131592242069548) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 125356406571173) (lf 2056379) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358554316997) (lf 3473785) (lf 125358554316997) (lf 125358554316997)) (node (lf 16779034843) (lf 112162266251316) (lf 16779034843) (lf 16779034843)) (node (lf 137454927315179) (lf 8486457139288823463994) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 1369121227842879504) (lf 3482023) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 62128917192781) (lf 3506559) (lf 62128917192781) (lf 62128917192781)) (node (lf 6376087639) (lf 131953878499386) (lf 6376087639) (lf 6376087639)) (node (lf 7449960551) (lf 82466190917654) (lf 7449960551) (lf 7449960551)))) (node (node (node (lf 5704458261) (lf 2023635) (lf 5704458261) (lf 5704458261)) (node (lf 8120606745) (lf 3490135) (lf 8120606745) (lf 8120606745)) (node (lf 9076798002144061571270) (lf 125358553464916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1876069) (lf 131956428636256) (lf 1876069) (lf 1876069))) (node (node (lf 6107389979) (lf 16712130775) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 3375473) (lf 516155) (lf 516155)) (node (lf 14564384921) (lf 125354526933016) (lf 14564384921) (lf 14564384921)) (node (lf 66528037642343) (lf 8633913994989921583156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 26941055131685) (lf 2105595) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027382921) (lf 3375485) (lf 14027382921) (lf 14027382921)) (node (lf 6241869909) (lf 123157382692916) (lf 6241869909) (lf 6241869909)) (node (lf 15906726117) (lf 8265123246295321624660) (lf 15906726117) (lf 15906726117))) (node (node (lf 434227) (lf 3178801) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 1409068) (lf 1728595) (lf 1728595)) (node (lf 14967062742) (lf 128656551526476) (lf 14967062742) (lf 14967062742)) (node (lf 16040935654) (lf 104457765650458) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 14228324501) (lf 1859763) (lf 14228324501) (lf 14228324501)) (node (lf 11584834534455804051482) (lf 3490145) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 123159932829786) (lf 53332287348821) (lf 53332287348821)) (node (lf 13134604255219358924836) (lf 131957099724906) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1812111373) (lf 136905775456473) (lf 1812111373) (lf 1812111373)) (node (lf 17181425840) (lf 3482023) (lf 17181425840) (lf 17181425840)) (node (lf 16711885013) (lf 8486529178191163850776) (lf 16711885013) (lf 16711885013)) (node (lf 16712016103) (lf 8043744285419708792884) (lf 16712016103) (lf 16712016103))) (node (node (lf 11068316684945203691532) (lf 25636487262) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15637979273) (lf 3473789) (lf 15637979273) (lf 15637979273)) (node (lf 794717) (lf 131953475846196) (lf 794717) (lf 794717)) (node (lf 16175177933) (lf 8855491114249139077204) (lf 16175177933) (lf 16175177933))) (node (node (lf 1482805) (lf 3522869) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1753174) (lf 14430150867) (lf 14430150867)) (node (lf 12986944728738600517664) (lf 125358553464916) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1657386792259289136) (lf 1071961172301299738) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1753239) (lf 958565) (lf 1753239) (lf 1753239)) (node (lf 16778748082) (lf 3424613) (lf 16778748082) (lf 16778748082)) (node (lf 66526426882073) (lf 131956831289446) (lf 66526426882073) (lf 66526426882073)) (node (lf 9003074083391570215076) (lf 8043591158634331406380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2885984291) (lf 1121531563521933528) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 3375481) (lf 1613893) (lf 1613893)) (node (lf 136904298930329) (lf 116559775957036) (lf 136904298930329) (lf 136904298930329)) (node (lf 1117024664621465828) (lf 8855419039062914973748) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15839109284) (lf 2105593) (lf 15839109284) (lf 15839109284)) (node (lf 129756332400836) (lf 3383707) (lf 129756332400836) (lf 129756332400836)) (node (lf 1826911) (lf 123157785346106) (lf 1826911) (lf 1826911)) (node (lf 1957999) (lf 82466190835724) (lf 1957999) (lf 1957999))) (node (node (lf 134152566751396) (lf 3547567) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632852) (lf 1884262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140752589619408) (lf 123159664394326) (lf 140752589619408) (lf 140752589619408)) (node (lf 811091) (lf 972881979022753830) (lf 811091) (lf 811091))))) (node (node (node (node (lf 5436219409) (lf 2007219) (lf 5436219409) (lf 5436219409)) (node (lf 434201) (lf 3490133) (lf 434201) (lf 434201)) (node (lf 1761367) (lf 125356405981236) (lf 1761367) (lf 1761367)) (node (lf 15504023779) (lf 131956025983066) (lf 15504023779) (lf 15504023779))) (node (node (lf 118757524684948) (lf 2007253) (lf 118757524684948) (lf 118757524684948)) (node (lf 499765) (lf 3391851) (lf 499765) (lf 499765)) (node (lf 119311441764505) (lf 117657945423896) (lf 119311441764505) (lf 119311441764505)) (node (lf 1908841) (lf 8486466138791496826924) (lf 1908841) (lf 1908841))) (node (node (lf 15302295717) (lf 958525) (lf 15302295717) (lf 15302295717)) (node (lf 15503909063) (lf 3506553) (lf 15503909063) (lf 15503909063)) (node (lf 16779010258) (lf 116560312827956) (lf 16779010258) (lf 16779010258)) (node (lf 137454793089250) (lf 8486529196882861523002) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 16174686381) (lf 3162383) (lf 16174686381) (lf 16174686381)) (node (lf 15101206733) (lf 1245208) (lf 15101206733) (lf 15101206733)) (node (lf 123710025195735) (lf 116561923440716) (lf 123710025195735) (lf 123710025195735)) (node (lf 131957436268774) (lf 855766396733538326) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 5704687637) (lf 2023603) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 3391835) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 128657088397396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 55531981545509) (lf 126459138850916) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214813717) (lf 16577781975) (lf 2214813717) (lf 2214813717)) (node (lf 516143) (lf 3408241) (lf 516143) (lf 516143)) (node (lf 136903762043033) (lf 128653061865496) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528037642341) (lf 8855274923874838855732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 33538393350187) (lf 2105581) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638077637) (lf 3391869) (lf 15638077637) (lf 15638077637)) (node (lf 761947) (lf 125356405981236) (lf 761947) (lf 761947)) (node (lf 15906726093) (lf 8486529211176512684116) (lf 15906726093) (lf 15906726093))) (node (node (lf 3959857203) (lf 3211569) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1474612) (lf 5839167571) (lf 5839167571)) (node (lf 1843297) (lf 131955086458956) (lf 1843297) (lf 1843297)) (node (lf 1974385) (lf 127550328455194) (lf 1974385) (lf 1974385)))) (node (node (node (lf 14228553877) (lf 1728691) (lf 14228553877) (lf 14228553877)) (node (lf 11584825526706189451290) (lf 3514795) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 128657491050586) (lf 66526426882133) (lf 66526426882133)) (node (lf 9003074085041039229124) (lf 6862999537914772619308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 4093861909) (lf 9445854497302812360920) (lf 4093861909) (lf 4093861909)) (node (lf 2097342) (lf 3359091) (lf 2097342) (lf 2097342)) (node (lf 14564368537) (lf 98967589650476) (lf 14564368537) (lf 14564368537)) (node (lf 16175145189) (lf 8265105214304626065460) (lf 16175145189) (lf 16175145189))) (node (node (lf 130304007577765) (lf 25636487230) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077577) (lf 3506557) (lf 15638077577) (lf 15638077577)) (node (lf 6241820749) (lf 112162668904506) (lf 6241820749) (lf 6241820749)) (node (lf 16175177901) (lf 8486529212276024311894) (lf 16175177901) (lf 16175177901))) (node (node (lf 4094074901) (lf 3359035) (lf 4094074901) (lf 4094074901)) (node (lf 14698586323) (lf 1785946) (lf 14698586323) (lf 14698586323)) (node (lf 1153045214564909264) (lf 126458065109076) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 132507057660081) (lf 972881979022753824) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 18143619768341) (lf 958549) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124085) (lf 3457381) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769429) (lf 98966247473176) (lf 66526963769429) (lf 66526963769429)) (node (lf 9003074085041038983332) (lf 8264952087519248678956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1351717) (lf 1153058410180968664) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 3408249) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711884953) (lf 123156845821996) (lf 16711884953) (lf 16711884953)) (node (lf 1630363545429098570) (lf 8855446060660679245876) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 129754184655012) (lf 17248952545) (lf 129754184655012) (lf 129754184655012)) (node (lf 15839371460) (lf 3408255) (lf 15839371460) (lf 15839371460)) (node (lf 53332690034775) (lf 125356808634426) (lf 53332690034775) (lf 53332690034775)) (node (lf 62129856929895) (lf 104457765601292) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 134152566751380) (lf 3490125) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726246480931749908) (lf 1917034) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859683) (lf 126458199326806) (lf 1859683) (lf 1859683)) (node (lf 811059) (lf 1044939574134423590) (lf 811059) (lf 811059))))) (node (node (node (node (lf 1220629) (lf 2056439) (lf 1220629) (lf 1220629)) (node (lf 991285) (lf 3359063) (lf 991285) (lf 991285)) (node (lf 48934106488855) (lf 117661971955796) (lf 48934106488855) (lf 48934106488855)) (node (lf 15772459235) (lf 126458870415456) (lf 15772459235) (lf 15772459235))) (node (node (lf 118757524684936) (lf 2007221) (lf 118757524684936) (lf 118757524684936)) (node (lf 499757) (lf 3441003) (lf 499757) (lf 499757)) (node (lf 15101272279) (lf 119856968712216) (lf 15101272279) (lf 15101272279)) (node (lf 62129454243941) (lf 8634112148975479734316) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 58827831877675) (lf 761917) (lf 58827831877675) (lf 58827831877675)) (node (lf 15436792007) (lf 3187075) (lf 15436792007) (lf 15436792007)) (node (lf 137453853434066) (lf 117659824472116) (lf 137453853434066) (lf 137453853434066)) (node (lf 137454927306978) (lf 8486457149184428113996) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 16107577516) (lf 3195179) (lf 16107577516) (lf 16107577516)) (node (lf 16174948557) (lf 119856968712216) (lf 16174948557) (lf 16174948557)) (node (lf 15034212570) (lf 123158993305676) (lf 15034212570) (lf 15034212570)) (node (lf 16108085482) (lf 8781505945485701529622) (lf 16108085482) (lf 16108085482)))) (node (node (node (lf 117110136316053) (lf 2056371) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 3490139) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076770979996205891734) (lf 119861129461846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13134604255219359170628) (lf 128658296356966) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 2214813709) (lf 2039929) (lf 2214813709) (lf 2214813709)) (node (lf 1564858) (lf 3441009) (lf 1564858) (lf 1564858)) (node (lf 15101272277) (lf 131951596797976) (lf 15101272277) (lf 15101272277)) (node (lf 132506789404901) (lf 7822338320538517733428) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 33538124898341) (lf 2007277) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027366537) (lf 3416479) (lf 14027366537) (lf 14027366537)) (node (lf 6510321749) (lf 126455917625396) (lf 6510321749) (lf 6510321749)) (node (lf 15906726061) (lf 8634112170965712289876) (lf 15906726061) (lf 15906726061))) (node (node (lf 483379) (lf 3424565) (lf 483379) (lf 483379)) (node (lf 6107603027) (lf 1523770) (lf 6107603027) (lf 6107603027)) (node (lf 53332690018337) (lf 119860995244116) (lf 53332690018337) (lf 53332690018337)) (node (lf 1657386792662138960) (lf 972881979022753818) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1237015) (lf 9224480056518695862450) (lf 1237015) (lf 1237015)) (node (lf 137451705688242) (lf 3375461) (lf 137451705688242) (lf 137451705688242)) (node (lf 48934106603545) (lf 128657893703776) (lf 48934106603545) (lf 48934106603545)) (node (lf 9003074085041039229092) (lf 7527082324569524437036) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214764557) (lf 1153058410315284712) (lf 2214764557) (lf 2214764557)) (node (lf 17181425840) (lf 3391859) (lf 17181425840) (lf 17181425840)) (node (lf 16711950553) (lf 102266124582956) (lf 16711950553) (lf 16711950553)) (node (lf 16712016101) (lf 8855401024664405458996) (lf 16712016101) (lf 16712016101))) (node (node (lf 129754184655012) (lf 25636356158) (lf 129754184655012) (lf 129754184655012)) (node (lf 58829979623499) (lf 3539325) (lf 58829979623499) (lf 58829979623499)) (node (lf 761941) (lf 116560715481146) (lf 761941) (lf 761941)) (node (lf 15906676909) (lf 8634112179761805312100) (lf 15906676909) (lf 15906676909))) (node (node (lf 3557072917) (lf 3391803) (lf 3557072917) (lf 3557072917)) (node (lf 14698602707) (lf 1835104) (lf 14698602707) (lf 14698602707)) (node (lf 123709958062288) (lf 128657088397396) (lf 123709958062288) (lf 123709958062288)) (node (lf 141303419117745) (lf 127550328487974) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1677910037) (lf 958517) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 3506533) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769369) (lf 102264782405656) (lf 66526963769369) (lf 66526963769369)) (node (lf 1892455) (lf 8412526040109193527340) (lf 1892455) (lf 1892455))) (node (node (lf 55528894341157) (lf 2056427) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295867589) (lf 3424633) (lf 14295867589) (lf 14295867589)) (node (lf 12765570287955625001034) (lf 126455380754476) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1630363545429098538) (lf 8486421110491804434490) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288719403) (lf 2105585) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 3441023) (lf 6376005711) (lf 6376005711)) (node (lf 6510338139) (lf 126456320278586) (lf 6510338139) (lf 6510338139)) (node (lf 7584211051) (lf 972881979022753804) (lf 7584211051) (lf 7584211051))) (node (node (lf 134152566636692) (lf 3375445) (lf 134152566636692) (lf 134152566636692)) (node (lf 1098997070630109380) (lf 1966192) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 6913040483) (lf 123159932829786) (lf 6913040483) (lf 6913040483)) (node (lf 679987) (lf 1071961172301299750) (lf 679987) (lf 679987))))) (node (node (node (node (lf 3556974613) (lf 2023651) (lf 3556974613) (lf 3556974613)) (node (lf 991257) (lf 3424599) (lf 991257) (lf 991257)) (node (lf 12617996333166656897046) (lf 119860995244116) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 15772475619) (lf 128657893703776) (lf 15772475619) (lf 15772475619))) (node (node (lf 118757524668552) (lf 16712130791) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564735) (lf 3457387) (lf 1564735) (lf 1564735)) (node (lf 16711885015) (lf 123155503644696) (lf 16711885015) (lf 16711885015)) (node (lf 66527500755045) (lf 7822257255745224917044) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10994520702001000833058) (lf 208914994659388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 14027382981) (lf 3219847) (lf 14027382981) (lf 14027382981)) (node (lf 6510321755) (lf 119858847760436) (lf 6510321755) (lf 6510321755)) (node (lf 16175177963) (lf 8634112166567665778764) (lf 16175177963) (lf 16175177963))) (node (node (lf 1466419) (lf 3522861) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 125354526933016) (lf 16175079633) (lf 16175079633)) (node (lf 15034212566) (lf 126457528238156) (lf 15034212566) (lf 15034212566)) (node (lf 16108085478) (lf 8781695096670051434518) (lf 16108085478) (lf 16108085478)))) (node (node (node (lf 12080840853) (lf 1859795) (lf 12080840853) (lf 12080840853)) (node (lf 11584834534455804051498) (lf 3440993) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 128657222615126) (lf 1777753) (lf 1777753)) (node (lf 13134604255219359170596) (lf 131956831289446) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 4093911067) (lf 1693419988130267224) (lf 4093911067) (lf 4093911067)) (node (lf 1556656) (lf 3457393) (lf 1556656) (lf 1556656)) (node (lf 123709622493337) (lf 136349643374616) (lf 123709622493337) (lf 123709622493337)) (node (lf 15638257893) (lf 8043699249423435006004) (lf 15638257893) (lf 15638257893))) (node (node (lf 33538393350181) (lf 140754267570412) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143173) (lf 3441021) (lf 15638143173) (lf 15638143173)) (node (lf 6510321741) (lf 128654940913716) (lf 6510321741) (lf 6510321741)) (node (lf 16175177957) (lf 8855473099850629562452) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550840499) (lf 3473717) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1736788) (lf 6107619411) (lf 6107619411)) (node (lf 12986944728738600517712) (lf 123159530176596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1657386792662138928) (lf 999903577189629978) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1245335) (lf 991349) (lf 1245335) (lf 1245335)) (node (lf 16778772667) (lf 3391845) (lf 16778772667) (lf 16778772667)) (node (lf 66526963769431) (lf 131956428636256) (lf 66526963769431) (lf 66526963769431)) (node (lf 9003056068993060733092) (lf 7822230229749414133804) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 6375858207) (lf 1153058410315284696) (lf 6375858207) (lf 6375858207)) (node (lf 2097328) (lf 3506547) (lf 2097328) (lf 2097328)) (node (lf 15101272217) (lf 112161729380396) (lf 15101272217) (lf 15101272217)) (node (lf 16712081641) (lf 8265123228703135580212) (lf 16712081641) (lf 16712081641))) (node (node (lf 15839133869) (lf 17249018081) (lf 15839133869) (lf 15839133869)) (node (lf 12249052440094493458500) (lf 3359103) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 761933) (lf 119859250413626) (lf 761933) (lf 761933)) (node (lf 15906480301) (lf 7852081178) (lf 15906480301) (lf 15906480301))) (node (node (lf 93091568025196665124454420) (lf 3522875) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 1867876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140752589668568) (lf 131955623329876) (lf 140752589668568) (lf 140752589668568)) (node (lf 9445818464107210014928) (lf 891817184522125350) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2214797335) (lf 2040053) (lf 2214797335) (lf 2214797335)) (node (lf 499771) (lf 3539301) (lf 499771) (lf 499771)) (node (lf 123709622509781) (lf 112160387203096) (lf 123709622509781) (lf 123709622509781)) (node (lf 1108016365787996386) (lf 8486340038001930223660) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 125906229502117) (lf 2056411) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 3449251) (lf 15369674949) (lf 15369674949)) (node (lf 12765570287955625000986) (lf 102266661453876) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1126030764565946594) (lf 8855355991966666555450) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1450033) (lf 2105569) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 3473791) (lf 1712209) (lf 1712209)) (node (lf 6510338135) (lf 128655343566906) (lf 6510338135) (lf 6510338135)) (node (lf 7584211047) (lf 855765297221812244) (lf 7584211047) (lf 7584211047))) (node (node (lf 516119) (lf 3391829) (lf 516119) (lf 516119)) (node (lf 1098997070630109332) (lf 2031736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7181475939) (lf 126458467762266) (lf 7181475939) (lf 7181475939)) (node (lf 1666395640378834994) (lf 1071984262045827110) (lf 1666395640378834994) (lf 1666395640378834994))))))
set_option maxRecDepth 524288 in
private def p10157 : Prog := (q (q (ReplayFast.packedGroup 6 0x63a0d3c2f905f6078c0ed83e701020ffa0b3c293055901fe01681d30346059c03f810305fa069c17f407f805a074c17e816700fe069e0d482f880ff059c0d182ed006a0bfc17c82590452049c17880ad03d202a40ef829907ca01fc17a4167805a074c0b3822705fa069c17f4167805a074c17e802d02ce069e0d582f7007e04a20b3c1a302060bfa0b2c2270207096411a403f83aa00fc02c402d805a0bb203fc10302be059c03f8400828709f41428106824f081c1138142805b00b409382fe828b0964059412784b203a202ec05d02e1042e0938446805b00b417a80f584be03a605680b2811f1014129402d805a05440b582e9013a085c1738247059209e413b84050576023c08580e9022e0c1407a83df005210a207ac0f505aa0512085c03505d200b4047821702a2027404382c9080a091c13b806d01e602a4048802902160b92074c0e9045d042e079810b08560c32085c0f302d6048c0b2810b04a607640e24143838607140e381e681d306ac0d38318811f085c0a8809d05ce091c13b806d01d203cc04782d70851023e03680a9011d03a604e82c9061601140bf82bf056600a40748143060d0b9e042808705ce0bbc07982fb00da054404e8045057e00a417942e785960c241738303001b115c0068213026603fa18bc1d904a500b61748035062e0bdc0a8811b013a085c01a8247059209e413b8405057600b411781ab034e0bec18cc319038e070c0c382f886330c640c381c503b202a4129431782a2027410b824704ee0b2c0a8821705f600b6036809d008a023c049807f07b200b41f0426f853609ba0e9c06303a50c560bf818e849302b4124431381da03e2188c0eb022a03e2079c0f3028500d601a8017003204ac17f42bf81260f5c15f4043808601620e9c1d300ad0c06167829b0319023e04e808e85af00a4189416d83560bf2094c08505d500d600b80350252006201ac01907de0bcc0b682ed015a00a4054803507d105b605680b3049605b216ac15901520b5a0b6c01907de05b416a825f06210b56176802904ba097c18b82d5038202a418a81dd07e105b600b801905da0c04006816c827f057409f416d82d60fbc0b683df01520fb41f9802d07b90fbe07a814282db02a4014816b04920fb41f4816d01ca0fba180c16b04920bb400c801301e2050c042830100520394054815d07dd0f7e183811b06210f6e21982b685a3085c208412b845204ac20f403587be00d41ed426584f20b6c129408f808a0b24139808e80c307bc13082c080bb0a44168404780ba01841328046812b029c04a428d851a0b8422ec1dd04a108ee09c823a88470914088842288b705f40c742a381d6044407c4243848605f4151445985220b8222bc00d00f5115607a814488a707741294193841e064a228c0f301f9113e0718178889b0964127444b838e093a152c29305491126167826103e1111e1148236888b0574221c14702e1110612f8178887f01bc04c40f784fe0a5c0c681f901ed10f6037807a820302fc080442f84b610ba21dc12d01f910e612f8437844a093a21ac25f0165106e05f841a88670a0407c442d80c602da208c42d045d0886037809480870894110804285b304dc0ba42cb83920b2a0fac1cb038507ce0fa81f3049d0b560f381e505a7061c0e142cd824203c421242cb830a070a15fc27305910ac612580b68533087c2084077843a01da07dc21b01f503e610d80f881ef086c07b4191843206420c6c2190319063e10c818e850f0afc1434293857e0a6213cc2cd059509de13c827684e309e4138426784f2099a148c29305210a36149828c85070a4c141427b852609ea153c2b1054d0a6e158829a85670b6415942a185b20a82123c2d5048d0b46169824685970b2c12342c98592091a167c2d1048d0ade167824683ff0adc0ff42b3856607fa11dc21f047508e610f82388827087c209419584420652119c21f046503fe11180fe838708f40e14141847e05020a1c23f0285064e1108192833708840cd41978442065a0ccc22103310406111810081fb088c07e41c1847a07020e2c23d038906fe11e81be80f7089403d407d844a01f211ac21f0469025e1208096812b090404a4145847e051220cc225083109ae12f824e84cb09ac13240e582ca059c07a814281b3039406c4431826e05e2217c0e702f102d602f80b4856b0b3415a81fe81df051c077815b027d09d61668274885b091c15d82cd05950a2e166828a857b0afc15e428985120a4c170427f859a09fa124c249016510ae0af8254885301b40548090884f017c05b427385b209ca206c1ff048e103415942d7842e0b1e12a8247081a0b5a162c40505290a8e0c781ff05460a52135c2c704d50a8e16c82b284d30b6c131c2cd05450006030800104d20b1413142af85be07bc130c261055d101e1298407045d109611180bd01f9108e0b8821b01d60a3c14080f8884308a4093841f84b208de10f823685030afc140428585b20a12136c2bf04d9107612881ed05ae0b64154441b844203f203cc22500f108ee12b823a8133090404c441980de01e220bc219032210561238299057e0b3a085c207041e042a209c259047508e61138238882304d411d440f843e08ea206c2d90591102e15d8297859a0a5a204c147027d101e15c840585b20b5a201c20f04120682117c217045d) (q (ReplayFast.packedGroup 6 0x874159414b8366066a08bc25f022d048611e821480b3073402c40f182960eba00bc22b018603c40908016806f077415582db006e07ba136c09f04d909de043832c82130484084427584be0a22139c08506a109c604f824e82df07740b7419b817e066a136c0a5066909ae109801682a3055c0a883648023004403d413382661142134c15502ae02141d6415d82aa057212dc15502a20dba0b1c16304b50136042804c84cf0e6c1cc80290725083e1c3835f00520e020cbc087065105760ab83628283065c10780fc81130d44044832c813b0274050809b0669045e0978178813b0cfc04e83328123047408b8322808b03ac022406b83ba01aa014c09f015205040ae802901220b6a08fc11f038d096e08f8176805703dc222802b020902060ae8080849f00a40a5824e835b07740d6424f859209cc214423f83ae06b2114c2330209054e0d581528387075c114415382a6070a0d6c261035a07ba0f3c1cb03ea07040c381e68467001421e421b839a093a055c1a5015506f607581bc842b072c21c420184be02da0b6c1d102d907f605180a5073900c614a829f04e6099c13880308343084410581a0832706d405f8131032608ca0fbc2090262106a023c26d008e0eda0b0c1570495011e0b083b2806700cc02341f184320a62048c275051602440fe8408839303840f841c781e203f20a7c21b043a0d0a0a4c0a3038d025e1118096827f097c0fb4093847a024a07bc149027d03be0a780bb023603da062c15f01520b1a017c0ef005e03120dec21b07b5054e0a98276808b086c0224109818608ac078810882b7056c05b408f811e07b209ec1c9027905ee0bd8317037d01b622e82c500d906660ee81bc830b06cc093416584b610b2049c1cd0451014612d805080ef0804102816480d703840f64051847a112a022c15500120f6a018c06b014600f4049804500a200c403b416d84ba10da0b2c1d704d504f60c28198825b05540ab83c4812f03c410a402d812e021401682ea8227028c134410381d6044c07c4101817e04f201cc12d0201000e0018038805b10fc01681d3007e0bdc0b6809681cb08fc07240ad839a0b4a04bc2ff0346025c0b28034812f068c04b810301590a0e21f802c84af0a0c0364251817601b2101c1dd0469010e1018099008600b20bec17d0601024e0358045012508d6054809f04c9075622982c5062906b602f805481ef03dc0e1404982ba0942023c21b02aa09e201cc0390092011a046c1ad0119069e12b817882b7017c0f840c582b6110a05ac1dd046a0c52055c1df08b6069c14b80a70556031201bc0b508a5000601b80ab0001069e0ea82c5034d037604f82788003000c06e800080ab05fc14d8055031d090e0ee80b3014e114c16f8261054106ee12181ba857f061c15f42b380d60aca02ac03b00a90afe0e681be84fb055413e41f7825e05da0f4c1e903ed05060ae825481cb03940a0410d839a08f41354017802e0432154c085069d0a9e043832a854b02141a140b5814e02d2030c1dd00c208ba09bc137085d08d614b8234820f041c12842a1884e07ba144c0e308610936042834a81b3074405e80d8820f0a24083404b83ba012a026c0870635012e0d58219009609e4164824d05560a840f780490379012e02582ab052e098c18a804d03790a8e117840b06290a1e1438106811f023c15441c58526069a027c03b00f1012e0bf81ef0096013c0e281bc83c7078c0dec17f03790a6620a806c84970864126401b803605c2110c15d01da0534037811b04960b7412a80a70441092e14080f9000a01ea0c1c183032d06560e781948337073c0cd413f81da04fa0c9c0fd0496064a136c15f02ba0ec202bc0d500ad04f6078813c82df057c08b816f04a108e602f80a7015d06a60ef81a903d906c60d8823883f709b40fd8076851b05440a583b6850b088c0e8807e8507102c11742158456085213ec14b02a20f2213bc0bb01ed09be0af82508207082c0814269814a0cca0d6c26f00ed06560c181ad032901760af805c849b05fc124c415031d05be22c816e82e7033c0b941b9814606e2123c1ab03dd090e1318235855607b2118c3d103be0f320f0c1dd03c20f3a058c1e1080d009612e80b0803300640124229843e1132113c23f049d07fe0ee840683c70a9c16f825283ab077c12941c7813e0eaa0e2c2a5031d070e15d822e8163018c05841b9813e0ea2021c24d0085015e0ee8056834f069422d4167829a0a8a0a3c12d02f1014601e8050827b048407e4127830a07240ca410b829a046c16840ad813202b2082c149062501fe12e807e811b00f40c84081828e0b1a03fc241049d01b60bf818c80af057402b81f9037609a4128405782ba0a340a3815d027900d6176802d006a015c0b382f900da049c05681e9011a02a40ef808107c901b602b8259046e0bb4036802d00fe087c124810505ee0754127410585f208640be810b026a04c417882f505de0534075840d03fe026c121828305d600ec151800500f90316058805f03dd023601681d303c60bb403f805702ce00d411480c5015a023411880a907c60ff41fb83f903b60414187408d87ea0fac04683fa82cf074c17e4057805a074c02b81b9007e04a417f4057805a074c17e807f005a074c01a81a7059607340e182f700ae01640e0817b00be00ec0ec81ef02ce) (ReplayFast.packedGroup 6 0x86401b800f008610fc02481ef009a046c020404983c2012408d808101520d52024c24f06b1003e009803704fa00040e5822f05760ae413f840500660b4402882ef001e0122028c43f0099003e0828005031a003a026c09f06ad01261be822903dd00ae1bb838300560e22019c22f05760a2c13f8013054a04040428347020a00cc07b4043854a046c080401381e601240458043009a10fc13982a50026040408d82a9000708bc16082610576098c15181dd00c2066400181ec8027097c009404d8002079c021c04900020744021807e809303d4072403780020484018c2750099009607181468033075c0318054801f02c40244001805a06240078001006200ec0128019006e05441b2800d06c6046c11782bb052e09fc0e9818f021607e402c823301f100c60168189001e009400c8037001a0d941b1810b014a0cda012c02d001e0094006808705c500960078019000200ec0128031014a014c02880ef03a6032c1bb80e10169014e19d80ef06710096007843f0032009400081d302a200ec02c81cd042e0b240bf840503fe02a40bd4051801e0064012800103a6054401d8051087e0162028c41701760dba012c283001d00660168019001e097c01b800d086a0804053805f050605740e9802506d2090c1b54025804a0764129821705b60b7c1308247087e030a01bc087063d0066016800f010e014400c800f04be0a0c02b8037012e090c1ba403782ba000401d80bb03220a5414e8297080a09ec155808704be089401b84350402029c0298255044e056416c80df01ae056c1c180d5072100de13b80370655015e007800105060bbc01d80bb03220a542028435014e094c0ec8024808309c41aa4019801e021c00c80310082014600682e280830594136806f026e0042018c087000200ec018800d02c20caa018c00100760574125841701760dd2012c1cd038100661128050802f00c418a400f80ca00b404280010076003c1a78315052e0aac00b8041020201ac0124017800200ec18a829704be00dc00b400f810a000402b805b00320104080834d03a609cc070807d001e107203ec15902be04241a24019800200ec0ce845b052e0aac02080190201016e1a180ef0201015e02b805b015a0d3202dc0410001015e12f8001007602ac00bc00100820594139400f83b20afa000c017001e00041268197083202cc006805900f900d604f83a6802f01f40078001015e00b400b808700ca106402c800d063d005e02b8283083202bc03e800f000207bc077809700b60ab415e803500b2003400b8091045d016604f818680af003c08080af04e601f405180a5066601641a780e1048a077402b816f083a0d1c1a2815908a902be05780b383a60a0a057c07d014602940e9833280fb00b403e8129001e0a0c0e98151042e0b4413c810b023a0aac04b805b063e00341b1405b8392017c158805a812f09dc006837680fb003c17a4065810a0d0200cc019004b074c1394019868203840d4834c801f00b406e8065001e01f4006812f022e09cc0128019019a03f406480d30805009612f800d004a004e0428012804b045c08f80c704be025c01281a080fb01f420c80f480fb01f4051807d0226097c06e827300b2004a03ec0dd04e6057408a82d0801f019406e825f009a01e403e84190506084c1058211000a046405f80af019e10ec07981e502d2003c0cf40af82ba027c081406580ca00d620c803480cb019406e808504be004c1394065810a097c02680e7022e02cc0678065013a037413980f1015d02ce097816308a2033400c40af827e056409780b3042e02bc05382c681cf016406e800104d2039c089810f021a09ca059c05f04be085c13c844905b6037c0ba81590166029c12a4115821e043612f8217088205dc06f8159058e08e422440e784e6039c11581fd02a606ba073c22f057609a410b827881bb074c1418137009903460fb8192808b045402240cf84460432065c38706d203bc1ba40c381ba0efa05fc1250185019608b8223048208040f98064816307640df402781d6066a012c0cf02f1004e121834e801f032c0b94001801e00fc0168085068600940098273069e02c4000811b004d00061a7822f05820ae41308405000102c6052810b004f040412f8242804b003c01f8085068600b40ca834d030a0d3c01380a50666018c0128201014e02fc0584027807e00b40858027020102fe01f811b0691009e0ca81cf04ba039c0d981e8802700fc007813d024e013406880cf0026009a007c03f005a003c05f814b027a060c080808506820d441a7834d009a03840ed8181026606ec06a8346820302141a4400f801e045c09780bf0202050401cc0d30031003e01f800f007108ae05180a5072d06be05280a3072900fe01f8282830706bc0c1422784be089a081c217056e0a04043832102060c8a0c3c36106aa0d6c1ac818706a507fe1aa835901de0d4a0f7c09f06b107861b6810b06f90466043831c812302441bc8119064d07160e282b6838f000c0f740c38416030c1354179819605e20d5c1e104610636108807a830f06ac077417f8432092204bc23d030e025a0abc32f065607fc1964123887e00d2047c1dd011d03c60ab80f081f706340fc80fa80cf048c0e3404f82fe0a5c15a831500ce013a10ac0a903fd00060ee806103fe117400081ec8337))) (q (ReplayFast.packedGroup 5 0x103c0db838e8007096420781b503d6002410e80030536001c0518155059d001e004800504b2103c0d18237040e08140d880070015000e001800784b208dc1058098800707ac004821d000a096420781a3046e081c10281b1088e002c0018155001a0f4c1e180a3008a02a419882c702b2001a006c00d06ce028c00f400d840e07d2001c21d00e200340aa800300ee003c1e381b9003d003e12881dd046a0ef2006c3c307aa0554101400380e202740098003001e00bc0c583a3004e0e7a005c21d00e20f2c00c83c10152002c1e681ab002e09941d081c30259002e12c821f03ea0034096800f0741002600481b1069900260d88122800f09642078447007205d2002c259046e082c002807b000e06c41a68037001606c41b980078012096411b820b000a01ec2078447006e001c0a7834300e601d4018825b036e06d41bb81c506e1002600a800900660b8a00ac259088e005400582370416001403d8344802b09642078015036e0bf200ac0eb04b208dc105800500f6077c00583490222006c0af831b020e0054011403784b208dc104800501fd00d60da8412806704ac018c23b027200e40d3402d8072045a015c1dd0059007600e802a805f086416440078686001c190402d88a60b7c13081e303aa071c04740258152020200dc11102be0534075826f020e0b6c170827f0522006c18840138432004a010c0a1001d00760a680eb02be007200fc0bb0049007600e8021003e050c0b3401d81d605c4211828f003a0a1a015c05d004206f2014c1a5055e094a00bc03d002d009610c8417056e01d4149828101f500660518034802707c420b817d069e00f41d2400f807a000e10c8002801b08f410d4003856e07ec0bf4001805a00040078019000600341668091000600a4007800d054e000411682a30076106403c8119041a02a40b6808702ad000e00780010006043c009842504260262009c029010a0d3c0098019051a003c0008219059a011c06c802503ba012c22e8267047e0b7a001c029010a0d3c0098019051a003c000822f05a2095c00182bb058602e4145829100560a1404483bb0772019c01783b4805705240e9809c8053003c00081cb017a036a012c3b904e20eaa001c2150005006612f800f004a0002007c0130062003c021801902360db4014843f06a9006610c837d04e210fc1ac400f802600c413e800f000208bc15d82c1058609fc1458291006600dc15182d10076106413681d7003206b4015403786ea0e041c38221041d00ce01980318062043c12f844f000100c600780130002086411782bb010e00c413a82a706420c94076804e806300c4000400f8026) (q (ReplayFast.packedGroup 3 0x6dc17e82590006103c0da8145014e02dc02f82f703be00a2001c259081e06d412c82370412000c005800d001200140d8840f000e068c010838a801b03f412d40078016000c004821d04b206c4223838506f6001c04d8025018a0dfc228825a800f0964207823703620cf40db81a304160d740498095000d002e0058009000a096420781a3036206d419e80b901420e2c034803d0119002e12c8237040a002c01a81c30181002e068809304b2103c0db80b90006096420781a30362111c1c282fd06f60e341c5815f00d9001e17e838d00560e2a001c003000e096420784470059001e004808305c5000e00182590362) (ReplayFast.packedGroup 2 0x10006001c00240038006000617f8129000200fc17b4003800609640038131002201bc0744005800a0b8a003c13b00050016041808705fe000c087800502d604c42108343029e096c00e8344800b020c04382ff069204d4001c259081e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10157 : (runProg 5 (evenMask 217) (s10157,get4 s10157 0) p10157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3902 u20 20) 69) u84 84)
  have u27 := (R (R (R u69 (R Z4132 u20 20) 69) u84 84) u91 91)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u78 := (R (R (R (R (R Z702 u70 70) u77 77) u80 80) u94 94) u110 110)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u14 := (R (R (R u69 (R Z4052 u20 20) 69) u78 78) u84 84)
  have good : Claims4 f s10157 := ⟨⟨⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 Z2949 121),Z7795,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3710,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R Z2188 u110 110),(R u69 Z4284 69),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2518 57),(R (R Z5168 u20 20) u84 84),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u28 Z558 28),(R u126 (R u121 Z2996 121) 126),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1518 62),Z3801,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2270 100),(R (R Z4758 u20 20) u84 84),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z2663 u83 83),Z5272,(R Z2663 u83 83),(R Z2663 u83 83)⟩⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R u126 (R u121 Z3157 121) 126),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3862,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u110 110),(R (R Z5077 u20 20) u84 84),(R (R (R Z2345 u77 77) u101 101) u110 110),(R (R (R Z2345 u77 77) u101 101) u110 110)⟩,⟨(R (R Z2769 u85 85) u101 101),Z5546,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩⟩,⟨⟨(R (R Z1203 u20 20) u32 32),Z3335,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2044,Z3885,Z2044,Z2044⟩,⟨(R u63 Z2413 63),(R (R Z5112 u20 20) u84 84),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R u63 Z2836 63),(R (R Z7190 u80 80) u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩⟩,⟨⟨⟨(R u14 Z453 14),(R u121 Z2956 121),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u28 Z1410 28),Z3722,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2236,(R u69 Z4568 69),Z2236,Z2236⟩,⟨Z2560,(R (R Z5175 u20 20) u84 84),Z2560,Z2560⟩⟩,⟨⟨(R u14 Z609 14),(R u121 Z3047 121),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z3826,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u100 Z2277 100),(R (R Z4762 u20 20) u84 84),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z2671,Z5336,Z2671,Z2671⟩⟩,⟨⟨Z1077,(R u126 Z3195 126),Z1077,Z1077⟩,⟨(R u100 Z1851 100),Z3873,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z2354 62),(R (R Z5081 u20 20) u84 84),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z2803 126),Z5761,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),Z3545,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2083,(R (R u69 (R Z4124 u20 20) 69) u84 84),Z2083,Z2083⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R Z5144 u20 20) u84 84),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z7298 u77 77) u80 80),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R u121 Z2962 121),(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,⟨(R Z1470 u61 61),Z3762,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,(R u69 Z4624 69),Z2243,Z2243⟩,⟨(R Z2586 u54 54),(R (R Z5187 u20 20) u84 84),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u14 Z657 14),Z3105,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z3830,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u100 Z2282 100),Z4889,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u100 Z2700 100),Z5382,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R Z1101 u54 54),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z1860 100),Z3877,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z5085 u20 20) u84 84),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u126 Z2812 126),Z5783,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z1288,Z3570,Z1288,Z1288⟩,⟨(R u121 Z2112 121),(R (R u69 (R Z4156 u20 20) 69) u84 84),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2477 u64 64),(R (R Z5151 u20 20) u84 84),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7369 u77 77),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z3778,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2252,(R u69 Z4700 69),Z2252,Z2252⟩,⟨Z2611,Z5200,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z817 1),(R Z3121 u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z3858,Z1712,Z1712⟩,⟨Z2287,(R (R Z5063 u20 20) u84 84),Z2287,Z2287⟩,⟨(R Z2714 u84 84),Z5394,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u126 (R u96 Z3303 96) 126),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R (R Z1971 u101 101) u110 110),Z3881,(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨Z2401,(R (R Z5108 u20 20) u84 84),Z2401,Z2401⟩,⟨Z2825,(R (R Z6905 u70 70) u85 85),Z2825,Z2825⟩⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z3620,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2159,(R (R u69 (R Z4172 u20 20) 69) u84 84),Z2159,Z2159⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z5158 u20 20) u84 84),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨(R u57 Z2945 57),(R Z7601 u83 83),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 Z344 7),(R u121 Z2953 121),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z3713,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2189,(R u69 Z4292 69),Z2189,Z2189⟩,⟨(R u121 Z2535 121),(R (R Z5169 u20 20) u84 84),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R u126 (R u121 Z2997 121) 126),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z3803,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2272,(R (R Z4759 u20 20) u84 84),Z2272,Z2272⟩,⟨Z2666,Z5280,Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),(R u62 Z3190 62),(R (R (R Z914 u66 66) u81 81) u84 84),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,⟨(R u100 Z1799 100),Z3863,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u110 110),(R (R Z5078 u20 20) u84 84),(R (R (R Z2346 u77 77) u101 101) u110 110),(R (R (R Z2346 u77 77) u101 101) u110 110)⟩,⟨(R (R Z2770 u85 85) u101 101),Z5572,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩⟩,⟨⟨(R u96 Z1223 96),Z3382,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u100 Z2067 100),(R (R u69 (R Z3980 u20 20) 69) u84 84),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2428,(R (R Z5138 u20 20) u84 84),Z2428,Z2428⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7218 u83 83),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩⟩,⟨⟨⟨(R u14 Z459 14),(R u121 Z2957 121),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1447,Z3735,Z1447,Z1447⟩,⟨Z2238,(R u69 Z4576 69),Z2238,Z2238⟩,⟨Z2570,(R (R Z5178 u20 20) u84 84),Z2570,Z2570⟩⟩,⟨⟨(R u14 Z653 14),(R u121 Z3058 121),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z3827,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2278,(R (R Z4764 u20 20) u84 84),Z2278,Z2278⟩,⟨Z2677,Z5337,Z2677,Z2677⟩⟩,⟨⟨Z1078,(R u126 Z3201 126),Z1078,Z1078⟩,⟨(R u100 Z1856 100),Z3874,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z5082 u20 20) u84 84),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u126 Z2806 126),Z5774,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u57 Z1242 57),Z3546,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R (R u69 (R Z4128 u20 20) 69) u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2454,(R (R Z5145 u20 20) u84 84),Z2454,Z2454⟩,⟨Z2878,(R (R Z7330 u77 77) u83 83),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R u121 Z2963 121),(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,⟨(R Z1472 u61 61),Z3763,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,(R u69 Z4636 69),Z2245,Z2245⟩,⟨Z2607,Z5194,Z2607,Z2607⟩⟩,⟨⟨(R u14 Z658 14),Z3118,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z3833,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨(R u100 Z2283 100),(R (R Z5057 u20 20) u84 84),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u100 Z2704 100),Z5383,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z1115,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z1115,Z1115⟩,⟨(R u100 Z1863 100),Z3878,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 Z2365 62),(R (R Z5104 u20 20) u84 84),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z2813 126),Z5802,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u28 Z1300 28),Z3589,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2115 121),(R (R u69 (R Z4160 u20 20) 69) u84 84),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2501 u110 110),(R (R Z5152 u20 20) u84 84),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z2920,(R Z7457 u80 80),Z2920,Z2920⟩⟩⟩,⟨⟨⟨Z547,(R u62 (R u57 Z2971 57) 62),Z547,Z547⟩,⟨(R u62 Z1507 62),Z3780,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2254,(R (R Z4752 u20 20) u84 84),Z2254,Z2254⟩,⟨Z2612,Z5201,Z2612,Z2612⟩⟩,⟨⟨Z864,(R Z3123 u92 92),Z864,Z864⟩,⟨Z1729,Z3859,Z1729,Z1729⟩,⟨(R u100 Z2288 100),(R (R Z5066 u20 20) u84 84),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R u126 Z3304 126),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u110 110),Z3882,(R (R (R Z1975 u70 70) u101 101) u110 110),(R (R (R Z1975 u70 70) u101 101) u110 110)⟩,⟨Z2402,(R (R Z5109 u20 20) u84 84),Z2402,Z2402⟩,⟨Z2826,(R (R Z6923 u70 70) u77 77),Z2826,Z2826⟩⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z3677,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2161,(R (R u69 (R Z4176 u20 20) 69) u84 84),Z2161,Z2161⟩,⟨Z2507,(R (R Z5160 u20 20) u84 84),Z2507,Z2507⟩,⟨(R u57 Z2946 57),(R Z7603 u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩⟩,⟨⟨⟨⟨Z440,(R u121 Z2954 121),Z440,Z440⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3716,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨Z2198,(R u69 Z4556 69),Z2198,Z2198⟩,⟨(R u121 Z2538 121),(R (R Z5173 u20 20) u84 84),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R u126 (R u121 Z2998 121) 126),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z3805,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u100 Z2273 100),(R (R Z4760 u20 20) u84 84),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2667,Z5303,Z2667,Z2667⟩⟩,⟨⟨Z1032,(R u62 Z3193 62),Z1032,Z1032⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3866,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z5079 u20 20) u84 84),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R (R Z2771 u85 85) u101 101),Z5712,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z3519,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u100 Z2068 100),(R u69 Z4020 69),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z5141 u20 20) u84 84),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7264,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨Z482,(R u121 Z2960 121),Z482,Z482⟩,⟨Z1461,Z3739,Z1461,Z1461⟩,⟨Z2239,(R u69 Z4592 69),Z2239,Z2239⟩,⟨(R Z2581 u54 54),(R (R Z5183 u20 20) u84 84),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u14 Z654 14),Z3071,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z3828,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨(R u100 Z2279 100),(R (R Z4765 u20 20) u84 84),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2693,Z5363,Z2693,Z2693⟩⟩,⟨⟨Z1081,(R u126 Z3204 126),Z1081,Z1081⟩,⟨(R u100 Z1857 100),Z3875,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2360 62),(R (R Z5083 u20 20) u84 84),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z2807 126),Z5779,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z3566,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2089 57),(R (R u69 (R Z4136 u20 20) 69) u84 84),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2461,(R (R Z5149 u20 20) u84 84),Z2461,Z2461⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7366 u77 77),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z493,(R u121 Z2964 121),Z493,Z493⟩,⟨(R (R Z1495 u85 85) u94 94),Z3775,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2246,(R u69 Z4660 69),Z2246,Z2246⟩,⟨Z2608,Z5197,Z2608,Z2608⟩⟩,⟨⟨(R u14 Z663 14),(R Z3119 u92 92),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z3835,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u100 Z2285 100),(R (R Z5059 u20 20) u84 84),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u100 Z2706 100),Z5387,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1879,Z3879,Z1879,Z1879⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z5105 u20 20) u84 84),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R u126 Z2816 126),Z5853,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z1302 28),Z3591,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 Z2121 121),(R (R u69 (R Z4164 u20 20) 69) u84 84),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z5153 u20 20) u84 84),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z2924,(R (R Z7576 u83 83) u85 85),Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u28 Z549 28),(R u62 (R u57 Z2972 57) 62),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1509 62),Z3782,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2261,(R (R Z4754 u20 20) u84 84),Z2261,Z2261⟩,⟨Z2613,Z5202,Z2613,Z2613⟩⟩,⟨⟨Z882,(R u126 (R u121 Z3155 121) 126),Z882,Z882⟩,⟨(R u100 Z1749 100),Z3860,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2316 u61 61),(R (R Z5068 u20 20) u84 84),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5537,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z1132 7),(R u126 (R u96 Z3305 96) 126),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z3883,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2404 63),(R (R Z5110 u20 20) u84 84),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u63 Z2827 63),(R Z7005 u70 70),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z3707,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2183 u110 110),(R (R u69 (R Z4180 u20 20) 69) u84 84),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2509 57),(R (R Z5165 u20 20) u84 84),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R u57 Z2947 57),(R Z7604 u83 83),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u14 Z452 14),(R u121 Z2955 121),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u28 (R u27 Z1404 27) 28),Z3719,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R Z2212 u59 59),(R u69 Z4560 69),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u121 Z2544 121),(R (R Z5174 u20 20) u84 84),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R u121 Z3046 121),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1553,Z3806,Z1553,Z1553⟩,⟨(R u100 Z2276 100),(R (R Z4761 u20 20) u84 84),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2668,Z5330,Z2668,Z2668⟩⟩,⟨⟨(R Z1044 u5 5),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u100 Z1845 100),Z3868,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2351 62),(R (R Z5080 u20 20) u84 84),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z2800 126),Z5743,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z1235,Z3534,Z1235,Z1235⟩,⟨(R u100 Z2073 100),(R u69 Z4028 69),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5143 u20 20) u84 84),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7292,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),(R u121 Z2961 121),(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,⟨(R Z1469 u61 61),Z3760,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,(R u69 Z4608 69),Z2242,Z2242⟩,⟨(R Z2582 u54 54),(R (R Z5184 u20 20) u84 84),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z3092 u59 59) u64 64),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z3829,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2281,(R (R Z4766 u20 20) u84 84),Z2281,Z2281⟩,⟨(R u100 Z2695 100),Z5365,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z1087,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z1087,Z1087⟩,⟨(R u100 Z1858 100),Z3876,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2362 62),(R (R Z5084 u20 20) u84 84),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z2809 126),Z5780,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u121 Z1268 121),Z3568,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R u69 (R Z4152 u20 20) 69) u84 84),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2475 u64 64),(R (R Z5150 u20 20) u84 84),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7367 u77 77),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z3776,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2248,(R u69 Z4664 69),Z2248,Z2248⟩,⟨Z2610,Z5198,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z725 7),(R Z3120 u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z3840,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R u100 Z2286 100),(R (R Z5062 u20 20) u84 84),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u100 Z2709 100),Z5390,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u126 Z3302 126),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R Z1945 u54 54),Z3880,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z5107 u20 20) u84 84),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u126 Z2818 126),(R (R Z6245 u77 77) u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z1313,Z3596,Z1313,Z1313⟩,⟨Z2157,(R (R u69 (R Z4168 u20 20) 69) u84 84),Z2157,Z2157⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z5154 u20 20) u84 84),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z2925,(R Z7598 u83 83),Z2925,Z2925⟩⟩⟩,⟨⟨⟨(R u28 Z552 28),(R u126 (R u121 Z2992 121) 126),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z3783,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2269,(R (R Z4757 u20 20) u84 84),Z2269,Z2269⟩,⟨(R Z2661 u83 83),Z5230,(R Z2661 u83 83),(R Z2661 u83 83)⟩⟩,⟨⟨Z908,(R u126 (R u121 Z3156 121) 126),Z908,Z908⟩,⟨(R u100 Z1752 100),Z3861,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2318 u61 61),(R (R Z5074 u20 20) u84 84),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z2766 u101 101),Z5539,(R Z2766 u101 101),(R Z2766 u101 101)⟩⟩,⟨⟨Z1182,(R u126 (R u96 Z3306 96) 126),Z1182,Z1182⟩,⟨Z2030,Z3884,Z2030,Z2030⟩,⟨(R u63 Z2407 63),(R (R Z5111 u20 20) u84 84),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u63 Z2830 63),(R Z7059 u77 77),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u28 (R u27 Z1347 27) 28),Z3708,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R Z2185 u110 110),(R (R u69 (R Z4184 u20 20) 69) u84 84),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2512 57),(R (R Z5167 u20 20) u84 84),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z7632 u83 83),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10157 ok10157)
