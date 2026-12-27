import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 855785095276511268) (lf 57349)) (node (lf 15369281669) (lf 126450683002891) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8412634130898297126964) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1035944470044786772) (lf 1859683) (lf 1859683))) (node (node (lf 13758734477) (lf 3359067) (lf 891817192172601406) (lf 13758734477)) (node (lf 846773498580123788) (lf 1144014369366392856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 828743704692031500) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925125) (lf 7516389387) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 9371756731943835041836) (lf 169328347856916) (lf 169328347856916)) (node (lf 53331750363153) (lf 1008908578629353530) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 7453367388276404027404) (lf 2023635) (lf 2023635))) (node (node (lf 6375858207) (lf 1116992772475125814) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 1035922479141011500) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 116555749425224) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067201) (lf 6125039693076896153626) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1204363) (lf 3440955) (lf 855785095410728998) (lf 1204363)) (node (lf 15503646887) (lf 1035951066443415563) (lf 15503646887) (lf 15503646887)) (node (lf 8338874188302428700867) (lf 981883682330198068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139264549) (lf 1117018059967332438) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433759) (lf 3359079) (lf 936859785516154954) (lf 1433759)) (node (lf 12819243183) (lf 125351037042712) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921869) (lf 981884781841825846) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973761194) (lf 6493947545257412608012) (lf 15973761194) (lf 15973761194))) (node (node (lf 12215107735) (lf 954857684640038923) (lf 12215107735) (lf 12215107735)) (node (lf 11437512784544503480342) (lf 7527109346167288709164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704933443) (lf 1116998268757803072) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 828752501322055700) (lf 8523800663) (lf 8523800663))) (node (node (lf 53330676293649) (lf 1144016568389681163) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823216672799) (lf 9371972904725949218860) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 1035953265466703944) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3293509) (lf 8191246172719034187814) (lf 1351813)) (node (lf 15637880997) (lf 1117019160754192486) (lf 15637880997) (lf 15637880997)) (node (lf 125907840311429) (lf 7527109351664846848054) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 9371981937213971415130) (lf 1892455) (lf 1892455))) (node (node (lf 1450129) (lf 3539315) (lf 8781587032269226901566) (lf 1450129)) (node (lf 11216124826914795126800) (lf 123151745466392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990906280989769868) (lf 7527136375461634375738) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503521126143398363182) (lf 6272640659568023879692) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12550627475) (lf 819754091852234763) (lf 12550627475) (lf 12550627475)) (node (lf 12416639157) (lf 9150449846254446313516) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 105560633163840) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924200) (lf 6125039690877872898070) (lf 25233924200) (lf 25233924200))) (node (node (lf 6644080675) (lf 9328836680) (lf 6644080675) (lf 6644080675)) (node (lf 140200551866527) (lf 819754095744565300) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 112157702930508) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 828752502127362080) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614411) (lf 3178833) (lf 855785096081817648) (lf 614411)) (node (lf 12550791339) (lf 1035922479140667416) (lf 12550791339) (lf 12550791339)) (node (lf 98531217821735768226848774) (lf 8486367065097252634678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1144039658134306916) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1117018059967332376) (lf 3959873587) (lf 3959873587)) (node (lf 14966989007) (lf 8265060181606887161914) (lf 14966989007) (lf 14966989007)) (node (lf 7584161873) (lf 7010555458514021908492) (lf 7584161873) (lf 7584161873))) (node (node (lf 846764701211852940) (lf 1116991672963498036) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11584834533905444192282) (lf 8412634126500250615852) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1835220) (lf 9371981922920320254016) (lf 1835220) (lf 1835220)) (node (lf 69826438225983) (lf 1044936278686892054) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29140078338053) (lf 112157702848523) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691421873) (lf 8412580087702768582708) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457250336) (lf 9150621000632472748108) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178789) (lf 7674737335355692335136) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 1044936279626416164) (lf 548871)) (node (lf 8412526040113556504708) (lf 1008926169741606923) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033746499) (lf 8043735278220454035508) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 9372062998708729348180) (lf 6913024035) (lf 6913024035))) (node (node (lf 385035) (lf 3539291) (lf 1044939579503476798) (lf 385035)) (node (lf 3288719403) (lf 102262098051096) (lf 3288719403) (lf 3288719403)) (node (lf 120410416455883) (lf 8412670160794827784246) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044900) (lf 7453151215494289850380) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 954862087049461892) (lf 139646432641035) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 7527091331768779194412) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298454544) (lf 9150611983537613340730) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 14966595743) (lf 918836583665713163) (lf 14966595743) (lf 14966595743)) (node (lf 1548469) (lf 8412697176895033917484) (lf 1548469) (lf 1548469)) (node (lf 999920078253801626) (lf 126450683002952) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1157564758855778496) (lf 6272631660065350516762) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597587) (lf 3309887) (lf 936849888703545382) (lf 1597587)) (node (lf 12416508069) (lf 1035953265466703883) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 1008905280094470196) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 1144040757645852758) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3309929) (lf 1071984267011932264) (lf 1187857)) (node (lf 16040452267) (lf 954875276826345496) (lf 16040452267) (lf 16040452267)) (node (lf 5436448837) (lf 1008906379606097974) (lf 5436448837) (lf 5436448837)) (node (lf 925797) (lf 8191048000041778364428) (lf 925797) (lf 925797))) (node (node (lf 153933305790484) (lf 981879286095626284) (lf 153933305790484) (lf 153933305790484)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586627) (lf 8412634137495366893632) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 855785094202769428) (lf 7986667575) (lf 7986667575))) (node (node (lf 87046201075363972919787536) (lf 105558888153099) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691405487) (lf 1116987273641852972) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 126451354222664) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7674638252865355120666) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8560289140584953397286) (lf 13221601413)) (node (lf 1908913) (lf 139646433361931) (lf 1908913) (lf 1908913)) (node (lf 1026932878448541828) (lf 8264979114614571089974) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365639) (lf 8486529217773582450784) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14027202705) (lf 3424633) (lf 8560181070686570725444) (lf 14027202705)) (node (lf 106114751783085) (lf 139646433148952) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 8412580091001303466042) (lf 5436465227) (lf 5436465227)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868947) (lf 98960878764043) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 94563771940908) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 8412697187890150195264) (lf 14832804037) (lf 14832804037)) (node (lf 16712130745) (lf 6272631657866327261206) (lf 16712130745) (lf 16712130745))) (node (node (lf 11476967587) (lf 125353654517832) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588751548590) (lf 837768491569725492) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612319) (lf 8412697194487219961932) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408153) (lf 855785095008075808) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1663115) (lf 3342673) (lf 936849889374634032) (lf 1663115)) (node (lf 26941055131685) (lf 918833285130780696) (lf 26941055131685) (lf 26941055131685)) (node (lf 126457663250626) (lf 100061330079798) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266394278) (lf 9372063008604333998182) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 94567328481304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 136347495825432) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 9150503897146556252218) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 855785093665898508) (lf 974947) (lf 974947))) (node (node (lf 990895282450497676) (lf 864791188308672523) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276699) (lf 9371864818334892130348) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644833492) (lf 112155958018120) (lf 16644833492) (lf 16644833492)) (node (lf 141304358887647) (lf 7674701301061115166742) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044026257412) (lf 116554004594699) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691323553) (lf 918833285130944564) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321425) (lf 1035944469373567060) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 828753601907441700) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7674728330355460833316) (lf 286739)) (node (lf 10846928735012479320070) (lf 119854284357643) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 1008905279020646452) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 119854284357718) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3342687) (lf 936856486981271620) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1026926274868150296) (lf 3154468903) (lf 3154468903)) (node (lf 14698520779) (lf 9371900852629469298742) (lf 14698520779) (lf 14698520779)) (node (lf 16712016103) (lf 8781316788803793485836) (lf 16712016103) (lf 16712016103))) (node (node (lf 30238650343447) (lf 819749699509993516) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 8264961094718503436332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322190992) (lf 9371981919621785370682) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 8781541968785162420236) (lf 2007253) (lf 2007253))) (node (node (lf 12819095703) (lf 981886979388424203) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 9371927868729675431980) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853197) (lf 1026940568519524424) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7305766428382346068006) (lf 1409392645)) (node (lf 15637815463) (lf 125353654616164) (lf 15637815463) (lf 15637815463)) (node (lf 97926681079912863791333380) (lf 9150611980239078457396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 8486511200076538052698) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 3288604689) (lf 3285391) (lf 8560172060188781084734) (lf 3288604689)) (node (lf 1450033) (lf 1026932871938015256) (lf 1450033) (lf 1450033)) (node (lf 12248998395249496195084) (lf 9150611981338590085174) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 827437) (lf 6272631652368769122316) (lf 827437) (lf 827437))) (node (node (lf 50031738740763) (lf 1026915282369413164) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505322647) (lf 9371783753541599313964) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 954868679890862144) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 1044936278552674324) (lf 17114783975) (lf 17114783975))) (node (node (lf 12953329809) (lf 1008911876090232843) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372703) (lf 7084369478396991160372) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451407) (lf 139646433361992) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 1044936278955327514) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3457353) (lf 7305703380186586021930) (lf 188423)) (node (lf 90067113590792198824411146) (lf 837764092583575576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47833655337027) (lf 9371783759039157452854) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 1035951067114553440) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 3539321) (lf 8560226107782356140102) (lf 5570207763)) (node (lf 106114751766673) (lf 119854284357656) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1026922976333332538) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 828755799320117260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684894363) (lf 981883680853491723) (lf 12684894363) (lf 12684894363)) (node (lf 16711688377) (lf 1035922479140896812) (lf 16711688377) (lf 16711688377)) (node (lf 52232641470535) (lf 8412724209487914467392) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712016057) (lf 6494019608349008805910) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013854883) (lf 7516782603) (lf 12013854883) (lf 12013854883)) (node (lf 9371806279240076607646) (lf 8412553066105004310580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371954918371161129118) (lf 8412724216084984234060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244315) (lf 936849888300892192) (lf 3244315) (lf 3244315)))) (node (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 8560145030894435418160) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 837769590141796376) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453701) (lf 100063074910262) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 134705745166440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29138736029701) (lf 105557411430411) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388643) (lf 7527082324569524437036) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 9371900854828492554298) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 936849886958714892) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 100061329932299) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 8412670155297269645356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 1035940071326974024) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203773386943) (lf 8560172038198548529174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 99517413499043) (lf 116555749425159) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 1026919677798449204) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305041) (lf 8486484175180238897236) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8560226089090658467876) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1144034160575987723) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 1144013269855027252) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 123152819290198) (lf 1859779) (lf 1859779))) (node (node (lf 1695889) (lf 3490145) (lf 936857586492899398) (lf 1695889)) (node (lf 7449468967) (lf 112155286896664) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 100063075024950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 7453160222693544607756) (lf 16040878251) (lf 16040878251))) (node (node (lf 84023517546408279781031942) (lf 94562832187399) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159329734800) (lf 105558888218688) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147495) (lf 8560226075896518934540) (lf 8121147495) (lf 8121147495))) (node (node (lf 35736342749209) (lf 102262098051083) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216705591) (lf 9371954890327439704108) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 1026943867054456904) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 12416589989) (lf 1144039658134208523) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311491) (lf 9371981916323250487348) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099005867797004452) (lf 1026940569324912730) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10805715085) (lf 3359091) (lf 8781541996272953114686) (lf 10805715085)) (node (lf 62126769446957) (lf 981901273039798296) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856897103) (lf 7453223273088327909388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 85232590957989897410068490) (lf 94567329038380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 864785692227010604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 5903651740395191353366) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079184) (lf 1035933474257109003) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309487) (lf 819754093999734836) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424395685918) (lf 954875278705459276) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 7674755346455666966554) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3244363) (lf 909828291207708714) (lf 1138699)) (node (lf 102815948431523) (lf 94563771711512) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687899719) (lf 864791189785149494) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 1035953266137808996) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403094675) (lf 3359103) (lf 8191291228506517274698) (lf 10403094675)) (node (lf 3691421747) (lf 123152819290136) (lf 3691421747) (lf 3691421747)) (node (lf 7449862223) (lf 1144016568389795898) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 8191120057635816423436) (lf 7584210993) (lf 7584210993))) (node (node (lf 12684845197) (lf 98963563118599) (lf 12684845197) (lf 12684845197)) (node (lf 1414164371814629418) (lf 7822338316140471222316) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104422856248672278) (lf 1026926275673751616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105533) (lf 882806692101259286) (lf 2105533) (lf 2105533))) (node (node (lf 8338730055520019054755) (lf 1008918473160097803) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 864790089333997620) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 1026932872743518284) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 8560145022098342395936) (lf 3178785) (lf 3178785)))) (node (node (node (lf 112711552868493) (lf 3424599) (lf 7674737344151785357360) (lf 112711552868493)) (node (lf 97318390292621) (lf 1008906378532012056) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077023300) (lf 8043699250522946633782) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 57731273498697) (lf 6051198665889813790732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182981059645083369476) (lf 119852807421959) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6863008549520194945170) (lf 8412526040109193527340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 8412697184591615311930) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 7674701295563557027852) (lf 2007267) (lf 2007267))) (node (node (lf 4228112411) (lf 1026920779927552054) (lf 4228112411) (lf 4228112411)) (node (lf 12953559227) (lf 9371900847131911159852) (lf 12953559227) (lf 12953559227)) (node (lf 12765570287405265141786) (lf 116554004594760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153061708313116862) (lf 8191291199919214952470) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11611185285) (lf 119852807929867) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545760) (lf 1144013269854912564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101206689) (lf 1008922872280514644) (lf 15101206689) (lf 15101206689)) (node (lf 3244331) (lf 7010555471708161441828) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 882806693040783396) (lf 155653)) (node (lf 99517413499013) (lf 7516897291) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 918833287546896436) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 9371981933915436531796) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 909831590682116158) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 864793387331960856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99739700883462732043010058) (lf 9371864823832450269238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 7010429357724455305228) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14295408773) (lf 9329049624) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 6863008545114027376684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553310987325458780586000) (lf 9371954898024021098554) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7674728317161321299980) (lf 2023603) (lf 2023603))) (node (node (lf 10805829787) (lf 1144014369366392843) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 94565516886060) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1144030862041055304) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 6272613645666841002010) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3506491) (lf 882806693175001126) (lf 1335435)) (node (lf 127005875298467) (lf 123152819290123) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 9371927873127721943092) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 1144039658134208598) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695903) (lf 3457383) (lf 999913478834339920) (lf 1695903)) (node (lf 16040468655) (lf 126450682888216) (lf 16040468655) (lf 16040468655)) (node (lf 5167996997) (lf 9371927874227233570870) (lf 5167996997) (lf 5167996997)) (node (lf 15973564586) (lf 828747003226963980) (lf 15973564586) (lf 15973564586))) (node (node (lf 100066162565266) (lf 954857688331354156) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091763) (lf 837764094462738476) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 1144019866924679232) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625612834976808763408) (lf 105557948629003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 96114251527134608588390430) (lf 1035922479812231212) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034775) (lf 125351842578504) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 8560054946807259938842) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3342661) (lf 8560181054193896308774) (lf 1613957)) (node (lf 1908901) (lf 1144040757645852683) (lf 1908901) (lf 1908901)) (node (lf 125908377182341) (lf 7822257256844736544822) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 1117012562409291866) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1712273) (lf 3252619) (lf 8560289153779092930622) (lf 1712273)) (node (lf 91882494649641645491191824) (lf 125351037157400) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990904631520952460) (lf 7822284280641524072506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584177088541343790) (lf 828753600296828940) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14698111123) (lf 837768490630152203) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 9371810775139363586092) (lf 136901614297269) (lf 136901614297269)) (node (lf 186922681532436) (lf 1116998268757917760) (lf 186922681532436) (lf 186922681532436)) (node (lf 141303956300009) (lf 828750302432985110) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2886000675) (lf 123154631229512) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 9150404814656219037748) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 1117004865827684428) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 828753601639006240) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155211) (lf 3211601) (lf 882806693846089776) (lf 1155211)) (node (lf 12550758563) (lf 94565516541976) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 864791191529979958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 9372063007504822370404) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 1144039658134208536) (lf 3959840803) (lf 3959840803)) (node (lf 16040730831) (lf 8412634134196832010298) (lf 16040730831) (lf 16040730831)) (node (lf 7584161841) (lf 7305703363693911605260) (lf 7584161841) (lf 7584161841))) (node (node (lf 990879889287708812) (lf 1144013269854748683) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105016045559979) (lf 8486421102795223040044) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644833492) (lf 1116998268758130752) (lf 16644833492) (lf 16644833492)) (node (lf 1720444884563640414) (lf 1071957876451164182) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528894341157) (lf 112159515082828) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 8486367063997741006900) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556703776) (lf 1117004865827897420) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195173) (lf 8560181050895361425440) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 7674701308757696561188) (lf 155659)) (node (lf 1368103) (lf 1026940568519524363) (lf 1368103) (lf 1368103)) (node (lf 5570617411) (lf 954862084565925940) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 1008926169741606998) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 3211615) (lf 1071961177267748926) (lf 647179)) (node (lf 3288719399) (lf 1144016568389681176) (lf 3288719399) (lf 3288719399)) (node (lf 13893214411) (lf 8486457137089800208438) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040712) (lf 7674512144379207122956) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1237015) (lf 810742494416699403) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7822239236948668891180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085573325) (lf 9371972912422530613306) (lf 123709085573325) (lf 123709085573325)) (node (lf 1108019663920054450) (lf 7674737324360576057356) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671579287) (lf 954865381221548043) (lf 10671579287) (lf 10671579287)) (node (lf 1548461) (lf 8486484153190006341676) (lf 1548461) (lf 1548461)) (node (lf 990912328639266970) (lf 7516897352) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162371) (lf 6493992588950267789338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3326271) (lf 999900283486847014) (lf 1597603)) (node (lf 1368229) (lf 1035953267949748324) (lf 1368229) (lf 1368229)) (node (lf 55531042054213) (lf 9371954894725486215220) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 136347495825494) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 3342697) (lf 7305793463174249873470) (lf 2214731789)) (node (lf 12819226791) (lf 112155958018072) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 925773) (lf 8781343810401557757964) (lf 925773) (lf 925773))) (node (node (lf 153933775577110) (lf 1008900880973791243) (lf 153933775577110) (lf 153933775577110)) (node (lf 135802102669463) (lf 8486340038001930223660) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107586579) (lf 918839884616663104) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 882806691967041556) (lf 17114800375) (lf 17114800375))) (node (node (lf 12953329823) (lf 105562445103168) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 1144008871808729132) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701903) (lf 1117019159478976584) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 909828290133966874) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 8781650069469870669862) (lf 11074183301)) (node (lf 1908921) (lf 1144050653250650123) (lf 1908921) (lf 1908921)) (node (lf 1026937276495052932) (lf 8412553067204515938358) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808365607) (lf 1026943867859796064) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1204243) (lf 3449251) (lf 8560226106682844512324) (lf 1204243)) (node (lf 12953460911) (lf 1008926169741606936) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 8486367067296275890234) (lf 5436465223) (lf 5436465223)) (node (lf 17114718415) (lf 8191102043237306908684) (lf 17114718415) (lf 17114718415))) (node (node (lf 8043618172539877081226) (lf 918833285130780683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 981879282807144492) (lf 12953526453) (lf 12953526453)) (node (lf 14832803989) (lf 8486484164185122619456) (lf 14832803989) (lf 14832803989)) (node (lf 17249018089) (lf 828752501456273430) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013838499) (lf 126450682888203) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548574) (lf 7527109350565335220276) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1144037465621479630) (lf 981896876469731404) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490073) (lf 882806692772347936) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3375445) (lf 1044936280431722544) (lf 1155085)) (node (lf 26941055131661) (lf 1026919677798285336) (lf 26941055131661) (lf 26941055131661)) (node (lf 15436669122) (lf 981884780365283382) (lf 15436669122) (lf 15436669122)) (node (lf 8781695141208057757862) (lf 1144050653250650224) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1220629) (lf 100059182202891) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 139646433361944) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 9371864826031473524794) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 882806691430170636) (lf 974931) (lf 974931))) (node (node (lf 990895282853150860) (lf 100060390408203) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105015911211163) (lf 954857684774584364) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 981896874993221704) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 8560145016600784257046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11611185315) (lf 981901273039798283) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744817) (lf 954862082686779444) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821471) (lf 116555749441620) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 828755800930730020) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 8560172045895129923620) (lf 548883)) (node (lf 10847144907794593103878) (lf 119856096477274) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 1026919677798563892) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 1144034160575987798) (lf 1892579) (lf 1892579))) (node (node (lf 1187979) (lf 3375457) (lf 999906881764573252) (lf 1187979)) (node (lf 4228243499) (lf 1035933474257109016) (lf 4228243499) (lf 4228243499)) (node (lf 13893198019) (lf 981884780365398070) (lf 13893198019) (lf 13893198019)) (node (lf 16712016101) (lf 6272568601973985820684) (lf 16712016101) (lf 16712016101))) (node (node (lf 47832447000599) (lf 837764092583575563) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 114912791199888) (lf 1116994970223247418) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007221) (lf 8191264172823892541452) (lf 2007221) (lf 2007221))) (node (node (lf 14966579351) (lf 981886982677020730) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 8412724198492798189612) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810651) (lf 119854284357704) (lf 1810651) (lf 1810651)) (node (lf 3293443) (lf 7453232287984164061210) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7674701309857208188966) (lf 2483134469)) (node (lf 1515687) (lf 1117018059967332359) (lf 1515687) (lf 1515687)) (node (lf 97926681115943859833552900) (lf 9371972909123995729972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 125909316706469) (lf 1008926170815397978) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 3309935) (lf 7674737351848366751806) (lf 5436088337)) (node (lf 35737416622125) (lf 112157702848536) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 9371972910223507357750) (lf 114912724082885) (lf 114912724082885)) (node (lf 630829) (lf 828752500785184780) (lf 630829) (lf 630829))) (node (node (lf 50031738707987) (lf 1035922479140667403) (lf 50031738707987) (lf 50031738707987)) (node (lf 7010591510958326464662) (lf 864785691287486508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 8043735284817523802176) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 1071957876316946452) (lf 17114783927) (lf 17114783927))) (node (node (lf 15100813457) (lf 1026926274868150279) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117047) (lf 819754093060210740) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364418639) (lf 1144050653250650184) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7453340374375221149722) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3539273) (lf 8560081977201117233194) (lf 319495)) (node (lf 10994466657705893576714) (lf 864785690750451736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56629748359235) (lf 864791188845625398) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 9150621011627589025888) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3187075) (lf 8781587036667273412678) (lf 1812127763)) (node (lf 12953460881) (lf 1144034160575987736) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 1035930175722291258) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 7010528436916257636364) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14832378011) (lf 981883684142137396) (lf 14832378011) (lf 14832378011)) (node (lf 1116998273120780468) (lf 94565516771372) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 52232641470487) (lf 1008911877164236864) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360888) (lf 828759098526138390) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235080355) (lf 9329049672) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8486340042399976734772) (lf 1581121) (lf 1581121)) (node (lf 1144037465621381278) (lf 1008918474234003532) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 1044936279357980704) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887797121270329483274) (lf 3539285) (lf 7305793455477668479024) (lf 9887797121270329483274)) (node (lf 26941055082509) (lf 864791188308672536) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 1144014369366540342) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 112155286503435) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 810742496698466348) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 1026922976333447226) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 1044936278015803404) (lf 679987) (lf 679987))) (node (node (lf 4228128799) (lf 981884780365135883) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 8486457131592242069548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 112157702848584) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1153061708850118878) (lf 7674737329858134196246) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 125905692565667) (lf 116555749425163) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 1035926877187407924) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101304993) (lf 981901274516242516) (lf 15101304993) (lf 15101304993)) (node (lf 3326247) (lf 7674611236765148987428) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 6494019617145101828134) (lf 1204357)) (node (lf 11745419427) (lf 1144034161448697946) (lf 11745419427) (lf 11745419427)) (node (lf 15235342531) (lf 8265123228703135580212) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 1144037459110920278) (lf 1859747) (lf 1859747))) (node (node (lf 1302667) (lf 3514795) (lf 999907981276201030) (lf 1302667)) (node (lf 7449600047) (lf 116553870278680) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1144014369366655030) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 8781325796003048243212) (lf 16040681643) (lf 16040681643))) (node (node (lf 100066162565266) (lf 94562832187403) (lf 100066162565266) (lf 100066162565266)) (node (lf 11437512784544503578662) (lf 9371765739143089799212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 1026926274868215872) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 8781650055176219508748) (lf 8121147479) (lf 8121147479))) (node (node (lf 53330676293663) (lf 102263910432826) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705583) (lf 8486529189186280128556) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 1035951066443415624) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 7674728331454972461094) (lf 4630814725)) (node (lf 1450149) (lf 126451354222603) (lf 1450149) (lf 1450149)) (node (lf 125908377182403) (lf 1116991671688364084) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 9150612001129799385178) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879456909) (lf 3391859) (lf 7674755366246876266558) (lf 11879456909)) (node (lf 62126769446929) (lf 1026937269984591896) (lf 62126769446929) (lf 62126769446929)) (node (lf 121509793849485) (lf 1116992771199991862) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 7674584201973245181964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671579283) (lf 1116987273641295883) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 8043645201829859950636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922681647172) (lf 9371900858127027437632) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 6125012669280108625942) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1335331) (lf 105560632983563) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 8043600170231632674868) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658223678075989245982) (lf 9150539935839179931724) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178773) (lf 8560199061995336056858) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3342667) (lf 936849888971980842) (lf 106507)) (node (lf 11611234467) (lf 981879282806915096) (lf 11611234467) (lf 11611234467)) (node (lf 56630687883331) (lf 8043645207327418089526) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777095) (lf 9150621013826612281444) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3383707) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 3959857203) (lf 1144037459110920216) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 7822338323837052616762) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 8560054939110678544396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832328845) (lf 98963563118603) (lf 14832328845) (lf 14832328845)) (node (lf 1414164371814629402) (lf 918828887755554860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104419007622332438) (lf 9150611986836148224064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1810621) (lf 891813891356016662) (lf 1810621) (lf 1810621))) (node (node (lf 1351717) (lf 1026932871938015243) (lf 1351717) (lf 1351717)) (node (lf 1441187619047604256) (lf 7527136372163099492404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818512) (lf 9150611993433217990732) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211553) (lf 7305793446681575456800) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11610988677) (lf 3473751) (lf 8560181059691454447664) (lf 11610988677)) (node (lf 103915460059301) (lf 1026920777309929496) (lf 103915460059301) (lf 103915460059301)) (node (lf 1477237857281687620) (lf 8265060179407863906358) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66528037642343) (lf 6124985642184786214924) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12147925139) (lf 119852807421963) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 8486313016404165951532) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 981886980865081402) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 8191210129628363997196) (lf 2007251) (lf 2007251))) (node (node (lf 6375596059) (lf 1035927976698888203) (lf 6375596059) (lf 6375596059)) (node (lf 12685107381) (lf 981879282807259180) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350219) (lf 981901273039798344) (lf 122610379350219) (lf 122610379350219)) (node (lf 1148553160883421374) (lf 8560226081394077073430) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15369347237) (lf 123151745466379) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595480224) (lf 918833285802065972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821409) (lf 1026937270790029396) (lf 17248821409) (lf 17248821409)) (node (lf 3309867) (lf 7305703376888051138596) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 891813892295540772) (lf 286725)) (node (lf 125905692565637) (lf 139646433148939) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 9150503893848021368884) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1117009263874408532) (lf 6778806339) (lf 6778806339))) (node (node (lf 139271) (lf 3440987) (lf 936853188446388286) (lf 139271)) (node (lf 846773498580074636) (lf 918836583665713176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175202411205714526218) (lf 954863182332723254) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 7231790286609372577804) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295670933) (lf 136347495104523) (lf 14295670933) (lf 14295670933)) (node (lf 169328347742228) (lf 7084369473998944649260) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901283135817486237712) (lf 8486529196882861523002) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 8191237151226128269324) (lf 1859795) (lf 1859795))) (node (node (lf 10805829783) (lf 864793387331960843) (lf 10805829783) (lf 10805829783)) (node (lf 1581245) (lf 1144008871808516140) (lf 1581245) (lf 1581245)) (node (lf 999920078253867210) (lf 119852807929928) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018049) (lf 7010483408616565243930) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3522875) (lf 891813892429758502) (lf 1597579)) (node (lf 1035927981531652258) (lf 1117015860944044043) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042021443) (lf 8412724202890844700724) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806309) (lf 126451354222678) (lf 6778806309) (lf 6778806309))) (node (node (lf 1695919) (lf 3539303) (lf 1044949475108126800) (lf 1695919)) (node (lf 11745452199) (lf 7516782616) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 8412724203990356328502) (lf 42336231399437) (lf 42336231399437)) (node (lf 15168258218) (lf 7010456379322219577356) (lf 15168258218) (lf 15168258218))) (node (node (lf 18143619768341) (lf 94563771711499) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 8043618180232095678508) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151171) (lf 918839882871832640) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679))) (node (node (lf 10625756950164884619280) (lf 918839882200645643) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 96114251522628260181950494) (lf 9150620983040286703660) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034767) (lf 1117018059967332424) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 8781415875692177211418) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 8560226090190170095654) (lf 10000375941)) (node (lf 1515697) (lf 136347495825419) (lf 1515697) (lf 1515697)) (node (lf 1026937276964839618) (lf 837769592020877366) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029942616103) (lf 1144034160576168026) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879587985) (lf 3375481) (lf 8781695118660283990078) (lf 11879587985)) (node (lf 11216124835161333678096) (lf 126450683002904) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990906280989720716) (lf 864793388808405050) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114718439) (lf 7010510422517748121612) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 837768496066019380) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 918828887084433452) (lf 12953526455) (lf 12953526455)) (node (lf 14295916741) (lf 1144019866924793920) (lf 14295916741) (lf 14295916741)) (node (lf 141303956299961) (lf 7010483406417541988374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3422871587) (lf 125351037042695) (lf 3422871587) (lf 3422871587)) (node (lf 140200551833759) (lf 9371765743541136310324) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 1144026463994560588) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227927) (lf 828755800662294560) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1269899) (lf 3244369) (lf 891813893100847152) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1116987273641295896) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486173379) (lf 9371810780636921724982) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 1117019159479058534) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 126451354222616) (lf 3959840787) (lf 3959840787)) (node (lf 13893198023) (lf 8486421110491804434490) (lf 13893198023) (lf 13893198023)) (node (lf 7583965233) (lf 7453277316283856453644) (lf 7583965233) (lf 7583965233))) (node (node (lf 990895282853200020) (lf 837769590141796363) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559963) (lf 918828889500385324) (lf 105016045559963) (lf 105016045559963)) (node (lf 2031828) (lf 1144019866925006912) (lf 2031828) (lf 2031828)) (node (lf 1720444884563640382) (lf 7231979443291280621590) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10773348923200854310916) (lf 1117004865827602443) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 864790092018352180) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321437) (lf 1144026463994773580) (lf 15101321437) (lf 15101321437)) (node (lf 3227941) (lf 8560226086891635212320) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 8560145024297365651492) (lf 286731)) (node (lf 56628540137507) (lf 1026940571136852058) (lf 56628540137507) (lf 56628540137507)) (node (lf 6644359235) (lf 9371900851529957670964) (lf 6644359235) (lf 6644359235)) (node (lf 1876195) (lf 1026940568519524438) (lf 1876195) (lf 1876195))) (node (node (lf 385031) (lf 3277151) (lf 891820490707484740) (lf 385031)) (node (lf 4228259887) (lf 981890277923356696) (lf 4228259887) (lf 4228259887)) (node (lf 120410282221763) (lf 954863184077553718) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835916005) (lf 8191020978444014092300) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 30238247673875) (lf 810742500255236140) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 819749695953223724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1035930176393625658) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 8191246158425383026700) (lf 2040053) (lf 2040053))) (node (node (lf 12819095707) (lf 954865384912748602) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 981879284283686956) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 136347495612488) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 7453223280784909303834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 873787397950750852) (lf 3350935) (lf 1044936279760633894) (lf 873787397950750852)) (node (lf 15637733541) (lf 125351842578439) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 8486529193584326639668) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 139646433362006) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473613) (lf 3162479) (lf 7674728344649111994430) (lf 3288473613)) (node (lf 16040452263) (lf 981896874993221656) (lf 16040452263) (lf 16040452263)) (node (lf 5436448781) (lf 8486529194683838267446) (lf 5436448781) (lf 5436448781)) (node (lf 925741) (lf 828750301761896460) (lf 925741) (lf 925741))) (node (node (lf 153933775577108) (lf 1008900883859898412) (lf 153933775577108) (lf 153933775577108)) (node (lf 105015642841239) (lf 837764096207568940) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 9150503900445091135552) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 891813891221798932) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813471) (lf 981890277923356683) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117051) (lf 9372062976718496792620) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701855) (lf 1144040757645852744) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 936849887898239002) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 828759099868315690) (lf 13221666949)) (node (lf 1044936280432230564) (lf 810742494416699416) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026937276964839556) (lf 8486340043499488362550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 56631493189671) (lf 9150612004428334268512) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1543675923) (lf 3473785) (lf 7674755370644922777670) (lf 1543675923)) (node (lf 12953460909) (lf 1026940568519524376) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 864793390553235514) (lf 6376005711) (lf 6376005711)) (node (lf 17114718383) (lf 8560036924712169029644) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805797013) (lf 954862082686615563) (lf 10805797013) (lf 10805797013)) (node (lf 136902151184565) (lf 1008900880974020652) (lf 136902151184565) (lf 136902151184565)) (node (lf 14295802005) (lf 981890279399964736) (lf 14295802005) (lf 14295802005)) (node (lf 141303956185273) (lf 828753600967917590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15235063971) (lf 126453166161992) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 837768492509249588) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1008928926708908190) (lf 9150566957436944203852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522841) (lf 891813892027105312) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9887652990688889487364) (lf 3391829) (lf 1071957878195994672) (lf 9887652990688889487364)) (node (lf 3288703019) (lf 1035926877187244056) (lf 3288703019) (lf 3288703019)) (node (lf 15436726471) (lf 1026920777310076982) (lf 15436726471) (lf 15436726471)) (node (lf 9076843046387410583718) (lf 1103463281961631756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 29138736029715) (lf 102258473893899) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 6715425585324827770924) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 8486457139288823463994) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 891813890684928012) (lf 974899) (lf 974899))) (node (node (lf 1302559) (lf 918834384642424843) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 8043735273822407524396) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 1008918473160097864) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388959) (lf 7305793441184017317910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12148056227) (lf 1026937269984591883) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744801) (lf 98961818452020) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321377) (lf 1144030862041071700) (lf 15101321377) (lf 15101321377)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 7674737337554715590692) (lf 548899)) (node (lf 10847144912192639614982) (lf 1117012562409111563) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235326147) (lf 1035926877187522612) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1026943867054456918) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 3408225) (lf 1044942878038360132) (lf 1302673)) (node (lf 7449468971) (lf 105560632983576) (lf 7449468971) (lf 7449468971)) (node (lf 14698537163) (lf 1008906378532274230) (lf 14698537163) (lf 14698537163)) (node (lf 136355080093924) (lf 828744804203675660) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84022336846697872777953286) (lf 837764098019508268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 8486322023603420708908) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008921229322190992) (lf 1144016568390123578) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 14966841503) (lf 1026922976333217803) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956087) (lf 1008900882047959084) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 1117012562409111624) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 8560145025396877279270) (lf 4630618117)) (node (lf 15637880999) (lf 1117018059967332363) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943860034904068) (lf 1035926877858742324) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474179749) (lf 9371954915616207143002) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5436219409) (lf 3342703) (lf 8191246185913173721150) (lf 5436219409)) (node (lf 62126769446959) (lf 1117004865827602456) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301387) (lf 1035927977370370102) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845061103626) (lf 94565516541959) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925158) (lf 7527136367765052981292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 8412670166292385923136) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7674701299961603538964) (lf 16577781943) (lf 16577781943))) (node (node (lf 15101075617) (lf 1026926274868150283) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117039) (lf 7527091336166825705524) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418591) (lf 8265096220299510841420) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 7674701303260138422298) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3162443) (lf 855785095679164458) (lf 581639)) (node (lf 10994520702000933650442) (lf 94562832187416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834058006599) (lf 7527136373262611120182) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214755541699262988326) (lf 1117015860944175200) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5570224147) (lf 3219847) (lf 8560289158177139441734) (lf 5570224147)) (node (lf 864788446912544912) (lf 1026943867054456856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 102262098165818) (lf 6375989319) (lf 6375989319)) (node (lf 7584211049) (lf 7305676342096147333132) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094669) (lf 1026919677798285323) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 1116987273641525292) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 9371954901322555981888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105589) (lf 7674638250666331865110) (lf 2105589) (lf 2105589))) (node (node (lf 12013887651) (lf 954875276826345483) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 837768494254080052) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144036915530023070) (lf 9150593979034708475980) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293467) (lf 1071957877122252832) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11611021453) (lf 3359063) (lf 7674728336952530599984) (lf 11611021453)) (node (lf 3288703013) (lf 100061329932312) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874311) (lf 7822338321638029361206) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 5682263784414951669772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182836929063844724740) (lf 116553869885451) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 8043591158634331406380) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412361) (lf 102262098280506) (lf 53331750412361) (lf 53331750412361)) (node (lf 1666396739890462770) (lf 7305766414088694906892) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375612447) (lf 1008906378532012043) (lf 6375612447) (lf 6375612447)) (node (lf 846779546229620890) (lf 954857686519414828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 1117004865827602504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1153061708850118846) (lf 8560181045397803286550) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 125906229436579) (lf 1117009263874179083) (lf 125906229436579) (lf 125906229436579)) (node (lf 7121298999747529801888) (lf 98963563282484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 9371927890719907987540) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 8560054952304818077732) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 828755801064947750) (lf 1335429)) (node (lf 12282290339) (lf 1026943867054456843) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 8412697181293080428596) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1035953265466703958) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 3539297) (lf 1044943977549987910) (lf 1433739)) (node (lf 11879702699) (lf 119852807815192) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921925) (lf 8265123229802647207990) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 6051225687487578062860) (lf 15235375275) (lf 15235375275))) (node (node (lf 10604437650) (lf 918828887084204043) (lf 10604437650) (lf 10604437650)) (node (lf 11437512784544503578646) (lf 7084387488397454164012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839167571) (lf 1035933474257174592) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 8781695091172493295628) (lf 8121147447) (lf 8121147447))) (node (node (lf 35736342700049) (lf 1116994970222805003) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216705567) (lf 1026915280557473836) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 123152819290184) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8560172046994641551398) (lf 1155205)) (node (lf 15637815461) (lf 126453166243942) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 1144013269855240244) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099004218327990436) (lf 9371972930014716657754) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14026940557) (lf 3424627) (lf 8191291221909447508030) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 116555749425176) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769924) (lf 1144014369366868022) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438291535) (lf 8560027917512914272268) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550660251) (lf 1116987274916986924) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 8412580083304722071596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922681647124) (lf 981890277923536960) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 828747003898052630) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2617548835) (lf 1144019866924613643) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 8412535051706494795828) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195727) (lf 981896874993303628) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 8560226083593100328986) (lf 3195157) (lf 3195157)))) (node (node (node (lf 221195) (lf 3391821) (lf 999900283755282474) (lf 221195)) (node (lf 12550774955) (lf 1008900880973791256) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 9371981942711529554020) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161191059) (lf 3408255) (lf 8781695136252470034526) (lf 14161191059)) (node (lf 3557187619) (lf 1035953265466703896) (lf 3557187619) (lf 3557187619)) (node (lf 14027448523) (lf 918836584336949306) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8781415867995595816972) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684894349) (lf 98965375549492) (lf 12684894349) (lf 12684894349)) (node (lf 1414164371814563866) (lf 8043699245025388494892) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711950549) (lf 9371972915721065496640) (lf 16711950549) (lf 16711950549)) (node (lf 140753864720572) (lf 936849887629803542) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 29140078338083) (lf 1026932874555457612) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926222913568) (lf 864790090273521716) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 9371972922318135263308) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 7674728328156437577760) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13758472325) (lf 3490135) (lf 8560226095687728234544) (lf 13758472325)) (node (lf 95119232770189) (lf 1035927976698888216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1477237857751474246) (lf 8412634131997808754742) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 62129454243913) (lf 6272559594774731063308) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14295408787) (lf 123151744958475) (lf 14295408787) (lf 14295408787)) (node (lf 29140480991253) (lf 810742498443296812) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9371927876426256826426) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 8560145011103226118156) (lf 2007219) (lf 2007219))) (node (node (lf 4228112407) (lf 100063074762763) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 1008900880974135340) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1026937269984591944) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067257) (lf 8781587010278994346006) (lf 17249067257) (lf 17249067257))) (node (node (lf 12148056197) (lf 125351037157387) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933327044768) (lf 8043699249423435006004) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 9150611997831264501844) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326251) (lf 7674638258362913259556) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286727) (lf 3375413) (lf 936849888569327652) (lf 286727)) (node (lf 125906229436549) (lf 1008926169741606919) (lf 125906229436549) (lf 125906229436549)) (node (lf 5570601027) (lf 9371864822732938641460) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 1144030862041284692) (lf 6913024067) (lf 6913024067))) (node (node (lf 385041) (lf 3490139) (lf 999903583229689918) (lf 385041)) (node (lf 1433647) (lf 1026922976333217816) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 8043735279319965663286) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 136348770959384) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 819749695013699628) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487312) (lf 1026922977138868282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 8560172032700990390284) (lf 1859763) (lf 1859763))) (node (node (lf 12819112095) (lf 102259413696523) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 8265123224305089069100) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867162) (lf 125351037157448) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17248821441) (lf 7453205266386399789082) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3244351) (lf 909828290939273254) (lf 1335443)) (node (lf 11879637157) (lf 1144037459110920203) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 8486511179185817124916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1117019159478976598) (lf 7047258181) (lf 7047258181))) (node (node (lf 927837191354318986) (lf 3228009) (lf 1071971072872398928) (lf 927837191354318986)) (node (lf 12819226795) (lf 136347495497752) (lf 12819226795) (lf 12819226795)) (node (lf 5167996941) (lf 8486511180285328752694) (lf 5167996941) (lf 5167996941)) (node (lf 130857051963562) (lf 7453178237092054122508) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1261025489527685140) (lf 981879282806915083) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505339063) (lf 8264979109117012951084) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151123) (lf 8043699256020504772672) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 828759098391920660) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756967207516225552) (lf 954868679756480523) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405495) (lf 9371981911925203976236) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 1144039658134208584) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7453277323980437848090) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 8781587019075087368230) (lf 11074117765)) (node (lf 15637881009) (lf 136348770959472) (lf 15637881009) (lf 15637881009)) (node (lf 954875284410613892) (lf 8043618185729653817398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731273252903) (lf 9372063002007264231514) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027071633) (lf 3408249) (lf 7674737355146901635140) (lf 14027071633)) (node (lf 11879702701) (lf 7516897304) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7305658327697637818380) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073901723) (lf 864790088797028363) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 954857684640268332) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916693) (lf 8265123235300205346880) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 8560009908611962896406) (lf 16712130793) (lf 16712130793))) (node (node (lf 11208532131) (lf 125351037042699) (lf 11208532131) (lf 11208532131)) (node (lf 7084410014100092207262) (lf 7084387492795500675124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202699612367) (lf 8265123241897275113548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 828759099197227040) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1400971) (lf 3260753) (lf 909828291610361904) (lf 1400971)) (node (lf 1417261) (lf 1144008871808172056) (lf 1417261) (lf 1417261)) (node (lf 13826056386) (lf 918834384642572342) (lf 13826056386) (lf 13826056386)) (node (lf 9076870068535266394310) (lf 1144040757645934694) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 94560952975371) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1144040757645852696) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 918836586081779770) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 8560081960708442816524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282853200012) (lf 837769595577647158) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911276715) (lf 9150503889449974857772) (lf 105015911276715) (lf 105015911276715)) (node (lf 2031840) (lf 9372062987713613070400) (lf 2031840) (lf 2031840)) (node (lf 1720444884563509310) (lf 7305766419586253045782) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10773348927598900822020) (lf 1144026463994478603) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691389089) (lf 9371810779537410097204) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212113) (lf 9372062994310682837068) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 7305793448880598712356) (lf 548875)) (node (lf 56628540203047) (lf 1035947767908483083) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 981883680853770292) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1035947767908483158) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 3318163) (lf 909834889216999492) (lf 647215)) (node (lf 7449485359) (lf 1008911876090232856) (lf 7449485359) (lf 7449485359)) (node (lf 13758980291) (lf 9150539923744552026166) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 8559955859918876213260) (lf 15638257893) (lf 15638257893))) (node (node (lf 47830433718291) (lf 819749693805658123) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002857884217955877012) (lf 8043600165833586163756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329751244) (lf 9150620990736868098106) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007269) (lf 8560181039900245147660) (lf 2007269) (lf 2007269))) (node (node (lf 14966579355) (lf 102260353220619) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 9150566939844758159404) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 139646433149000) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 6272640667264605274138) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1071957877524906022) (lf 1089541)) (node (lf 1450151) (lf 125351842578443) (lf 1450151) (lf 1450151)) (node (lf 97926090784102505085681668) (lf 1026919678603984948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134550210374361710628) (lf 8412724223781565628506) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957261) (lf 3244399) (lf 8191237178713918963774) (lf 5435957261)) (node (lf 16040583343) (lf 1008918473160097816) (lf 16040583343) (lf 16040583343)) (node (lf 5167947789) (lf 1026920778115612726) (lf 5167947789) (lf 5167947789)) (node (lf 827469) (lf 7453205258689818394636) (lf 827469) (lf 827469))) (node (node (lf 1269787) (lf 1026915279751708683) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 9371864829330008408128) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 936849887495585812) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454623) (lf 981890281211904064) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 6863008549512073887796) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451415) (lf 136347495825480) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 999900282681540634) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 1400875) (lf 819749693805658136) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 837769593765707830) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 9371972933313251541088) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 3506553) (lf 8191264204709729747014) (lf 1812111379)) (node (lf 11879686289) (lf 1035947767908483096) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 102260353335354) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 8781397853597086302220) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805797005) (lf 98961818288139) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 1026915279751938092) (lf 16711622837) (lf 16711622837)) (node (lf 9003002017000365523092) (lf 9371927879724791709760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 7305658333195195957270) (lf 17249018041) (lf 17249018041))) (node (node (lf 11476983971) (lf 7516782599) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588483047582) (lf 8043618184630142189620) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621479582) (lf 9371927886321861476428) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195163) (lf 909828290536620064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9887797105876965343236) (lf 3424597) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 98963563118616) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457663250626) (lf 1035927976699035702) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266164902) (lf 134702523793446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801122323) (lf 102263909990424) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 810742495758942252) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 954865383100809274) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 2214846491) (lf 954863182198259723) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 8265096202707324796972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 1026932871938015304) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 7674728322658879438870) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15369281699) (lf 1035944469373550603) (lf 15369281699) (lf 15369281699)) (node (lf 106115557171361) (lf 981883680853655604) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345490641) (lf 8412697198885266473044) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 7305676355290286866468) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1117012563684425818) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624729795) (lf 98963563397172) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1035951066443415638) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 3440993) (lf 1071964475802632260) (lf 1433745)) (node (lf 4228243495) (lf 1144019866924613656) (lf 4228243495) (lf 4228243495)) (node (lf 14698504387) (lf 1026920777310191670) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 7010438364923710062604) (lf 16040878283) (lf 16040878283))) (node (node (lf 84023517438318590189256710) (lf 864785690750451723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 819749697698054188) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159329751184) (lf 918839882200711232) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523817079) (lf 8781559983183671934988) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 1035930175722176523) (lf 1318945) (lf 1318945)) (node (lf 69823350956079) (lf 9150593961442522431532) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305037) (lf 1144034160575987784) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 828755800259641370) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8781505954281794551846) (lf 2483200005)) (node (lf 1908903) (lf 1117018061242564708) (lf 1908903) (lf 1908903)) (node (lf 117111747289283) (lf 9150620987438333214772) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867797004484) (lf 8486529214475047567450) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1187981) (lf 3482023) (lf 8560181067388035842110) (lf 1187981)) (node (lf 35737416605713) (lf 1144026463994478616) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 9150620988537844842550) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 7305649320498383061004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404368998033136959498) (lf 94565516541963) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 981901281160872082) (lf 954868681635692608) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1144050661371723958) (lf 8560145015501272629268) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 123708011454609) (lf 1026926277485690944) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 7822239241346715402292) (lf 140200686117023) (lf 140200686117023)) (node (lf 105784551419033653416149022) (lf 8412670172889455689804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 7453376403172240179226) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1179780) (lf 3195211) (lf 891813892698193962) (lf 1179780)) (node (lf 11745468587) (lf 918828887084204056) (lf 11745468587) (lf 11745468587)) (node (lf 56630151028807) (lf 7822284278442500816950) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 1144037459111051360) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3416479) (lf 8781650087062056714310) (lf 10134659219)) (node (lf 1466419) (lf 1035951066443415576) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 1116994970222919738) (lf 7449731143) (lf 7449731143)) (node (lf 7584211025) (lf 7453250294686092181516) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684845205) (lf 1035926877187244043) (lf 12684845205) (lf 12684845205)) (node (lf 34638576050203) (lf 1144008871808401452) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672326) (lf 8486529200181396406336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105565) (lf 855785094336987158) (lf 2105565) (lf 2105565))) (node (node (lf 15235113123) (lf 981896874993221643) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 9371783757939645825076) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 9371954907919625748556) (lf 1843297) (lf 1843297)) (node (lf 3326235) (lf 7674701306558673305632) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13758505101) (lf 3408215) (lf 8560172052492199690288) (lf 13758505101)) (node (lf 97318390292645) (lf 981884780365135896) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874309) (lf 918834385313693750) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182981044251920580612) (lf 5771558923) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 8264952087519248678956) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 1144016568389910586) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 7453340366678639755276) (lf 2023669) (lf 2023669))) (node (node (lf 2080595991) (lf 1026920777309929483) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 1144026463994478664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1153061708849987774) (lf 8781541974282720559126) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12148121765) (lf 1117009265149542484) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595545776) (lf 1116991671688036404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 8412724220483030745172) (lf 17248821457) (lf 17248821457)) (node (lf 3195179) (lf 828759099465662500) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 828759099599880230) (lf 1597573)) (node (lf 12282355879) (lf 1026943869671735392) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 8486484157588052852788) (lf 15235375299) (lf 15235375299)) (node (lf 7047258211) (lf 125351842578518) (lf 7047258211) (lf 7047258211))) (node (node (lf 1695883) (lf 3391845) (lf 1071965575314260038) (lf 1695883)) (node (lf 11879702695) (lf 123151745351704) (lf 11879702695) (lf 11879702695)) (node (lf 5436448843) (lf 8412697182392592056374) (lf 5436448843) (lf 5436448843)) (node (lf 15973761226) (lf 6272586616372495335436) (lf 15973761226) (lf 15973761226))) (node (node (lf 12215050386) (lf 918828891312324652) (lf 12215050386) (lf 12215050386)) (node (lf 11437512780695877238806) (lf 837764093523214380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107603027) (lf 105560633049152) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7453178241490100633620) (lf 8523800679) (lf 8523800679))) (node (node (lf 53330676293657) (lf 1116994971498381370) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823216672815) (lf 9150611975841031946284) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 1117015860944044104) (lf 1810637) (lf 1810637)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3227973) (lf 7674737338654227218470) (lf 1220741)) (node (lf 1515685) (lf 1117019159478976523) (lf 1515685) (lf 1515685)) (node (lf 117111747289221) (lf 837769591081353270) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867796758692) (lf 1035947768579670106) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1319057) (lf 3506547) (lf 8560226103384309628990) (lf 1319057)) (node (lf 11216124835161333678124) (lf 119852807929880) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 936861435992506508) (lf 864793387868880954) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291503) (lf 8781388846397831544844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14698143899) (lf 1144008871808172043) (lf 14698143899) (lf 14698143899)) (node (lf 106115288719541) (lf 864785693971841068) (lf 106115288719541) (lf 106115288719541)) (node (lf 1531270608053633044) (lf 1026926274868330560) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 7010456384819777716246) (lf 25233924214) (lf 25233924214))) (node (node (lf 2885984291) (lf 112155286896651) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 8486322028001467220020) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 1008918473160179788) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 8781587012478017601562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3490127) (lf 1044936280029069354) (lf 352267)) (node (lf 11745452195) (lf 1026915279751708696) (lf 11745452195) (lf 11745452195)) (node (lf 98531217785703672605851654) (lf 8412580088802280210486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1117018059967430756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 125351842578456) (lf 3557187603) (lf 3557187603)) (node (lf 14027448519) (lf 8043699252721969889338) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 828759097855049740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832377997) (lf 1116991671687872523) (lf 14832377997) (lf 14832377997)) (node (lf 1414162721943142426) (lf 8265060173910305767468) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833492) (lf 9150620994035402981440) (lf 16644833492) (lf 16644833492)) (node (lf 2089087) (lf 999900282413105174) (lf 2089087) (lf 2089087))) (node (node (lf 55528894275619) (lf 1035940071326973963) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421881) (lf 8043645206227906461748) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 1035940071998275660) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 8560172043696106668064) (lf 3277089) (lf 3277089)))) (node (node (node (lf 112711552835717) (lf 3539287) (lf 882809992917844030) (lf 112711552835717)) (node (lf 846773498580123812) (lf 100063074762776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1477237857751474244) (lf 918834387058524214) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66527500755017) (lf 6493920523659648335884) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136283283) (lf 126450682494987) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856932) (lf 9150395803058917769260) (lf 169328347856932) (lf 169328347856932)) (node (lf 62128917192777) (lf 8412724206189379584058) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 100064887177270) (lf 6375596055) (lf 6375596055)) (node (lf 1548475) (lf 1026915279752052780) (lf 1548475) (lf 1548475)) (node (lf 122610245066907) (lf 1035944469373550664) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067233) (lf 8781695096670051434518) (lf 17249067233) (lf 17249067233))) (node (node (lf 15369412773) (lf 126450683002887) (lf 15369412773) (lf 15369412773)) (node (lf 9445602263833815416992) (lf 8265060178308352278580) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 9371972926716181774420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 8560081973902582349860) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p35516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4e3868752a2571c4c8955125882e4492927c043222d49363bf875ca4970abc8f847f58fea094a906c05d019e04d20b1c6190059046e0c2811a82c3058c3ad816090530fcc3ae42bd851a02c41ea82bc904f00f405b80568fdb031c28b43fd911e20a21d2c3a50fda230c41343f587fa1d641fa485b905a216a8d8c28b015a46c4135920ca40f016c0568273006601b23f8c017240e1fc2924c0cd024a0452923c065031e48fa922c185014d490e021910e8f6b09cc05691ae8427014c10940918f6a0242920c0c909be029a91fc0c9247b1384053523ba39e01c291cc2cb014d48de36f8504a4271f3c42241a9a42606a291ac409090d20164028090a4670a448d85231819248c242bc8d510ad48c6033829d014d46fe04891bf022d0cbe19783d0853f0a7c053522f82f20174069831723c948b643085048fdf1fbc04847b98f720242915c761074948a62a685688bfb17642fe47af8f5e02428d9d1b3042522ee46b88bb0de94836036920d0fe10b161ea82c4900b201410b51bb8f8a1f423c6c017012246ec3c647fb911e1fea913c193023920fe461883ea44b0724140484d905a21328e7d1cf01211ec63d88090a37b0d5c04891bd026917f604885090bfa1eba911d20907b909461ab8250a443148c2d18572a43f168c727521d831a486e15083cca433017c128521787260f5a90ac8dd103f235c40f52138f8a1f72908c869105a1eb2907c7fb241b223c3d5520b8e2e169c40d5209919220ca3ccc79910d1481e4478792a34f147c8d3479d8f3a21c2902c7170e7945d646e888391ae220a40ed1751039232646588c88f6f1edc048487d90fa226c471486d91ae21b2901c125060144de16d83008feb1fd489b82bca4030f5c8c0d181103947fe8cb82fea3fb1c842d48766a3f70b6c17f51f9902220e446890eca3ef204441c88d10e7d47d6170839906b5236646d88d9233547ce462873ca3e3138c05351ef89de17428f1c2db23c51fde129809123761fda8f6c8d30fe947ae0e1864f043147a602f8091100a46c28f3c8c30fd947960288091237e04628f1c2ff22d20d6a8f0c8db1039477e17f91dda32e1cf2400c7f710020b028edc03f222d46668cc873c8f4b23543d251ada35a0b028e4c05f00a6070c8e4825323b31fac8ebc8d50fed201640287eca3ab06d41ff51d380a647228e8c16f012201bc8e7c7af11a61e8a8e6c0ad04e60b023ccc0910f321ee23d9c7b30121211e4618846a397139c2ea51c98386084a8e3c4090aaa118a8e2c0c70bf206e2161c2c30121470e3d2880191aa20028e0c4dd014d1f1646187c4a37f1f14402c8c30f650b0e3db82c30f2b1e5440247c191a61f023e9c8b10fa51f3e46a87cea37b1f3c8ddc8d50f6146de1f483cc8fb31f640d247efa36e1eda3e3c7c711621fba8dcc7db0f7b23543de51b7842246d63ca87f0a3671fc404887950f6d052e032814aa363070c108414b81be052a8d7c2bd235b02443ff88d30f5d46ae879873aa1ef01940a543cb8e2e43da1e4c3cb01420f228d4c0a30799206e27f868722851e7e3cf881aa2d345a440e41d383a2074c3855151870a167c8a851a78a7a4696438873f0f3b1e7446751a38f4245e28d0c71723361e863d088d8a33f01dc262519d90e20b6c3ce880f0601466e38b8766a2bb457440e51998602465e463880991ae20228cac8c70e7d1e6e464879b10660f5a3d0c7a1118a1cfa8c9c2b107ad464628e853ca31f0e243ae518d8e4a11642ab518b814a174a8c4c0eb0601461e3798300a30b1c5c39f5183a24e00b28c0c7a1105d45fe2ee851d112e45f6437853ca2f722643ce883507b145e63918766a2ef067c1ec51758f4220bc1ec5173863a45c6417881391b6204a8b7c5db10da235c44a516d833e297a405c80b07b21e6c419516b91b245a646d8806a2cf0b64180516582260c7245ec8bd0de921be465886ea2c71cac3ba47cb8f3a1f2a8b0c8871136208a8afc86b1103236c440515d91b623128adc79b102e0c728acc55722af21ac43ac8db10e94556465880aa2a7167c03b81b302cd45460d8807702cd453e394914d82261562881c6f92205452e1c2875ca2930a9c13242bb857606741ee51478b3610f425e51458b22124425e51438e7645062ed85199192232c44b450f8a1e026428c46378e1e18da89fc77d0ea544f63918395063544ee28e853aa273006c01484468397072c0e4837484f7072413d82648bdf105c2f747e985821fa489bc8d30ffd44d61be8374a2671e04898c3830eb944be424912d91621f1a895c37b05d20c2a894c09f0059449e0e581cd0e1544962728466a2471cac2e55121818e015a88fc4ef014d447606e8536a237165c26051198312173288bc0bf00ad44562cb84c4a227138428b5111818a0b522fec8d310c117d615186d28bdf01a427284988bcf17f42fa875c8b9f17bc2f3875c8b97173c05185ca88d3137c234510f8186015a886c4df08cd442e37d91098b3e441e1c5875ca20b1bec881c3852203167c3ae50ff839e099244fc8d7113d43f62cb875ca1f71c24380818b031a0cda87cc0dd01ce059287bc73d21eb1d94879c8c521e3236c46c50ef8e361cfa876c71d0e7d43ae2978531005943a639f86ed05fd439e170838f06b143960e782a50449438e2d190e18a4615c286fc4fb09fe375223cc45908f1) (ReplayFast.packedGroup 6 0x277a98cd2d9148617742d48a00a60b164c1af93050b0d4c5e96c918514854c5615383cca61720f443152e1912a225c43688c90a7a1bac39f52df833e178a96cca3b25da4b8451492df14761d5c02c805d00c2016c356893301024b64507849124fa130c753825b087211040a1802ca5b34b8451492df25b2208c443882122aa1d5c02e8061261615dc96386f313de10f42a780eb020a4c3a989c60d01021d6412e86a505063a7c247820503e64c460a0802ca61f0c044ab530d8206153a983c6110c1e00b296cd2df0efe28843be8a3f25b2280438d85a11476206c4e552d9a60e283c98688c725b14c3696f877f14420174441922114014b669838a0f26164b7c3be8a3f0eb21d54876897b0e664b64385930d132e0ef43bd869906dd4c3602e805f06be1bb439f52d980ba017c16b82ef25b14c2e96f877f144228ec3ac875700ba018428d8577110a220c43788950d561ab435489df126628a4040930913de10f450084c50b4613c42ed53098a7a14ec075842302d613140cb84f10bc54c1e96f877d0efe4c1c296855ea60f4b7c51d875725de1612982c145132d4c0e2968584a6031c042c252ff8e1e1d72969c05d00be0df41c392d2a5fb1acc49952fb86fa1d7297cc577141d4bde90483d8a5eb06cc0d680a6a5e7041418752f18e1e441a977c49125db1aac4ef52eb80ba01842c6859525d54b7e96f859f25cd4bae50792c713dd4ba61c683d8a5cf277c972c6ab14754b8e12e86a0a5bf4b7c51492e18d5228ea96fc70f0eba4b761c592db92661ab451d52d986be265a96bc60d0c714b5612e836ea5a7265c4ab92d185b60d7a967c2cd07ed4b3691092cb910a4b26464873e86c30b841cc8360a58f147c2bb52c580a6212c42391b50f66003410952c380c602e405352c18b22162a95fc40f08cd4af63d28844a25f01442aa88b3225e0462458c03100a202ac03688b10f831f043d152bb8c261a7a95cc59902d54ade78b864f1e11046e06f811a90031b6c32186c08fdf09a40df8800884b0174029829702f21fba07cc7bf0fca1e3c21280f8a56b061c0dc525b82ba1d7286cc4e124b5058e30d8162a19f433c26684d52199433e86c84cb219d4ace389875ca56316743ae441b8836106438552af80be0a4c8de52ad87120c2a955c03f00ad4aa68d88446a54f04242ce8166a54b147c2b852a38dfe1d4a950c2e706154a7e275846ea53b13343d7529b881e443294cc2a305a94a5e1f283c6a52b183431b5291879a0f3c1bf9290a527166c3ae529185de0dd2947c3ab014d48fe1508195247d4a360ca911e91a706fc12988d303c94a2e0608056a513184c352528788061172942c82d0fe5492e0c8924aa50700a42335281834a01bc3d287daa4e713bc939527f8516191436e86c0a23f0abc88f527d8c1a1a92212c42503cd49ee3df87a6a4f3184c33652778bae145a93ac40f09d6119a939c77124bd474613791d0a4e30b6c1ac526f895601ba936cf090c8e3c528e4c26b239149ae17f880910620f5a934c117225a1e42933c823110e15c2932c40f088d498e386875c8fd30a2c32286dd0fd2084a930c55502311f663d787d8a45b1ebc916525f855e1b4a92ec0fb03da00b292dc5e90a2d46ee08b91bb026d492692483c6a4b3064409052578d4a183430d8208a4ab0d541e352538bf61d72928c04100ad49261578772a47702941e352358d52297a400c2891002094a917c771055e0f3a8f5c02701c20c3410451d1806606fc8e4c06d241e094a8e3c05f04d206fc3fa51b3906e0f628d8c41508261c2a46dc17b0f5d235e157876b079d2356409880691a71f943fc48cb9132176a288c0c70a210cee056828b006606f413982110fd61e94036433386661c0c19d47f585121fd2461c05b23611ed602d87b49183016c91d48bf80a646ca402c053100922f605591d084a3017c12842c5851a0b1245cc061246922de14b922e916b01548f548b389a6471a458c171249122b614891c8826b017409a421180a60842038c05b00e1094e02f8252826f017409b413980ba04e222fc05508bd01b602d806c890b0184242445d80aa1172231c05508c5118602a8460842b014c10a421980a6086210bc053042d04660288118822f014408b411580a20452241c061090501be02d806e80e7016c039425580be0952243c061090d229e46588bc90f3232c43c484f9196213a40bc8cb102d217646b885c8f1f230c3c7489b9186229a3f2c8c30fc91efe46187be8f5f234c3d7478b91a61e2a42ac8d3115920e64698854906f20e441b482590722092408c83910211f3641c87cc89b7226c26d489991362262443c89b110d21c644d8870914722dc4514851916e21423cbc8db0f2d228646d88a0905b20b445a48ab905a22aa448c82d112121a64168868908720b4421488f911e22ca454c88f11511f9e44787e6911b22c444647df91621f7a41ec8d510791f8e46a87e28deb230437a485f917e1bd23cbc8b90de9136e42f84da802f1e5c00b47938f26005a3c8c791002d1e3e3c780168f171e2c00b523380a648ca906c16f241945260339148a27f1c3489f427b80ce09ea24cc0690931020e03180828c731c3c31c430f8e260c3a132c06704c943fe03390fe8c7f1c3c31f463b8e1e18ea31ec70f0c79153e388854e861b1c4c18643118e260c42185c7130615)) (q (ReplayFast.packedGroup 6 0x20a377c6e90dde155a9b5c1d503ae1c2a9b4c883112a17729b3c5ed0ba54d9602981bd0f154d8e06991bea6c3018426987aea6bf02ec13c8082a6bb1c7c3b2535b818a4d660c380a6a6af03149aac189014d4d4e276846c84ef0a7413b9351839209929a7cef300623cc29a6c6850d0236a29a5c67b0cfe19dc6d148d991b223129a4d341014e01941ba5347894212747424f77a5ee43b27a7d1750ae50c867ba8f770c8a3d3a18cc3190dda0c829a2c56f0905483e135920e8ffb20b43fe521980960422907c06d241e48629a1c7830eb94d0603382a7014d4cfe07290f6a37f01448df533d809e00b299ac77f0ee54be639a870aa5df0b441c1807905014bb614481bf04d2094a973c4d70c86117a96ed1c305814b660c580df0245468e275846c9487139499a4a3f85ce0e241864a3b831a0dac15383c694430dac8a44a0fa2aa20ca500c399234527be2cf808102d5272e0cb85dc937316a48fe89978bba25ee44c88e292af21bc46f4933859a0ffa47fc1f7061512c62ca875c869b24cc507834d14424b6452185a700c2017498d8883112a176c97c89ca869b12c451f8933141e25ec4dc8785070a4b64521805d00c206d42ae88ff140227bc39085af258e45f444380f311c6255c3b3834d071a0fe24bdc4b1147e4b64521805d00c228ec510855d11fe28044f787210a3a16bc963917d110a221c079887911c6255c2ac87670216044c1c6839312f6265c39782ef06860cda51dd2d91486017403085a72636220c44a8a3b0bb924ce2588a3f0b264b74386875d0f0a26e43c18a2125b2290c02e805f12664bb251dc19f11fd24ce0a292dd147624cc02e806100b64b9c9778ea6a6770a9c1e749339476164c2588a3f0e1a4b64521805d00be1d743c18785126628844dc8169028a4bb64cb839306ba209447291fd140124ce356893301024bb2973c59302aa4b6402e806100be4b9c248858b0b123e74382869f055213bc3695339817a145299bc6930c6d4cd620b846e889b02041424445888a007c2265333817a020a98bc411088d4be627f8a3aa5d7169c2ee4a2985d20dd2258ca3b09621aa451452e58b5e15e24efc51d0aeb21b429d44b18aea4b645219317118e2314436888321e212c451092eb25ca277c9998a0f25f227bc306932d0922146c93e869f05521b4c271853b0846451297cd2f9265d4cce02e8061258e15dc4f7851b265d4cc6296854ea5b70e4c1ae52d38bf60592258c4b125cd2176174830e89634b6c0309317118e220c02e857510ba12c44f792c7141e1644467889910da207c02f92d301024cc4984931d132d4cc62c88081028a05a2996c5910e2e18342488585265a1a7a258d2d914860174030805b25f24c6c507858f0a9e108c21e89cb13be13e4258532f887a153a996c6b50b421d8a994c2d9072a0c72989c7050c7218dc0278413088d4c3e1c0875ca5fb10f431e457581d615d451092fd141e4ca44ab9313132e4c3c995c82122aa44da989c59900b2017402d805f06fe4cac4f787110eba28ec35586ad0d52277c499931314514cae96c8a430e2e017403092c70a3e22148aa88c910de0c1439e854103b619cc31484230c7e28a2994d2fd141e03ac082917d13dd4c9e12e9134a63316842c352fd8aea288407592d914861c5c97e851b0a5a27bc29e886b10e243c48f088cf0e764c3c4cb93190eca1b5451d52fd8aea28842c680eb25fa16149778a3aa5fb163496c8a430e2e168450092fd11ba1d9c9938997072626e43c3914b00ba017c389871112ae27bc16d851d06be14f44378820a64f4b6452185a10e2e4bf446e93190ecd4c8e306869ea6330e342c692d914860dfc0a283710dfa0bbc3ae897b0f0e0e544dc52fd8b7a17042c68809103e4c3c4cb814525f94c3e96c8a4300ba017c1af91f506ba0b6c4bd838d0726255c4dc833f07121e1c982c1b507f14bf602c837f260a0dc41ba82a7014e4bd48a9816713be01d497e530585ae0ba498752e1871a0dc22bad31913de03ac97080eb0aea4c644f7932322fa283c2ed85a1262e231c40f886d0a7a1bcc98253258b2212442c2530580ba017c98252cb8b264b2a991d2d91486146c29e8a0110da16a498f53198aea4b6452193190a5a4be450788830b4e4c7e44a85daa63315d407592d914861c5c2ce810512ae1cfc46388cf1012226489b85db132e16842d38a0f259705142c34575a63227bc07592d914861c5c02e806125961cec46388c51012220c878931f0aea1d9c507838d020a255c89b899706fe05141b882d706014c7e98c89ef11064be440480eb25b2290c2d085a7141e163c2c38105028a255c89b8996a5974c644f792cb141e4c7c2d0854d0ce613c402c854b0a8e161c2c280d9139613e434289df145213142468637008a4c86308802ca63f4b645218717263e1cfa965d2d914861c5c02e80610b4e4b2c2ba531f918a43c43b186db14754c6e2d38574a5f30174030851b0a5a4be298cc4f101d645f45079319112a21b42a18423095245144ef531981d645f4507931b263145f602e8061258e147c8be8884a63703ac98d899725b2290c38b919500ba017c40f886d0a7a4c76379835ea637164c2ec819725b2290c38b837f028a059c022873f01d64b64521871700b2231c462886d21e214f42a187670a360e342c5837101b60bd4016848d0952) (q (ReplayFast.packedGroup 6 0x1f9c0f2542b88121212a14c27300d921761bf885ca84f0ae41ee54258efa1d722fbc5f10bed508e055806ea4f700c4055927aa84318dca0fc7050a9d5076323828b01624b14231800f002a4f522fbc5f70eb901c61398070a837182c31b47998f32141aa0cc6b70ca1505e35b839526b9505643988110609504e0e188bea3a70a448e95411849e439a46cc8d92409503e14581bd04e6230403884570f4e479c109540d8e3a47748b3540b828a0bbc1b851f7a3ee44daa04c60d0c79501e463880922cd501639d87971189500e3058638a7c31c4c9f048bd80ba22f2a00c8570fd519be40483048cd719bc37f866a9f0305c47c05057a0ae09ac83253ff8e821e763ce913aa65f166c99753fd8e2e1d8a9fdc4910d3d4fe604084c4a7ef06f49ea53f58726466a9f9c37f07994fc62048482a6c705dc9b153e790120bfa474c8e90e8149ee037927b01ed44fe395913ea4d70dfc9f341118f0a1c341c292b0821b0444086878ca09f1cbc1a3904ea1bb0b6493550d7871a0cf2825c2190f8e0462824c3850371410686a90492082190c82550d5a1ba435432290d6a1bb191c32790dca7df1d9c465c8cb11c54fb61ca917927d70f5c9f4c83711c927be1c589eea7cf164c0a28164a7cb202418053e3a7b2453a9f0c38922014f7e1d6837907f5178640788990bc14f762c9875ca7b7182c33653d990ea224a8abc51d27ae455c8a753d781e646429eac28b117d4f4e8b883d8a7a3039406d8164a79f0bbc1be8370a79b062c08e53cb837a4f2614c8212a78f20fc42c53c589da11ba9e1c6130d4d4f0605180990371483e36386130ccd0cbe155832e8fab12e42bfc411093109463998774826b15fc87b400586ae09ac00281350006004490740058faa1f4c3fd87a904a2001403653bf81064ef61bf9100a77715bc09c522b83020a6c915520f8512483a9dcc17701a604629dbc05102fe1eda20fc41f0e154ed61488218a37705dc069812523754ece221804b0c794ec60cf93afa5ee1d026efcddf0d662e8a9d5c1b70a1a17fa933c38b02ce4ae406c90f68e2b1dfc38c871b0e2a38949338e110b7e4eba933c7190e36389438e8c9927560e341de8cf5276216843b886130dda1bac93353b18efe1c549d7c6c50ee54eb697a939ca4cf4aec3508481049e499c1ac53ab8e361c5438c8e250efe1b143ba53a9823a008405353a786f21d729d2c7310ee54e8e38c873aa7431a04902539f8f0e44c29ccc6eb0dda4e629cec5990bfd4e2e39983b327154e560c39340a70f0d4482753858922130a98bc6390c6e013c98b537b8eae122c260537585da03fc187536f8b4e15c2944c38b01020a02931c39507b147e6034806725114596396904f8f0a1d4a80dc1f706213fe682f8ef304d641aa414d36f133e20a27c4c06900c6446a414c8291d424e1c49e4f5184e63b427a4c78524c53b8603480650b261622750c3850f0a158438692b0943f027c049806900c64dea4bcc06900ce49f40318025003225e250bc85f10e214ea4fbc6b1143d27763c0875c931b167c26049458d662772414d3851051244635a876491df01a4033927c9053244441488ee924707fc31c48ef92460b8438e88ee923f163450b48ef80d2019c39f88c7128a247c47788bb0c021a92477c06900ca146c28f92c1125120a6488882900c601941c2816901d60414876890d11d3231c40491369053166c1f9c945123d0c0e1a883f311de0c0c9c48911069620a42ce890d11d20b8449180f3131920a61a5890d11d20b8438e8829124603cc4b3482986961c441c288291f1525e622584c2928b01a4033894492cf47dc18049458d5e49f4498430391de24541a883f312ce4e3c0ed897901d60c244a282d923f20c0a4bcc38300c6019c032816107e20a02477c35107e625e44778966933f0e14031806513ed23be1a588ee931b47e418048ef928a0b64477806300ca0e1487688c710120c0407580f302d216744c64979a6ea25e41a583851f160fc41f38ea100c6019c4cf8ee104663d241398e93062e3b027a4cf51062e406a770c06300ce413c1398ed2933f0d2c1c28f8b07e20f9c75080671dc208cc4cf4ee184ce01a400c806700464e52750c26700d2018c00c806700463a841ab8ee1272a3d22750c26700d2006403380231d424e547c44fed87320f2a770c26f04d23b827f3c8c7101247ea750c06300ca09bc1348ea09e933ad41358ff8942f01a403285bf0b1127de2cc81b502cd277603480670d6227724cfcfed1e920c5c7f349818a3e14f2483c72922c90fce4cf898105c20e140318021003201941a5890712c23e2c1f989f702d20424388875c93ef16742c989f7142e4e6e28f80f3273314f49cbc301254f20444394f8b80c6008400c8065254e05827c4c06300ce019474e8f8904d63e2a9cad27d04114e4e031806705014e46296858aa71f0e149c6c06300ce0a0a9c5c7810eed195e32b870aa7030e1c9c053898706018c0339382a70f1ab4523538580d2019c356927d0d6228c24eed27d13b94e0e1668280a70307dc141537f8e3a4dfa8add15b11bd4df69be831ca6ff0c7439f937d8f3e2342987c713261d25e603480670d6225e29bdc51709814de62d3857292f349f44bc53778d6a1a8a9bac0210136048a9b9c79d0a794dc645388de92670e0c499536f922a1ab44cd536d8092) (ReplayFast.packedGroup 6 0x2fa2adac4e709d254c2ad9d5b31846168c60c55b38b52169c60755b186fe56741b895af830e0592ad6c68717e556ae1b8837300ce569aad4c06500ce0dca7c5c093013606e47c555a785ea0bdc01655a580ca018c0b455a38c220762ad0c71d0e363162acfc1b902cd56760b28169017206e2acdc4c3017a145aaccc6990e1546e607b91b90349565e3c083ad0eed565638b8966ab2708a43a9531f8b464c7c871559189fa13e46c9558f8b52232c9fe558d83620fea8c4c51b0de64622ac5c2d705fd4fae9f58764a8f716bca3d55898b5e4ff2ac3c66d0cd256162768466ab071c3c9de5581a9de0e549f5557f8b5246aa8c4d1890a9d55f60978576aa27148ca89557b8d221d4a8b2c69122c955e60cb8164aaef0bbc1de8370aaeb0bbc1de836ea98f147ca63557384ea54b2ab8c80910ed55be43c8884aa631df4a9850dd8572078c86e550d8b4e5432ab6c39523f955ae2cd807d087e1312ab4c4f90bb5559e2d78e14aacb1c1c1b755638c2207bc31c556181624fdaaafc58f0a5a5576027804b0a9d4b868cd812f25c1556e38682ef0e5e1c2a3cdc79b0e7955668a09204aaaf0e5486e5535856254d2aaac75b0989467e2cf919eaa33546439d555381e614f2aa8c04f0895465616c88bb232954961109524aa9f03cc8c3554d8aaa3a32aa5d3970a855526454884aaa8f16a43b155458e5e0d1c19a554388b219fcaa1873e914322844625543919a228c32852e9832e4ba2aa0c2d90e4e1e5a990c63f0c7211049905193871a464aa9fd52d04ea0f5aa9ec2ef2a771cd419c54db8a3a536c8b3553983c647fe8ff90ecaa6f4e5c9eb5535832e0f72a99c3490ea554c63958772aa5f078ca96c2d905fd52362c9837f2919107e20e841eaa570de47a455298df61d72a93c37905de0e9c1b855258e6a51fa9d1c2b104fd4e6633b93a2a30f4e648c3552383b60bfaa90c5350292161aa8fc3bd0e661dda8bfc5a922fd5476216913aa36746cc472551b83f609faa53c411294d47fe16c91feaa33231c44190e2aa2f44dc18082d9189552de1c194b6a993532439f551581fa00b2a89c5af0ae15446340868517e9543e05183ce8a33177428c873aaa1b16a4706550b8b3610fc986550990421c5c964550787063d22a07c0ad281d54161c78f76aa071df4a4e5501872a3ddaa7fc2a729fb06341e6531f91064c7aa7dc12f25a153e6014801f021153de01390f6a9eb1bcc2bb53438e1a4d0a911d2230e7d53ce07991a6a9e31bcc17f54ef8e460e543b253098b3e231c467886d11324c22a76c77f274953ae3c08772a2d345a493854e9872648148ae9270a32f44dc8cb9204a9cf1cc433854e583ae072431c54e385ae0cd2a56c67b299e52b446f54e18cf64e8aa6fd16b0ec9536630594d8a9bb1adc33d83caa30f1cfc463880910da461aa6dd2a70a7953663478666a9af076ca6ad1ff0e81534e4648740a9a31a3430594cca8371a34a0d54cf8e3e1adc3b154cd8e5a199aa65cbd9072a2ecaa64c66f118d457e28f915f258d531e9b7915fa2be14eaa62c5a711b1530e50783dca9831bdc3ae54bf85a20a12a5ec0a1037152ee968916923f552e61c98d08a96f0b3414254b58d1e18e2a03d40721d952ce439881122cd52c622094af840a18f2a56c8c9240952ae35b935ca953060c05354a783f618f2a52c81f21cd528e1c991e2a94307ec31c549fa82a150aa4ec72b0eed526e56194998d522b1aa4bc2cf0509525690a8764a30f461c29e52678b32499a002c28d000928063918a00a4bb07f492e51c9815a4722957c179255d47ae06b91ea9187014c46147f580be1fd2a14c0b128514a060559280a8331c7ca0c512f82fe44ba400c4d71001447e031911e80e300cc03853bb82f64eea9c2c59127094d3633b934ca4df02bc937535b85424d6a9b3c18926cd4b9629192e4858b02c416248b989a222e245ac295116922ce02a88b2a91f164ca4754838b1e520aa2cc4c928b1513e0c7944ea84700c4a1153f98b3e4fe24bcc59712f10cbe0c8832ea927037c9e65475872a45e2917c195245d51ce3c09474a2c70ba4a394135831e04d213dc2a704f543fe3be9162854b0a9487f5491a9122652a47c1450b1152360a2948b8b0e1c241ba548980ba017c968548789de0aa40535485836a4e72a41c14528b9520634687530cd2199c27592bf045218eaa3cc69328f151fe1778334a8fb1a4489f547b8e421d8aa3cc351227d51de1d68774a8eb0ecc128547386f60dbaa38c7070cd951be3848338a8db09a415e546b89de06543b885d0a76b070c9da54698efe1ddaa33c7250e361c8473454658d0619f43438e5a954f1cd4305866695472a9c33d8aa2a8c719d434186811b5551866d2934b1b4104d60738134a23f02dc88f545f837a0a5c108545d8a5a161aa2dc617005946ae38b91ab0ec55166202849d0905515e1e883cf06f20dd2a2ac65b2789514e073858321ed514601d84770c5610c2a27c4e70b021742a26c619091e1a7aa25c25d04fd03e601c80f8a893010c02b54478c06501633b9404a793193c9e454458b3e05aaa21c7a70fca0792a20c59b0a9d50fe2ce854ea87b147c29d543b912a178a2bac51f0ae91e863d08762a50300c494054398f361d02a1bc5e9286b15ac2e6427b86c609eaa19c171016246faa18c70f273d50be44c8834a85b)))) (q (q (ReplayFast.packedGroup 6 0x1a841528670ab3f0194031959eae1b018c03484c2ae170cdc114833cae1310f431b55c386fe0194033809b013a4a44ae157078c165c1639a82212b0d5c0e05b8082ae03183c21d8636800b02b400256ff8c2207bc10e82f103b15bf610e81d8adf7198c38556f9870a06d495c4a71872629c2b7bc195079919b639a866cad4f569cb53569988865a62b7ac52d0a6243dab79d315030e06340b356a78b3a5a9c01656f1812e52f2b77c18321ed5bb60b5816701b24862b75c04d02115ba60c38160adcf00b40a095aaacc701940165467a8ce598aa6fc39329be47ea195c32b0e155b968048ef304de417ab71c43d09895b8613483d6adbf10ec297854eadbb09a493856db80ca019c1ba56d98eb205aa7a8d04d1ea23faaa7bd4f704c95b5e83f90930ec2425aacfc0930136567a98bd32309664c5a415c06910555b562e8944f2da706541b856d1872a0e4c58156cf8b1213842e956cd871e2f12b65c7012b0d59a60a19668ad93174c2c456c7853a0a8c35056c5853a099228ac0950a295b0e1c683caad834184774827320015afe0278636a4df00d493756bd85d20c32b5dc18d21ed20ae208802c8d871b0c416882a822f033408b50cf89a6433ab5cc41d09315ade19c833503220472b2ec60d2cb9202e40582feac730254b1c56b5903e22ec2b6835aad6757142c556b1827605940c280e8ad5f1c8c99456ad87260f62b55c49726452356a9688d526515aa609f8586ad4f03f40a095b0a6fb1c5c9be9184ad4b1cd4b4d870a987f0e4c61f56a386725a86071870aad3f025c04a83ccad3b03ec01642ed85d60bb40165699871210ecb4c569b85e25a6ab2ed65d0d415a6e179802ca1eb1c5c87a47a18e2e1e82b4cc10526e948561c98767242a0d729bad375061e0bac0165697820a0c42b4ac0f30e32469ab49c5230b5e4632ac5c8092b155a462d091aaad1f02044c6568d8e120cd2a4ac393292a0d72b41ccd91a225a0c23c8cf6988b0e4c1ca8c44ad1713ec23c568987260d62545c38f15152afe55f8acb0b5e2b02b43cad31987168c5644c5799860e6462b56859b6213e46f2568399b233ac27d8d14ad03205c46f567f8e5e59eab3ec0db01ba1c2a8bfc0f322fd59ee1798334acf306242e956778b3e130ab3ad0f702c159ce2c98584ace347ec1c99168acdf0b6c16c8c48acdb3f9c902565d8c1a1a9427481fb2cb959ae1c994aaa4cf4bd4053807524cd59a629a8586acc71c64714565d871618e413f868f0be9529e5d88399178d522e1c5860d04ba1a84b2e94a7028a164ca458373055e1dc40ca9290a94f598ca535667980613e45fa566589fe56446b55379872a4de2b31c25d2cbf0e2c04081fb05055976306825d0d421a94034838b2cba597c0a2859329164a341b9565fa94e097430686a50d4213a4b2e965f00d252c424795a6a94f097430686a50d4213a4a538498a51f0ea494756618b324e7ab2fc069071644d41b7813d0752029ab2ec38b00ea0b44140563f804258fab2dc7170e3638b2b2cc7170e3a32f2b2bc1450b15595604b8095079d594e2cc837f24995946207846a97ef30ec3418bf6ac9f4944126564d8cf23992085c721021545362d7914cac971e1c987564985420f3ab23d629061559161ca83d6ac87147c28e8d3ca29b148c8a6564186fe4d0ab1fc01902125692283d2110a0d38fe33c8e3eac7b4fa43b2563b872a46cca77556f8a4655bab1cc0990ba958de1bf96358b324d0ab19c50d0a16029aa2dc6af16d1435e1c6937e8c2b1854a2d410b90ea43c429185af0ab21d9c08590d6ac6305141b8562f8b5e4b82b16c721022651d4b15c87d0ab14b8646388c5110643c49708572ac5307b40fe802cac4f0abc155866aac4b0b6439188a6a6f3169c9bc917522f1588e05a86df051e46b28cac71d232955be394956eac431c8c3948e1a8a834a9c2a0556f822655ba42fc72905b2217ab0fc42d085635cab0ec8d5060155beab78572aae30c04ab88558911b024444685b69e9f1c8429185af1e9e1d9a972c5af25ca45d4a3a561b8b5e36fab0cc07d2889585e16c80f3060138fe8b28e3eac2b04bc0b24997932e1d9a8b2c35122c9584e91085a3033e4da2b08d47522d654b2b07c7210e462ee255fc5a70b522afa3e6c7cd113958368bb8a0f0601582e00e802702115826082816aaadf55bc2ac560789ce17329c8c59d028a4e42b02c5a30bb94e5e0799396ac0705940b3804502115806079949eabff03ccaa555fd8132174a87ad0f50e7d4b3638d92cca903182ca4055fb833e296aafcc7810b9a1de2afbc0e3023d4f8e9f185daabeb1cc43ba451581461452af9d56f21c557c638e80eb234d57be2d494ceabdb574caf5c04902d1453e29185a3229d4cee1ba933b06e157a638f8d88abcf1a4c9c3553781e654daaf2c38d2955578e213913aabc323344518652aaf304bcabc55df81e62602aeec78b107610c2aedc60b0c7557662d08776abaf0b6418e55d5833e0f728d2c71d234a50f28a0d1410e7d574e0b281690172020aae8c01d0056111a97cc70f0c164be29bcc51f26f1573e15c879aab9b10e431e55cb8e461d92ae4c20b2b8f0b6438e831aa7ab193c9ea55c589ce174aae1c0652b555706ad3836ea2af16a48ab55bf88ce19aaadec7170e3a1c6465c55bb823a0ccaadcc61103de18f2adbc4fd09fe) (ReplayFast.packedGroup 6 0x166c21e941f25f960861be827905420dd40c680a6891b00b40a495aa891310dc24684c285930b2416896330912446ac0fc60d0052097417b92e324fa44d42748149093152be22194aeb03b18440f992fcb03707ec97e563d872658f4b56581987265d64b565817855e1a82c0ac4e924bd604e05f9250b023305c27f8becb01f1c343888564b01b13a42c253e7913e4f9c378862e838b06f40e282fea3bb1c748ee952cb0172b8c3548aeab0131aa457458078d523802c02c6a914dd600e1458212b00336043548d7c9ba360046e886ab1c95600635786a91ba55ffe30195409bef37e43548df6affb031414257fb8e3a4bdabfccda52fef1aa46d757f58d52396abf9c39522b55a1e05d816a957f2afcb438adaafe3184c35057efa7164d5ca3957eda05a3d8418b9088afd70d4496757e98c261b1435053a3871e439c1eb824f27454ac6388838b25615f9e1e2811cafcb1e041c183b3259d5f8e1d683f68ccf1b1433357e18d8a51caa40c77d290254c29abc4ef26ad54ce3979532afbf1244a4757dd86a60932bedc4ef09ce4aeab69c18f2da55f6639886c50cd1069e2ec81a6afaf0dfc1ba830705ee0422beac02b004600741bf95c0ae4b1c44b9253fd8b4e4ff28a1c71b0b46450ab15c7212c561d9abe9c51d0e4247f42d4962aa37303340b891b8a78f101424293c708615c0e01e9702a2b344ec28e9158afa30e641708358af9f0d0495057cd80ce0aa4b8c568d8e025a32bc1c6472f053e8e02f805d1f455f2e6b08ccb07323182be4c17301661ee2be3c4df08d94806873838f24015f163c097150eed5f0e40b8879063a5f06379855aaf7f4fa493157bda4f21b4a4b0ca37127a078c4b05443806609cca2180708fcf1f9c3d557bb870a58d2bdcc0d3026d5ede1c28166af6b4dac13257b389ce15fabd8c4090ade121abd7d36b22913cfe0b98f3eaf5b0a5c3d757ab96aa1ab46d757a98d5a1aa45a757a7812a028c289579780365e5abd2c2e106b55e8e57e913716595e860c98120a2e7013c016843b22e55e7e02f805d1d3d5e763e787daaf3718cc8b957999cfe39e48e38e7caf2f00a422441d7805600a417c91b08353075c351411582e25e540d48114af2b049474057938966144abc8c8430f595e3e05f818503715e36305868d0c715676ace818502c95e2e01f8108af1302fc0dc57878242047c04a801b00ad5e1632293cb0fe622ac3455783a58a117c007c00f2f03005445f577f8d5a1b02bbec4d9099e176abbbc05100a60c7abb1c7c50f1e149408b561d8b1a16fc2c353e581ae047a5a2c0f327c9248e4918b6716ca1a1c5a2532983b647fa951c4c90a0945ce027820892472d6c951892315e245cc5ac851d0692295c58480f302260b64394932906022da4403872b0efa204c43a831d2bb215628b9d1730aba2d7a994c2d906a2295c59a81132c3a4ca28b9d2a32ec62d8c8b98349161145ce52b92a312462bc416c872902260d4459a977716d245cc1c686c521fd45ce16c917322ed5dde1ca974ca54719cc95187530e5a2d8cbb1cb450cfa2d92951c673227e2da43c1878516ca2d7c59a8b450d0619f45b08b6328362d6c3398b65168a1a0c5b0867d16c6182c31c81db12462bc42d492a32c222d64584843b2e094a8e2d4872116ca19ccbb1886d22761aa4211929516c1248e339892316ce0c2c5b0977716c90c2e1a781ff2ef60c2c3ac92a30c715dee3838638aef344ec5ad57778d062d12491c92316c619ec5b249238ce6248c5b0868116c95dd60828a3ea6e34dc43b3488b89ce12622dbc5b7026e1f3c44557738d6e19ec7f657718b361312bb7c5170916130a470c8a311c15db6166944aa96b1834a5a576b892e1612bb4d16506a21a4c8279767a1ca0932bb2c04f10554ce625b9338aec7225446e85db0db61d8a3cec79d2309235639188d4a4b7193c322909ca2b71c8c8ad9178a383060c03280c7238148de0af925a8f2302d491b403b880a00ec3c851b7830e46dabb0c49d28a148f6061819524795d7e268840908b95d76067816f026d075e13281d70d3d49860bf9260aeb718343505759ae7620c2a2ec58f28b95d5e3c09755870a5d4e38892b0ae5b0e14b9655d9871a5762ba8c2710c4a234aba7c61325c55d36390915b23f95d2e3848370ae934fa4b565747816a0f72ba2c0cd0a4e1562845d08b0c9e4202ba1c37f06e15d06240869eae7f1ce42b3573d871a4682b9dc81f2e615ce639c8562ae6f124496057358b26452a29ec0d5019a14f2b99c6f727b95cc616d835aae5f14742ab572d8b263d22b95c12507b15ca638386ff06715c9e16d8796ae4b163c3ae5373a6e61ceab91c2e1071e0c6a96ac37d25a95c86971825d2ac91fc60de87f128bd50a60189428ae3f0494b8f50cf8b42433ab3bc0812ced595e2c99656a90b1e1ca42511f832a447aa25c37d289501c60568070a93b1df4a4e56698b2659a2b5ec37b2d79503e02a940e821b014408654818e5a5202b8fc171022d4d8e02e9362a987530c89b42d185a20b2405357138efe1634b895397a7ae0b6c9cb549d8e561dcc157949cae3b0e2cb1a48ff870e23fa368c7310da21dd2b8dc3870eb95c6606391f0ae2f06dcb8a52f7a5ee1cf2258c77f09614d5e1519356ae2b0edc1da80a6ae2716fc2ff49238c16248ab88c5a722f152fe03a94beae1f)) (q (ReplayFast.packedGroup 6 0x412e15191f08017002c74380a3012a212c23348ab81661a22425c01f00ad11a602f846180c21fcc73e400b823639ec02984691d16002c73981851cee02cc265818b1cea01740b681911d060a5c3d991e708c20c4cbc3484988e24a1a005c4691d16132c08d8e7b00a605b40088e770166002c2aa8e8d032a063c7418e75052e0c5c02e87b323ce118608d8e7b012a4944424400b88d23a2c0088e770166132c08d8e7b00a605b40058e83031a39d402e884b11564d8c3d9884708c211d43f18e8e9157046c73d828b30c5212e08d84251cf51f8e1259794801711a474580111cee132c059811b1cf60a5c00584258c8e1092234d8630146025428b97a70b2e046c73d828b30b23a3c921805724a260ac31f801f005e39e40de846904261fac3f181e504d239f4261869b1d2256fc36e8e5888d3190432384691d0d2126a2f8e788fe71a6c744468b81621a260088e7682470644091445f8992101424242159d0a100c97340118022046e1198e8080231a24008904b1d0d00463458e8d249e3a143448e7b30b23a3c4e680bf0c8e11cc20184d508be212c42391b510ca474c73e82a9002239cc0c292452e3213a47458e8930c239fc05a86e72545004673d98591d1e191c9278e8508e6100c3458e8d09aa117c42591b523a639f4424912d0d12004418b8e811d0608fc12281871cf2046c73f4011842a00449304689a49e3a44c148e8530b23a3c73d8645302639e4c159785279611dc3f98e8b115617e4b9f8688b053616474786dd30c55e1673c982b2f09412e88b801f2b09046e1548067017e5f34745811b014d002e0be8051062e002c3d991e523ce004410c400b8016003482556a184321f1c9dc554d81c25a822fec4cd0bf955260ca87710d3660a42ea53a98dbe0b0294bd2971d014cf69428e78a6631904369530b8182029a91ec173051a1eba918c28b052239fc9188e7ca21f46c499e468ba49e3a142f681892f12443c74380bf22263a2c9288e790d161092887d1a322ca159a454c475084b6164747411b837a0a2c2658055016a026427784e91d1a3a24030811b1cee05d42ec87af10c2109423894491d091096265850328924d1a08dc06109960154c2e84251096211c8da87b3042205fc0bd83131ce6046c73a44258812109422f86471d1d200626a923d1d19109620484d12ebe117c2128e910c9e08dc73d4425900222a47398185084922a62aa8e8d249e17b488c8561108b16749984425817e0474a4981212752006c73a831305460abc15482ad221e39fc7418e7d1cf63a2c05a81c30849200605184ef1d1a1554739811d0036445a345c40330ba132c4e6880130c218ac73f80b50dce55243238e7b055a1a2c22e884509d23a24951930b2ec1211605f9245014e39cc0c4954c8d1718ac2018845107a5d84744884b11526174400986109d239fc373868b0c863a443238e7b055a211c4e684cb00aa02d4c2d80bf014e05b40c387b3051a3a0aaa4d54908bd20069278e8508063a4440086db1cfe08ec97358639cfe61861228e80b0bf02d43738508b0bb11c49278e84b0b70184744805f1cfa200434d8e90a5cf190c742982b08e64b9caa4d5490d151ff614a82530ffa1b02a09c05f28255dfe13488aca47b13442658e891d1601a491e489b8dba1914145977f001a226abbfc28b00a61edc44786c0a50b08fc74048afa24a3a2244dc6c110ab4a1410948018dbe0a3c05a88010582190c2658855115e5dfa42ac6df051e02d440082c10c8611d444d86b10d15200614787ff10aa2002c2cc24b1d01615e99597308cb30d8c1c591488caf196432b57cb871601d40b556d18bb23f12a5cd4b914be1acc558545b8d62516aa5cc6b10d5e295a626d4b91ab52c765458b1d0d622cc25a1d7cb1a220e3c65c4b31996635741c78d0a963b1ac4582cb0518be0e646644b05872a0e4c6254a97af960e541c98c4c95172a2c5828b1d07322d0a545d6d116360e3c5984a8194e22a2c54b4a7194e22a02c2ad0ed1965331e62e8399198d29ce1be8a72b0a71abc5b356a98b265aa2c28c59f0979613e05887eeb09b100c97352a3893a4a8ac25c5d70abd4846908850494e744d40c6836e94e329c453956c983b6512a624c393072a31222e8c5d12d92029ac24c0c3255530fe1ca8c3e9a773244678838f1a75351667b8c9b071e3512af4c7212bd1611e1b2969e92af255ca1e5845803a00ac2255843820a0e242ce95a4b08307fca5a583f89fa178a1bbc06900ce01941b983770eb61c242c5515da1da4574873538180c6019c9c0583d8b3610f4b86583b8b324932c1cc3e706055efebdf9474ad93027c04d806900ca5b22c1bc7570eb2567ac1ac06300ce1d6414156db86f25b6a9e1c06900ce4f0a523ca470d5223bc51b583380ce01941779134a0af415c77649cd91de2732c18c3ad059a20a2c17c09d013620a41e354718e0651c2c16c0930032015ac15ce790c563a12c14c5d30b1a162ac13d1f9013a027c369806900ce1a8a3ebc7d710b6121ac12c06900ce1a929c1c54d08954b3e0318067242620a41c19382a427019c0328a2a947b0e0c967430380ce01941a2830314570de41b94a2980ce01941bd8a28916722cc90993ba8ccf1cc43098666939b47e44e68a2b139219d44e94a2b8cf219f451849cd945627343418a3cb04700ac01482f8a83f) (q (ReplayFast.packedGroup 6 0x39e21d1c08f0236201473d4255842e046c73d92831d0e023c327880500434a0c743811b1cf6193c35a800f1d1a045473a80210016017c030834d1cfa3a242738581014e58e434e94e6842f046c73d800f1d1a045473a92831d0e002c052821700be018473e8e890552160474885d50d3a193ca73834c842f046c73d80df1ce6014404787b323ce085c74882a9246639f210bd2831d0e023c32782168473045473a92831d0e15ac2c088b91d1104e6010800b015222ac05384e11d15003e91f81391cfe4a0c74382391d22193c1d180df1ce6002c12a800f225e0c4c18b92971d050e8e9418e8701be39cc065829d054239f474183170f8e498212ac115028239d2007d2831d0e08e4748864f01be39cc0bf8555011e003a11cc1391cfe037c739817f25063a1c2aa81151cea023c065800b054648c423491e504720c4c18b8e771d060fa40a083c6847304e473f82a32462037c739817f25063a1c2aa808f019646fc12297948273037c739817f25063a1c2aa808f01961a2c0088e77283a3a3c09c8e9108d21f8c8df41398d16037c739817f25063a1c2aa808f0c9e003e962800f08c504569418e8701be39cc028808f00ba05dc08d8e7b07be39fc08a868b0c8204e4746855509aa1ee442691b682730e8c74183df1cfe20f49418e87100208e474883a31d061dc401083df1cfe20f4005868b04aa029c06f8e7302ee0174028808f01961ec43e783fd06260f441aa81390ad658e21fec05d023639ec06f8e7302ee0f7c73f868b022a1904047880487470f7c73f811b1cf6037c739831707450f7e11c8e910042002c15192312616095611c8e9101be39cc0bb805d25063a1c028808f098e13a427784e30f723a247468e8b109a095208ac2391d22037c739817700ba4a0c7438051011e39fc34587b70f72213408a84e909de138c7448e8d1d16095620485551152117208ace7f0d16037c7398177011e017402887b70f7222443d891d7023639ec1fe8e81062e3a0c189883d04723a4409780290036008400581151d1a197c73e8487023639ec0e192831d0e037c739855504723a440bb808f0052002c736875f0ed616ec2dc856b0ade3a2424c825506aa0f1c1f383df1cee1d742ec84b51d15197e9418e8701be39cc005812f04723a4473f883d07fa0c4c08d8e7b062e3a0c74081151d1a15543458177011e017402887b70f7222443d887cf0196197c3af85bb0ade1fca32fc00b07a21a6c1aa865e822b0084014801b0ee248bc1e883df2b4e04541ba47b781be39cc08d8e7b07fa0c5c74183131cfe20f411c8e91025e4a0c74380290036008400584d509a23a3474487710d36121e1e895a728ad0ff673f883d25063a1c1d18e83100239fc1d18e830d1608e474880df1ce605dc02e92831d0e023c06591e50aaa49cc74643a3907a1a2c11c8e91023639ec06f8e7302ee01749418e8700a2023c010800b0fae1ec43db88b7237a215c1fe85551cfa3a3495180a70d363a2420484870ad658e42e6875f0bda0e8c1ea8e768faf4a0c743802100161f5a41ec68b04723a4408d8e7b01be39cc0bb92831d0e023c065800b055e0aa47418e7d06ae4d8c8de813909aa132c2b58e8d1d161b342f491ee8473046c73d80df1ce605dc9418e87011e193c26b8239107a39fc34595bf062e4b9c741483d847202949418e87023639ec06f8e7302ee032c005829d054239f474181c306ae0c5c41e88b52b7e3a343f588ab0f9e3a2ca1b813884734a0c743811b1cf6193c06f8e73019600840059599047202a4455868b225e029c7458e7f062e138426e8e831d023a3474483e524aa22ca11cd2831d0e135c08d8e7b01be39cc0bb805d04724d1c73f423981be39cc08d8e7b1d024a0c74384d702ee023c02e80510f6e46d43278239279639e2adfd2831d0e135c06f8e7302ee023c02e811b1cf6193c4025599a5063a1c26b811b1cf6193c06f8e7302ee01740478313100a44be9418e8701be39cc0658021001602a445580a71d16138426e8e8d225e3a22aa4c0c3014d4eee3b89638a37b037c739805d02ee032c047805123791f5e26384cb0fae029a973c2a1054e39fc73e868b282548fe08d8e7a853f037c7398021001648fc0648e83053e0c5c73d5283a5ce4a0a3e3c7c727694d8e3e891e703864d8618b8210a68f1a2c32793f72679037e06f801102c14b9e00d809900ad4a8e26384ed09de13a47438e8d2f623a22943c76d0e1548c6010800b015222ac05384e31d1546debc08462811f046c04747d781863a2a32fd3bb1d110cc632f96fa822b1dc4aa485350ba9023e73d828b1cfe002c0108287261639ec9188e8b052239f41458e7f052e3a0c14c8e91010e0a1c065800b1cda13bc7469287011e0f448db83cd06260bcc73b83d307ca1a642ec96a306620454739408f85323a442748e8909da3a1c20484ef1d1a0a4473e82971d06023c065835506d639d42b787d727754a1e14c86cb1d2148c614c8e910016138c918512d8ede5662742c7730dfe1a7a2fec1750bf920f614c85550c9e5a82195c2f301c60caa230c28b002239dc05884ed02e2014c230864108de290c8d18401081e3a247468e8526c24d1c125883b28a23a3a230c28b016205c40de82130fd646d441e912d1d1a13349db941308c144b627691a3224a49d4233865b1d123a1420097611d1d) (ReplayFast.packedGroup 6 0x160440051838096460ab0ac37f07165b12ae2c049082212e422455bf86d6025404b96bb29ee0364be543eb831a4d021f0c3e107d61d7296ec0ad25ba01b2accc473309951be380946eab271bfc3838e7eaa8b040c07e8614aa375ab49049184a9cf176c2b884f109026142a36c51d261151ae2d493eea8cb0e3c9f95463887a5c0431b87050c2250fca859514a8c3205c18d545f8dae5562a2bc6030c125772a1bc34523e150761c282d303620ffa8f8c78123e150662d393eea8271cb4a01822927b53f967f287511fa1500611181d8a7e70b8448353e98e420e4c90b93d5a7d21d9a9e5c59724994ed628f89810ae64e0e0759614a6d31cb4305868d2f1a564cac353638e1e43f29acc59725f54d5627183dea69b0b441fd4a8383de2a0a9a3c383059a546a9a2c4e30a2d4cf63f591e70f4a200c03886ab23994cc624887570d4a1a8c38287690b094c1698280a70b925f12982c5c70d9653aa979c6c525754b9e39983352fce0ce2962c37f0b260514ae948e18c06533c4709418a5471a9434f92a185521b4a7ffc54d1ffd1fde02f87f6a53b01349c140c5818a06e294bd82308354a1610582b104994a0e089831ea4c3098c0ec5255809a153489c8108a09f1a4c8275249855608921a1c343254148fe34992d6a4631d2c3ae51f187ee1dda8b8d171063547be1d683f72b2d47963c083792fc546f617088ba922300d4217979100dd1ba630086e912221a828dac4690e0a5cda8d7c1e322d73f9c8c24425884a19a2331c39323f90cc62ce816b02c20dfcb7a41d38442198c19881d305f116e62dc875522d646bc8de82af032a1dc48da83850ee206541579639028a0f441a291d29b671a0c3408db2a3bf587c6c084291b7116e63b891af237a0e1427785b90f0e1d728e9c2d307fd46f615781950ee246bc8da84ef079a05142ea51b782e206928dac1672f6e4fca8d7c5930b3251aa8b5c771032a0abc277928d2682019494897b7133e164c8f7512f89ea16acaac50538e62170c36787728cef19dc38c91de87ef1e041fc83f726ae1dd2825c3892c693ffe02694f9089501ae035826b1ea13fd620d84669f63009c01595d12642112a773c30924313af639687830d221d4c2ae8233069e53e430995869d231a44a994e8f8f0e4e9a746c7310eed3a2e92487769a470e3c1cc8d229d13137424c4e8789a64d12741c167008a0592740c04b008e05a273fc41b08d539f66228c589cf7169c9b485729cf35994ac88dca9cef60446084e738d4a0a0c27487d4842b0854a328e730d0a19fc72c4e73a8ca39cc72f45c18b825aa273ac6f7273d39ce30e94652c9939b601582650552513255ac36b02692a0e983863a950309741be8282915f04044574a71868a0cda510c52f2e0922fea96916b29dd22e621f9440916f0e2c0b248b58d5239121abd08920be0d5c7d848b3870e07dcbe748af84062172455c06909ce4d5214ec29d1dce3af41348eda9153372c3578e3891371aac3548dc891230de41fc484d95d21aac55a483d959a20163548ad09003063cb0347f3831e43da3f4c787070a4c12118c785209e551411883f68fc71c4cb8d47d78d6a5d6a3e3c5232c5d1ede1c492f28ed7125c34f45bb86fe16ea345c39905c2044c9be46898d5232922ddd2cb0b76595a32fce4f0d52395a2ddd6d32b8916e60ca85d2896b09743524487805a186c131846989221a92231c437287d11862ce807d087e130a22ec37f2ea5109638386ff06690ff60fd94b487bf0abc9ac400f8162003a1d1ca7115020e541cc8a82858b033418b87f0853f0e141fd429d853a414c1378ffe853b09cc1358ff484ab1d5cb6c4239831a5ba210bc0b325390856a30934d28c636ba109c049105504e636984e90d49046e24592ba822b1374bc940dfa3da4bb2008c49b0909003e14787b28017618c94298591d1e045474889cd001e3a2c061800b01be137c0538e79247e616474786dd050e1a2c0088e770c8a06f410987e923ce09a44018e7d058a0a9c7414115b0b23a3c4e6800f1d16030c00580df09be029c34582b1002239dc15482af1d060f54942979881bf003c74580c330b23a3c4e680111cee002c74380df022a3a4427180a7055a0aa41578e7b1cfa3a0c8e991e7100651b499e41159d0e003c74598591d1e1b7494292430429037e06198591d1e273400586470c8639ec74882ad23e1003e91f800f0016037c08e8e7281bf0a2c34598591d1e004473b817101be3a1c26584752f05037e0088e7702e26164747868b01be3a0444d823f1d22118473c40df899222ba047c40f28a90086064904a801f39b49418e87022a39d407280e7001e135c26a84d109963a447468e891d161a5c385876d0bd2513a007c11b1cf6003c74692831d0e002c01088ab0d1604e47458e7f014a17a414f82a3053a17347488e7d0c9e4ed4a0082388043037c739802102e21a22010c11b1cf64a0c74383df1d06008415082a7055e39fc73e8e9100be070c9ea4021811e11a40108e90811f046c73d821706260f7c74192831d0e109408d8e7b022a39d406f8e7300a2023c0139413117e39f40de836b144228ec73c827704ce0f4c8d78e7e842f0f7c741800f1d1a085c12a8e9108d213bc3b8933107450f7e9418e8701be39cc08d8e7b00a2023c18b82551d2211a43d991e70746191c747945f0486))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c3ac808102d10b966d28cd11b22271c4e2849b0d6a1ab4171c7190a3e4dcc39d88c7119a207c43688a3287a00e417186f10c12181c21894571082033c3fd835b06be0e4412942e39176194417282e308065772c70cda31b4a0b841c786ad169e43b446388d1103e20dc1ac98df87ae093c1589288a80b1c6430182e128090cfe399833eb1bb3ff48ed83feb1b7222c34f58d9b1aa3342c6bc6a91ae563563548cd4b1a71b2ca9858d18c261b1435358cf8d52364ac66d8cb1ae61aa46b758cb8d5663263578da2b1230df4c48522f8e0e0bbc91786a0aacb0974ab284b4a767110c9d9854eb18f5b1c05d82d4b187630c1b59736b18b13bc2e958c3892211a4351861324e562fe2c998beb1830414c4f58bf86f60514c5f92cb02026252bb5d8812ed600b2c5fc85d05d20dec0a297df1d024c9cae958bd8b1a16fc38286ff0b0a1a5c99a448788925cdc0a48486b177058c38558b983fe4b5ac5bc6c52e9d4cd62df9334b16b01d480d47d7849e1f5ac59d5970dee0de4c1d53a58d8a4e928bdd17b0bc562c6a4692cb04b26202c57d6ef02d55a76080969cb15b035c08e554daa9a0472c55c1052d7962a62ce930e885f100c217564b8b2e592a8eac787070a4752c53c0f323ed1ede08287b70e1250fa258c711096155c608982d92ae16296082943ea8170dfca0558a38ad61262862c1f70f6d42e616c9536a06f431481b864721715b861c796e121cd50be3be92b0889b0e2c22643dba85e0f6aafac77f2be962863548430b13f17b4935589db076158ac4dc2e92c6162660828389287e1c2418655e18c065782c4bd3fb0e0a4c92c4ac7093102624e1318374abd70134af5589184ba4c9c1b986fd0e0e0bbc0ca875d11ae4b8a1b6c70b06da5ed28f7c379075a56a48f74dd9973a1acc6ec46ef90f21bbac47d71523e1623634f86a505525ed2a40c6c52901622ebd092592a05508621e859b284162268929322838f18440e38638a4bb00a451f925d2f9d56ce2cf84c4a9530e2c13f4c1b80ca52a2608d5b31822306aa75d4eb1de202d476f54eb815a02bc8344eb384d23aca1e8c3c729d60f42866cf0b219a12948634ea780b6018475353558e364d52c43d0eb0a9d62161cc8ccc9a67148c699587db0fa1732c41c70b310314d4299802cb0ff32ec6b1838f1a2561f62ea877f0ee90b0e1ea82c28a13133c36f8508b0f71834bcad79525455b263499532a90f12d427492e29f0b0ac4b644f81814612627a0cf411a3d3d166838d5927ea39827a0cdaf1b622fd4a748cd49e7f49342b34f3b9e7605bc0bb8f409e773e0479d4f398c36096c350417982f205dc0b8817d1f0905e679c816f02f23d1279ccf3f1e71406e1be825d05013ff61c3901a9fe7019ca4348db80ba236a75dc0950146145a615cff31d7609ac7fe4c11985616bc6085567aace393a949c711252561e61d6837906dd43ce87690f329dd61de5cf86a9175161d630c84970d4d471e05691c6b0e70f24ad3933ab0e31c1434f53578eea4d5c3bb586f82c205ac2c996baa7bf017c02d8ed487ef1e049ef433fa7160ecc19f83f6b0db0974bad4a3f868228fab14c7090a5e14c4b1487b6a36746cca55586b8e061c1c3345853b0a6376c3598b9eb0a71ac4c29586983b647eab7ec25b0c365bf2c33cff50ce161960fd9408b0c704bcbac58618c3607628b8d17107b1606e306981aa54f4a9c4c05161a2c24c6ac2ec6a91a691a263448ca8903b0e3c40e9784b0b70e3cb06585981e64672c26c6a9115160c668d91cd8d52347a8e1c07123864732bcdd79b1a0d336661f8cd8b0572ef43548bc097d32fc43578be89fcf3f9c3a058298d5234dac08cc890d523232bf5c39324115f9e44a8831033e45dcaec85dcaeb35d641ec51bb8522070c1294f77871e0b848768f7726fe231c468812502ea0334b8f881f106e1f1487397a507ae1f7402f8289237602c4a1985a503495f962748498afc7061c74557d9855e0f32904c3d924124812bd8c6ab0d523772bcfcce70d5e341abcdc6a90d56338abcccd290d563562bcac6c925755e4e0f581f9005946768ce8980af230e541c98baead9b5b345eb4ced99de19ec6765785871e5e925fbd51117ed5e0e3548c02aa135424b7457818c1a1a4ca504fc99e523f240928f56aec32ac43548ab2ae371a743854293852e0a4c80e56fb851606f499e9360855b439411282ad2eb5528e19183c89663076ca514b05960a2cc298cc12f26315ba61c997308247038409156e78a4616bc2ab56d9873245e29aac71d0e2e326a6e3c4ff09f6371a063c0c726a9238633a88e0adab067ca8d5361852e4d82aa3c7212a8d4b3ec1892ce8913163c244558d870a5632b0fc3832fd51e462678790a97f0e14a5f53f18e0a587a002c1790009134626893f088bf127422f55938df2564ab65c0c9268939d62cb8e749093132c42456c581924a62b54c3452fc95a8e30997d8839b0734bcd533989ba4ce2ae1c0252b85519e39c9466a757165c9d550538efe414a981c58f26055a8602d979e8297062c0a5430b8d260c2ab32c4e72da959361bf96e6ac5f0bccb514e3f8d0638fab11c4cf2c45550e38d9542a88f1c64a23561f8a665b2a8a6c7212299472614491c8a3d7006c8f555c38032570aa33c71728cd4eae3c393aa8833103c20c854ea537449494d84c09003) (ReplayFast.packedGroup 6 0x346c9a68bf11b461ab45a798bf319a1b8c040955703b62a02c5fc3950e3a0f2c36c879aa69b60c4ba98d1b072a5c3c171934d318236448d085af1b0d4d36b8782e905c6570c1bf8d7d269a3644c4dc14531354d366d186ad269a2d3ac4fd89f2905626ec4d933b032a62fac60c52d29060ba4c6085ba8a83147c2a09136ac53610cb1458d5871662be040859f02cd5c3eb8797f8b0b71c8c2d7852330b55e961cc90f123c25e948bc574d82265d32bd2c5a1315e5e92c65c8372a6962ce08985af22b562be097945cb0cf16549cf585ba6e21884b08570fae1e6364171985b1b622a943458d8ab0b71aa4c2d570fb1b25c3cc2dcc6d05c6369c550868b1b0d6166166983f8f0e06d414f583185c660c46d347e38b2e1f8ac18c6a91b614f1e2cf93c69b670b8c6d38db31b6160be39e92050e3a31ca907c6c70d92029a691c4450896104488d4c3f987e314c61f8d23197d3366363920f09ca4aea61fccd9071e30fc639510ba2164aeabcbd797310d60060cf9504a4471b8c91140e981d222e401657f7858e0b3c05357a98efe17fcbd38e8aaea731b4b87c6a918e106160c28120a6af04f4168508f8f020fa49ab434b869627764ee84a1093a3baa4eed08f09563bba1a5cef12142129484842e386960e14171859d0e222772b4ac3b3305e5c52a16d6bb21ee1714a345391b15e05a2984c3851a41431687b97b6881b0ed4933434b881a0b8c1a589678efa11721a5c9670696259cbd44d6f89224e424b3d831081a0dfc17189671b4636bc55290c517ea50b46ce819f26125a546b78c70ad2b47fc38e81db2bba488aa16c37f09612716075953492cf2714a16840d0d520dfc6d28aa11b32067c4b38c6d1adf0974aba496785b243b48ff871d12ce233c46881db01d6226441b9535307e35ba4e2c40d06fe2712a16c40d0d520b8c5f890c585d24312206d695081a1df4a1682e2ad2b10343be8da305c64ac4bd455718e5255c29e9c38f033e4f4c9f955f185b6616aa9ac9ef2a6a1132aeec2b1089915d61c58574ab5f095474582390eed5676126804325154d2ea49959c99af4d2c66b440d881a159aa1bd8231fe928863828a20a85b4ac41c0518f8e0a1c24c3349c7a49e209c95c440d881a27141c58380938b1dfcba982e28f274eb497a80a7017a4ae22abc18d2b5d10366688da51b46346c550918f17e20b6c1718d870e36271c4e2877f0b3a43bc46388c511a2259c404881f10ea20dc07580ed01e247eca1b838d071e31b439987770b4216fc6c885231176155c2ac81c1081a480c3c99427285950deb9883d9286e0f5a8c7c2e30efe1674388918eaafb484c91cc2d32471538e2df98b2a80b50549eb42e38aca1df438682e3277a4c2438682e30efa4ef4a0254d3885a2a62a52d493066d515e3558d74a75f058c971534d83ee22cc42e95f118d94b26b0292c9112d4c2635798d6a5931c6c96453018b7e4c928e0c6a91b1546d63568b54a21744943384627a6024cd2171d8cd05c61df4386910906960b8c3be870d319a4424bd446238922162230fc77d27c11726354940485c7442c17197f68a3302044f793f92cee47040b442e3a216636417194571b0246d43c093090b4216fc2e385c91b3a362c28e871b0c4631c439983b30a32085430f83450442538a28cc9d30a321ac40cb8b5307064d32311c71b0a3a0b84311861f8c3e189c50b46238e36147439d88c710da46f4311913aa61346d4a2b94a522160b8c2c886b116a644cc37d9324a36b515c6c094a52216636417191b50b7e362c28e871b275e31c4a698d9d0e761ac45a9838b01024c22a69c6730c1208528dad45705c66364a5291b50abd4ebe68f90ed071e231c468881f0d6220dc87398df16a546d63bf8d1f13a646d46388733266a51a41c682af078a58ccb898197275e4e9410a51b5a1da231c40f978521ce04bc12791b49a431ccc69054a5a8ae51cec658d72a8af1aa4885c2e3280a157c8858da2a86f04bc15c8197116e2d3a885c77f0b7e5ea48859324a80b632c6b753c787160204b3b8169090255f29d8c6132e1d3d261c2859f1e914dce12786a085c70b8cc668841067d0d2e1a58da290831df43869108867f0cfc1c0c6a906971ac45a9433faf52368a171d80105c6633419f97f926960d2c340884117ee4dcc6c9434b9b22368c1a58bf107025ea2690c3b3286d0e06b548d2118d90d2e3c097a906960e0416698dca69733443408cd4867f4d2cbfb82e32696635419f86a91b262fd49b9d85915490cfec6a83810d52364c4e9833f18e21c7428f873b118e21b48de862328794d2e17198cd1b2236944208bf1269631b4a3986c51b425a54550534b97e2348638e94f3154121063c093e085c70b8cc00457581020a0a171d8cd05c6633cc6682e331aa1aa46d78d1f0aea19cc10a86272d4608848d28c708aeb1aa46d786b116a6147c4208c7111662fd416d874129aa231c31685749083501438e8da90e7a1b14bf888c70ff7093ca5242e59a3e1a0469042e39b2233446d28d1b31c231b41718da105ca1ae6339860984425a8a172d2f30902147c17285a10ae2534c44242e58d8a1ccca76877b1b320e349d88aa085c7364466898e118da1ccc6d18da50a3e271c4e2849b26961c6417293730e7603ac46397a90d5a21b444182e3287a1ae401c93c70ae215dc2d0812f0ee6)) (q (ReplayFast.packedGroup 6 0x57f6bad927d0d961262025c047009605aa507c43b141d56b65ea8c3d2ea62f926efcd710cf656b26b8cbf50cfe30d23cecddf0d0e19ec3ce800f0ce635c400794218ce64a526b8c43d08765c1c3558d709bbf003c339860d29424a543ce843d1bbe19fc5a986b31ae5377e00786730c1a52844e692950f3a5c04ab18a0f087a377a30ac59d0ce6508431f80fd0c29559e297853127a9546e3568afaaa131acc601479d8f3a542400786730c1a5284a8d4b638d5a1aac5b1551b8d0e19ec3568b5094cf1ab4533479daa121e74700867f1b011e76a8d867f0f3a36c2aa6cd2b0d662cfa3cec00f0ce64a54211879d1b15546ea84800f0ce64a542118e670f3a3892a84c00f0ce64a5439a822129e7336495f93daa29716643c3914aa7eb07fcbe753f1951233bca798cfa88274f54bb2910f08260bbcc4653d5840207bc01646118c1e184407f4a0f8c16110c50746158ce65c0438789cd0c6e1c1437f8614a64303f4a1f5319ad3a28fa974c5450e15488e0c697d89bd310e431b4c158c7e10e49904ac59bd23054aa78ac4a3ef1ccc1e285c50eed45ae8c288d1106e231c40f839322d65b7490b4ddd97421acc6ee51eb81d64ba4a0551af8b1a1d728a0c01b010536ceab38e2e99af3a0c04197b697ef0254afe4a218e2214b43854a0f8e2243acb5249df93be23724e8c3c3014d0c961dc83bb014d041e1738325023a035c18640ff820e03fa4e7c5d3031e162a335c7170b4e450230ad1830a9d0b0640182c0801f003c30a4525866a0ce40c886132a9910962d793f4801f109439c800f24462fda007c00f2e7e47ac1a284250d021a1439c91d51b66335c16691af16a5003e212800f0d021a146c5433d8e2a596a007c4250e72488c5fb82210e6a109434086850e7219cc1718db313a2273c68f8aa5230a23142928d811442003c66b82ef067a0ee4085866b2cae364a007c00f2a35149628e80f30e3643bc463886d141d003e0cc90ef11a220dc46290f1118e202438d91f723f64fd41c99217263203c407681df0b661d9400785250f1d4ba6974926a941f283ca645319a3f61884b934f458d622e8a507c62b0a7d1ae61c693d507b103fe07f802c8cd7449433584e92f7919b68fd8a0f242d109639c82150d721092232c12f2e751096b238e611c3e1c6c21289cd0ce608849118c2f1e8a0e141a291eb0f0e06d41fc83ff1a0e0e341d783b105a60b6c053970f1c72148c2d793710c025c14232866c9e8b591c9118c2f0442398470f8735084a166433990ef118a43c47a28e3927e24c64965940b0b425cf27a2d0f11cc216bc08582ef1e894c666ac8e611a0e3d1498c9508ac8f088434384250e7227343399647070a0d143c381b507f20ffc1c683af07620b4c0538db31b0e5c3c6c885af2341591e34382210e6a1ce46d98d1b2e42591c668838d067b0bbc19e9742ae430e4cb23570f8b324fc4b6ac5bd092a1612212c4252e1d0cf6a49833ca4bb0ef4a054223844619b2911c73507120b9c4e6925d06820884b5b51d38c265a92212c4250c2b1ce410a4425844218544e6867323a60e141a28d211cc2109470f51d38c2a19cc6ac8adf23a6182473051d3833e5b548c28d07119e234444c883725d645dc71c8d7d871a502a30acd7d071219ec34389cd24ba22cc8e9834105ce1cd41108615066a0ce4bb683b1023935f639c82152fd20d1491186870e7219cc1108cd71b662fc455082db0e2e56548b59721314e03ac0ed8d911afa56749f8943e884b1cd42d487a123421ad41c68424b05f03f4c4357e9a4461a1cbb6c73919ae36cc68d96d515415d4e1c990f4a447488c1d3940b06fe19ec4e68d2123d6397471b97218e2e169c3d086db2281488e3438d1b0d0e1ce46d98aa10e2e067c9115647a30a234441b90f52a4b1b741eb51eb874e0d14a924615a25607f4459837b0e260bbc4e686730e6a088419c91eb2c8e185420d866cab1f166c25e46e1ac5e5ada36ac6e10daa563ab87cd990d0e392ab61c6ad174158c63568b70abcb1ab457c53779c961ab45c951d38d5a2e6a8e6d6a322c70a94bf446e386fa5c82172d70f05ca0de437189cd042a633419f82cd239936860db91d28dc70cfc3718c7105c660c4c1788c710120b94b8798cd22c636845fa516384ba4bbc1bc82e922c629cc1c683a926920f2c24593768dc71aa4371534d81d650fa371c6e305ca5c3c19f821513920de416698cd239b0974a25974f0c261a9497781f90d8e123c94795c08dc75c3c17286e3067e2fc4171982f118e20246368da185b20bfc0ed976c8dc70b8cc18982f2e1e0cfc46290f11b46097437191632bca3682371c25d2e9e1ad4b6191628a33167c28c42e5aea60b8cb8798310dc64d348e6868117ee0b94c2d96311b25616e1ca82d90d02616c6c551cd8dc660c4ba982e32e1e6304c5f91ccac6358c48c258c1828a0dfc90296311a3e1ab459998c1071a633e12e8372b183481446290f1079652ac35a974f1a3958c646290f1028a164cae1837f28ea168496587092c624cec0c3989b9d0662528dcc12523714d36b8782e32b860dfc174989b269962fec679205118a43c4a3a85af23814d36b8782e90dc660c41bf934d0d02364c8c287c71b154d36b8786e330625d4c8e69205118a43c417195c329de1ad419f88af85d222bc9938141275d1b8ec1897532e1e) (q (ReplayFast.packedGroup 6 0x1864c8c869ea8c35184c8890ab08ee42caa30d0b7322642fa9a4c6912999340e77e90bf095642c2185c7e70616340c9a4859f2b3e5a94207970ca6934d24b529381a7020fca9a4c30b081e51826a2c1ff2811340e03484172d490c2e681830b0b3e1f9c389875d2e1a4d246a28415805600a420a90df03ee5f64b65844cae1b167cb869677321f5a94736c6191aab39b4c844d03861601a424796a49957340c6aa838f19553516c1b96a48617159c185991b321e23fc0fb8d452d2e1112c87d90f0acd647604b80990da53516384870708426094b524c45988a3512c8dc0692d4a64662089461b132158273ec7230eca518446f4c459cfa0e646228cc4b22f0984c8457b1892e10826edcddb0d56397a69dd7b11cc1315e69d8c5707260e54621512980ce0274894494583fe614a1f9c94507e5437e35298f30d3d367e86f8d9eaa431634a905135a26a48d691a8a62b0ef61dc35586a91bb56456382982521d54ace3c492b2b22711c4858591188ea11cc8565761aec21aac3578adea687165c9a1590f86162d82c86c6af0d5231fac3acb6105db0ba41768e6d30e94f1623793c5148602940d44d299ab213ec694590b8d961de2c7ac6cb31e961d6383990905d9487e90f8e3c8d4f13943534faf82fe3eba939d87524e65daa894c61931de44a43695909891e1a92c83d70d02c55aceb598586b0ef378c3578e5e9bb307fc5b0cdd90d5a1aac3548b609bb3376435786b116c95fe6c3b86ad0d62397a9cac265027144d635686b115bd3dc617297f884073dc42388f7483e34e540f8820322696416214842b16b148a650f816285d748a42b482eb061d62a62bf92a2b0df00a4225504b84aa61bc1fd47e78fce412c3f38785315215823f3c7132296159a0f4c03304e6481c3f381e8b20701dc28b4d9f9b5e35d427e8d9e953f2a9454c84fd153d03fe9a48069082203fac80c703311963f6c7e8ad909f62abac7fd12526a64c8a07fc2ed01fd63f627c84ff156563ee2cd84c2b1f34494ac286a6b1ef5024415927c827304e435058f589261a7ac79c2a904c963c6c7785f50272186489458ef8d421a8c0348162b1db013422558eb9fd23b0c137901c8cbb19747fa58e98452561ac73ce211c7616bc7314da18f0e3682c01c1bd1ce6600ac72c707084103fe07f830cb1c7468c9a99530b1c319f456e58dd89f2378a9ecd3d9229d636684f902f0c8e42a23e6c7cd02594bfe396834f2af5399e2c992fe974f399c3568ba6a64360f421e93209143228439e58d7a5ea3a0ac66c733266963061718bf8885b10b45da58bfa3f6311ac58c3992955629ea7786d92c8962962c6924cb03b507c21e981d040a621ac41c9811841616e4c0943d278f03ac9e355418a3e5502c18ca3b0ef1155eb2685570059590e29195409a63590c69851cb8b02063c8e54b3996721ab46a04d698d5635a2c10c24f2fa15fa6a0f92fd2fc7040c07e93068aaf05042ab9872afb34fe4415968eaf872f0453f954f19195d8e27f8b5eadcf540490196ae96e72dac22c8b72ad6332bc3568b12ad3358a4c5256958d622c325c0caef0d5a2fd20facb810d5a3892090c1ff03e9038608f812101c25ac2581c6ad1605184697e983d0c22507a514c459213922be51488ae9dc30eb4b4a45099dc262c205ac0b50a11587e39096e69f63008c7d841a78166069a0fad699308607d2ab2c37d2ac947de3c2961e9b4f0b8c6d34ea78efe47da6f4c60f1bd10cb602e8ea682470cb409144638a5e118a99ec0d52ec539ce145933c868f39cc3504231868e08c2162c05305891fc602987f0ab83018cc1054138e525f0a2dbc17b0b6d503e019940ea47b1a34a09406b856201aa7d8c01d1f611236058923c842f05d410b437786ee12320d3c175034d00ee030803aa8c760f4a3155a9ab5257029f8c68f27e15f3e84a909d08e24292b4cd8432d31463e380918eaf8301e4a4b42eb8e120c1c1754aa9885610a4554576d904e0a12b4bc3892d2d4d260fe804d06210bae23182eb01fe22e41764d3382265f0448343bf87820efc9a44d319a6634c2ba9d7e328d15be60da85992df20364bdb53c788464f1a3dbc37f02d5081e3ac827e83eb04143db943f040e07d2b9ec14526755cee0b493c118355c861c285990e1e4932b87c1132d5d5c2e27084e307a15b7616c8c4eada729bc60b8bd50d162f02a86c18d11ad36cea868db2968704f413080a6828f051c5a185890e125b4a5a1c1470b152a5e54b8b42a6431c14990930699d734bc1c78ceaad4b4e540fe81ed22694e561c492ad06220404176513587125a74176830c87db0e2c0a0964d02d244d40b280750bf60fb49e093948c2b10f430a42e58e720b920fac1f521d5596658386ad18e153263598a62a9431c54b2c53f18c165c226efc70f279533b6a16813f0b7e3a2a562c1d7088d2a8ea1e8c208f3b201c409913c8c670494a8046099b4e1a1c73040e3a80e32ca007c9cd0ce6003c387879d0e66038c30692952e02110cb4d870b2ac643aa06bc0d7244d104e387863325d1038e3ce8733001e1c3c4e686730c1a182496b92952942558c0ed81ff0402104c179870b3106038cb8583bd158a2a8a209c60d0e1e104a551cddf0e72532439f88c7101247ec67693f101e61a1c551565b8e721592562c71b0e322b12b23c5c3014d4a7e9e2929f0ee5) (ReplayFast.packedGroup 6 0x36e20fbcdf90d5636d20f4cd2f28b504867c0975a820f10545b386ab175103fe53186ab14ad03ee3558b5c804b009407d837b05d203fc1a0833481ff00940f480ff069e51f207fc71301f607a407f810506f6627207fc0fb10ba07a4b5e8229004903ee01280fb069e4bfc39687590efa07a4173810681f7159c07f80250e6a0b9c07d82210e26149207fc0ff004a07a43bf87e3070e6104bfc40ff804a0e1c07f812083db1dfc36297f1274a57d412b97aa82431f9c012916303d103fe1fe987681f70e1c09087e7070e0d0407f8ae901f607f207fc38701fe04860ff947081ff0e1c07f834103d21dfc3f180fb2ff103fe1c3987701f752d4012c0ff069e0094174912b2d7a0484c5580fb0619009607f834f004a0e2409088b305ce28fc1a180fb03da4e02090c02501fe187c0f44101ac66446a07fc10106f604849fa88b301fd04860808025024207dc0408a8085d701dc2614121870e5fe40f4810106f600943088ddf0ad1040608081e9068222cc09082ed004904060128389070e1c4c9e581012ff200943898389279604049c087e70b3e567c0ff82eb1a8904063f3859f0712567c0fb97c101021134080857482430e1c012812130860414b1488b90712118ca3893748c2307fc30848ffb0925f3a116c4410c7907f635496c281ff0e1cbfc4025ab4a03fc174912b2d7a62ac07d822d03fa0094186c1ed0ac107f6ad280ff31560e2438981fc845b0e1cad288ff01fd07f6c1d856081ff07f407f856083fb0e24ad294ed004a22cc9fa8b6083db1cbc3c18753045a5ada07fc3892b4a1c4cb4b8105313258a4090859d03da07dc0fe830d01fe5ec4c80494584560cca47fc2e911fe25148955825a72a0294c544c4d989a398ac00c21d043e4e5298cd31900595ec638286190892153abd4c6a50d3e1b349a855fdabfa104493e5775aeea5ea2676c5bf2cd21c243818cecab4b5ec40fb95a5069e0e1c96b98768edb1db498157758bda5dd2bd8c34f070e614cad298b8af5717141e357759d16061c3bb56c3ad86356a676c77f19da5872ad2c34f07125dd41a081e9069e5692574cd1315d2358c65d8e2b27a63952bbac1210d295b0eb618e4c9a47007c00e86cd0d960994691573baf421dda7c0c75b0eb260c42c34d2fa2920a9c1e3802b1f01105635986ad1bc50406163825b1a5e0404b4e944d091e1054b3b4d2f8b3e5ceca2243879a5e22cc0f48713070e60ecb9f4f3fa87a36e22a4c5491e7d5696389989c953f63f454f4d2f9a5e1ce4ad254c98d9a1de2559cab30d565322559cab30d5a295aa9dc76d31b5516e24c97b332154c66c4097b09bbb516c6ee4d5582c6355401652ada9fa5bdc2c3476bb1de019c0b1876b005934bebd58d2f2eea596a19ac735020f0884a9d83350322041a176c2e7255a07b451f810101f64e044bc82ed1aaa4c62bfac4ef25453d163548f44af5707a4b9f94ed8e260e24c1d51638e621b1430994ed2bea458c2e28671078e449415398d0a7030e243f3859f2b3e643a95dd2bb0d521ac459652bb96521ab46834e4b8e621b1495d9125276134be1a081e91c9634ba894c2e1071e4dfa725cb610efe4f82697c7e706821ce46979129226a331c9c086ad1a0e392cc008caea7032ca45c99801162544a63f383410e7234bc89a8cc70d5244a4358819f165a541458b4d2f8e2607a41bd856727962d82114c24104525a8a663ccc70d5a4e02663cb3f0d522cf2655c6af1a5d31266558c49198d5b0e5708cb11a124f4c71044a389464a02b4cc6af0d622cd2b1ec19f22f5076630681d931ed5046b56963d10621ad440f94112eb507a60f48025069e56960908564a8c31ab45d253818d623562959d7f51cc942c6b618e609ee34b6499d819106e1348e24c86a4963b170405343cf8c261a841528668861f0dbc1e7830786de06341ba41e9a56616641c48025069e569410a86950fce0bec4138245047e08ccc1283071ee24ae40b4885d061e06b40d983c9267e015c0219699270a2c7480690b120e240d477e8273037a64140f44307904e609434a8307020a0404c2497ab00ae348c04980992caa64749c08b1d08da51829c0c10101f6058cc12926127025a72ad2d2b3004a0d3c125823f046616641c48827322605ac18795a5035a06cc907986ab04b0e1c14254d3a9a62e7abd5c2e52f555c36330869ead4b1ab470254d38d5a397aa38c1f72ff14ace012834f0fce51c42ce8389256551c6012834f0ad12afe9818abe95372a6ca698aa0a3634ddc894c6b10d522e527fec61b05d9376639b870a94cb4b64bd0945c883310641cc839519811066620839318a90c2ec8a854e85db44a40b1402587120c2cb1a802531561592012c30b2c6a0bb4186810511fe009418584192d4a25e41f944198e6e4ab40ff88ff0e2646c420f970d16c10bb638398252d4a007c20c81f705da376220cc30b2c6a5a5c2b24025804a61d4186431195d21ab45324025804a47e4b52402586163ff42cc9875004a10642b24025b0ea0094188822b28e161d618581050aca3ff63c192fe804b1a4401296a530861592012c68f32323ff400f802530e964663489913820a1592c88c1450b2614cc24b858aaa1f0294a875381a89a2d82185c30b31561582185c7e706165a94acf859f270163969e09366a06319143219030a99b1c24c72430b8616)))) (q (q (ReplayFast.packedGroup 6 0x301e357978291670abc1fd47d780ca01a42c445c18c0655021c4c38b1ccd097ea5a812084970dfcaba41d9ae060582090c7390ace0484387873911de502430681d90e6634542b241d9a812108c47785991606048401286d12cb6110c21d94670e7a231c466881f10a21f5c0ec92f12cba22cc127802d0a9a17ec2f588b72cd204bc12592d119824b6c603424ba8ce1cf446688512d061cf44668851197e231443a88c7103e092c3558ce519be33b42d794ac849733d46868cd52d2633ea0ecd40903b206cca2441d98242596c30694090fae076401380fd304a4e540a1809726da05820ecc60d2812596c09087d70a9a0764c54809901464db4b3a41d9acb650240908b0325ae1ce430687d7300223bc21d84432d360764016825f0712166495685c1049656ea65fccbf1999301e6038c3c99832f746608bd88faf23bca04843b08865a6c306837f291631dc3eb4d238d6a5d0268ac44308765a6c9744ced97f65ba466e4cd78d5a2d5a603cc0717f230e4b458c1899971acc5a94cc197ca2f6cb458be298f71ab46c54c77843a4982639cd410d563492630c5232e4d316605291a898a71c14bf1943e9883167400d810327212f4e8a08b62978f06d42cc838519ad2ed61789400974f59ec913833296c706d42cc96f921892c0e39c85490acd28fe35986ab17551526387914a866b0ecc39991f082430cd4090870f0e725024173838b0a921b440908a3f16060d1c38b86ab18f6319c40d85a918ed2c0e63f8ca9197a31c427c95590b52326251fc335024228fc3bf92b105cd28fe3878739066a5024221843b0c1a23bc2ce8b0307164ac4459802d0bf60ff49e88a3e96070094090833528121c3c8a5859d17a61db421186d1296a1d0446290f1119a21445b18b03176a2f1c5d38c8318e65a2c64d4bc7a2d659ac58a4bb598aa3184629968b18b12d8e3568aec8edb2f0458b8c4f197a45ac6314335866a5ce2173d2c105cd0d1e3558c82866b1834a048121004a1b44387914b0eda0cd4be18b6307160d1cc1d824f0d5631545da8c4129d2320a5b1c3350eda502430694b51a465744c12433582421db4387940908461b441bf948b307652d4ade873d118e21b496083348edb1c3c2cc940911de009439c937516c60e2c978983b11660ff489c96eb0ed92d8e012812125825f0a1f6d5a70b3a00b42a683ec82431ce409085668faf1674221843b005a15340f4c1412bd904863eb81210e1e0e2cc1d86d10b321ce4a04860d29160d1c8a592f1049e07a4a5a98a90146503407585fb0b3222dc87b933f147e44e23ebc12107161c3cc1d885d2916597412781e92812399cc1a88b30da21c7439d88c71012009439c916701d652d43b6c5fb0716166445b92b9028601ec39b81d7005907a6368871d0e76234441b88c521e2231c40f802503d252d45e393a317ce5dcc5f141e997ca45745ea41218b321c3c47794090c1a452c090876d0efe60ecafe837f1a4610ec0f493230d961b3497a924322151db6387914b0da21c7439d88c521e21664012876d17a62d8c38e873b11a220dc4628813118e207c40491bb1a2a1f5ca964bd3a812110c21d88ef06fe569c5e9854d0aad2f4e3069261296a44aa3b6c70f22960484a0484230da21c7439d88c521e2231c4368b6306690486387914b0c1a502447786d10e3a1cec4628813118e20242cc85d7004a1ce49ba8bd305b2459ca96803719821dfcc1d8ced0b7e59a4bba870119961db49d985c12c3a048429c8353105605640a8869b068206ecb8995a301520324105831f23723ab47e291c91f8d332ea0484230da21c7439d88c710da34bc387914b11de50249ba8cc10b7e1dfc21186d10e3a1cec463886d103e166466597750e02587409797852a99332e677913b19e93306368871d0e76231c404870f229623bca04937517a6234441b88c521e2207c9e48b63270132fe6608cbf198a5a2c6655381aa5a204c68a97a52701345616c8ccd1a2a5b9c54453c98e1e23bca0493750c1a52d489c95d1272a0294c3d804310552d8ea5a8b628faf1f5c9c0cd652dc22eaa3ebcfed0fae5f425e9c02523752f1e5eb8bd3282e2f1a9bad14b0b320dfc0a29911314a57acad598950b8261ca79fcf3f1b954bfe12b827e95472a8c60551bba376542457e52c18d5a1aac5845287a0a61b1439892f3266a15fa8ecc6ab0d5a2d7a8ddc6ab0d5a2bc25ffc6ab17fd46bec418c0a950b1aac542512b8c1a4394156821b0271442e2ff85452a765ed27c0c37d04ba0d1a6ecc49127f611a412d802d31024b0499280e5250d30fe6228c3f1b73116454b4335866a50f46dacdcb0d662e32697c6ab1a5d35167008deb08b23602697c3350d5a5de2691d4090c1a574489c861f0d9a348c13298f696c71aac5b186ad16d22cd4a0b8b0895d306f473993c88edb1db49914a3f8a8a3762459c25b2cb921763c391ae8fc71abc3588b088e271acc63e46d18ce64b5a30fd75b26460994052857e861b0c3459086ab16591846362975a8a4b17a4b1983c328d1138691991d923750e26382863d0a8a15921c3c4e309c21de21bdc61322150d3e1a086a286873a04ae943418d9a1b2c0534335866a36e43598b74866b1ab43558b58861b1acc3568ce685db1e041da86d085cf2c5c3598c7e8453139c97941ff89221644b9b85890e0a1da49fd41fd8d5e) (q (ReplayFast.packedGroup 6 0x29cc16798b4a69762b49a555598c3205040b1979300f62a02aa6c9330be6541aaa1d62f005908c617783a706f208c2a3fc2f128fd55062ce81032bd650faa0ed67f2b754b0608192c0a6d70bc410e912726d661825e9c78723aa1fa4a0e82cb07622f4c5e355398e5e1c34370c7050e121b82a94c845020603f40b19318a537123cb3b4397872e1e324efc9df2a8d451617792d4a20b4e148829903228923862d488e08987449494d84c2a2371ccc88d5299b23a4a62a84c58f2761367e6cf8e5531ba36baa66c2ef077a4b52a3fc1eb2df951c699293fb08d25cdc5fb818f1fe54ec629696b28f8f0bbc3e34669a41e19a29c0c48b035131de1778c76a22363bc35284e907bd0b5616a91112d0d4d3e12d928e8a4b3a9c3998524a5df01ec62052b9afe21a9436396b8a37343ac388802d317610dca26848f26a6533288dc3bd28fd3cfe01382f1043a5ada738c37f2ad65004725c437091e61426dcc809103e4e0a55dc0810716167c4f78f3f02cd1db612d857485930b24040838b004a5cfc30e965b0e224ac42fb85fb25710b26b9f861d004a4e0438882c906fe11742fb85fb269d0b26b9f938125fe1ce430e82e50d0a36e472582c92ad6445c73842c9a5fe1ce4b9f861d05ca1a146dc91f92702392c7368613004a142c286910d0bd20b243b686b527621c04a8580568edb1874172868525de1cec4628875118e202497f86a90eda56b4a979471157539c6012859f104e446c26292b9091612447ff875902c217fc0c785d49b7318742b28db90bf206ccab580569b7300941a986951ce246e46dc837f0bee4d3e41392b89b7339b49e283c9213a42246dc8c44a3731a5401283531fa614e42eb877f08ba39b49e288271de602aca8481611e624d3c96c91b91ec154267ff88fea573167c2628fff2571495e10481c924ad53b688d869f0d4a01dc7f954bf82820dd2a56d5c527a151f6382816302865cda9e8d7f50d3d4ed6247802ca70300949c053aba6020f929c0c61d0d521ac49e491352a9e2dd21f2c37f12f21c141f253018b3e0dfc980952912f14c060a281fea5ff0094080528f8b2659a43eb4e75810252dc2cf83851cea5bb2080d3d10201498638096d4a20b029424581a92207122c271985082030404b9f90c58e22452a692cd2500ad3fb608196189f5f43acc5d4f3d89d613b43bc417b82f63ebc79e417b82ee05ec7af4f3f81b25baa73ac1b10356020416694b72512095c053848b2cee5a3cb8c944d2aa132fe65f901a9a4b030c8cf4cc1a89a1a84131802c92f31244b2b410182025ce21f2c59f09224fecbef814731890b2624893fb0592483c95142c98b3e124409f8588820333042cf81b5059234940408e752f6e0f940c7810112f22d8a692c1b50f0e167c1c2875d220a1bdc98083e50b861714930983f1dc20fdc03b8b6287cb267ca4293ab0a165f12164ccc10b3e34941f24101836a167c04097b7031e267c1648581251260fc15381009a4b02040da83852dda52da1f2c1b50f0e33042cf83850eba441437e8741118e21b444186b11e7e0f942d08d25071a431446c8b79276a2e421f2c99f290a4eac285928f0fd260fcba1813d07c93cfe35887872206187435492bb27023fb45d54d258fd20914c1f4cc199825d5c6608ecd059a301c357990d0e82231c43686a923ba076c3168f3f070a4bfc6925383a26e4e0cb984cc199da481446383851d9a0b3440f861d321a301c8ee81db2896330413f52cb828a164cc4d92caa8e3298c58b8b8d229a2e0aa00d4012c9942deba182f72c053b3630e8b6097a714b458e4bc7978e2f4c87b46c9884618ba1dfcecd0c9e3c3a183d0b70c9e40d203fc37d04ba34bc364914105ee5e4a03cc37d04ba2a0403f80792282018cad395a9060e0efc1a0848b0d4534be1be825d28962a048a0806300fe569cad4950f1a5d51ae3548c20a8cf2a048c9807f2b4d516e3019542a80b0974187540184c656a29fac5a1312d4f46342861d05c94e7ea968aeea5df1c6c38e969492f3165c4bc939f0dfa1be497753c98d521ac457e536f8d6a5d3a691d3fd1a464dba9d9c491096a559438290c4a5df097496a948725de4a3a9c8c52317054e0635886a9162d4dce29693fb264a1ad4b484feda40a231c40f8fed2fa21ad49b94cc1849e3302364c25d2e9e1b24187537585b65b728f8c2f523e14db61779192a6af1dfc4e8cea70e660d043b982510b86274299ec7330d8a08841bd5193a5aa464ca2541edb16e07b2982c24f2d1118a640a88090c5254b2974c24f29d130063568af495772eaca9c8cbc9563301c6004aa995622aec2138aa095372aa454d52cf8d6e550a960c0431089300661786ab180133066608ceca55b030c289526185a60b2c96780a6a45f03cca0251f18c36498228cc38b0a312a0e00e8a82976b185c5da51c98c3263d28d4c619322d450630c99089a671ca469943e587ca55f2074c46301d1074e01281d2a2570094bee510b80a24cf2162c037058917f605985fc86cf0d9c91747d78fae5daa862d8c32fbd2a0e0118a829f8b0294c3d4e678e4251aa697c0bb2b8134962c994bf22664e2437b93049a2b1b14afa4ced8d5e1aa46f24b1d933e1664b6a8b1c99cb12d4a43849899bf1c44c334cc1b21a1aa4be8979e997f0974ab28a2b0dc613a49ab4a7384ba4b8c539920f0271) (ReplayFast.packedGroup 6 0x1a9c6d88bed98f60b8a353cbed169236746348d1f209e1a9a5f6cb491b3a2fb4a178db12d921e146674bed969236741718db117da333e68f8c69833e198c03c4bed8b3a541a331d7490cc52d2603c8b490aba36025a4c02517ea4e5c5524677804a2fd228cc2e31b62368c38b800f0e7a231c33b8da90a321abc6b9467785c6003c6d887170e7a231c6d18bf50d622d4c4e98613319235cc0408b4903b659b43378cd501d64514a43901b26b627ba28ccda30c060b8c6d88bf50d622d4c007889f1692076cb3686770cde18bc66a82d701d6108c96a83b90a312d2604082e30e7215d4540824f296e3d0203ccbed00f234645a48d8b1e9235a25a4cd8b00f234648e08d871b1a1ab45a489c1859a07ecb6e454186021bccaa940799b164aa46c493051b1a19ec38c873d0d5a2d2446888372382361c3068c691b1e2704c3281fb0846097c97e8dd900f235e46c28ccf138a1502982cd8b2382361c356943098f71df4b644c69a5523624982930d199e4aa4af491c11b0e507445f8c691b164d8c6c68c7b071a4fac15c9431af022d2263dd41d117e31ec6345363ad220e343569362a83b4c3466792a92bd2076ca0e93eb1b160ac415c944b169150761ca8c69071a31ee9868ccf18f64d8e8a28b48a61b4aa4af482db07264c34a6f876503b62374472881f106e5a2490b824f056209a4a548b48a61b4aa46c493058d6e362a5f6c02517d94aa69828d8b0d52361a507c7350e1e283c17792a8a60b362c1fe86ad16914a7ec4494d09b5b1cf490287191b5949ce10281f3005948ce2d493e8a24f1c2c89380e52ec948c60b5816701b25e2a90fd545287d36ce388950b23a522c64588db31c4546e60e48025041145b61d68cbea2374c0424896772d1544169938707096925e637893050dd1173e3558c80828f0dfc2c9849112f25f7c0a386fb0e0a173ca764fc5a4fa3f149a844bda24a5f1cb2884bc9787078c5e14f3f8f0e4d8a6ecd86508720ff4306846927f612446ec82570be65a3a750d43708cd2f0e0128bc29ba7025c04a83c697a7231c462888321e2348a5d3c65b26a50f9624883e52cee44122eac7330ba924ce1b482f891870da499f48b19b66487a456c1870312540a369d3c1323a52f436946e1ae7a1752338c41b253d0dee362837a8cb34f0428840c582d603140b4454b803661ba27ac41f093113ce9e087ec85430a8487f43c388da11ac04c884a82f722b40bd85670efa3a420bdc8ad1266159c3998f3f05c61b8488d953931c644fc45885611ffe152c1e283c3020603f4c56802d2e521084ada80a70152209cc2491db0492090c8dc952906265aec2e6816702f60e2c32c96a1118619c4c758f5100a648cc14891e70f6613d427984f71ba5230e189902920d24244778905b006a230a499c8ad0e663cfc370911b0762159c2b0870d2a7222c41e2859d287e209cbc4804302c205aca4986592e520ce4b17969b24e64cfa458c733174e540a456c6e10ace54e43978561076222c401f80fd00ae5adc04b809505de22b2458c5610b3a209c2b3943f249e4c340b58161012a611ca0e48ad879a50723dad1a326a61dca370c6e10ace1cbc45687530eb21ed2456c5670ac20e2c386859d24611ed6117822b2ed91b865b085670e5e0ec411b87530eae209c12a98491ffe131212ac7590eae09540b481832f1119c633884f909f62e52338d76316c917ce27186d2898f2cf48b68b92876309ec827856504f6413c38783450ace1e1c2ca94312d2a0e148808bd28243048421e863e874f507c09043358e021b8213dc345066a09ea197c6af173909ee1a2827b2df21e1c2f9893304425bf41d883af0e6a3cfc1d39149065e0b4c338432f868a475213dd6fd074e0ec4b7c87871d420d1418985f31266209c13d82d30476092410a80571fa63bcc00e801b007e452408e8f312dca22c47b0427b865e0d143c383ff104e1a5410a964f205a093404c991d04f611b4854905f1ff2496c456432f868a1e1c49983a7075e0f4c19782a5104e08bc11b822b042a3bcc7e9905f098e41ac7b09009051201440b887b48be75bf41f196f90f0e17ccb8cd80f0eb95c1e013801b04115bf6b7c83450fd1131e263846d0da6427426b90a8adf33a842b35691801e0f2aabfcf2f1e5611c47964ea18e720d1475096912a9b1e14aa641c380a6070a986c05728924c3290dd31524360a023fbc68d0ea5070e0e182910fed45be2d3916f1301517ea2f957eadeb1644a8340c583060312b73d3f92f8255f2b6ec44d04bd3766387860d29623762b6acabb27f15b0e39787830ea55af6121863cad73290cbe3965130a15ace3c196c8ad2f1494b8956958e1e3a3ab48c6a72ff15a2e306940909225ea257fcaff0d5a30eab43ccd71b615a0e3068138acff108c94a567b8d1e5c1ab3ac71f132d0cd61c28334ac531a3c3058de92e095866736802d27aa57f62209408a0a309bc82855f58c1a4fea4bdc5a912f5564eac996510c6d25ee2ed897b299d574e3188c52aba32f840cf8a6aab836384550440f8e5e1a34a0d94030c161c3411093db2c5e103c9ea54a585de52941b855bb866250fa6c8cda70b4e3642ad5c43908825a6aad2d6c731e1567e0aa8280a1f743ecb7a4e7b8a3e39eaabed76f0a1d1a9e7a48b608ce3184c90780a70d4e19c2539c2ef25aa533499383b92ab2))) (q (ReplayFast.packedGroup 6 0x76c41b89c48ef71d5c1c580752ffa5f2a3aac75501d644dc403880923c220c4c6f92708eab167c040838b13de05a40cb986284a309441c68daf004a30dc1d48d5f04db399459886a90d56093c72d8de124e2208440f9155106207ec4e2913684a309b47348d9304a21dfc3ac87570eaa1ccc3bd8daf1e72399452086a90d56396c6f0860d29624c8ca26848b2bea5a6c016870b223243e26c9c26d1cd21ccc7328daf14821b2c1c586a90d562cc472d8de10d361a6412d870f2962167c9e5968f2cee10e4ad5802d0fda43e43854b319b5e399435486ab1cb6597c6f0426d9b260ea46af8b3123f659c4404883104d92cc659883a91abe36745d282b91cc936767328b3103b60ac46ec4b318752357c1c983d70cda20c40ed881f24e2093c1388ba50aea36a2136c3a91abe485c15882fb049e09b45d2838b166209fcc348de10752357c1c9875f186e201c40491e1106249c490b824f04da1abc5d2965d1cb52cc6b569217032e0ac4c57844d025e2cc21d4cda9075239946d18d0f1b5e29043548e5b0c1a52c496a825d2282569a1d4cda31a1e36bc1d483ad1b3a396c12e96829b576084bad4da39cca368c73492b30a8636c26d1d2b31b4632dc1cc8e650a9236ac72984ff1cce389a4abc9572e2137662268db18d5637826d7d4611cc936a66f086ab1cc9368e5b492b29b3b1aa47324d93804a30da6c7d4b729f25e4a457d40525aa0abc4574d8da3f2483a6c2d4cb17f1360628f90ef118e21b44419191278e44ea36ac5a90daa517a465c5a91196551a445c5811115135e01880cf00ba015426b828f01221ec43e987a5026e01bc2b5849b093135ce2a696ea9a3f0a2c139805b00aa132c8d684fb281d080e68f8d7304063dea6b9c47308ea3dba68fcf751ee611dc7b6430f8626044c1e1978704371d447ba41d1843607441874c278d5230d2526c6ad149929b65f18a6d033e309a66ac7192bc24e62665d11f0b7131c665d8101195d31a62b585ca96d323bc1d845b78ade16da5a9c99f07611d6e3c3875b07c617fa51fca3f16d21ab46f24b4985de5b6c1d846c38536136491587610d852a960d880a693a74f442c24677820643aa2a1c3850e1e1e04880451983b64a121eec19526810ef61de8677004a2fd43398daf001e0b9496b81db23fe31c21dec6771b5e00945fa83bd19aa0b6ca6b83bd19aa19dc28c8db1004a150c68f8bf505c636bc4e9825f1fce0f74bf48d81230e1d0407598cb11a10f765a986771b5e14646d882e304be00945fa83bd19aa0b6c2a18d1f296a36a438c873d2332231c46880eb103e20dca0f8b4925a204bc552819704ea0f72552c677004a2fd46d783bd19aa0b6c38c919901d62a94638859f02ca05843ac80770abe14646d889d313a12d261388b52954b0ef466a8677004a150c68f8bf51b5e1c748ee838f281a1cf4bfd80eb118e23440cb881f106e27bcb708b52877b14646d882e30cee36bc4e9837f154a097c6ef83bd18e21834a0493ab25fa108c6c991a51b010ef61bf83bd2aee55d40a08d8c954b0dfc28c8db105c61c3cc1d85191b6219dc0128bf51b5e076c8ee8c7124ba364c1bf9577025e367496680788a8714646d882e30cee2c0c6d745198cee36bc5a48d1f0fce150c28c82e48a872a946b98b491a3e1f9c5fa86771b5e481446388090a86076c8fd8cd52916332a552cb491a3e1f9c5fa86771b5e481446388090a86076c8fd8cd50e1e167c7478d9d118e20248fd8cd50cee36bc30693ab1b2653c45e945438cee36bc5a48d1f240a231c436860d0cee36bc12f87e717ea4bf431e8d810846150c0798aa4969319dc6d79205118a43c44638883169236146344d8dabfa098c98395cd2c9936161c6839319aa0e5463882ef2e8604bca058d930cee36bc03c85232b1235a635a8761264612042bc4c6996920f4c33b8daf0ebe274c1e588d924121ad42d081972eb600941278f4106fe4b2c6c985af00f12d2633b8daf05ca009428c4967a2d244da353d5670e1519de33b8d9d154a2d2468f86a712ce363c6d84b499e922d2233bc6772e3a0cfa5a4c67728e51a9e33b833f12ce36c43538c71072a35a2353c38d0d4e335433b8da3228a0e02353c6771b46259c6d88b490726367468f87e717ea0b6c55286a71b0203cc9cd86b12a96364c5a996f523bd19de33b8aa491231cb43fb46778cee259c6d88c6919aa22446ce8d8d0462347c6c2838d1b1f45dc41790f123fa01e26c2cc6919aa36346c2872f2d921d64a524d8d912236744b38db118e236346c783950222347a6c7c2d912ce36c4ba680789b1b31c44b38db1112236746c0915700f1362e391831b2d0245e26c4c2d9072a5832448cc6919aa1e0c2ae8d811b0a01e44b38db111225b24638489181e60b640898b450f92205409389072d5e065c1c688911a3d31a65a482db0e1a36746348d1f0f0a1a9c6c0939b2e6a364a353c2db12ce36c43538c7100f20e64ba64c6992ce31a46d84d87833e45fa6c2c34900f2259c6d88c71004a2fd455281130d260d4468f88d51af3076c96b4d69871a47dc68f4ccf8c161a3439698e892cf19dc4b38d8117da31c416c872b0efa2a94b0b80f3100e204c03c89070a3a5764ab84967999e259c66a4d1981e65f9c2a0c80910da1502667cb491b3a1cac3be82e32d921a4c6389387154a347c9e980788d4f) (q (ReplayFast.packedGroup 6 0x448206fc0df002a143c81440df81763f0c0ae815f01bd00564138014823b000ca2440df9cde494a00ac015204602ec9278fc280e302bc908806e802b3b0c0578003095600542388477204a40b4121805704923fa400f901f04e601c4a2a87ab205e1e5414793a8802b3b0c06f801f008200fc7f48f23023a40b431584ab006a048c3f2883f28a2005421a41238f4e49ba08ec4ab006a02bc124901f00e21e9c3d6883f10d21e448179455204a132c21785030a72175c2b040df8006015a00ac01501e6079a05dc00301763d3409292ab1e45036e25589108177524c00480b5832e01ce413816080134aac001c507000640ac05f8fc3018640a42ec84cd023a02a402d80090a06218c43088670f4a1f7c0d3806f000200cc10b8fe90476407c15980728007000c81180bf1f8604740619029018202dc80f8ec3095649bc8cf87ad10d21e448178ccb20420fd41ea8d168007000c05f8fc301b6047406190290152030405b901f1d86016c93a902500aa132c05a8f2302c200c405d806d0f4610243d79021051e16e481740db82e605c481081231e9902ee00187070e061c2404b8e6f04ce09ac1b6901c816b009406d8d728013030c25690288007002405a9025016e3b0c05d9023018640a4060901f023a000c81786df0779000e02a80c32052132c25580df2042000c9dd40df817e3f0c060901f00b60474061902901520a340b9848d245a1e8c37391012059000e01a80c3205212ac20184cb00aa04742b580df1f221604813945910b220fc0018f6d0861037e01a80c3205212ac05f8fc30182407c45e828d1996408205dc0bf1f86030480f80b71d86016c0619029016a40942658055001202a404c80430176126c250902708225ecc44584470ad63e442a6816f1e465d7426b87d3205e3f9c04840bb8182407c05b8ec3018640a405a90250996047405480bb1fd201c43d688690f22141481786e701be40b205dc0c1203e02dc76180b5204a002408e80c32052000c1718635017640b2001c0bf1f86030c81484cb023a02a45fb96390bae15ac28188630f9e215c3d2848309a2508c00190271e46160406b8f911e7604da24ec4fd0779120e054806e88130e341ea848d07ea268a05ac49d0012030c8148e6f013202d4816811d01771b9c1de40b58cba468a004c0c3205240ac00485d9099d00268158009204a02dc76184cf016a016c02a80c32052133408e80a902ea02ec2fe82170f6221848eb85030936128425580c1204e408c80f80430dce446481640bb816a030c81484cd023a030480f828d0512408480e80bb10ca218c42388570d36409c20484a12ebe3a1c24185551f2215ac7a6836b029502ee08e80c3205202a428184a11e8102d6817849d00b601540619029099a0474054828f016a21843d788db02fe3992047c69b205d00268158009011e409c060901f051e0a247b9902e811f030c81484cd011e218c3d280ba893b030480f40bb818640a405b8ec324de408c04c92be811f047406190290152140c250849d1d86408c05d901f051e023a004c0090a0f02dc76140098012133e05f8fc2811f617c817808f2059002602d80c3205240ac26684cf1072085c0049125204e128424244cf823a030c81480a90132218428184ab099d047606190290132394c08e902d08ee133a08ece53018640a408e808f0cb6408c52180c1016e409c4ee901f1d8644043d1883908bd04767298099205e0474267d2bf2045047608e902b018640a426780a9018202dc05f901f1d863f0c36f84ab22021764283411d818640a42678e530152026404a9275224a408c813846700c21274014801f222e030405b811d1f86407c7618f4d22020a3c0288171239d394e06190290152409406080b7017e0154265847108ea407c7618fc3204640b402d8e530f4a037c817828f1cd21ec206fc0c1203e030c81484cb017e3f0c05b8ec31ca61e8c41c91ed0086447c06f942b204d037e060901f0d36407406f90fca23f030c814849b0942409c88cc4110d36112480e863525da3fa2729c0432202126c25090270822394c223854d1e45440603890fd84863fa2729ce53285218d47f44fe785123dce34d901c9edf1aac1de4f6d8c3a0b8a7a0c69b204d39a60b781711ccb3e4472dd4931e99394e224929d0936508c7914e278e1a1df49de4de18e4e0e5435b93ea966312447e246f98e1e440212bc081270a36a424893fb1e721a8c38287070df21bfc12b97371662443c14249c582d2093ca7d426d828a097413648e985b61d0447494d5138a23426efd137100e478416d838b0aea113412782b106be530c0978197315d37661c787549b6307ec12f4daf801e23626d4c1430a6a5cda0f5c1eb251d368e1c5828504fe01ec9a74d9d83b657726c9c1db0da1357e0ed8d0f8572555a60acde927aa305265bc72d0ac92e960fd92d70c1a2e9261bd3411fe661f25d2c1fb25fa1a4c3878569071643f2598c59f2d1e491c2c2476d87162cc4c5789ef01b21db2598cb31186e1db407e8ba48edb32dc30694b111de49cc3b6802c996f10e494d4c378b3e23bcc0e8b31174b5e042b14b3191de167c387838b0eba0204c1d85e72cba4dec12b92f4948313fc98f43a98b36621a136d891291909461288d0f1cca1ab45d286a92916396a128cdaf0752357c1288cb7071e00941368c36938b) (ReplayFast.packedGroup 6 0x1c441618e8f2da50b0e5e0895d17ca43cc1ca860d0d6a468435096ab0b42093c0e4802d22ba54845ea429b82022ac2136c1011562085c61e91850a922f94537826d182d0a4e66f91ba83cf040433981e71ae1085e2ca877f020207dc61792f1237507de60381018202057c9588217034d040610b8c2f12ba30f40fb8c2905260e14080800f240a0a5446288cf184243c444c866b27fa4bac35884f10d6a065c57e8e4b2ad662bc79c89ef01b2598a149cc3d03ee085c61787390f124ac49e441f792ba1ce4388914b03ee0a546109205118a21d48788217185e0a4c16442958a5a36a49b9950b02c50a4e60b8bf517ca1c5c212969317aa30d417782210e6a305c007837b0e7630f408588c4842f0a4c614843d284225743a088c521e2085c61e8295184214b49964295887a50843a088c521e2231c4418c5325fa1db4691866b0b4e4ff428d84f111b21ad4a20838d0d4203f473881c92c31085e21e82931852446c6108217182d0a4e1498c3d087a508419e873b118a43c4463888312ba314c97e876d182e166c2a48be5052a0dfc6b78c210a4616bcac488d90d6a0e346b4944d280204bc7404295987a2f54598842518410a4e21e828728420cf439d88c5102629bc4ae8c1702be150c22e8be517aa51944e88bc0850f14348cf426d918a21d48788425229a2f545e0837f0f8d085e38d843d2842450ca8c84f10902451a0f3d2872529057e0f3815f118e07fe3a090ed001e2f020afcc0b03fe308428f877f185221b44418aa302be108c57e86b1185e4a543398741119e2264a7385a3182d07fe3c08be503fe2f0487693012662231c3fd8bd483ff1dfc6058c290eb225740078741092207fc60b813f28da01dc03e834128fa1a7a0f3c77f1852079c60b41f79876544430a8c2e83cf1e045f281e7033e29ba0f3c95d25923084296950b264a1da4a3e93fa834f4f2461741a58c1618dc95f923c83231844bed82a5231e5ed20c5c5af1a9105be9ab8525233d057e28f985a8247167c1c58081138a15d2084c7191142194a065c45b0c0e1942063c02b003e082205ac07b050102ae396941b2f1a1fdc91e804f24c9023e1c99690811b37dc0fb808d0eda2dba046c6ad1bf1021e2c9826c807b4bd42df9335055e51a201dc3850212412a00ac78128ed002600480028027411486d864f21a10046823864721a5002692d98d88007209c0088fc30012000c7378ec30246004a008c1a7002a0024791808f204e05bc0ba9243204600442eb84a308110046008808f204e0024791816f09a605d403080030a1e145c24d84df204a015401d815f0f6100ee055840880230044001803b204a212c886403b82de002405a401180223d340048f230076032c06793cd1f2100ee0088f4d007a407c11d8fe9011a021c921902302de05d40479027002a031c80e8295037e40bc01d96cb0fbe175c0d240c780223d3401e901f050e490c811808f204e00247918067018e40bc14d90210322490481288271d860924252902d28464af4acc40c7811e409c0b784d300425b2c0c585d70b6e3e4201ec003051a0a241479021203a40bc033924a8023023404790272486408c20280091e4600e40b784d302ea018400a80cd2e3e49a43e18857042e3b0c00880c7203d004601e808f204e08ec7f481bf203a00449af40c7811e409c001828d05120a3c810901d205e031c271927682df05bc0d3c013081105be815800321b1057e3d29423081104764e785ca811f023c761815f1f86004c26e81e706d9023e1fa80091e46057c7e1842f1f2205bc02e8293034e0b0c25b9029093604748118069000610c414380a7032a023c810443188e2132c2018055016600e43d7922d10766282217c293058612ec73781590eba17ac4004293858612dc814815f05263f0a0d3c2c3096e40a40af8fc3016600540d342c382be3f0c00a836d205202cc16181a789ce069a161c3f5085e39bcb81838b058617ac2f2875c85875c0c133803d06da40a42658055085e057c7e180b300123c8c4008f91116e0174067816f0b2617340ca9021255e407434d935f205e407c14d86df058510be0af8fc306da40a4149c0b3002a069e81581750bb206941fa811d20461f74423902b02be3f0c0048849016b069c05a408f8536023c149415f82be10264138ec282bf004c26e815e87eb4494812415f8bf21fb206dc273051e1b7496e4013823a004a038c4f90939004e814902324de1e8c41c801308e24094892845f204d004e8149023002a00247918031002614e4038902502be1582038d26f0f4e20fc255807108066282009d26f0f4e1efc057803101b6004c07b4071899612ac2388070842f0024791971f0f861e94253942283cf000c25b81e71d861ea405587df042e145a1b6c4dd0006144a10bc0150bae17a40d281752055079e0048f23093612dca118ec2834f155472d40c78006019c946902b00123c8c00a80c709c63f0c1f580b102ea3e442b781a52f3a5d720afc0032892057c2fd856507861cb4abd415f9f860024892815f1e9a524c05a415fa04640a481380b30bae00548db87db10ae117a06fc6a9077902ee16c879d22cd005606f8015205202ec7e180031cde6124091c5f92242006c2b385f909e6444c28b8ebb0a1e0e143c284dd0b3e05a49de90f72606158206fc015205202ec7e180df00fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e41ca87230b524fb437293ee8a0713c41728da50a060ef43568b4f06fa4d0c2e4450399a2369c1c983bd067e17243aa802517e113c60128bf11b4e0ef419f85c909e2137466844f1939229ca26ec3930ea9135e3c18e90847b406c11e8a8089a30b349a381fb2ed1133e1be94048943128461444c985ae1c2a250c4c917fe1db425044c98d52309225dd88b1eb512b6ac9909c8943128457b44a78ea21cb4252ccd90349128e396868d29e618ea0c8c349081d00563628731002a0642250c6ad18511276052849885ab1d643ab82d4890717e427941338266340435586ad19c21db459343bf8b3660720d7c891199e500a099ccff0d52340201ece6b0726358a01dc03d007616342df9713123e06bca818133293a5522099c18d0c465e9a01dc03d2e2604cc2df803b012a15949818115108900ee01e9713035e247caa486cd00750e1e1df8f1c835f16fc2c684dd09c6189a01dc5bf007662f43bf98cd266a1de4380961d14761a82099c03d30925c4a095d4150a7d00f60958733319a247c365803c825704ac05f85bf0efe1de4a3487012c3a060c48f8340825706cc0c3803b123e16fc09583df055e13a4a4783c682574cd4380961d02a21dfcb9993348077247c2df877f026600ec0d79717036e532405340bd8cf619fc1de403bae2616fc3bf803b307e51a43bc82a3019204aa01dc3850efe163401d94c1266900ee3b7803b2eae159201dc58d070a5c4c24181331dc202f40b383870b061f9c2df98bd019259a49c594e30e1a157401d870b003a24ca1c3d713090604cc77085bf0192475498183510ac904ce24185bf2716538c3bf80a50132028c0da97130a160e1c2718132890716fc48f9485093a04fc24183b507061dfca71938b09421e4c0aa87e72cd259843888d8e89431634930970a893b1dfc2c6961d0df644c2241c77f307e0e1c168445fa7b2581222dc341275d0a6e14d8b18888f57cc8a74435a5fa097a218d8f30c3d1026204843114d11026c028a6b081229ba218c6ab14dd10be9c2852d108a0554b9b442596924bfa204c76d14991016395856487eb18fc31b860f27a90c3e22c830e87cb5afc31c43d18e3e4faa1c8c60f0c790dee5998b57079646acac483930b422d2c58f952126310db65978bad07262d02176c75d0dfa0dba14dcbc3196109b692c973a81c34f94afb80e0842f00945e041ffa41e5d3a0fbc55514b1057e41392ab02c104ce1e88bc702571c0458e40f5904e48c201cc95912b6040460581f71842147c0af8bd505362f9410b8c2903fe231c46788d110da220c3e58899106e2a8c8d782ed04da0dec01c85a50ae213242ed4039826604c401c87b30f721efc3e2885b01ea0db40cf90e32a0a4ee4095437b83425d1c2f1426d84da07dc080829b03fe231c4368aa308465024a10815f17ca2f541c89439056607ec57e436d8ade117c2ed42ed83ee085c6148c21259a305a10bca6f042e1c540af829b17ca09b43068bd50202302c0fb8c210a3e1c3c4ae91a70e7e231c462983b10da220c409838b154646ec2119409050e5ea49ab8481178215c4a328f76853709b414d82170a8646ea0c8c7810e1e1b1417693a50e62064214dc21704da150c14d421782be30f45ea826d042e0db41c9854917c90db661e81f718420db45e08daf0b5e305a1b6cc3d04da057c5ea918521ea231c35a881f1b550cf63b68db082bf057ca45826c82bf09b41bf833d02be1be48dd415f82be46ea19ec37f04da1c3c61e82170b321d743068101181607dc610895d230a231c8dd886d11062a8c8d7842301d6502414385fb06fe012c0b2812f028204f49638cc11b1a120488192a2842f09b430681f7184204046058c29042e4612161c60d096a07cc102981f092e00b20fbc26d052607dc12f429b9b6209b2149c26d0e1e040460585910c1a1244161829302be44cc88d93a7182e5ea414d429382020a4c614826d2bea1ad46058c3d07ca108c4ef8c1685870a4c13695f50d6a0b0c9d595ac858704041368c0b182e43bc463886d2276108c88d429384da57d43068469055225741618be505262f0419e96970d964bd219ec2c304da57d435a81472b590b0e2a4826c8537108c36893fe852709b43068469049e57d435a90f322ba30f49808bd484db09b46178c170202302c87788c710da5474601913b0922108cb3b93c884db30bc60b8101181643bc463886d2a3a300c61086b11b022bf210bc51f17a507de0fd91ba820304048dd81f7185e04046d841e7820225741368c210536079c0078217187a0b0c19e829328ba16848d586b507622f941c98bd530da46ea19ec52d12ba4be41778bd507260ec45f242938586085c61e81010536097c1368c2118060cf435a829303e646ea149c26d1842085c14d85950a5a18344e98497187a1e842d0810104be557c4ae802d2a420a4cad6433da646557c4ae8581092e5d6c0e4802d2a422f54359839315fa337c5f242c383ce085c61e9185118e207c1368c2102020a6c12f955f12ba5a446d786b50b424c0ca2e812f092e5d6c12781c9005a54841ae8bd483cf040414d825f04da30845e094a1058630f43bf98bd0b7e079c5328c1726062fd4537912502261cec462881310ea0cf41c689071a660b5c22c8a210e6230d219ece8d186a11647ad82411ee90b0e1368c2102020a6c12f955f0b2a) (ReplayFast.packedGroup 6 0x28ba2dcc7830aba58d41bf886f0b722532437c86f11b32364485486f90de03cc499887392261ab44cc486f91ce1ab448045b980ba017c4d388f513d224844c59489297620840f1881713da5194b64896e888f111cbdd84470a922442223c91b123e111c482891f1236111c50a805900ba018402d805f004a257c4a289f510de065cbab8a4b2636169c4448887104a238ca44899d148a1aac35694cf13ca24ec1a680812e9e097465f85b91db121be48d891f088e2854012895f128a27d448f891b088e28544379757149521be02e80612636220c44a92ea888f009402e8873088e23dc32985230b4648844428879231a2462223c86f1292018402e844721c64c6c2b097571409111e3c28885111221e4412948922ca0d344ac80610a46168c223918d12d608c44c3495993d211744c7494980c2253c4a48a4112b521be43789591e92252a4acc06100ba457c213894890df018402e92c711122094442886f0f0a1c34aef948911da4ef447986ab120121ce43989f892674caca44487392a223ec439811113d521ce9eb939710e6264440882312c2e25ca48fc91b144a28244fd852300ba01840128577094222244129489026608c449989750e56565c2d0891e9267289c1188975126627ea4a2c0f322f924ce02e85af123f55bc47e491bae5a236a48cd16506990e1e1a6805b00be0e1c48d8ec11d8e1a6c3218ece870f0d3448c805b00be3b6c34d83869237016c32286471e221a6c9ef491980c2016c9368ec891b7236c488ca350d52291246dca4511b61db435589e491b724ec3568a4491b31ab44ad48c991865714bb28a8091870974ab291052a1a1a8a2e4c7050a6214b4297884919ca172401648bd97962bc40438bfc91434b3445090e2915f044c89448a1825e1204882488b9e72012e1c585931b46012c947486985d222ba433c61d10cb0b245b045bb86fe14b4c8881450b765504ad34863814a4e02430c59f30a2131403e883a90bf1aa428947ad8f5a128242cc0812afa4fe242bd1db00ae02dc0b3484ba49e015c05b816a8fef040c07e81550fee0a169128284909300ac423c61b108d019e0338838908f096c41c483f847e251241dc069276920e635097e50d491fee413949700ad1fde7c5802c8fdb1e04169958c8fbf449488684be8897112c02482848fb7014cbd647c78d561abc65747bf8be61a7a3c9c6a91ca10e963c98ae4852f0a5c0be8317074a4d8233cd1db017e22e402b40df81be0b9233ac6750cf20ef23d8c0250a251eb689b81328f57009425042a185460a823d4c8ad23891e8645697888f3b2c4c97f8b188f2b1aa46a447938d522b723c8c6ad168d1dbe01292308ed305048a093bd02c656a4a8686a08df71a4ca314353804a0d4a363c6fb0d8e2a1a376c6ed0e2b003c39e46fd8e3a1b5237dca89150a1db43568a508dab4554464952d1b261cf2363c6a9151119761a4802502f5194e1de86a90d561ab41728a990eda2952328d47905c5189e6af92d68c471aa406544a38c16128a30fc3992b95185e2cc92f0835f37a40d7461590e2217a308d2a722cd183e38e95d6816b0e2c05a45fd81ca24ca2e4c38b25dd16de30d8c7686f7028c1bd4581807650b2111c617044514fe0bb97b8828f051c9d543bfb07a0efa292c0271505144e01c8c3a8a0f0634461411b8d8e046a207c6ff2a750e5e391941086f70294b8542df8c263ff216ed74d0de658b215dc68d2bb5060638e9557072a076c28340cb8a0a0b94289840f0a4a032c1de948b2369032e1de8b49001e14fc12f81fb040207bc03c8cd701964a54347837a81972d2412f81db001e23bc03c871b0e7a231c40482ff05be0b7418288d1106e231487888cd11460ef450786ad1232246c5998b5114aa533c35b94ab01e20aec0c085b301960e5a29fc0791692522c00783bd0e3658a439e88c710da0dec211843d0a7e44ec6c1453f801e1c6c39e88c521e2231c43686ad168e2d44a1e94ab1afa2d2a1bdc71b0e7a231487898ff077a23bc30695b90c7a080466b86ad06f61adc5a8452591de1834289855f00f21494007871b0e7a10d446381db040207bc40490eb060a03ac997860d086a07ec1de8a3f0daa4762292c53f0779144e20782ef2d661a4c39792d7252a104c2b0440f8a260f96349956306921cbc387860d11de5e0496b929507ca103cc008fc50822550a289c5130b02003c1de833d0a9216dca5a81db19ae59b429245b7877a149466b800f077a16dc04785bf8d5a2cca2dbc3bd0d6a1adcbad92e91a39169600787408a2f076c07585168b030ef42a1c6ad0d562d543b68d748a7f1ab43558b55303635d228bd4b5074d144e1de8b690f12145c007850b0a4a144c0ed94b51b5a231487886ad16ae2cccb358b508a4b1ab458f451796d21e241de91b5077a2e94a2b4513acda335a285c1fb174a097a283c6d10f35141617283bd1ede319c3b685038d5a2c1a278c00f24090b961728c6d09e2346c4e4827a85cb13c468d850506260b946d287850e1a140c6cc97351b21140e2788d1b070a140c66885070fce2fc40da85991b722a8440a93f300f1141e6d383990a063342282c31309e2346c3f38bf11b4e0ef42818cd12db22374404881f2a2e54b407581db067e048c2e4450389e2346c18982e51b4a1e1438683bd277a1722278c5031b3213c46d38c6d077a)) (q (ReplayFast.packedGroup 6 0x81a140c05f00b65a840a58e931db217bc9ef82138aaa0c22103c48f2f2507ae07296a104fa04fc1c5953103d6487414041eb80b6039402f8edd04fa54c476c813f00960a14769404d84fa04fc02580e500b61a6ca98804d0e5e1cb41e4834d148643940dc89050296081a026c27d027e012c34d95310e1a013498a81b9267e514cb8d41b984fa54c409f804b01ca017402d8ea91d560a14752404d84fa04fc34d953101ca0e2c02c805d00b63ce40f5859f289a5bcc0268ea91d5605a4752876101d65a740dc404d8b3e0e2ca268f39012a039402c818302765114016804d10b1081e24483c083d709f4a98813f00960394386805b0bde15fc24c84f500520c2c0a596bb07821224782820703d626c2103c2071126176c10984a913cd084e109841c89130c2402d82851e22155474d43c180b63bec77a8e970aaa27ec50285a713f10c2e13e9531027e012c072805d00b63aa475582851d4a528c75142858ec20c2451385a3143109f602580e500ba016c02f827d031e06541968e9f0d3643fc2e5427d809604fc072960722461c34196933f026a1c2c2e6805b00c213bc27586131e2e3c241a692b70c863b2478a82351ddd095e062844c83ff0d24777413f81ca04fc02c825d290e5564b50413f80b2406c12e96a1027a5fda025c0870b2603941c58059009621043b6813f091214b413e950b028600b414282b1018a03ac08281b903fe2664354899483ff24cc25089472466253a0dcc9a11266258a09fc025009603940dc813f07160164030805b00be12449c28257131a3b5cbe68aba83731244196404b87161c34025877d27b9012e2c980e50716017402d805f0372012c74f96f31d4a07fc355874283ff29241c9899883d7289c1c98132837307fc4dd404b83722fdc04c8593028607ac0728059061659cc24b81f104b60f040a682cf00950f0624b80590b261c3488397930ef507c61c58283050207c4062430b8716039409f921b0b26018402d87010e12160c77b8f1306124d2c386806100b63a642aa8ff51e110c264d48a050726263a0dcc13f03d6164c072838b03721dba0f8d219061207c20f5c59301ca0e2c02c852d03d609f409f8143061659cc24b849509ce06e4b0483c089cf14b418596730e1a164c883838b04fa050c04b84e7287e03143bd82852ec9139e2969673092e164c1c5870d02061f5c16f825b050604e4396918287830e2c0dc80a702d6040c3fb82df2d8d0c2e1c5827d028604fc296859317ee200408e84ef03723ce40b581030ed509f62c9816728ba0624a8441eb8e1a5092072c38b0e1a07ac3be93dd01ca07ac3be8025010209f495883c106161abc4eb430b80ba018418592c687831abc4ea430b86161abc4a5430b91122094a4486af131109f607281eb0efa009402e80612f02265450589552912208c9588887258e27b2072c1eb01ca01d403d838b00b209e6993825d05ee0dcc1e0845a83d7039404081eb04f20c2c13e84e704270174030805f0d56084c4d2427d871603940f5827900ea01ec040827d09cf1aac4ec427d80b2017402f9327220a097438382f7267263bc7cf837322224a347c185d91f4109e602e8061144626ec5248a11083a4c6c2d3888711c651d44be82ef264d07ae07280810b2607ac28a84fd1376278452483bd09f209e41c68395072625f49e7899884f302042c9851500ea01ec02e806100be3ee47cf8fb504fa09e415387450a12139c0ca85d089fb020402e805f010e07fc2fa84fd1f3e3ed413e8279054e1d16b7b8da289fb13fc27e89be8beb02042fa84fd0e87279c1c989888beb0e2c386805d00c2017c7dc8f9f04f21a6c9ee8fa91f7e1b747d6874d1f79145699c85152d9d124e012894683ff1aac4d241eb810207fa072c9190efa03940f5813f028601d403d82df0d3e1a9412d8ff3251d07ae48c877d01020174030805f03d607fc20e86ab134a279c109c9890426275a20ec05d00c2017c4dd8a4913322844109d16125b5081e02e805f23c2081c4d68a1925b62642103d1e111020174030805f263615dc98e89a083ff27643558a2283d7039448c877d00f6050416f84b481cb039448c877d289e01ec0f5820712321df4072827d2cba05540ad807b010207fc109830b94921aac4f3421380ba084c4da8995141627f41c98f4e8427212413e870d00b2084c1a6872d0c264ae489398870ac1084e38f805d00be244435785a9134a48544c441ff810221240aa815b00ea01ec02c813d028207fc9d78213302a621c8a2830b136a1abc4d2430b861629243548a3886170c2c20bc6af0d522782185c05d12ee27b49bc8a0a840f24643be80e504fa59740408dd081cb24643be805901ca074e03a807b0102021c09e814104ba512c0ff884905be5692072c919123601ec07280290c32125c249841d082e43dc0e982790d364d2410387430e5e1d12103c0250052016420e870d3176608c1a4817a83a702843be870d31de04e439681d30d225ef2072c0591232246cae2877d02aa056c03d80e5040e17d418585608beb01d404088471e7204fc24a8d8d0be903960a7815b00f60e2c386825b04f21a7401690f901ca1c2c3a1872f0e5a1d163a2976692371d2c96b491982b61c3488345b9ae3a16e2488c9fd0d52280a482cecb1e36193c78645b9888e00942dc48f7af0a2502437c92f0d5a) (q (ReplayFast.packedGroup 6 0x17c4a0896330da0d844a1427da5c601f211ac05d008e4bfc4638883103e0184356892f121e183411a802504be10d4125c90b124252249638913028e249a11ac8c71106202402e806103b608d449392c712421aac48e824b0f021e1c49f931b1255092e2cd930f2a5a242a11ac2350d56247211ac60d2bea11a4154814726a108664a692c712a1056602586a902b1084e19c82ab066d05664638b6902b101f63b6807c82b3207c012895529122d244ca404b937608d410c89bb008e092c46290f102b226f41099145071a5a44a55804a8427092c463881f0425056612588c7103e086401294cd02b1092e02385a50433124c4dd8219046b1ab448b421985f608644da804700ba017ca45876d130a013412f4219808e25a438e89bb00ba0184340873d118e207c4418159010e26b42bb85231351084e0128158840f009448541c9a302485a0acc947291226120a7d2c713e504fe012894c827700944b140b79312522c4ed407d8d562622026c1db2975011e02388da80974dbc1a64047888e16e4026813f039200940a7872b0efa011c504895108ba27ac68c88fa808f01340a78e27004a012c05b804d029e1df4025813f008e389c22e81c902761df422e894500f9053e0238025039204fc0a78207009604fc0e48025008e05640a7ca0912e6254450c814f05b223ecba689f883ff0ae46f04159814a07fc0ac40a5814a243a0ffc39503fd081e02e8061144e25d497289fa83ff0174030931b22ea5c420dcc90f0d6625b20a7c973072a28620a5c0f31b1104ee49086b313a902de48586b3129501f6473807d1c4e1acc479407d80ba23ac47d88fd11ea4de44844047816e1c3402682ef0e5e011c030805b03fe01f4026814b06d604ec130813f00960dfc386806102b6053c3ae82d50692420c7e783d520cd052e02e8061029602dc386804d05de1cbc023c41f008e072403e869d0a6e556a05bc13b009a01f413082ef0e5e0724025837f0e1a016400d802928020eec0a080592b621d5c2cf81b909ea029c05b832c8373050400d809927824efc0b04047809a01f413182ef0e5e1c3402c80472d4e00a47d74047837201640248047281219720dcc04d0b3a04ec03e872f06fe05a41b58349294904ee09d834900ba018402d8fab02aa3bba09dc04d00fa098c177872f03921c3402c841f0d3a556cb3e86770a6d01f6026804b039200941a482ef06fe0dd40a0824b0e5e1c34030805b00be4164768841f2cca053c82e813b1fd6081c03e80491d1250240dc8a1d1256078c250420780be1c34177872f00c2416420f80590b6e00b209dc05f00c2416402d8ed1008e04ec0dc8a27141216bc4fd41eb81e602320e4c04d0096051c0e4891d0d5624da0e4c6ad0d6627820a5c3491f550296356897c809b0134025805d004a04fc052891312160724c0c413f809604fa052c04b014a013402581eb1062052c4cc82b92baa23b20f5c05d00be207c35692db1331052e1c9814a839324ac48b819f11cd052e02e805f06ba207c41896ad07ae067c0a541b9ada2416a026c04d0096056649f86ad1491052e47388f10572240209dc4b72665039693f864510a9029649586ad14450136025805900ba017c02695b5014a0394a819531293a1a5c34d8fa10276374c1ef8f832d42017402f9339318e3e7c7ca85d9136224ac15c8a2282770f1402c80a7016e5a82072c0a5009a012c3be870d01ca04ec87f805f00ba3e64b508697246e631c7c18f9507aa04fe48b86ad137504ee026804b014a03943b8805f00ba3e94350805d00be184c1a68a431f36193c3218f8f1f4608d47cb40e5ab6a1cac386869b21fe0654bd7857d0b990296026872b00961c34052869b2a6243fc55a97ae814b0134072880100b6017ca81949d031a0f1c1a48ed0809b1df4025870d009a029409d804b00ba018402f8f9d054e06a4030805d00be3e74025813b229207541528f930d8a3eac1a6877d0e561c3402e80610ce21d447db86471f7504ee025804d0efa0094386805d00c2017c87f813b1f3a3eccc798699039248dcc638f8d1f0e3e9c1ea8917128e078c4da869329c904ee025804d01cb1df438680a582b2056c3ae404d8e561c34030805b00be3b5c196804d2a0643fc09a86993119013602d806100be3b5c19681ff1475012e386806100b6017c072804b027e09f40268ed7065a0294a8195312d76141c073912c814b0294072804d065a016c030805f1dae04fc09d8ef72d3e0faa09dc061009a016c072813b1e2e012c09f827d050a3c4a09dc0e500b60184026813f065a488c77b80a50096052c74c827d1e26099c18485551e124afc78081b90276506c45841b980b6018402f92a11dad04ee02d806100be3b5c00680890c82199432d8ec91e2a0c5c31582191d72479c13b88031dca0af4c098eae814b012c09f80e5009a0cb40a5827d00c2016c78980a531a653f409d8ef70b3e046c26085f309be122209dc05b00c20294196814b1d323c4ca7e8ef7027613b41098f088277018402d8f131e2e4c8c3b08a390d5e279a026c27d027e012c072870d00b6013405280a32b6a13a427283cd03d606e40a5933f28a61a74385872f0e5a0f041a690e509122412026c27d027e012c072870d009a5a840f5813b0e562104a81850709e904eeb50805b00be01649118ed3050215d494497f70276) (ReplayFast.packedGroup 6 0x1640ac827d04965a8406c8163005a10d4084824684fb016402e806100be3e7435280d902c5092e02c84b92812091c0849514848f092c023415985b21bc42cd804700b2507c0ac82470972621c084824b859225da123c06100be3fc417e8f2482b3016c02f8eb105fa002a084c047001e016401391f10c362ed4660820b069a1ad408440e9816e01f44048059060203aca0f80e921d616dc02382c910dd03a603e8809002a011c18080eb283e01642cd871107a61ce402e80610a9e0564131802d01d212e4123823506a6003c8e986951f75091e02e806102823eaa074c05904c600b402e805b01d2050475140e980b2098c0168809002a011c18080eb027e1c441e98739046a03a4196869d06560d4a11ac05902b7098c988415980fa166c4048015060203ac2a78059027e1c441e9805b00be056476896a106fe05043b49401064e62ea0acc05900ba018402f84b91f3a1a940a3c14102c504fe38482d7060203ac23188b92b4d02de00a88d1106e202402c825d016e4504a33801503b60c1417f80eb05ae4b541c683d9032e27ba05bc01507a6021c00a807d11a220dc40480b703b6464c38482d70e0e0c047c0934c816f2024a45888305fe1bcc20b80a580ba01842bb8a0a80fb207c03e80a5016e275409f898b2766051ca4589ec827f522409f4147816e01f44ea80a511a220dc4f5813f1106202402e80610496076ca7a82fe816f01f405288d1106e220c023805d00c2016c02f92c7016e056411a8147141600940ad825d0592003c04092891db6091c768414783b609f4012814684fb4ecc248881f1012227c02382fb05fe0b5416486f12cee003c364423580c2017444192c7103e00541e9823482b3018402e8883258e207c00a83d302b208d64eb808713125224012894a82b3018402e8883258e08d4505824b004a0562125c047002a0bec0ad936d059108d640f804700c2016c24893b3004a0b541648081089a003c78a82471ddd051e02389550d520a4a05bc0a5103e1db4012861d1296522405b40a5809602940a78147040f1ab44f081ef0402018402e8883258e183402c8a1109226204b2b90de829f248435689f2809721bc025886f0d62051e48e820700c2017444192c7124e207ca44814712250296441881f008e0174030825f004a092c35689f30d5a5024211886d2276280a03ec8d1106e011c24d86af00fa02940a7825f040b1acc497414f80c2017444192c7103e202400a81db0d66249c012890b2a5a5224182890f23d6244a052c06100ba220c03e92c70936207c0a781db0149053e00a83d3008e097c50580870293009416a40a58936207c40480a5004a0524a96948912ee522c4b241499106207c00a805900be25544a0815921ce0b0c4a140a5814a0094441881f002a016402e805f12aa0564387860d040a07cca45988112864b6c4b1835f0e661322052c07d00c2017444192c7103e00541e982fb29121aac0528a0b010e0b52052d48b133101f640f89ed0d662484012894d2912522c4c5404b8d62248200ac0a5008e01f40258015145e4bfc2788a4900b24c2200ac0a5002a01f40238a110e8200944ad804700ba018400786d1284225f40ed81fb126e54b4359880713c2220421e814e814b011c03e873f008e012c38e87170e320d340528149004a5f844b14149804a2502052c0470e361c744b880a50096011c38c834d0e2e2d24bf089a0814b017402f94891046221c05294bb03b6052435480470e2e1bac00a804b00ba018451c8a0b271616842bc4149808e1c6411a40a5a912208c44380470e3a1bac00a804d80ba01842bb8972802b011c13e801512fa1c7403e873e802b011c03e804d008e012c13e92ff00fa005487789fc802b012c00a8379004a1c3c42e94b5040207bc305868f07fa0164052858f06f218dcb92970122e61e041bb814907564ec2052d739008d0136a70834c802b011c025827d25fe009439c801512aa144c4a08943009a258c3c0850b0d5a242a026c0470e72144c15e882511ca62c430f834d0d6a0ff4afa91ba802b011c025827d25fe01f400a90ed12ed005613e804700964bfc03e804d0f02142c052871d002a2664a4486d51041005603e804b008e1cf433d8015069902f6356890e809b011c026834d2b7a02f439e404d808e461402e805f1472268402694b484fb011c03e85a48433018402d805f1e2a1a6c76d407d8096231c40f807d043209f216ad49112a9056e441881f00ba01840ac82d52912056a16ac883103e262ca44815884fb011c39c8a2f084a2664a4487b08433009410c88c710da20245b48379008e256c4be916701d654b40ed94b52812097c1d384231e7e27cca1e93ab142108d6a5a834c8433266401288c7103e522401c804682b74b1c4c8415980ba018410c407d918e220c40f804b008e0174030815925fe08d413e80250f02056ca45807d2eae0e24a44821882b71e04012838300b22554a448995075a45b412e8a2b02b60bb213ec8c7046a011c97f88c521e2207c02c827d12ee28e438e82bd132a0974140838d197e020435589da85031d94a558280857b017402f836085031ad4bf8834c84fb08d446290f1004a09f435a82811282258c30f948b12850a0611a88c7103e5224a45807c84fb183411a88c7103e0a04463881f291209f2142c989077e262a140c02500ba)))) (q (q (ReplayFast.packedGroup 6 0xef20acd1ff184104fe5c686b11c7101b609f806d067a05620d1d52d317d0566171806a829f025c04c926680db01ac0368d948293048c8c09534827f1ab45a5413b8d522e22084c6ad171d039635480bd8d5a2e2205cc0250d523072052d67f1af2527a036c06d0efa00945f782e31af65b246358a9d217201e2036c2e30d561bec6b5406b9b2e02e46a780a500da391c05e81db016e38f43588b91059a113403540bd80da391c05c8d4f004a308c8ff8ca3001e1d04463880923f62d2467e40b980da391c05c8e3d067a39143568b90817301b4723868500d6009461186b11722286c16488e914e633f205bc25f2bfa4c8421a40a580da391c0128ad31846553c6fa406d804a2b4c6118e1300da37d428e80f3014a353c8b285611c8202dc4048b45226e0b6467e8231194502de392845910ee156c0898b53194502960128c231bea03cc45a8e3d1c8a0294b598ca305b2044c5a287c9025102966fa8e35033e13fc045c07d287501b6036855d1c6a384c5698a1b06a2391427f83b11946044c1c2859d1e920384044c50f1eb901b67228a1b0aba01b404496c90cb902261a4855d1c26286c3a5865d2e020644720846b0cfa28a2036c55d1c6a13fc6a78ad3033e384c3868ca302264f4c67e837f0b3a038403693bd0e9e3d742798f4280fb03cc2a0406d8d56373a035c6af1b9d018613582731fdd017e7a8806b04de3fda02ec00d02e20334b8f91bf0f861f143d287dd00da0acc0d140598de658aa027cdc30d5638aa026c5c7301a1de2025c779264615ec3ae4021875a1de401083f6808b60240228ae0808f167c2488da90a5a11849149470808b21343b68310802b03ac091400d808e011446385a5008a231c02390ed0096003400a8977291602f200ac04b008a231c023801507a65cfc9cc93a1069a1ac44c181ed121d012e4be8045118e43b4023400d801a012c4cc8047001a012c4b28045118e1c7439e867313421a0433d8995069a0ff48e6404b808a231c40a8047002a012c38e97230e7a082c339804d02760094b51895b0cf60d32026c05f008e0054025805d2976076c02288c70e3a1cf4339920105622054b91820b07a61ce4895404b808a231c0238741004a250402f805d2976076c368824712ee1abc4b6400d808a231c023804b240a003402e805f002a011c38b9495008a20c490b86dd12f9003602e805f002a011c38b9495008a231c40a800d01160224b91920101ca4812025c045118e011c00a8965240a2374a7788312c8a1b744cc4045804a012c0228047009e0134a6684f10e2a1c6c502404d8096013c0228047002a0f4c043804d0e7d013e40f801500ba013c02c88f7128501660278045103e011ca4490ed12c9013e022881f008e1c5438d894f2912263a026c883008e1bac38e804c809701140238059004a01f402786b30096053c103806080fb011c0ed807d0da201143a0407d80b2012c357820480c31b443a04059804a0164022804700c201f449b892f0d021cf438d892480fb1ab44ad81e3145d018602c804f0d5a1ac45174059808a2024023860d086a076c012804f0d5a43a44ad404f808a2024023890b2a5a0bfc376890e808b0094027804511b1013e027804500fa23148788883002a0f4c023802500b21284043894f1142254202cc37d04ba005402387390962253c28989630e360a041c68395228a2502027c025009e011403e8711103e0054023805900ba017c4a192db2f0a0d7c4b1894105ae1ccc03081490c1a10d4a57870b03e643aa030c045008e016e39c885e809f011401288d8808b207ca44804510e6013c02282fb00fa207c02d81db00c20b5421e940880c3011440f94890d52266202dc49b103e522402382fb0a72220c404889f00ba018418282ff2a5a03ac37886f312ca0a1400782d50c5e108c21785771321013e022881f2912011c17d89890d66244c3578db105a9011603e88831012017403080b7008a013c02d81db060a0bfc07586f3108a0294359857713ad029602e80610211016e0278045016e011c03e88831012097c2ce91890172016c05240b986fe016442281453222040c07e95a7312600b2027c045016e011c03e804f04be04fc02dc6b10d5e2472027c42305f6202402c81db039a013c18282ff2a5a03ac16b8159027e10ec0dc805b010602e42ce837f258a57b4a0095bf1071016e023800f0c6a018402d82191e2a3bcc8928aa7070e0ca42094159808e202417f86f12a5a227c358862f001e243a09fc92f0d66276a022c0b7008e0bec03e880900b6017c02281db2a5a04fc21f843d24ae46e412395c5001e3b6c1208ed0827f01f4404804503b60c14075846305fe1bcc02c859b016e153c422853127aa04fa074c48b22061a7a022c07d0b3602dc40480e9087e50248c48045092204fe441805d00c204fa022c59b101210fc8c4888300ba0184c7d8045108a04fe05286b1021315dc49340e980b2202403e813f0e2203a401580290a5e51342478619086e10847d786612d7103a602c807d008e166c05b881f2912220c44f805d00c2016c07486f10de60b64084826321d60564a0f9887048e108c0078487046a002c17e862f1d723a744978a0b0d360dac35685791d7e1b0c75a42358b3601640848263310e0174030823509723c7c17e8f8c82b3016408482632a29042616c86f1008e) (q (ReplayFast.packedGroup 6 0x202411681db03f64e7a116c60d045210d4b2d422984520ef2100c59f25fa10f410081ef305e4f52114c6a90a860b92113d71d227e0b8c1048691044e08a411681e316ea1aa4104424d8626044c25d422d804a4f22114c77f080a44fc34887b504864012113cd450d5a2dca104cdfb2c62596c6fe86ab108236da0dbc5a5118e20241c491fb257506d6100822c80b7009402d41b18b3e0d0434d82ea82c70bd4c49415b80ca05040b1837f0e1e097c31e87690872056a031c25d06fe018c141901b059e07e40d8910500d209e20d8c25d06fe018c14181f920360b3c03281b080c70dfc031807500f609e40d8c141027a116a0a9c15316ea1ac46fd41538d5258c20a7c08104ad031eaa79760815b1e546a64083804a300202fc0bd027d013e95290e11bd5013635683bc809721d440982d92c86044c18f864d0ab501062cc91068047009401c401980321cc43c086c50eea0f9c1f181b10e621e0436293c3274a08a4c474019804200641a8804f00320d441a280210046173c65d402380320d4401080450226065c1a281b507ce1e040d8983903560d043ba86f70ef21684020818507de0fc401185930b8e012c18185111b3e3d547be804d0dba1a547bd404d9caa397c5d485e12a5d008e00c81b507ce06c4c1c81ab0682008a020c021004a144c3558c0480330064020804d0e5647bc0db8b532a9a17b441498d32f89013639591ef115a158441380bf00ae41249608c4080830084c3b40238f020a7a00cc0190d2606d42b340198032604c96b4019804244fc128878100320e0cb5482cd272628f41da83b7017e5c541a08f39044a0024521814e803300941e9805f0032479483580232e0601047798209237202b40dd905f1ff21fd2011d06b049a4024b8182a51de6471c82f401980be44fc0108781004a0b4c16583e9003240244b097ef211e0a6c3808703004643941129879003a009c026808306ae5b945974023830a5fb200cc025018e089c0a98023003208220a9c3e905a6008489f82510f020e9c00481ab0681017e89f8214809b306cb7781530099004e7a8805f1d663b7a008c01100250dee0128ac480430084b90973e86ef1ab452742d1ad7a4a52151c77709de1dd214fc7750ef257e48e4840e8043008439c87812eaa158a0a7c4eb1d0900861c283d50f02267c0da829f05460084a4285c305a20fdc20683fa80430ddc14f82a3036a267c1ea87810bd200840a783ad0eee0decbe243ad8f0216641c294c085470edcc2c429f8b32267c1c28781053e025405185c529825f1214fcb61036a0f543c082a3075a1de42e1829e875b267c1da83ad2c662d8ca4280772c8d0a8e3c081b5070a0a8c4cf9633290a170c3b887ed014d0dde2d288cf11324e2c2d083b3070a1e04b5483451a420fe43f489cb06ed1076aa8844a85470a8c45944178d5a31c20c9d239032629c21eac03b2e7d0c0e3c0938929820d04b8a8774853f0e1414f83f9060648e21e2c7c718f90c1e1839036802300443228643207d0f060fa83c11c3a0f141e38db104a10f1e1e08e1d03ea07ec1e08e1d25ae0f043498e1c878b0f0470e876d03e90bf6a77947509b20e5416c883710221e7c1eb83d92a5a44f4058817505f90f063548e24877f385c4ff8e0f007638a4a3a839524c653bc26c83d7016205d4147832a82430484ae98434860f40c418343bb826a05821d8cd3730ba34dc1d883bb2f0234e21ddc3bb30520cf469a43bb9a6e0ec63568b3687575b84a9643a79e7a11ba1ccc43b072108b6116825e87134f2457c86ad00710e1e1c382ef0e1e1cd434782212cf6106c9ed4387ac520e241c385a5118e21b4404825f03b647ec1cc8cdb19ba44ec211825f03b647ecc32830c87330e1c2d288c71012097c0ed91fb071221b43558cef19ea578c1de4389870e182c21a83fd0732166c1c443998b4a231c40481db23f60c321c4c3870b4a231c404860b086a076c18280eb0c165b7c3479704870f0094b1483fd23750dde4fb892c86c32fe41cc8bc8801b00343ed435f801a49a21aec00d0fb10d360069560865b003424642c5801a0b12195c00d11190ca600697c8864f00348854311801a1fc2185c00d0f190c26006962285fb00349fb42ed801a50ca07cc00d01f10436006810c85ab00343cc42c3801a4eda15ec00d26c90ace00691be802f003400b4293801a1e2a142c00d0f7102460068090850300343d7427d801a1eca125c00d0f1d091e00691ac822b64742f984e3022a5e520c5c18b1ab908d6adb96668463170c61b4219afe20942103d8851ac9081659d95fb170d06e63af81b8831b06340c7950283e71d4483d41ed80061d4482141cd839a07b46508ad1004a30842ae8e11217237ca0f6c1cd194201ac0128ad1184206e471c877d0e5638cc0f68d4d1a325f9c6f9880922ce54b407581db2562507c6da41ed837238e4a3c806a839b01ac0dc8c7b1c7106e6354806b004a308403681b91be610ac0e68ad12c0257fc0f182db171a533467d41cd8d5200946108ca105b201b40dc8df3085657fc56841b98d521874509855d0cba01ac5688e110aba38cc0368ca13116044c0f68d4d1c7e06e40e6850f1cf21d447ae41ed80d638cc30e93d319f6389c45441cd9c222b44650811300d6622c2ae8e330372143c73c8f7a837338cc7138cfb27a63d246a6406d80da) (ReplayFast.packedGroup 6 0x43c4072815919f229cc13c415987260b3ca7440b98106009402f810903b602e434086871a92056403640b983b602e4084808323ba1aa45068c9f0b4a231c40491fb19f229cc05e40b9810602e20acc1090e2e003c3408c9f183a0e54169952c8107017c084833d01060c646a640838212056c0848159010632842d288c710120cf40128c210c1a06d447781db23f60c1467d80eb02ce37cc0798ad082cf0dfc0f7859d21d65b7cc43932f03d24f52041d80f02b2042430681b511de0cf4041816703b607bc0c0965b21d61ab458785a50e66231cac5870a8303059c0ed810902b2020c03586ad02120cf458785a5118e202417f86f1070e2dec5c592cf0099059e084815b816e596a041c33d01050566084833d004a056c036965b016e076c0ac86870d5a477457a4159821202dc0ed815882b70c4c084860d036a009402f83950302308437e88211066237c1ec94ef032e1ad4bad9323049e5f4467d837f23fe076c12f940902b6167c25c81668303042419e802505d6060460042eb82120e54a6e833d004a0ae457a8b8b0dfa52d446f81db29de1b748ee42798716327c02f8d4900c601ac434941705fa3072091c60d10724d4424e8fc480bf0424010806b04f20e041c18cf900be38e40128c1d02120bac0849205232e59b446380eb03b6207c091889a80bf09e41c1805e875f046c2cf8385044236cc87d946f2d1a45440b283af24890f8e3548b8c87070e0c08492ff04f209ea1c1c10925fe003c1c08025004201ac4a989930d6259b449481db271d0e061c082cd04f20424212825d25120e0a1c0c2790212109402f427984f20e04084427184e25f420d1c1db034509e613c82e3021200840359205119a214446388090a922da44e086ad170e2c3ca96804d03b613fca04842308fd0b8e175810884f304245b48ca105c604240108b69194201ac9028279118e37cc404961715a10e060128c2113823002084c10907010c961bf82ef064a0dbc5a1974284331ad435b8218828f051c6ef41099c861aa471d876d02110f5627d804c877b03945c643b5885601321d9c02528d50eb64688837118e207cb569217309e5a221d3c6ab15a10e0e6e486ab11510e066e686ab1c850b0e1618ca086c302c41234357959a5e34567433f8d5238ca18fd23f15990c663568b3a861b603c9ac43038d562ff207dc6ad01f50bae343804c85c74ca436842c38d52327a142c0b10d8220b444782850586014c18c42d3900e202487888312a4a1d92167c7170796465cb36879b0d7600dc13488d284af1d7c58287390a26341c9ba82570e7235642898289a2d6341a12bccaf145a3564167828907a20f5c322825685131c5c339873905620b4c14482e31cfa45c46c584d905cb02c40ba824685c719cc10586452256076ca6f42d38e7249c4b38882103b6205cae4912a859f1c5c72c8613059e457412786a10d6a537cbbf8e7c859f1c5c9f5866d24024fb426c81bf0ff9095e41988172b8d037e06f812c8453030c86c4149832a0facc3940df80fa1f22065c0c3268901eeb8f87c1284501e6a968cb0809b0094026814901bd013602682571afe032c03d82290ca61664b208cd3272e01e212bc2290aba01ea0a4c2290e5a01ec3c18691094a1d4a065c22900f61e0c0268bf301962fe4c6090530d1a069444840cb80f208a403d80cb0aba2faa065c229009a2fcc03d87830a72032c2cb80ab17d1032e0a4851d01962ecc391875f00f608a46c28bd92c822f243299465102a1e7c40f91bd11ca25e20a4c0cb17661d7c114807b0f061c34a9583611792194c17098b32e6a2fba065c04d17e608a426b807b8196009412b82cf00f2052412b80cb004a01ec5ec82290e5e1d643be8bf90e4216a4329819f0cc62f243a786b929490b3e0268bf31d2208a203dc025009a095c03d8bf284af032c1148bed01960ef4189862282930ef4114804d1b3615840a482e5283610f43558d6c8293270c06582290c3a19720a3c0eb0291032e114825722ca037c06583bd0d5a1aac599876d1a2d032e1de80cb028e1aa4355968705ca1db46bb40cb81960ef435485048197095c11480cb077a0cfc356978d03b60b2c0128aee859722fc36c955684af037c0268229077a1ab4bc08b50828f08a4171948100f2051c114877d009a34746378d9b0ca615849e9845d19a5013602680cb84520ef4354978105c901361de86ad067e0ef4026825716ae1adc5ab82290c3a00943498aef019635e445f429f8aa60bb2026c29f0fce2e0412b829f009a2d5c1148653077a0e0417280cb2bce1a4c37f863900f2076ca9690b9100e2d1c878855d2e1257bc8ec429f809a2cca12bc22905c61df4b64829f028e0ef42df965904ae08a417186930ca608a43be80790aba0b8c0268b4d27a61174a31830c84af0ef414f8503053e08a417183bd0d26194c12b82cb0f21095e1de802504ad0b2e16c80f32cfe552a14fc2292f020b8a0a3c651045101ee8b2822880eb01d403d914505de0c949938147290d0a6e11a84a084f3477428b940c845308a406f422dafd6065c1c993828453013411683130c1a23bc30e8279019608a42d288c710121c3cb2d8733086a076c17f82d70d4d09e611480250c1a09e45774283a82e0bf213cd65b03f610d212bc6ad15dd08b61de86ad04521874282871d0e7e18740128505118e))) (q (ReplayFast.packedGroup 6 0x6602f80bb0936022400c872b0f0a0e141a8938704920ffa044c3850116039c06e85610b3a038405d804d01f63274705811301de037405d849b00be0d4404440fb80d603742e580bb0936013402f84f901f604242d483510a1e428a084c05f01ba02ec24d804d1c1a3844287916506a21a4c1e3867d214903ee35780ba81df13ec71940e7874e02ea06ed7bb00bd02ee05d8f4900bd02ee02f8dcb0d52372426880fa8117603c02f80bb209e1e140738e390116442406e40e78d52017c05d904f141a09ea05dc05f009a01b405d8d4b1a9a19f469e84590f2a0d2434984ac817701b44d7805f017606446a440bb80da017c05d84d71a8d02ee02f861d004a175c08440b98a3a18549eb406d804a01b402f80bb183a02e42508783029e01b4607814718121474026840901de2eec089872900be308460f80e708b201ac2ad887d282d051e02f806d0172157425040b980da303c0778bbb0812017c61085d727a602e45e78e27060504ee21d84432d3503be05d806d00be009460e860d266e009403680ef0176307402f8693301e0bbc17982f10e12183402f872f0c725d940fd988c81df009403680bb183a183402f933700da009405d8c1d00be1a4cc07802500da02ec60e860d00be1cbc3858c210c7203bc397841281df01b405d8c1d26261db460040dd8c3a613205dc06d076502e6035839500da303c60882dc81171ac41f1406d811603bc06e80b90176067c036805f05b21c8c1ca813f22e25d340ed820b09463832045c0ef011504267488349306e05ea06ec0dd0d6202e405d819f01ba099c036808b05b20e54931974d105e43c40fa94ab1c21022e045813a81cb19f402640bb81ba03bc045810901760374036805f01ca157471881ff1c65039603680dd017603bc02f80e51c5e1a343138e32817703bc04580bb0277051c65040bb827602ec05c80ef01ba01b41ca815901e6585c404883129b60f5c15c8e1082b3017c3c18def029f129c448413b81de022c06e806d027637cc6f881ff190d02ee077808b00da02ec64e413b81de022c06e813b0211051e35680dc827702e4079806d2c2e201c40490f11062536ca7783bf0d6e3842084c6ad194103be35880dd85f604ec07783d302120e2c7c580dd0cba017a09dc0b9028e067c06e806d0276076c161813f85b20e54405413b81de051c09d859d02120e2c06e806d01720f4c0a78c931c1a3624075813e829f051c05c819f021201b43af83d30b52198cbdf8c4719421aac6978c78828f0374077833f1c5d04fe357814f1b7904ee03680b90176321c6c38c92821303741de40ef81de2e3407780dd027503bec07805f0f06010206ec05f01ba1e0c30b80dd017218740458b0f01ca2db407994db16f503962ae805e81bb02e430e808b00da03745878b8705b20e54ba68b7a81bb02e430e808b00da0e2c3b680dd05b20e5405d859d01c2013428780e5033e5d346de959122f5039602f8e331c16371c0898f5d0e9e4ac206ec08b19421aac63c406db01e017c035877d0e5606e405c80e500da2e2402092b104123464717406d81ca02e403580dd00be0734036806b290203bcb8e8b7b01ce2e2a077c05f00d61df42b0942f08ba2e1c5bd93d316490376c07805f0372022c3be8b0f00824ac406e40e78e561df43da867d08b20c3c12640b980be039c52d80b901ce296c07786b3155903be0738a5b00be167c07796410d8e04240f1866d05722b42084c0e714b6017c045831f14ee076c6878ad081df017c402808b159a29dc30680bb0d265c22073c3a7155a1db441e40bb85b20e5405d80e7157203bc40a883111ba5abc89e83d707b251d4ab6828b0b560bb429e80cd296503be1ca8809103e54b48b3810903b603bc09f83d7056209d452d838b04fe4e8c12e86c6827f06840cd82d9106620bc41a881721e22264b57913d29de55b4bbe8299056504268b380ef2a5a00dc0ed88f9072a1c8c16c805f2f7e45c44dc83d90b5a071441988172d5e0d7c29096250c4a181c1ab40e7872a36248bb80f3105e43c4a77963d0dae37ca05dc395140e023456590b92c2e03cc4038809017643c441894ef28ea0f5c1ec829902ea1364058832a81cb02e402f40dd80be1df43958c8714ee346464e408b80be022cb59808b00be0374b8e8b888117022c71c808b00be0374bc08b8c81170374072808b2f02017a045c04d170e0f4c02f84ff14b608143558b5d0df62e1c0458b6c81cb037402f8b8901ca210444d40e580d603745c480e519f20e4c3aa889a81cb283453940dd8d5a017c71c86931c72042407283d300be5b243ab956307ca603c71c8a1300be1cbc177860d252a4b5caad910f01ce0374ad8410980be1e0c08496c91c71042602f87832d920ae4072806b04ce0f4c084804d00be1e0c706805f06923a4471b86b708b241b49a990648213017c566878300d60bec1a48e910aba383471b9299009a37bc22c86b701e63ccc84f94f908d5039602f875f01731ab40e6408385b60eb202fc083017204fc01280b91842017c6a681091426020c71c80e50b4a29cc4638cfb10120b6c17f81db028e1abc6e540e5821202e40418e39059222a205cc6a9017102f699e9162817302e4041802500be352460e8159017a33e40728147113502f60358063017905660418025183a283402f8d4905c6042490288c511a2) (q (ReplayFast.packedGroup 6 0x10ec477859d22e603f40b383430286048a043c04716061ce42b3873906a6039c02388ef01c6021c01280ef0876110c31a80fb22e603f40b381052eb609dc9a882a5012e593a082c60d31e649f441c84e90076050c947936703b103ee02380870c6a558a077c047252a090c04340e7867a011a071c04728c6021c06e868f01c310f4c1e8c5301d20804725848f289a450475d81b12545037621e828724a102ee7368200810f056c023407f8b220062023c025008e596a025c6a903f9011e03f804b009a1a1402382c901ba021c90288c7118a234440490f1102621d435886af321a0384b5791670c6602ea070d80517f622bc8a688bc81bb603c025807f2e7e1dfc020808b85921ac435787e32972117459088af16b5021e02582c919d901fe025973f008e01fc01d82c9004a32ac03f973f2cb6021c1bf94830bd65c92043c739009a012c342807f2e7e596c90288c7103e0b24023835300760f2404391a10b422994981945d1eae449409790810aaa2f74b988cc4810f1abc20c407facb6012c0268685008e021c08282c90116568439d88c710121abc03f408bb01e012c04382c90e72011c1a980fd2e7e013434280411092022c46188c9224a23fc413823c8117603c020877f304e172408180fd05be21241c58105009a0be438587371ffe17dc04597cf224a5c32045c2430ff5021e023804b01165cfc2cc82c9010e0e2cc1385c9138e153a045d80f2e7e1dfc020808785925a6203fcc5517b654bc59a404bae7e011c0438c5f004a2f8416c965b009a01fc59e808b0076006469f8a910226012c6ab90d71a29012e291871d0cfe012c8f9408b98be022c5828cc91a7e357487791a1118a5e940c5408b9aba1c744d985391ab21a1c90291dd281a23140f081dd01d621d4c4f8d3f0032062c8a6961f2e8a03dc22882930f7501fec07965b008e021c62f859d136e1ce40268041071634fc3bf80e106a62a446ac8d5d02261a1c34585f71ec23d74664869500fe34a2043c02501162ef4043804d2d6232bc0318687189623a43558c7c81171ce42b380250116304c20488af01ba2f42045d80f0e3a021c3bf80410e7e2314409803b00320b640458a5f16fe148c483804b071a34545cd408bb01e021c023877f008247fc38e873f11a220dc463881f118a00ec00c96e10116037467980bd0a46012c68240ddb01e594c043408bb01e594c3634087810e42c40718047004a0e5404580e705b20374a80940726fe2314468812521e2204c05d40e789425744a80408b81c60094043965b0e3a01340458af9173a1a1c39e88c511a243c4141408b8bae0e5438e804d0116079c51690ed05b20e5446388c511a220248788813106e0bf4a7794750c1e59141ec86bd0d7e480c0bf82b706b9038eb588087808e0094b2d804d0b3a0e2c06e88c7118a202440f90f110ea038c5de8cb3192e32bc343822d1896021c00c96932b124dbc65640e3acb6011c012804d01c61a1c33f80e7010e39841ca80dd2342231446888b121e20bf40f340e7809a038c3438047004a095c30440e3acb64d541c5859d008e009439e88c7118a2344878883701ce4bdc0cb80e307ae0ac407780fb186636e468540fba2f20f2c2d085af0d6a222c00c40ef982636e467940e38e7a23148788087003203bc61980e3182503be8ee8f850f35039eb2d8047256200941c68b05072a4b54619870905ea0bdca0688c92699038e2d791788177501c8ff803705b21c74bbb88372a0243cc1ca91a126fa0bf4b22913d09b20a3c0ba864b041a02c413e83272329022e34395ce80d713641ae404780d60224023913500424bfc06e88c700fa054a023d0c525fe1f9c04487390116013497f806b0112011c00c80bb004203744678899118a204c87888c711061c7416c977701ce03bc85885a71402038a077c8092a5a207c7278b9304e204ca073c04d25fe01ac0448047003202ec9bb835505b21c7401092ff01ba23144099777119e226487888c7110642c4071c5a72e224ff433592eb2ad20e841cf977d0a020ca4048885b0fa6483498d85730a52121205dc02125fe0374463880901c644dca03801925fe329462595950b4e0de437982d725c1011e97f808900d6008405680dd118e20240239137280e312c9d58b60808f008497f80dd118e207c462858f011203ac4228047070a57b409781451bba4bfc39c80bb01ce5e9438940e78d66338a06ed18530a9011e0568021008d02ee3ce91f5165102b6c07914a8117105c5894089ae7e01b6c07966080d7603c3f3804d00d6598497f8c2f177a1c740108c330942206c2d48c1280d71f9c97f8af90d5a30ba02fc1c70559006602f806d009a00640448d4d0116351c27f80ad1a9619f405d877d0e9e1d2c03586b7214a42a43068115252902ee044805f0d260224306808b00be158494a97812ac6518c22e9701086220e2052c0f30149022e00c806d00be02246a6804d0f0602ec27d8d270116352c34681ae81170064036805f009a022c62d8a8d1a7a044c394855d1a620ec422c855b10ee2024b0b802517bd02ee026801900da017c0448d4d0176352c33e808b18b61c9c3c18a8d0aba34f41d88d31022611642ad887710f6202443688512bc611e4693842327c2560ca0481a317bd02ee02f8783029e0222056c01900da02246a683fd0631022600c806d0159) (ReplayFast.packedGroup 6 0x504a49836b05be00b4c7c81390b6e087411182412a790416189841919d503fe9fa8018814f109c02640758ace07b403a80a68123569c993407983820c2a03ac14f0122398c71098e70e4201d45cf80790ece239441b83d70572397a03cc14f020a398a03ac14f1cc604140a78e631c421c8404898e70ece23744728809106e0f5c15880ff146e512c80d81db00ea01e207fcd09029e0f4c62680ff2ff1053e0e4856681af166425e804d0d2a085422c907b048a4272048c0911cc600ec2b340919c42053c04881f31a1102ce1bf81450b2659a4a41960281231c841028d5b004a30c41aa839305b602443b388dd11ca207c41b835b07b2065c0594091804a30c416d82051ab60e4c2c9856b0b4216d40488809103e0c0417f968906b6033c01b81bf025e04dc2c487d10fca0794133849130a502462da85b30b4208146ad83930bae1c840128c31146620c446e83d907ae1d940cb80b1051e0d7404887d3044e615c07580f31bfa211498195c501ad089e2da802518620b6c1028d5b07261c842b581372eba149c4b38301049e201c3748796829f08140a78d5a840b5fe403685668407009cbcb41f3aff24eccc3b41ed815a356a0e4c77f29a606046ed416ba4d600620a7c1051c9a38848fe88e5106e45dc5704105aff20f4c3af8105189904d6aac84b4820b0e341ca9145196103fe3aa987681af164c082816a81730724b7440b39a12202489b859301d604bc45b94d2814f00946184077887e0fb2024c14f0b861714c16804905424c2a024c0a7055a01241218751104e053c2f285ed0b8a1574b8e803b0e5600940098231012e01dc41380f502c20dfca7b4077a9f2447407a837f031501260538751104e012403b814f0b860b1c026855d2e3a00ec39580250d2608dc05992352afe035ca7c978b0932059c113834b0c025ca45ad8af101722c22059c827009201dc0a785e50bda170c2e282c70aba5c7401d872b004a03ac07a816106fe089c07f933f01e608141a58af0814f029c89f814f234608ccb5140a7a27e08fc413804900ee0b1c026855d2e3a04d405380b3320a07b483e90191e3207cca218233037a41120f9c049009a15742139295041107b603b855d2e3a0134c8280491246109ca0482088167029c02682c70092209c89f823f026a1574b8e803b003200943c190cb2022431c05981ed14b22bcc5c18b7f16d654cc079867d0576184458a41ed88b2199c94a8b9a81670094341862114c62dd45c18afd2a6602e458b40a78aba5c7402682c70092209c89f823f026a053c2f680a700ee1e0c0f682790166248c3739409065d02ce89f823f104e01347839013219202cc89f95330466622c81e820302e2347a0f6c477320a11c4787901703e612aca2181bd046607b209ac135047a11dc2388f0f202e09cc0f9423d84f20a6423a8f0704e6404a09ac135047a11cc83a901104e63c0a11ed07d203209cc78c41359e1641e41399014814f029c7f08fe508e63f72053c0a71fbe11d47ed40a788ee11c47f1404980ee157422280a70e5601243c196c92c6e08f2053c077004a49542ae9139029e17b413f816080ef01dc1638827222901de395814f00ee025c11882c71f12170c2e2803b014e1f541a740a7829e17b40129637015a01dc04b855d058e3e2401d872b131a10443669357059e093412f40778aba0b1c7c4814f0bda170c2e2803b0e5600940538077233e58dc4c68411059e058412f933f026a18340a142cfb1da35cc3068166832308fc96b414f832254c43959469076e053cacb971d10520b1c3ad83511b420d020c8c14f2a621cac163855d004a1e0c2cc939d03665d4c1bf963f115a0d020a7c349227e1e0cb64823703221c1c753855d0e560ce497398ad0a96053a0c8c783058e15740c896c9088a165c92785fe83230094395855d059e0d240a7c2c7009a1caca349531029e60b4413971d0f06547c012949d227e55fc12182490322004c9d695b52d9212fc1a5822701fe03cc5784191854a54e40c8414f8e562e9cac2913f0646053a167c1672f150b1ec2482c685870b0c0b542c78e5617a4a4e94690bf20b1c413816104720194b1942c78bd254c427192ac85870dfcad742ad8d22638a14cd00f04e63bfa13fc72b0b321edc2c0427d87165bb2118c03b0b8a08c2113c55d044d09e683b847520e509de395802531c63a440fa425f82c21fcc2ae854a849b54c42e190ff032a00ec39593232eb64d046e9836306ce4d0c102420181020974540901b14e645040fc82c72b4e133a090cd41049a0484bc08b38824304846a14015a3f644dc0ed80148243048412f8d3e8243039c2d288c7101226ac012838717ba596c2ce812103b631cc182843d01d6314cb6f820084bf1aa46a0425780760062126c6a91a7d08f6c07837a8083603c020422db01e594a102d80f09e907fec07929683fb603c88341f5b01e3a820f4d80f06690766c07936a83af603cc5d41cdb01e39fa0e3d80f30750716c0793ca8373603cc4641b1b01e0f820d7d80f1fe9068ec0786568343603c926419bb01e075a0c8d80f2f5d062ec0797b48303603c8844167b01e59f20add80f27790566c0792fa82a7603c2fb414fb01e106a0a3d80f0bcd050ec07870a8247615c09941098e524a0a082c38b2ff103ee2b995790bb903be96f8cc681cf021cb2d40e38886))))) (q (q (q (ReplayFast.packedGroup 6 0x3b541348ee280c30184828424d88520132120c7511f9908f6955854f0ac108c67f78eb704d63fea091c123094108b617b94be844f520c00c407587fa087a007c00f00e9086600782188447003cb524045801e011201ec00f00790886007836c843f003c1284215801e291a105c00f15fd0816007841483f3003c6cf4107801e041a0f9c00f30ed07b600797f883cf003cc3f41df801e38aa0eec00f1ac507660078dba8393003c64041c1801e2d9a0dfc00f180906de0078dc2836b003c6964193801e378a0c7c00f1ba905be0078c8e8277003c5bb4139801e2ea2085c00f172d04060078b4081ff003c5d640fb801e24f2077c00f1ca9039e0078d6681c7003c73540dd801e379a06bc00f1c1103260078ce8817b003c59740b7801e344a059c00f163102260078cba810f003c702404b88720e4201dc36b29fd0086b348018801f1ce42b3965b0096008421f859d001e00562a6884a801f003c380965b0096008433c965b010e1cd439986ff002a0224b2d80870076012a044c7592cb6167492185fe80771bfc2f494ed0922122c2ea40158eb2012cb2d84370112028400a939d253a063c3ac804b014200549ce8089295a058200ac4b30f7d003eb2d80210a8a012cb2d80210e72003c2b392b10a9a17ec4f7400facb6021c0ec804b004210dc21f80890b4a23142ce8025002a02f4059969b01fa36a40a180190c02003c06480b715f22ca401d8b7e81930dfc0ad814125a502de35680892cb6021c2d288c5004a00540808d070076387a007c04b2cb6008421b843f0112003cb5380b723620224007965b010e16944688837004a06dc66382752baa44d205bc089001e0054b2d80870b4a233c44c804d173a2e4c27f80ef226902ce0ec81d705de3552010c0212e7d01de1c580812dcd008602580b3017a022400a965b0096021c03b8b9d1c3e05bc04480152cb6012c04385a5118a21d402680211cc20bbc06480b71cb10326b2d80870b4a032446240778112005405e965b010e169446286ad16fe01dc177822d1742035c0648b9a81af012cb2d80870b4a231443a80b7009901de0448015001e2cf40128af9017a012cb2d8087165201dc0b78ba081931cd411080230216031e2968018817b022400a89310d5a28c205bd693085e0062059c38b02a64fe2044c04b2cb64fc4070965b0096037405b404bacb6021c0258733011202dc477860d036a07bc875814302760b42044d65b00961674b9f877f00cf07f45b0404bacb60094044804b067a02dc30681ef01c60b42025c0b300ce005400780252cb6021c0258ab100ee5e62044c38b16c2596c1c58067010e02dc3068387036a07bc9ca809700ad019e00795c32cb6021c539837f004a2d8405b806701c6090c94a4021801e596c012801503ce35641448e60801f003cb2d8b49010d003eb2d802101ce031c1c280151606022401280c90b4a231c4048345001e1ce45b081b707124aec8d88e6d226e03ac1d793c50d2a427485880552cb601342d288c7101244dc01b80eb0b3a233c44c8883001e005414a80bd225e00641ce839b2416169c3358b9d1cb203ec28081dd08a614ac18540c9818e0224b2d83f30b36287a063cb5301cd02ce00a8d3a80d702c4147806a811f2c6c3568cbc80ef1694463880923f6234441b800f242e023ca7497eb01621b643f7406784c65bfa025c0152f35011e296852f0e0a019c2e440158d5e1aa400a4039908a0062011d21f0285005601180150c3a278c695827b25fd008e01180151bca00e41c581c72e7d008e03b80470046481416d83ad2cd9011e023801519cd011e03b8015009600e40239145071a36bc05980c700325314b0d40c7b06606fa059c5a106fa1654b8c8dc10bf616bc01280b30031011e30e804680ef187400780468097012c00a80250c3a031c603404b802a012a02dc59b089a05641be857504b2016c9fc81530192216202dc43700ed005600a803903f20b24a3f804d001e1694463805b03b64f9c21584230cde03ac40491fb01ae1aa4677899b0751035e16480cf00710056b2d859b059200e406b805b05f616944688837118e207c404838b010200542ba938d1502130c12d86a9199a54d407e81030cee35ccc83883b084200b206bc039059a1132067d83314e502f62d288c521e2003cb48919b298a1ad407f40398d6200e401086a917561c5c49a89390e72009428992ff068a169446688a3118e207c40488c5001e0f4c5a98425172a2cb4bd191fb006e1abc0ef8b65017a082c152821f044260045d186010e0e1bfc66a86552e4e1ad435f80d108161a8c9c08293049612443ff87f900320afc12985a7298a413482e838d032502f601b8313000613849689271025e033c1c683112d1a1814b9b97270a520062045c5850031020ea2e801880731ac430e8cc70072020c4334039ae7e1874b2d877f0072022a01dc71b18c100e6b9f800f0b32187439c8139017a3b3425e804d0d2a00e401d8915165a2c8c06b8b2a807700ec00c82db0d523d149c8944680731ce409c861d004a02f40078ecd0d2a01342cc84bd121a00e45798afb01af4d5c06b945b08b2143436f90d08107169430e802502721aa40db92bb2792020c5d541bfa4ba16ea09cd73f2cb61874432822d2b860dfc2cc8ecd02b6054c2fd8e711c9655ac09c8163029f54540b241398772) (ReplayFast.packedGroup 6 0x12c08580ad004a06fc02d86ad020202f4354800f01fe01b4410882522aa23948fd966b03b6027a036c6ad044203fc08080bd020e1aa4007860d24e25cc412786a504320a4c098806d01fe093c10c86ad0442040408380bd0d52003c05980752c52087a03ac60d049e1a94245975b0d5a190438f91b307a2497cc0094df0162138415a81db23a23b1425c940880db183412786a509020b6c35682cb072e53bcac08e7d0162238c372977f038616c416884da809700ac354800f0d561db4023804b01ba018c03681b52cba0e4c127807524e20cf203ac1b5104a239403a408985264a8a02dc5690efe0114023818100b6011c3bf818102b60cfc079919d04ad01a635480b6808f011c12b8566808f033c355810700820e2c03181c7009603a403480e103b2011c0db85a30112067c022408983e6183408394af00d21aac10a80ef071e072404481fb073103be1ec883511320aec2ef40e1804a041c0df804100c60b6c07040e9820e00940df804100c60b6c06786ab2eae03840ec40cf804a06fc015806305b6033c04380e1a7360112067c19303e618340838025037e52bc070812f2916018c16d838b0b3a5d5c02381c7009603a417f830103b603aca048165032e033a074c1df0b46201c407888111320c9c24f85da81c3077c083859d07165d5c0d080690096584c02240cf80d2012c0f9860d042a10ec0fc808903ce45ea064d435054631a204ec6a901c5024e0a2801881230b64391917081131cccb4d814280d306d435581dc80c70d04064404b831e1aac077402b81ae00ac35687b100c602d4015820500961ab4044859f00d20274c1380930122009c00d802904a603ac30840918c1a0dfc60a80910d1e123c21c813a813f52d410f404b86fe012ca93809300d202740319827016a00ac35680e3040a183437c878922a6077c19285af0e42046c074821f08460ac48ac404b813e033c05a804b048637a2067c0b500c6027cc138b4906fe050404840698056081406b845d016a018cc13878928c610f4ae9828724a218f201dc069052900ae020803b005603840a080d706fe04e407d86ab038207b4048c60d27aa18f4220802d2b4e073c13195a2807701042b3837f02720714048402b8082041c01580e1028204f402080d70ace0dfc07d81c523524504b19803b10c2033c0f6413b81d24a8a070c04106fe03ec2b3816301c207040ad85650b32054c2fd8e4b2ad6053a070c0410d5604e206bc0ad0acd027e0208106813b010402d4093828a018c13380d700d2024c04d809d013e570c14c80ad0ba1035e1bf82672e32038409d816301ae051c384826906e20dd401682a731ad051e13385eb003104ee13d8289053103861bf82672e32018c09d80e105120a6414a84ef30e104ee1bf826106ea0dcc383981681c3099c06b837f02c60384741964d2b4e00b41ba802117ee0f72070c0e10f1104d6ba5801881c306ac552406386fe071c031856281af09ac13f8294819f10e4220964c80c7018c39892f30d8a02d489294d8816b01040f6406386fe071c0208063027208c409c80e101231aac0e0406386fe071c02086b1001e0384083405b844604ea020c063036201b402d813d0282024401d8041019e570cb2488d7016902460d8806d01ae016c0a0813d2b861664a45837f04ba0dbcbea87090e0e0bbc020948701222324aae98872fee567a06bd2d50362016c1778145025e01b4ae18147110a237c09a86e309021ad496380d7076253bc0b74147a2aa06c417481bf05ae016c03695230123570c0e98a8080b70dfcc6781b100da570ca45837f04a20d3c048954100b6051cae1825d275e0abc94841478b3203f4101405b8b320dfc04098d500b6051c0b481cb01fa5f62048c1b100da570c2cc837f06a20204c6a8025028e05a4a7c91152bd602421a8d48b03e50d3e0d8948b035a63540f942518e124c9a0d8d48b036207ca05ac0b5275d06c612e80810b3e056c944878903620942194c32921410a660a2826705310d163af80b7007a00940ee87550a250d0eafb801886831aac05b40ff81fe1ab4071433f817a1ab405b433d804a06fa105c20b15510ce679883391e56594479682cd24863cba19cc2c7057e3cbcbe38f2c80b301648ad43359de241a41399006865f3d740928fd08653428c2b78fac864f03bc87181de8647097c04542dd8b520e5416e431fa826237a18cc3c11cba39246168add1aae16a416c81132fe50c3e0128be2860b64341e24303878219d464b42f38aca1e0c178c565196e1d4a176c07f05260a6213cc6cb051209e4742404d88f60132175c47d00990b8e23f804c85bf114c02642d388aa0132168c45700990b3e238804c859b11d402642c989ee0132163c47700990afe239804c857713fc02642b188b20132156c68300990a962b58536854315ac87b40198b0e006214cc58900310a562c580188527124400c4289892a006213fc497003109ee2de801884f3171c00c4145828a0062135c533003109a629a801884cf164c00c425f8b1e00620e8c58d0031073e0e781d081b701243d040338066036a12dc59b2dc5096630682d0841308246ff422d86fe08b2129c37f0aad06963a881a4843b01441af41d1843a0742128d213197d082e30e8a9a80eb59ac03a41bf8a26082c35586a9037e1db400742318d52003a030c23100c2)) (q (ReplayFast.packedGroup 6 0x2fdc133837f028a012c85b4029ab66010c2a5984510562632002c00f006200a43498031000a00bc848820b27f244d2014d091005200bc00290a5139a0afc84c8827222e006c00f83f50fbe082a018d24f0053003c056802f0052009402e87830092018c9ce85992346426401880692a66209ca2480f502c2611c1bf8c3f210901a6007802f00ba1e0c9ce80310bae3f440148f2f000a1a4c2a58445244e126c7ae81712502209c7784031801e00bc02e80630f064e748d19099000a424415f8827214a56cc0184063801e1a44179405d805e1582018c693041500be056800f005215740188039005e209c06d943f02c20634198404f82a25c62018c00f00ba018c027909900aa15740148f2f305a209c1218249249e3bc43498237200e41a47e880310cba000ca149787037a600c3d38f5d05be0334125405d801e018c02790990aba00a47978005227e00bc41380432892493c9458ef101522fdc7e890690062428c04184d500da524c158805d1eb9018e00780ad0aba00a439680270ea6209c12a402f800a01a40314029801e0014014802f227e01bc2ae854d224a209c955958f06962fdc55b8aaf155616a4851406f801e00bc01294f900de1cb43a987830ac101be2358028809f003c892855d000a468cc718abf214500be0078025004642443a3874b0052001434986912346290c851846d09da1dcc017855d157d00bec28820a8053009484c80550052008c848882723b6026c955824304923bc411b8fd11eba02a4803833520d200d400181710516600c16884af1181008e6b980231ffd00a600780ad000a009489f90a5057e00fc95590911ae6495406c859f10ae1d641bf95330746374c8424023801e1d1c3188166800b003c0568025005e01cc1978f2f007e4aac413928b012e02547789069004601242ae978b2c1603642cc8fad10ae0e2c1bf83cd04ca4214002905a8047003c0178073065e3cbc01f928b20d2209c77892ab01523d742b0854d212200d40118691046e090c1e18003200e42640de9803051639cc20182d1021a0842011c00f104e3bc40178073065e3cbc2b0854d212200d42a3803f251641a495580a901320254c168f5d00a23f4489f90a50ba60afc851909908ce11b489280290e5a008c027834b21420ca4150806f09a60da43d1832d210901cea49809b005e01ca04dd8ad012a4aaa017c00f015a00bc39780bf2f125e3c04d818706660cdc41f82372ef6197205fc00f005e0c4cb619813104e08dc12490071de2000c19d9068805f003c05f80fb0f060614c0992ab104e015ca248f5d200e3cbc00f802f21220144066855d0bda428c0bf80ff2132037423540ff857e100c26a90a5046e0924001906929d606f4145830a81f7209c05f80fb005e015a07dc00f015a3bc4bc78f5d00a25e240c390850312428c9e080bf2de2306c7d6816d01b603ec0018237045608bc852900720d253ac9038033051a00143d190a720b60a0436986650d36433a07dc0ad2f1e3d74bc48187210a4f0405f96f118363eb4069924f212203ec928900681f70c5c18884010806119c84c40ef85765a12074c12f24420512073ce570cbe1ab43558b990eda375a071c55d001d0386007850f05363f9206fc00f31c60ac41208fe281bb1a4417840d7857658f2067c349001d02d613c80b48127099c049404b809631a4133814506e21c2414a40c98d26003a05ecfb10a4902ce15d897a815b02cc0568560817707ac25040b981722b7c33a8ae481730ab4ae040b780e20f545ca40b5ab36143a059c111001d02c684b90a7059e427a050c0f301bd027e60b8be5187a0b745e0409d801e1cb434694f3283501b656b8ae70b520f02034c04719862b6a023c5af008d01961e08ca70b5232e2023c5a7158100ae74580c9247650d2013c691001f009c2b3802b0716003c2a689c6801f003cc32802a8077019401d402b801e009c083983d0c1a00ac05d400f83e60cf40f68069001e1374036400f816a011c00780d701ce02743548344813b035c00786b1020101a605a8068810f1c843b385a10b5e020a03ad3e9017216842d7812f010501b6023809d001d011e02381ed03021dfc2b3406980d2003a025c04b1155016e08d805a80c731a4851405b8b36031c149811d0526013e0638322809702848c5404585261302020c29305da0a5438293d0807b16840104027804e041c02581df004a012c013804100c6021c0df9397008900b624094c70525009e01387e70059009e025802703da016c0718041068900b601381ed042a39d2013c04b0c1a1db404381df0a3a157c01680270c7a016c07f85af007a1ad4a3d88dd110615c4240802b1f8900f6025876d010e077c2af802d00b603fc2d7860d0d3e1204027804b0eda021c0ef855f005a016c07f85af0e42221c4718767009602b401e802b016d009e025876d010e077c2af802d084644ec4358881004e1204a8980e300b7009402d81be804f00ac991860d0d4a0aa402581df0846021c89d886b10ea10e43b6855f005a4d4486f92d7004e075415281a30372087c20282b12c3e03fa016c5970c1a23bc12b829300da03fc99186a5084610e422087210d6a093c89d886b21e247843b187650b420bb4045812f04d200b413180b7007a4b44b2581be80db0a4c991860d0d4a0aa431e802b26a1012ec2586ad0056) (q (ReplayFast.packedGroup 6 0x14006801c803f038c031400d859e0b1c7ad8eed213642740be80af24de133411b87a3001a000a00ecf591e56400c13b80d9059a0f0484a82df046e0b140014013b05a038c007816d02a2004c124928b05e2006c00f846b07ea0074002820b04a202b4846401da516007c071816d04920bc4235801d01824aac11d822f001e05444138599004a17e491881fd2c2a06bc00481b720023ba47e4905504de2982009c00f02a2209c2cc80e3004a004c2f485f93092030c918805724a20e2c00f910d0142072412c80ad01b33d64849855504ed02867ab96c11f92421c0fb90808027003c0a888270b32038c0128005014206fc955978b23b6582ca7c846b012e0364918822502f20e2c001826500a60964b83991d002602c40d8830920c1028641395b30141082e83f82cf210102860028827041609fcc0980a08417003c0a880e3036a41fc163820b01924222050c82704fe065c88b85ed003a068c002800f02a2209c0718025014241fc7748f292d8212ac57880f316b102860128005001e054441380e3035606c4082801307aa029c13282a901425b5c61e427f801e05440b6939d02c23f248e5834b020904060cf815481ff03fc354810084f71aa40a4427982160e5465441cf82a2073c9244277a8924232135d09b213e1d84840426389420aec61a4073832a01ca0e3d1252346022a034c0692d9a04ea022c07f008902f605e9844820b04140e38c8284c303bc07341ef8b4616bc07340bd819207bc05e40ad83560ed40dc409f815a027a015c0ad0055095e0568318840302b41874049815a0802007c049001d095613b800e820b02b40824253815a0b0a128c0ad187d092eb1b800e831b06340074241815a1962103c0ad040d08c60568c5883e302b40f84223815a5bc2062c0ad0189088605687a9001d036e05680db001d087e9b4800e843702b4241421987ca003a0d2c1a5001d02ae055800e842b389c00741cf815a073a108c0ad09e508160568a6c84074a7c00741fb8436003a0fcc0ad1ba507ce420800e83db02b436941eb815a131a0f3c8ad001d077eb61800e83bb02b4ae841d9815a331a0e9c0ad2a1d072e0568c48839302b462241c7815a10620e2d8e3001d070eb64800e83835e0400741bf9d7a003a0dece91001d06e60568b04836f02b454b41b5815a0e8a0d8c0ad151506be05696c4835702b462b41a3ae3a003a0d0c0ad2f1106560569654832758d4007418faa62003a0c4d55b001d061e89f800e82ef02b49e0416f8efa003a0b6c783001d059e3a4800e82cb1cbc00741638e5a003a0abc72b001d0486056812082ab02b41d84153815a34aa0a8c0ad0791053e0568d58829b02b46a84149815a2a420a3c0ad1529050e0568a8e828302b45f2413d815a2f8209dc0ad17cd04e60568a92826b02b45d84131815a317a08fc0ad18c504763a8800e82371d4c0074119815a2cfa088c0ad166904360568c5c821702b46a94107815a3192080c0ad1ac903fe0568d5c81f702b46b040f98e96003a06ec74f001d034e35486ab0d5a3224019cc750eda2c2a010c0ad31c90066056800f0066009400c805d2c1e00845d881210b52232c28e85db0d6a225444b886d10f214ecb978559089e0c54453864917c653441da8be08043003c012960f0066006402e8395177216a4465851d0bb61ad444a889710da21e429d972f089e0ac41da8bbf29a22ef200cc0d30042006401280331e6a3da420480ad00a203342eb8005024a3f5c927823f04665e24856900b206606240c181bd01f242f47da87d10b4e14fa069c0ad00420094019875f01a60374034837f1ee20bdc08f40ddaf4242f2069c0050b4e099c0254021871a00940198e67015a1024b1e81208033003c056801901d6009401985d70ebe0014a7c834901ba0f24b2a950f04ce05141bf95c300e63a0cb0197d70292008200cc00f000a0d2401280eb006603741338019029a055c0aa92308033003c01280fb00d2001401980eb01ba099c0258f690ea242fc7338fb502ee034c29f87d10f8a046439193ef0b42008400c8d731dce1c14856863b201618ac60940fb815a0094b0594f90ebe570c01f964c81bb45bc5db805d0e46506205fc7cd0bc501ce05692b48067009401984a080d302b4bc894a6806702b40078069000a0d240198bb1072658dc5d740698b32003c0568005081200cc1ca83490242529c1c6806900e617b41bf80f480e7044c7bc85af00df0dfc0a2813480d3003c3c197a1030a17fa02ec0ad07620e545db404b801e0d2496c97a1068500ce007800508120d243af8751009642fc02e97a10bda3da47eb81251e6a0914413823f1d7a4aac8378ef92016647401990c080bb003c02585990f0617fc85e81b300ba42cc89290bb00d21c24045856f1f6a0544b1a4069801e017485980050e9206bc27690c1001e00143a890bf048a209c928906f1df200cc805405d801e00143a890bf057e493c856404b801e02b400287510e9216641a487830ebe0f24b2a950f06fe570c02585ff275a06b41ef82ab00ba06bc99d9627002204bc0a28f4f07810176056800f0ebe00141a4950f0792102438482d705ea17f4c35801908da00445df98b30781012e05683c906fe543cb2a8599032a17b41ee804b045a0bd42fe9602809702b41e4950f06fe1b82018c0ad001e1ab4bc08a52805f) (ReplayFast.packedGroup 6 0x7ec00140b78466000a05ac167000502ce1228002816308fc00140af823a000a056c0dd000502ae35881b080c7009c03140a180fe027604e82c7057e42ca04ed0ad059a42aa03fd0351dfa4034c01907080cf40e481d82cd2079018e0018067305a06cc0d6823300c5019e00180dd0436019c2cf971902ba493c26240678006037403f85610b3a019a04dcca921723862045c00301ba060203fc00301ba01fc0718089815637a410f407f800605dc0d2406b8942072c8f1813280c7058c309866880b704bc73d814480931b3c275818e8083033c001402380061aa4358861d0ebe00940678305162e25fc5e0811f09ba0124627401d827e584446a88bf2aae05d4028806a801b0a448f44003b05a0034007816f000600940e1817a8037003c2b0400d80fe000c006816d03862d84001800d02da070c0de81df046e0074031802306665ca40c4805b0035008e41385970136524c0b481610bf2555200dc00d000605b40e1801d03be08dc41385972e32056c01195551a4a612410d801b02c2524c15082390665008e03f8863001a165c0b68003037a0a4c044804103521c1ca49802280ff068c006406383d2000a02dc23124bd015e05b80a08047000c0b28212801b00342b080030192059410c92d7252a0bbc2094013a7ae0402006c003004a60b40bd40058056016a001d78700060014006822b0139002e03f8269011500160098561001a000c064818730260f0c9288827018664740ca8bf704b600140608063001609aa006c003019252d4ab1800c8043225400ad5d50dca4b7a006c63f2b3a089404b94488013322c0798bbe8007004c2b080230ebe0054009802500061024031859b001203e4006802104ae1ac40c08a60804300340108adf158602cc56a4021808e1ac40108a5d02b2137436340218d62526415885a911c24fb4b088d9d14c5003653f8a75004229ea004c00300460054009800d008e002453f8a75004329f40108a78808f048409c81470286008615888e08013004c00180630b36005405c80230ebe0094204839500ae42242d0806d008e074c0a8925f018e020c0e3800906ca073a006c013004600940018409158629ec0a48ad50b52015a001c0230ebe0054009800300e602b4002817708da1d7c01081ed104e493c105800d2dad02b600982108007000cc2480132486209c01acebb2b75000e00a83c3000a000c005909d058e02b2005c2cd059e3d847e99095024a153419c4003800a00541e1882700461d7c11b82490486000ca758035015a02bc0058fc71f963ab47e0944915d264747ea40af904e3d6474a8f531e965124574991d1ec5002e00284cb0786209c092800b20c63bac795900315d24aacc8e80b0801705c41e1854d28923c9c790800b323a0654845834c815b3d6c8468fcd0a9a0494796403580a60b3c7ad8fcd1dda41948028171095600d4145827323860b244604023802602d401180af015a0012057c0af05760f5470a8dbf0d6207cc5be40af9c32387c03886b11b8207cc5c140ad8452032c0c74023815a02d40c3867302de055c05780150026018c01180df044608840f38177042a4b0c022c02b0089008e0098561015a02d4031849b0a7202bc1588015038a3d6c0118f2d019a49ec4138eec817b1ef407b40238026158405680b500c600940c3802302de209cc249555252502b605a8015038a02bc15881870ce602b40098f5b0226036c06f819f0d1102d605780ad002a004c073980b033e02f415880b501ce32f415d80052f8e08447e640bd817a388a060c0e70a1e03bc00240bd8d5238b205ac2b102263d6c7a1817708d902be00a83a5015a005400980af19720f04073819f02264f4c2b08f431a2200847af81ef044d02be0568015015e0f0406080b5002a004c7248cad1cb2067c08982bb017903060128013177e08141318113017b3d0c1108004816b004c3c983c102de055c00997e7033e1ac440488830d5232d45d1811327a6459c7a18d0d01d6088c0f38177258603a41be859d02d102be0568015002602bcc038208815f05bc0ab8025015e392468c8c2c815f00941da8c2702de055c0798d192a960b6465340ad802603fc056814d029e0aec002850f03e60762056c16f0d621aa435781190302054a02dc50f00fe05bc14980b480af0b641ca961127da14646c5401580b6009c0098187002a143c056800500e20aec1308c7f05b2054c1ca80632e9a370200ac0af0026058c013811b0eb21d5c00a82111fda61244258d24802b55ac02b8163004e046cab587590eae00548cf40af80261582056c0250a1e08d40024077842201da02dc013004e061c07380ad004a12846e880af0d5232a456c8e1904f20b6402d40af95aa05346528e1505b20e5402dd8b300b502b60098027004a058c08d87590eae37448d8808100ee086c262968f1ffe1044062841c80ef020455d827d00ed02865af82bb16c9018e2878a9f000900a665294db1c29002e413800b0486092411b8f211e4e5bec001401f83a611b200ec82701c6490c0144013803a007c1258012803f007c1e1882701c6003c9219449000a065484082cd21120324014c0290889007600f83c3104e1664071800f004a0074a24924f012e0304918838b06fe06c41289057017a099200ec01f0786209c2cc80e3004a004c1bf92310bf217b4c0981b323b6)))) (q (q (ReplayFast.packedGroup 6 0x57a01ac25f084602bc0088157015a003c0e28005018e08f404b8039007e03acc1688272ee202c4059804103fa03f40c581d705ae0c044038813006a00dc14e82bf00c100de0078b9303d6297c02b80be806b093401a8b0914ae2c845ad8111071e241a01ac1e3053a0b1c6154005802201040078157015a3aec00240118082054401b85d7006a018c00881772cf211b4026805f0b4e020c0c181a0809b00d401b85d70b3a05dcb3c801100c60544056846d009a017c2d1804f0105017e05790b52186493c15f90ae809b00dc2eb8035004a05dcb3c801100c6065c09083c11592326c67b8c1922ee0b84393881d22e257c44188835101604bc10780f1103e226404183590bba5d44b5a4011806e175c01a8063009a06e40bb818503da0844b3c846d0192017c008404d809a041405681810155013601a924f093600dc2eb803500c605dc1288071049a090423690c6806b01349219849104e00dc2eb803480a30094035404d806e175c0268c6917ee097c0638050809b054401b85d7015e02d402687050e1215142a395f7018e14bc0328827016e0cc4ad995870146628c08281cd04a201c48664065904e02dcac381cd013a3bf468190c31fb23dac79b81ef00f501362ce804d00ca02bc05a80b724f1019605a802503ea026401b85d700a3512411e404d816a009402681ff08d50136026854f016a02bc01b81512f0e02cca248827016202dc04b80992f7a0044183807f00a242f416690b480a30f042eb85a900da019468893d301f5013605a80af006e175c0a893e50a9a02cc11e80b1104e02dc04b80992f7a004418380a0802307240db8251036a0044820832102260aec2d48cbc806f00dc07181ca806f038c01b81211c363254b108025094204cc0568e1900a20134025859d0eca1ad410181fd1c2a43745be40519c32386c64a8121078259ac0258ac0806f00dc071813302a2009407384a1015e02d4921805101d600e463481ef215e430c15f90b500d7137c0fa4051b0ae44dc097880721e2021a01bc0e30f56038c028966f0266054405780e70e42021403a806b04be00da035c7210a4607bc9b890c3217a1d9c16686ef11bd00de07382fb015e04cc0a88083000604bc03581232eb25cc44108825102e23943b2876709b200dc0ba834d2e4629e465481250dba3daa042c10d028662cc483808308ca2052028cc69018e097c5fb85a105f6039c390876711ba20243d680eb2892153a026c395158e01340138a591a1e43740ed92d7158501361fe949a802f067c1ed92de8003010401b80010d6e032400b4047814e57fa01bc0370002010435b821714fe1ad40e0932325ae4a540ed842305ce10f41498c8d0a3e03cc09540378002010435b8017804632ba000c025002e000435b8140802f0004012875f08120e5418986b70c821ad404f8c170942044c158816d00b2504c2d085af106607441ec81970bfe02bc00197c7016e0c82000c04d002e1adc3af86b5006e013416c871f008e205446e831d024200042a9876680030134000804711ba1c7c16c88150242180cbff880705fe18b48fe8907142e05540718142808f013400086b7008e1e7c472805102aa038c09091fd0215014616c871f0c06014445d40478002013438f82d90c0622ec320804700a20552023c0e30242241c02340518a3a0482026c0510c9e1914029801700021af435b86bf0e3e0e5406296af019620c44198809109e54b4316804c80a3005c00082d90d7a1adc35f8051227a18a40484051800219d400b860305b21adc38f875f0d6a04841588655114a1e7c18d8037871a04643718206802f1ac4000c6b70002053c06480010d6e1ad400b880710264c8c16c814702420c4c32086b5120e044c0848a430ec219143278f752f42435200bd52d03b6032496b40018002032400b82d9100e455440980cd2279005e6bc952c8003000416c871f006e0214029864b041a191432780512d5e03348aa884f114e54b48b381e1019e4fb400b855302fe035408b821d0f86148405e4017a7da1684a9681e101aa146cb0b80930a52005c359884308660132067c001010a03348aa9572819b1c7c35f86bd0002014c32580512d5e193c322839505b21adc41988df07b20f5ca3a8175056e1acc13a82ff101a201c42887970aa60354159917705aa0baa028c39500a102161ca82d9227a014640a8817101220cca9f403780020b6435b8037227a001c6834037872a0b6435e86bf0e3e192c0288821103e455440b88312d5e0f64901803680a31c7c35f86bd0002014c32580510d6e09c4683405185b20bfc09f88d52c22555c4038175056e47843cb80d50aa60acc0cf832b0ada47d46794037872a0b644108825103e455445388e51062459c068947507b20a7c1eb4007902a205c404881f10660eaa000c6b70002053c0e0811880030b6435b86bf0e3e0e5401b80510002001c042977711aa205c0f288330fca0b041eb40378d6e0e5416c86bd0d7e1c7c062913d2d5e192c10686450c9e032c4188833101222ec42783012a5a034401b81e50fc20af4203804c81970f641eb817106c103163cf881711ca20cc3b383d905ca0f5a048c60305b20e5438f80910636362c0ba8819102e228c419865507ae01541b0404b85b2237446f88e51012205c41b83012e565aba001c04b0005030e0c880028183) (q (ReplayFast.packedGroup 6 0x340048c911bda0b640aa9465120e33c41c6824b0023001405d819f08be0014017802680130014001800f01e605540088009191a004cb878dea80270014007800301e6055402594ef0002380403182fd10fe45e426c82d913e203ac40a88171012207c41982ff07b20f5c0cc819d051e091c6f596e1229a05ac6774009800a0044001800f01e6055407680f1002600240cb81250332067400a82d9009653bc39196af22f2235414186bb09b2205c429883307ae1b7415c86df05d60b8c00b80550aa2100c03c86f4802b00141258c43000a1664642816d02aa068c58582b927d219b42d081e30bfe001400a8c88802f00140d18b6a80130014007800301e60554008801323660f6441988170012018c0b686ad0d521aac044801716e25b546db4009800a03cc0aa80092e1e0f0200bc00502da003c00180f301122dc42f881fc8027001406b80ba80230014001800f01e6055400681ab072a3234125800501e6055400d80ba8007000c007800d00260104250838d01d601a4010809f002e004460c839502410046250851d002204ec2d482bb27c50046250819f0022117c0bb9679004d005e1bf8bc5026a2ee40cf85a900b617741b9889d04ba20dca138aec8027000c0068041049601a2008c19f05ba4f4c22f816b17ad000e0088313001a003c075801702da004c0148113005630f400c859900b2058c2d085af000500ae00b800d00561ab40d18b00805700440148113002e004c0b68313001a003c07580590b4216bc05a81d10007000c2ff816b02a201447b58f67057e490c7b24029802e004c60b8599000a1ab4579801f871603d2009c01106260614031800d0032004c61c8c1901ca044c1588f6b003e0302009c00d0022005c0318019002600040d1951a8027018c0cb80132c760802009c313030a065c00991b30241004e0898012803330f461a8c1700020ac4089831f26b9005e0088313001a1284014806300e607b4108809f000a0aec00c90c1217e005c09d402989420044189800f001a00a4015819f01c23f64056815b02a100ae002802b094100a600284a1001e0034014819f0057055409d802b024100a62508011001a003c07580290576178c44990f1006603941008c39002e53ba019c00d09420aec2f1889321e200cc8bd813a806700140b184a105760c4c39180192e221d94287816b0d6a27bc1e740298626027a008c00f001a00a4020801080575f4c09289b88023001425080eb17822f1409a8bb7033e1ab45768011132e1774b3a86eb112a0024436806307fa14ec4f7842d1779004600284a10b4e099c15d8011003100a60d1804115da1ab45e0402784ce01ba010c00500ba303200bc6dd0db6005a007c00f004a00840e08ab101160082011c0051bda33c49e98c908043003c01080250186069a010c0c3004a003c35495e4802b001400692950c1a022408a93168027190400080e505623dfc9a980c0801f001400a81550026003c0208023014a04c200ac013001e00540108027008232a464a939700461ab4099802929162c42013c1a3004e0084009800f00821ab4586922f0046076c96b8b12804f008400780411932092c9cb8c4e8043001400a8013001e02340208005001a32346428721049600140d58c4312ce44dc127880721e21d94a5586b52fe2322a00ac00f0042004c007807d1b0e20c400a8041193100860028041191a006e0028041003620c403e80d2803700140cf86ab0082509c00a80333021005603e802080270014007800d002601046484013801e003400d8013001a003c00a802700820d1c0b69397011e0c346284027801e00340208c9a802b005400dc0411979005603e8895106200540734013801e003402081068023001403b850e801f0014007815505b254dc090400f800a459c4048831100e43c4006800f0022004ca77839507ae1b646f54013800a00340078ded002300148b3880f10e21f2c403881302265194b57812719e2004c1bf81930119003e8b3880f10e2260440488311132201c87882d927ae554caa5851b015a0b64006800f03a200ec02383b5002238b46e08e1f28ea00f460a40118d5a629c6e28e23174a2e12007c00f2baa052c96f86e51c59003e1898e1b314e026a006c01b000b0014056845c800b001406480c2800b0044012800f000a12840208157015a09b420480db104e02bc01b800d004e07740cf8121026a05040898039055a61247bd40278022009402080af01b600142048157015a09b401a8027024204d409e802b028100d65e68baf17aa2f44015c113055a3d1a013c02500820014c158011004a003c020800508120034250838f2c79003625082bb1cee2f040a093d317a900160088005004e199c00880ad00920952002c0110082003c01281570ebe02b40e280af006a1674002850f006e07f406d80b3104e02c4c1680b700ce00e4075854701fa040c95581d7012a02a40fc82d705f2075401583010376201c40791e10f9600fc05c809d025a04a40b9829726c20c5c3f583030f9e043c006813725a10036029800d09c20b4c030403f801e143c865829d00ad00e62ce80110082055c2a783bb04a500de0088005008200940ab819b00861122002c005002201040078157015a209c9219449012a0112002c005104e5dc201ac0110082003c0ab80ad01b600d40158095031a) (ReplayFast.packedGroup 3 0xc012840915d600040208a7e8003001456f8147157a0e5400080eb2ec2167c89a838b13de02046ec819700c605a436383d915ca05142e0882e80030e548b38807101243c4409883129de51d4b5783d707b2000426c828f02fe0a12003d7610007009402080050006003c079800d0012324416c8013102a205c404883305fe00440b68599000e018c00a820903c6007c5bc4015800a0222003c005001e03cc0068c911bda044c70380eb1c0603940034011800a03cc6f68c9102aa02ec0119177071a0042003c005102e20cc64881550b32092c0d5815119e20f647b58007032e524c45b8b7880270014007800301e6))) (q (ReplayFast.packedGroup 2 0x255c016800a802300040068003001f003c0e08a66801f001c0008003004a1024004804106ee35e4165400983820002003c001000600c40a340018006000413d80050012001c2cf8001004a000c204800d001e0e2c040963f0d522b8c26e86c704ba08b48a081f0801f000c89a40098006068c89a4001801a) (q (ReplayFast.packedGroup 1 0x10240038001008229fc6bc801c800b010400280090006004456c8903157a00345758007000200942048a7f072a4b5c0ed96110b422acc94a8423182a) (ReplayFast.packedGroup 0 0x578003001a00040078003000a003457585d7004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35516 : (runProg 6 (evenMask 217) (s35516,get4 s35516 0) p35516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R Z7522 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z906 84),(R Z4603 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5367,Z1659,Z1659⟩,⟨Z2507,(R Z5780 u120 120),Z2507,Z2507⟩⟩,⟨⟨(R u78 Z293 78),Z3733,(R Z7734 u28 28),(R u78 Z293 78)⟩,⟨(R Z1126 u118 118),(R Z4812 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨Z2677,(R Z6891 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4039 u76 76) u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5207,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2048,(R Z5569 u120 120),Z2048,Z2048⟩,⟨(R u121 Z2956 121),Z7010,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4364,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),(R Z5280 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,(R (R Z5669 u100 100) u120 120),Z2336,Z2336⟩,⟨(R u126 Z3294 126),Z7294,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z4655,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1706,(R Z5394 u120 120),Z1706,Z1706⟩,⟨Z2564,(R Z5805 u107 107),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z330 71),Z3784,(R Z7754 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z4843 u76 76) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1928,(R Z5485 u120 120),Z1928,Z1928⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6921,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4215,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1366 u28 28),Z5224,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2091 57),(R Z5596 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),(R Z7085 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z778,Z4419,Z778,Z778⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨Z2401,(R Z5693 u100 100),Z2401,Z2401⟩,⟨Z3341,Z7340,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,Z7615,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z1011 84),Z4704,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1757,Z5420,Z1757,Z1757⟩,⟨Z2613,Z5831,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3841,Z7790,(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1205 u20 20),(R (R Z4869 u76 76) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1974 u118 118),Z5510,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2848 u53 53),Z6959,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z631 78),Z4255,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1422 84),Z5245,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5622 u107 107) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7189,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4480 u100 100) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1595,(R Z5324 u120 120),Z1595,Z1595⟩,⟨Z2431,(R (R Z5722 u107 107) u120 120),Z2431,Z2431⟩,⟨Z3422,(R Z7401 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3689,(R Z7688 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4779 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1790,Z5438,Z1790,Z1790⟩,⟨Z2656,(R Z5861 u120 120),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z4892 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2012 71),Z5535,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u54 Z2890 54),Z6983,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z699 78),Z4308,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1473 u61 61),Z5262,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z5646,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3231,(R Z7255 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z881,(R Z4543 u120 120),Z881,Z881⟩,⟨Z1634,Z5346,Z1634,Z1634⟩,⟨(R (R Z2479 u44 44) u64 64),Z5745,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3488,Z7469,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R Z7529 u28 28),(R u1 Z11 1)⟩,⟨Z915,Z4623,Z915,Z915⟩,⟨(R u1 Z1672 1),Z5374,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z5788,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3741,(R Z7739 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z4823 u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1899,Z5467,Z1899,Z1899⟩,⟨(R Z2688 u20 20),Z6895,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4047 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,Z5211,Z1328,Z1328⟩,⟨Z2055,Z5575,Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4379,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5286,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2345 u125 125),(R (R Z5675 u100 100) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3315 u120 120),Z7308,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z4675,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,(R Z5400 u120 120),Z1724,Z1724⟩,⟨(R u54 Z2573 54),(R Z5810 u107 107),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z334,Z3799,(R Z7768 u28 28),Z334⟩,⟨(R u71 Z1171 71),(R Z4849 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1936 54),(R Z5491 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6929,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),Z4224,(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R u57 Z2100 57),Z5602,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),(R Z7128 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z783,(R Z4435 u107 107),Z783,Z783⟩,⟨Z1581,(R Z5310 u120 120),Z1581,Z1581⟩,⟨Z2407,(R (R Z5699 u100 100) u120 120),Z2407,Z2407⟩,⟨Z3376,Z7348,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7630,(R u65 Z68 65)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R Z4727 u120 120),(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R Z1761 u100 100),Z5424,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2625,Z5838,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z370 71),Z3860,Z7801,(R u71 Z370 71)⟩,⟨Z1210,(R (R Z4875 u76 76) u107 107),Z1210,Z1210⟩,⟨(R u7 Z1981 7),Z5515,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2864 117),Z6965,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z644,(R Z4267 u100 100),Z644,Z644⟩,⟨(R u84 Z1429 84),(R (R Z5249 u100 100) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2173 108),Z5626,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3107 108),Z7203,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4492 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1601,(R Z5328 u100 100),Z1601,Z1601⟩,⟨Z2443,Z5726,Z2443,Z2443⟩,⟨Z3433,(R Z7444 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3696,(R Z7692 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4788 u76 76),Z1077,Z1077⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5445 u100 100) u107 107),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2661,Z5868,Z2661,Z2661⟩⟩,⟨⟨Z436,(R Z3984 u76 76),Z436,Z436⟩,⟨(R u121 Z1268 121),(R (R Z4901 u76 76) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z5540,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6992 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4319,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1485,Z5267,Z1485,Z1485⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5654 u100 100) u107 107),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3245,Z7260,Z3245,Z3245⟩⟩,⟨⟨Z889,(R Z4555 u107 107),Z889,Z889⟩,⟨Z1640,(R Z5352 u100 100),Z1640,Z1640⟩,⟨(R u108 Z2485 108),(R Z5756 u107 107),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3498,(R Z7491 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7541,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4639 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5383 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R (R Z5793 u107 107) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3757,(R Z7743 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4832 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1905 117),Z5472,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u84 Z2701 84),Z6900,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z499,Z4196,Z499,Z499⟩,⟨Z1340,Z5215,Z1340,Z1340⟩,⟨(R Z2078 u100 100),Z5580,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7021,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4391,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,Z5291,Z1555,Z1555⟩,⟨(R u126 Z2382 126),(R Z5681 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7598,(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),(R Z4684 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1735,Z5406,Z1735,Z1735⟩,⟨Z2589,Z5818,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z342 7),Z3823,Z7774,(R u7 Z342 7)⟩,⟨Z1182,(R Z4853 u76 76),Z1182,Z1182⟩,⟨(R Z1946 u46 46),Z5497,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6947,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z615,Z4232,Z615,Z615⟩,⟨Z1386,Z5234,Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R Z5608 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),(R Z7135 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z798 78),Z4443,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1585,Z5314,Z1585,Z1585⟩,⟨Z2415,(R (R Z5706 u100 100) u120 120),Z2415,Z2415⟩,⟨Z3384,(R Z7360 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,Z7636,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4770 u76 76),Z1044,Z1044⟩,⟨Z1767,Z5430,Z1767,Z1767⟩,⟨Z2634,(R Z5844 u120 120),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z3864,Z7825,(R u1 Z396 1)⟩,⟨Z1222,(R (R Z4880 u76 76) u120 120),Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z5526 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,(R Z6972 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z681 78),Z4283,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1438 84),(R Z5253 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2200,Z5632,Z2200,Z2200⟩,⟨(R u108 Z3117 108),Z7227,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4503 u100 100) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1605,Z5334,Z1605,Z1605⟩,⟨Z2451,Z5732,Z2451,Z2451⟩,⟨Z3445,(R Z7448 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z270,Z3713,Z7703,Z270⟩,⟨(R u54 Z1083 54),(R Z4799 u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1819,(R (R Z5451 u100 100) u120 120),Z1819,Z1819⟩,⟨Z2665,(R Z6562 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z454,(R Z3999 u76 76),Z454,Z454⟩,⟨(R u121 Z1276 121),Z5197,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z5550,Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z6996 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4335 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),Z5271,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5658 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3257,Z7270,Z3257,Z3257⟩⟩,⟨⟨Z895,(R Z4577 u120 120),Z895,Z895⟩,⟨Z1649,(R Z5357 u100 100),Z1649,Z1649⟩,⟨(R u108 Z2491 108),Z5763,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7559,(R u65 Z20 65)⟩,⟨Z943,Z4647,Z943,Z943⟩,⟨(R u65 Z1700 65),(R Z5389 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5799 u107 107) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3762,(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z4838 u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,(R (R Z5478 u107 107) u120 120),Z1919,Z1919⟩,⟨(R u117 Z2758 117),Z6911,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z519,(R Z4205 u100 100),Z519,Z519⟩,⟨(R Z1362 u28 28),Z5220,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5589 u100 100) u107 107),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3020 57),Z7029,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z764,(R Z4411 u120 120),Z764,Z764⟩,⟨Z1566,Z5297,Z1566,Z1566⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5687 u100 100),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7605,(R u1 Z44 1)⟩,⟨(R u84 Z1007 84),Z4691,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1744,Z5411,Z1744,Z1744⟩,⟨(R Z2608 u118 118),(R Z5825 u120 120),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z3833,Z7781,(R u71 Z362 71)⟩,⟨Z1197,(R Z4860 u76 76),Z1197,Z1197⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨Z2831,Z6953,Z2831,Z2831⟩⟩,⟨⟨Z625,(R Z4244 u120 120),Z625,Z625⟩,⟨Z1391,(R Z5238 u107 107),Z1391,Z1391⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨Z3071,Z7173,Z3071,Z3071⟩⟩,⟨⟨(R Z809 u76 76),Z4451,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1590,(R Z5318 u107 107),Z1590,Z1590⟩,⟨Z2426,(R Z5714 u120 120),Z2426,Z2426⟩,⟨Z3390,Z7383,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,Z3665,(R Z7646 u28 28),Z194⟩,⟨Z1054,(R (R Z4775 u76 76) u107 107),Z1054,Z1054⟩,⟨Z1773,(R Z5434 u107 107),Z1773,Z1773⟩,⟨Z2644,(R Z5854 u120 120),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z418 65),Z3880,Z7834,(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z4886 u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1997 7),(R Z5531 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u54 Z2882 54),Z6979,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4301 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5258,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),(R Z5640 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3203 126),(R Z7249 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z859,Z4527,Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5340 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z5740 u120 120),Z2463,Z2463⟩,⟨Z3469,Z7459,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z289,Z3719,Z7713,Z289⟩,⟨Z1105,(R Z4806 u76 76),Z1105,Z1105⟩,⟨(R Z1839 u44 44),Z5456,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2669,Z6887,Z2669,Z2669⟩⟩,⟨⟨(R Z465 u14 14),(R Z4017 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1282,Z5202,Z1282,Z1282⟩,⟨Z2041,Z5560,Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z7004,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4348,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1530 126),Z5276,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2321 u61 61),(R (R Z5663 u100 100) u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3261 u125 125),Z7284,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u84 Z902 84),(R Z4591 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1655,(R Z5362 u100 100),Z1655,Z1655⟩,⟨(R u108 Z2498 108),(R Z5771 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3521,Z7513,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z7523 u28 28),(R u1 Z5 1)⟩,⟨Z907,(R (R Z4611 u107 107) u120 120),Z907,Z907⟩,⟨(R u1 Z1663 1),(R Z5370 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z5782,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z3735,(R Z7735 u28 28),Z296⟩,⟨(R Z1127 u118 118),(R Z4813 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1893,Z5463,Z1893,Z1893⟩,⟨Z2678,Z6892,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4040 u76 76) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5208,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2052,Z5571,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z7011,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4367,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),(R (R Z5282 u107 107) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z5671 u100 100),Z2339,Z2339⟩,⟨(R u126 Z3302 126),Z7295,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨Z958,(R Z4663 u120 120),Z958,Z958⟩,⟨Z1712,Z5396,Z1712,Z1712⟩,⟨(R u54 Z2566 54),(R Z5806 u107 107),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3789,(R Z7760 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z4844 u76 76) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1930 54),Z5487,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6922 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4216,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1368,(R Z5226 u107 107),Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R Z5597 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4423 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1578,(R Z5304 u120 120),Z1578,Z1578⟩,⟨Z2402,(R (R Z5695 u100 100) u120 120),Z2402,Z2402⟩,⟨Z3372,Z7341,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z7616,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u84 (R u68 Z1012 68) 84),Z4707,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1758,Z5421,Z1758,Z1758⟩,⟨Z2619,(R Z5835 u120 120),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3854,Z7794,(R u71 (R u68 Z367 68) 71)⟩,⟨Z1206,(R (R Z4870 u76 76) u107 107),Z1206,Z1206⟩,⟨(R Z1975 u118 118),Z5511,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2849 u53 53),(R Z6961 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4259,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1424,Z5246,Z1424,Z1424⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5623 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3102,(R Z7192 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z823 1),(R Z4488 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,Z5325,Z1597,Z1597⟩,⟨Z2435,(R Z5723 u107 107),Z2435,Z2435⟩,⟨Z3424,(R Z7413 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3690,(R Z7689 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R (R Z4781 u76 76) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,(R Z5440 u120 120),Z1791,Z1791⟩,⟨Z2657,Z5862,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R Z4893 u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2013 71),Z5536,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u54 Z2891 54),Z6985,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u78 Z700 78),Z4311,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1475,Z5263,Z1475,Z1475⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5650 u120 120),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7256 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z882,(R Z4544 u120 120),Z882,Z882⟩,⟨Z1635,Z5347,Z1635,Z1635⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5750 u120 120),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3489,Z7472,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z7534,(R u1 Z12 1)⟩,⟨Z917,Z4627,Z917,Z917⟩,⟨(R u1 Z1674 1),(R Z5379 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z5789 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3752,(R Z7740 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R Z4825 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1900 117),Z5468,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2689 u20 20),Z6896,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z493,Z4191,Z493,Z493⟩,⟨Z1336,Z5212,Z1336,Z1336⟩,⟨Z2058,Z5576,Z2058,Z2058⟩,⟨(R (R u121 Z2964 121) u125 125),Z7017,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4383,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5287,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2346 u125 125),(R (R (R Z5677 u100 100) u107 107) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3317,Z7309,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3612,(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨(R u84 (R u68 Z999 68) 84),Z4676,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1726,Z5402,Z1726,Z1726⟩,⟨Z2576,(R (R Z5814 u107 107) u120 120),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),Z3800,Z7769,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z4850 u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1937,Z5493,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6931,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z4227,(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1377,Z5230,Z1377,Z1377⟩,⟨(R u57 Z2102 57),(R Z5605 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),(R Z7129 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4436 u107 107),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1582,(R Z5311 u120 120),Z1582,Z1582⟩,⟨Z2409,(R Z5700 u100 100),Z2409,Z2409⟩,⟨Z3378,(R Z7356 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z7631,(R u65 Z69 65)⟩,⟨(R u84 (R u68 Z1016 68) 84),Z4731,(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R Z1762 u100 100),Z5425,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,(R Z5840 u120 120),Z2626,Z2626⟩⟩,⟨⟨Z387,Z3861,Z7810,Z387⟩,⟨(R u84 Z1213 84),(R Z4876 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1984 7),Z5516,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2865 117),Z6968,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z651,Z4271,Z651,Z651⟩,⟨(R u84 Z1431 84),(R Z5250 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2175 108),Z5627,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3114 108),(R Z7205 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4495 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1602,Z5329,Z1602,Z1602⟩,⟨(R Z2448 u107 107),(R Z5729 u120 120),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3437,(R Z7445 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3707,(R Z7695 u28 28),Z247⟩,⟨Z1079,(R Z4793 u76 76),Z1079,Z1079⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5446 u100 100),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨Z2662,(R Z5872 u120 120),Z2662,Z2662⟩⟩,⟨⟨Z440,(R Z3991 u76 76),Z440,Z440⟩,⟨(R u121 Z1270 121),(R (R Z4902 u76 76) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z5541,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z6993 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4323 u100 100),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1487,(R Z5268 u107 107),Z1487,Z1487⟩,⟨Z2295,(R Z5655 u100 100),Z2295,Z2295⟩,⟨Z3246,Z7263,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z891 84),Z4559,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1641,(R Z5353 u100 100),Z1641,Z1641⟩,⟨(R u108 Z2486 108),(R (R Z5758 u107 107) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3500,(R Z7502 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7544,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z4640 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5384 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5795 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3758,(R Z7745 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4833 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1909 117),(R Z5473 u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u84 Z2707 84),Z6905,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z503,Z4199,Z503,Z503⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5584 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7024,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4392,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,Z5292,Z1557,Z1557⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5684 u100 100) u120 120),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3325,Z7326,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7600,(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z4685,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨Z1737,Z5407,Z1737,Z1737⟩,⟨Z2596,(R Z5820 u120 120),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z3824,Z7777,(R u7 Z343 7)⟩,⟨Z1184,(R (R Z4856 u76 76) u120 120),Z1184,Z1184⟩,⟨Z1951,Z5498,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6949 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z618,Z4235,Z618,Z618⟩,⟨Z1388,(R Z5235 u100 100),Z1388,Z1388⟩,⟨(R u121 Z2126 121),Z5609,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),(R Z7136 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4445,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1586,(R Z5315 u100 100),Z1586,Z1586⟩,⟨Z2418,(R Z5707 u100 100),Z2418,Z2418⟩,⟨Z3385,Z7364,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,Z7641,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4771 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1768,(R Z5431 u100 100),Z1768,Z1768⟩,⟨Z2635,Z5845,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7826,(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R Z4882 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),(R Z5527 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2876 u120 120),Z6973,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u78 Z682 78),Z4284,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1443 u76 76),(R (R Z5255 u100 100) u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2202,(R Z5635 u120 120),Z2202,Z2202⟩,⟨Z3119,(R Z7238 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4504 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨(R Z2452 u107 107),(R Z5735 u120 120),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3446,(R Z7451 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z271 u14 14),Z3715,Z7705,(R Z271 u14 14)⟩,⟨Z1088,(R Z4800 u76 76),Z1088,Z1088⟩,⟨Z1821,(R Z5453 u100 100),Z1821,Z1821⟩,⟨Z2666,Z6884,Z2666,Z2666⟩⟩,⟨⟨Z456,(R Z4007 u76 76),Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5199 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2031,(R Z5553 u107 107),Z2031,Z2031⟩,⟨(R u57 Z2947 57),(R Z6999 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4339,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),Z5272,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5660 u100 100) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3258 u125 125),Z7273,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z897,(R Z4579 u120 120),Z897,Z897⟩,⟨Z1651,(R Z5358 u100 100),Z1651,Z1651⟩,⟨(R u108 Z2493 108),(R Z5765 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3506,Z7507,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7567,(R u65 Z21 65)⟩,⟨(R u84 Z944 84),Z4648,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1701 65),Z5390,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5801 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3763,(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z4839 u76 76) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1924,(R Z5480 u107 107),Z1924,Z1924⟩,⟨(R u117 Z2761 117),Z6916,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4207 u100 100),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1363 u28 28),Z5221,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R Z5592 u100 100),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7035,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z768,(R Z4412 u120 120),Z768,Z768⟩,⟨Z1568,Z5298,Z1568,Z1568⟩,⟨(R u126 Z2391 126),(R Z5688 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7607,(R u1 Z45 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z4699 u120 120),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1746,(R Z5415 u120 120),Z1746,Z1746⟩,⟨Z2610,Z5826,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z363 71),Z3835,Z7782,(R u71 Z363 71)⟩,⟨Z1202,(R Z4862 u76 76),Z1202,Z1202⟩,⟨Z1959,(R Z5506 u120 120),Z1959,Z1959⟩,⟨Z2834,Z6954,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z626 78),Z4247,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1392,Z5239,Z1392,Z1392⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5616,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7175,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z811,(R Z4459 u120 120),Z811,Z811⟩,⟨Z1591,Z5319,Z1591,Z1591⟩,⟨Z2427,Z5715,Z2427,Z2427⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3670,(R Z7647 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4776 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1779,Z5435,Z1779,Z1779⟩,⟨Z2645,Z5855,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z7848,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z4888 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,Z5532,Z1998,Z1998⟩,⟨Z2884,Z6980,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z687 78),(R Z4303 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5259 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),Z5641,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3209 126),(R Z7250 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z864,Z4531,Z864,Z864⟩,⟨(R (R Z1631 u28 28) u64 64),Z5341,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5741,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3470,Z7461,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3721,Z7716,(R u78 Z290 78)⟩,⟨Z1107,(R Z4807 u76 76),Z1107,Z1107⟩,⟨(R (R Z1842 u4 4) u44 44),Z5457,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2671,Z6888,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z472 78),(R Z4019 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,Z5203,Z1288,Z1288⟩,⟨Z2042,(R Z5563 u120 120),Z2042,Z2042⟩,⟨(R u121 Z2952 121),Z7006,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4351,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1533 126),(R Z5277 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2323,(R Z5664 u100 100),Z2323,Z2323⟩,⟨(R Z3263 u125 125),Z7285,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u84 Z903 84),(R Z4595 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1656,(R Z5364 u107 107),Z1656,Z1656⟩,⟨(R u108 Z2499 108),(R Z5776 u120 120),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3524,Z7515,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7524 u28 28),(R u1 Z6 1)⟩,⟨Z909,(R Z4619 u107 107),Z909,Z909⟩,⟨(R u1 Z1666 1),Z5371,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z5786 u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3737,(R Z7736 u28 28),(R u7 Z303 7)⟩,⟨(R Z1128 u118 118),(R Z4815 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1894 u53 53),(R Z5464 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,Z6893,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z485 78),(R Z4043 u76 76),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2053,Z5572,Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z7013,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4371,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5284 u107 107),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2342 u125 125),(R (R Z5672 u100 100) u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3303 126),Z7298,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7590 u28 28),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),Z4667,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1720,Z5397,Z1720,Z1720⟩,⟨(R u54 Z2567 54),(R (R Z5808 u107 107) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3792,(R Z7761 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6923,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z547,(R Z4219 u107 107),Z547,Z547⟩,⟨Z1373,Z5227,Z1373,Z1373⟩,⟨(R u57 Z2097 57),(R Z5599 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z780 u14 14),Z4427,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1579,Z5305,Z1579,Z1579⟩,⟨Z2403,(R Z5696 u100 100),Z2403,Z2403⟩,⟨Z3373,Z7342,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7625,(R u65 Z66 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z4723 u120 120),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R Z1759 u100 100),(R Z5422 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2620,(R Z5836 u120 120),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z368 71),Z3858,Z7796,(R u71 Z368 71)⟩,⟨(R Z1207 u20 20),(R (R Z4871 u76 76) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1976 u118 118),(R Z5512 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2862 117),Z6962,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4260,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1425 84),(R Z5247 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2164 108),(R Z5624 u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3104,Z7193,Z3104,Z3104⟩⟩,⟨⟨(R u1 Z825 1),(R Z4489 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1598,Z5326,Z1598,Z1598⟩,⟨Z2437,(R Z5724 u107 107),Z2437,Z2437⟩,⟨Z3425,(R Z7424 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3691,(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z4782 u76 76),Z1070,Z1070⟩,⟨Z1803,Z5442,Z1803,Z1803⟩,⟨Z2658,(R Z5866 u120 120),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z4895 u76 76) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2016 71),Z5537,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2894 54),Z6986,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z701 78),Z4315,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1476,(R Z5265 u120 120),Z1476,Z1476⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z5651 u120 120),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7257,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z887 u20 20),Z4547,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1637,(R Z5349 u120 120),Z1637,Z1637⟩,⟨(R u108 Z2481 108),(R Z5751 u120 120),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3491,Z7481,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,Z7537,(R u1 Z13 1)⟩,⟨Z932,Z4628,Z932,Z932⟩,⟨(R u1 Z1675 1),Z5381,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3754,(R Z7741 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R Z4830 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1902,(R Z5470 u120 120),Z1902,Z1902⟩,⟨Z2694,Z6898,Z2694,Z2694⟩⟩,⟨⟨Z496,Z4192,Z496,Z496⟩,⟨Z1337,(R Z5213 u107 107),Z1337,Z1337⟩,⟨Z2071,(R Z5578 u120 120),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7019,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4384,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5289 u120 120),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R (R Z5678 u100 100) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,Z7314,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3613,(R Z7595 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1000 84),(R Z4681 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1729,Z5403,Z1729,Z1729⟩,⟨(R u54 Z2579 54),(R (R Z5815 u107 107) u120 120),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z337 7),Z3818,Z7771,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z4851 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1940 54),Z5494,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6936 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4228,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1379,(R Z5232 u120 120),Z1379,Z1379⟩,⟨(R u121 Z2115 121),Z5606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),(R Z7130 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z788 78),Z4439,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1583,Z5312,Z1583,Z1583⟩,⟨Z2411,(R Z5701 u100 100),Z2411,Z2411⟩,⟨Z3380,(R Z7357 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),(R Z4768 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1764 u100 100),Z5426,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2629,Z5841,Z2629,Z2629⟩⟩,⟨⟨(R u1 Z389 1),Z3862,Z7818,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R Z4877 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),(R Z5518 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2866 117),Z6969,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4275,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1433,(R Z5251 u100 100),Z1433,Z1433⟩,⟨(R u108 Z2177 108),(R Z5629 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3115,(R Z7217 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z847 65),(R Z4496 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1603,(R Z5331 u107 107),Z1603,Z1603⟩,⟨(R Z2449 u107 107),Z5730,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3439,(R Z7446 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3708,(R Z7696 u28 28),(R Z268 u14 14)⟩,⟨(R u54 Z1080 54),(R Z4794 u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5448 u100 100),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨Z2663,Z6030,Z2663,Z2663⟩⟩,⟨⟨Z443,(R Z3995 u76 76),Z443,Z443⟩,⟨(R u121 Z1271 121),Z5193,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z5546,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z6994 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z705,Z4327,Z705,Z705⟩,⟨Z1490,Z5269,Z1490,Z1490⟩,⟨Z2308,(R Z5656 u100 100),Z2308,Z2308⟩,⟨Z3254,Z7265,Z3254,Z3254⟩⟩,⟨⟨(R u84 Z892 84),Z4567,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1642,(R (R Z5354 u100 100) u107 107),Z1642,Z1642⟩,⟨(R u108 Z2487 108),(R Z5760 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3501,Z7503,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,Z7547,(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z4643,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5385 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5796 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3759,(R Z7746 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z4835 u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1911 117),(R Z5474 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6907 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z514,Z4200,Z514,Z514⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨(R Z2080 u120 120),(R Z5585 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,Z7025,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z751 71),Z4399,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1560,(R Z5295 u120 120),Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R Z5685 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7603,(R u1 Z42 1)⟩,⟨(R u84 Z1005 84),Z4687,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1738,(R Z5409 u120 120),Z1738,Z1738⟩,⟨Z2602,Z5822,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z344 7),Z3825,Z7779,(R u7 Z344 7)⟩,⟨Z1191,(R Z4857 u76 76),Z1191,Z1191⟩,⟨Z1952,(R Z5500 u120 120),Z1952,Z1952⟩,⟨Z2825,Z6950,Z2825,Z2825⟩⟩,⟨⟨(R Z620 u14 14),(R Z4241 u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1389,Z5236,Z1389,Z1389⟩,⟨(R u121 Z2128 121),Z5611,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z7140,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z800 78),Z4447,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1588,Z5316,Z1588,Z1588⟩,⟨Z2420,Z5710,Z2420,Z2420⟩,⟨Z3386,Z7365,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R Z7643 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4772 u76 76) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1770,Z5432,Z1770,Z1770⟩,⟨Z2637,(R Z5850 u120 120),Z2637,Z2637⟩⟩,⟨⟨(R u1 Z402 1),Z3868,Z7830,(R u1 Z402 1)⟩,⟨(R Z1232 u120 120),(R Z4883 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1995 7),(R (R Z5529 u100 100) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u54 Z2879 54),Z6975,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u78 Z683 78),Z4291,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,(R Z5256 u100 100),Z1447,Z1447⟩,⟨Z2207,Z5637,Z2207,Z2207⟩,⟨(R u126 Z3200 126),Z7243,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4515,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5337 u120 120),Z1614,Z1614⟩,⟨(R Z2453 u107 107),Z5736,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3447,(R Z7452 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3716,Z7707,(R u78 Z287 78)⟩,⟨(R u54 Z1089 54),(R (R Z4804 u76 76) u107 107),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1824,Z5454,Z1824,Z1824⟩,⟨Z2667,Z6885,Z2667,Z2667⟩⟩,⟨⟨(R Z461 u14 14),(R Z4011 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),Z5200,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2035,(R (R Z5556 u107 107) u120 120),Z2035,Z2035⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7002,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z714 7),Z4343,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u125 125),(R Z5274 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5661 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3259 u125 125),Z7276,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z899,Z4583,Z899,Z899⟩,⟨Z1653,(R (R Z5360 u100 100) u120 120),Z1653,Z1653⟩,⟨Z2495,Z5767,Z2495,Z2495⟩,⟨Z3517,Z7510,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7568 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z4651,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z5391,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z5802 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z3764,(R Z7752 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z4841 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1925,Z5481,Z1925,Z1925⟩,⟨(R u117 Z2764 117),Z6918,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4211,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1364 u28 28),Z5222,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2086 57),(R Z5593 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7036,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z775,Z4415,Z775,Z775⟩,⟨Z1569,(R Z5300 u120 120),Z1569,Z1569⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5690 u100 100) u120 120),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3337,Z7337,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7610,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z1009 84),(R Z4700 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1755,(R Z5416 u120 120),Z1755,Z1755⟩,⟨(R Z2611 u118 118),Z5827,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z364 71),Z3837,Z7788,(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R (R Z4865 u76 76) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1971 u118 118),(R Z5507 u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2842,Z6957,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z628 78),Z4248,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1393,Z5241,Z1393,Z1393⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5617 u107 107),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7178 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4467,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,Z5321,Z1592,Z1592⟩,⟨Z2429,(R Z5717 u107 107),Z2429,Z2429⟩,⟨Z3413,Z7390,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3672,(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4777 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,Z5436,Z1787,Z1787⟩,⟨Z2647,Z5856,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z422 65),Z3882,Z7852,(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z4889 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2007 71),(R Z5533 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z6981,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z692 78),(R Z4304 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5260,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),Z5642,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7252 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z869,Z4532,Z869,Z869⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5343 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5742,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3471,Z7463,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3722,Z7725,(R u78 Z291 78)⟩,⟨Z1108,(R Z4808 u76 76),Z1108,Z1108⟩,⟨(R (R Z1843 u4 4) u44 44),Z5458,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2672,Z6889,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z473 78),(R Z4023 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1296,(R Z5205 u120 120),Z1296,Z1296⟩,⟨Z2044,Z5565,Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z7007,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4359 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),(R Z5278 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,(R Z5666 u100 100),Z2332,Z2332⟩,⟨(R u126 Z3291 126),Z7286,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u84 Z904 84),(R Z4599 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1657,Z5365,Z1657,Z1657⟩,⟨Z2500,Z5777,Z2500,Z2500⟩,⟨Z3525,Z7517,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R Z7526 u28 28),(R u1 Z10 1)⟩,⟨Z910,Z4621,Z910,Z910⟩,⟨(R u1 Z1668 1),Z5372,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),(R Z5787 u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3739,(R Z7738 u28 28),(R u7 Z305 7)⟩,⟨Z1129,(R Z4820 u76 76),Z1129,Z1129⟩,⟨(R Z1897 u53 53),Z5465,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2683,Z6894,Z2683,Z2683⟩⟩,⟨⟨Z486,(R Z4044 u76 76),Z486,Z486⟩,⟨Z1317,(R Z5210 u100 100),Z1317,Z1317⟩,⟨Z2054,(R Z5574 u120 120),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z7014,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4375 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),Z5285,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2344 u125 125),(R (R Z5674 u100 100) u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3306 126),Z7301,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z4671,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨(R u54 Z2572 54),(R Z5809 u107 107),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3795,(R Z7762 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1169 71),(R (R Z4847 u76 76) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1934 54),Z5489,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6926,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4223,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1374,Z5228,Z1374,Z1374⟩,⟨(R u57 Z2099 57),Z5600,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),(R Z7118 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z782 u14 14),Z4431,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1580,Z5306,Z1580,Z1580⟩,⟨Z2404,(R Z5697 u100 100),Z2404,Z2404⟩,⟨Z3375,Z7347,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7626,(R u65 Z67 65)⟩,⟨(R u84 Z1014 84),(R Z4724 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1760 u100 100),Z5423,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2623,Z5837,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z369 71),Z3859,Z7798,(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z5514,Z1977,Z1977⟩,⟨(R u117 Z2863 117),Z6964,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z641,Z4263,Z641,Z641⟩,⟨Z1427,(R Z5248 u100 100),Z1427,Z1427⟩,⟨(R u108 Z2166 108),Z5625,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),Z7200,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4491 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1600,Z5327,Z1600,Z1600⟩,⟨Z2441,Z5725,Z2441,Z2441⟩,⟨Z3427,(R Z7434 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3692,(R Z7691 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4783 u76 76),Z1076,Z1076⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5443 u100 100),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨Z2660,(R Z5867 u120 120),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z431 65),(R Z3983 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z4897 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z5539 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6990,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z702 78),Z4316,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1484,Z5266,Z1484,Z1484⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z5652,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7258,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z888 u20 20),Z4551,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1638,Z5351,Z1638,Z1638⟩,⟨Z2482,Z5752,Z2482,Z2482⟩,⟨Z3495,Z7489,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z7539,(R u1 Z14 1)⟩,⟨Z935,Z4631,Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5382 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z5791 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3756,(R Z7742 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4831 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1903 117),Z5471,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u84 Z2696 84),Z6899,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z497,Z4195,Z497,Z497⟩,⟨Z1339,Z5214,Z1339,Z1339⟩,⟨(R (R Z2077 u100 100) u120 120),Z5579,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7020,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4387 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,⟨(R u126 Z2380 126),(R (R Z5679 u100 100) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,Z7320,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7596 u28 28),Z35⟩,⟨(R u84 (R u68 Z1002 68) 84),(R Z4683 u120 120),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1734,(R Z5405 u120 120),Z1734,Z1734⟩,⟨(R Z2584 u58 58),Z5817,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z3821,Z7773,(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z4852 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u54 Z1943 54),(R Z5496 u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6940,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z599,Z4231,Z599,Z599⟩,⟨Z1384,Z5233,Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z5607,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R Z7132 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z794,Z4440,Z794,Z794⟩,⟨Z1584,Z5313,Z1584,Z1584⟩,⟨Z2413,(R (R Z5705 u100 100) u120 120),Z2413,Z2413⟩,⟨Z3382,(R Z7359 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7634,(R u65 Z71 65)⟩,⟨Z1023,(R Z4769 u76 76),Z1023,Z1023⟩,⟨Z1765,(R Z5428 u120 120),Z1765,Z1765⟩,⟨Z2632,Z5842,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),Z3863,Z7820,(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),(R Z4878 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,Z6970,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z680 78),(R Z4279 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1435 84),(R Z5252 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2187,Z5631,Z2187,Z2187⟩,⟨(R u108 Z3116 108),Z7220,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4501 u100 100) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1604,Z5332,Z1604,Z1604⟩,⟨(R Z2450 u107 107),Z5731,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3443,(R Z7447 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3710,Z7700,(R Z269 u14 14)⟩,⟨Z1082,(R (R Z4796 u76 76) u120 120),Z1082,Z1082⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5449 u100 100),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2664,(R Z6410 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z450,(R Z3996 u76 76),Z450,Z450⟩,⟨(R u121 Z1274 121),(R Z5196 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R Z5548 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4331,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),Z5270,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,(R Z5657 u100 100),Z2310,Z2310⟩,⟨Z3255,Z7267,Z3255,Z3255⟩⟩,⟨⟨(R u84 Z894 84),Z4571,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1644,(R Z5355 u100 100),Z1644,Z1644⟩,⟨Z2488,Z5762,Z2488,Z2488⟩,⟨Z3503,Z7505,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7550,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z4644,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1698 65),(R (R Z5387 u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R Z5797 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R Z7747 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z4837 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1914 117),(R Z5475 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),Z6908,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z515,Z4203,Z515,Z515⟩,⟨Z1358,(R Z5219 u120 120),Z1358,Z1358⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5587 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3019 57),Z7026,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z758,Z4403,Z758,Z758⟩,⟨Z1562,Z5296,Z1562,Z1562⟩,⟨(R u126 Z2388 126),(R Z5686 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3327,(R Z7333 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7604,(R u1 Z43 1)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z4688,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨Z1743,Z5410,Z1743,Z1743⟩,⟨(R Z2607 u118 118),Z5823,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3830,Z7780,(R u71 (R u68 Z361 68) 71)⟩,⟨Z1196,(R Z4858 u76 76),Z1196,Z1196⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨Z2830,Z6952,Z2830,Z2830⟩⟩,⟨⟨(R Z621 u14 14),(R Z4243 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨(R Z2131 u107 107),(R Z5614 u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3069 u107 107),Z7143,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z804,Z4448,Z804,Z804⟩,⟨Z1589,Z5317,Z1589,Z1589⟩,⟨Z2423,Z5711,Z2423,Z2423⟩,⟨Z3388,Z7377,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),Z3663,(R Z7645 u28 28),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u117 Z1053 117),(R Z4773 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1771,Z5433,Z1771,Z1771⟩,⟨Z2640,(R Z5851 u120 120),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z415 65),Z3875,Z7831,(R u65 Z415 65)⟩,⟨Z1235,(R Z4884 u76 76),Z1235,Z1235⟩,⟨(R u7 Z1996 7),(R Z5530 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u54 Z2881 54),Z6976,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u78 Z684 78),Z4295,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1461,(R Z5257 u100 100),Z1461,Z1461⟩,⟨(R Z2210 u44 44),Z5638,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3202 126),(R Z7248 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4523,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5339,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z5737,Z2454,Z2454⟩,⟨Z3449,Z7456,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3718,Z7710,(R u78 Z288 78)⟩,⟨Z1103,(R Z4805 u76 76),Z1103,Z1103⟩,⟨Z1830,(R Z5455 u107 107),Z1830,Z1830⟩,⟨Z2668,Z6886,Z2668,Z2668⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4015 u76 76) u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),Z5201,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,(R Z5558 u107 107),Z2036,Z2036⟩,⟨(R u121 Z2949 121),Z7003,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4347,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z5275,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5662 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3260 u125 125),Z7277,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u84 Z901 84),Z4584,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1654,(R Z5361 u100 100),Z1654,Z1654⟩,⟨(R u108 Z2497 108),Z5768,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3519,(R Z7512 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),Z4652,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),Z5392,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2561 54),(R (R Z5804 u107 107) u120 120),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z326 71),Z3776,(R Z7753 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z4842 u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1927 54),Z5482,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4212,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1365 u28 28),(R Z5223 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z5595 u100 100) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7062,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z777,Z4416,Z777,Z777⟩,⟨Z1571,Z5301,Z1571,Z1571⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5691 u100 100),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3339,Z7338,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,Z7613,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z4703,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1756,(R Z5419 u100 100),Z1756,Z1756⟩,⟨(R Z2612 u118 118),(R Z5829 u120 120),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3840,Z7789,(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1204 u20 20),(R (R Z4868 u76 76) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5509 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2843,Z6958,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z629 78),Z4251,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1421,(R Z5244 u120 120),Z1421,Z1421⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5619 u107 107),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7179,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4471 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,Z5322,Z1594,Z1594⟩,⟨Z2430,(R Z5718 u107 107),Z2430,Z2430⟩,⟨Z3415,Z7391,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3686,(R Z7650 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4778 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨Z2652,(R Z5860 u120 120),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z4891 u76 76) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2010 71),Z5534,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R Z6982 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z693 78),Z4307,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5261,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5645,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3211,(R Z7254 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z873,Z4535,Z873,Z873⟩,⟨Z1633,Z5344,Z1633,Z1633⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5744 u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,Z7466,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z292,Z3724,(R Z7733 u28 28),Z292⟩,⟨(R Z1124 u118 118),(R (R Z4810 u76 76) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5461 u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2674,Z6890,Z2674,Z2674⟩⟩,⟨⟨Z476,(R Z4031 u76 76),Z476,Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5206,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2047,Z5566,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z7009,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4360 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5279 u107 107),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2334,(R Z5667 u100 100),Z2334,Z2334⟩,⟨(R u126 Z3293 126),Z7292,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z905 84),(R Z4601 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1658,Z5366,Z1658,Z1658⟩,⟨Z2504,Z5778,Z2504,Z2504⟩,⟨Z3545,Z7520,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35516 ok35516)
