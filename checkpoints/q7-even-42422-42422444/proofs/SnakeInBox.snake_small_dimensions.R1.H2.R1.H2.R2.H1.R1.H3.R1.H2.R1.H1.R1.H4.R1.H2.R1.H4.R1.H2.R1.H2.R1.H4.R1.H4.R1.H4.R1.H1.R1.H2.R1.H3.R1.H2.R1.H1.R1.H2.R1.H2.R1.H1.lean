import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 1008894837687255184) (lf 117655797940264) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1613961) (lf 1080992560946430042) (lf 1613961) (lf 1613961)) (node (lf 15504007335) (lf 8781541985277836836906) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 1053936877918584843) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 7896026217641687826484) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 7231844329804901122060) (lf 62127843418129) (lf 62127843418129)) (lf 62129856716849)) (node (node (lf 46731190542357) (lf 774702704831594520) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 918834385582129206) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 7010510428015306260502) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105581)) (node (node (lf 972865490711117960) (lf 128653330300956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1432179319744348190) (lf 8486457149184428113996) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6376087639) (lf 8191327230915257237530) (lf 6376087639) (lf 6376087639)) (lf 3227961))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 7527091331768779194412) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053954476615417994) (lf 1053968764695822438) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13355929156955920744490) (lf 7969930285327948841008) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8265060178308352278580) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 7453277316283856453644) (lf 132505178579089) (lf 132505178579089)) (lf 9445818464107209818288)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 8634085132875273601078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769369) (lf 7305766419586253045782) (lf 66526963769369) (lf 66526963769369)) (lf 3449251)) (node (node (lf 88521223397517) (lf 8855392004271011168284) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 7969876233336327274528) (lf 53332690018337) (lf 53332690018337)) (lf 3162443))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 6125057697579801018376) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 8191291225207982391364) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 983047) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 8634040095779488186420) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 8781370836397368541204) (lf 963886882651390098) (lf 963886882651390098)) (lf 1859763)) (node (node (lf 100615985504407) (lf 8634085116382599184408) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 128657088397396) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398212635) (lf 8781587010278994346006) (lf 51133398212635) (lf 51133398212635)) (lf 3326223)) (node (node (lf 4228112407) (lf 918828887084204072) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 1080980466318393428) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397715736690848) (lf 7969741127546529169444) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3473749))) (node (node (node (lf 1155211) (lf 327687) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 1026915279752085548) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (node (lf 7584211047) (lf 8781650089261079969866) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 1053965465221333003) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 8855473082258443518004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834291348) (lf 5903651740395191353366) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974935)) (node (node (lf 2214797333) (lf 810733700873879580) (lf 2214797333) (lf 2214797333)) (node (lf 8120508441) (lf 125359358771296) (lf 8120508441) (lf 8120508441)) (node (lf 6510321693) (lf 7305703371390492999706) (lf 6510321693) (lf 6510321693)) (lf 3326241)) (node (node (lf 53328528744465) (lf 15435874344) (lf 53328528744465) (lf 53328528744465)) (node (lf 13893165251) (lf 117655797973078) (lf 13893165251) (lf 13893165251)) (node (lf 8634112179769926238370) (lf 8781442903887011250214) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 125352379449384) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 8634103170363527299168) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870067985174806694) (lf 7969930282029413957674) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 12080701492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298487312) (lf 6272631652368769122316) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792527724592)) (node (node (lf 86321931657363) (lf 810731501850624024) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388627) (lf 918834387595395126) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 7969741119849947774998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1941725)) (node (node (lf 10537361555) (lf 918820091930968092) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 963882476483821644) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 7453232291282698944544) (lf 123710025162959) (lf 123710025162959)) (lf 3309887))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 819749698234925100) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1103500666968145956) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458493610) (lf 8781532989073698357310) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 15033171975) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 918833288083767348) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8855446076609906966672) (lf 8191264172823892541452) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 8265060162915189489688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 13690945612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272279) (lf 8781505945485701529622) (lf 15101272279) (lf 15101272279)) (lf 3227913)) (node (node (lf 720662262378037388) (lf 1080949679992815644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150469) (lf 8855473095452583051340) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738600517664) (lf 7969885240535582031904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3375437))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8633995055385167888428) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 6272640657369000624136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 7674755370644922777670) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 1026932871938015243) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1035926877187555380) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7674584206371291693076) (lf 48933972254741) (lf 48933972254741)) (lf 958565)) (node (node (lf 118209782210711) (lf 10469310492) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107986125593821334) (lf 123159664394326) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287955625001034) (lf 6493974574551758274586) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326231)) (node (node (lf 10805829783) (lf 94566053412904) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 8634085149367948017748) (lf 14295801989) (lf 14295801989)) (node (lf 7181475939) (lf 7969786163542802956324) (lf 7181475939) (lf 7181475939)) (lf 3424599))) (node (node (node (lf 1155085) (lf 112159514787880) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 8412724198492798189612) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 7231799293808627335180) (lf 14027448519) (lf 14027448519)) (lf 132507192090855)) (node (node (lf 1812127763) (lf 125352379449355) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027628) (lf 1080962874669400116) (lf 131953275027628) (lf 131953275027628)) (node (lf 48934106488855) (lf 8781343815899115896854) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 88520954929301) (lf 100066027552796) (lf 88520954929301) (lf 88520954929301)) (node (lf 12013887643) (lf 15033368672) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 7674728324857902694426) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 10625756950164750401552) (lf 954875276826345512) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503843527) (lf 8634112172065223917654) (lf 15503843527) (lf 15503843527)) (node (lf 13134604253569890156580) (lf 7969876236634862157862) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 128650914381864) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8855491120846208843872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974501) (lf 7969849220534656024624) (lf 1974501) (lf 1974501))) (node (node (lf 139275) (lf 1053941277911760948) (lf 139275) (lf 139275)) (node (lf 90673421238059478307602444) (lf 123157382692916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178595533) (lf 7453232280287582666764) (lf 132505178595533) (lf 132505178595533)) (lf 141303419363505)) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074931) (lf 8634031089679745056822) (lf 4094074931) (lf 4094074931)) (node (lf 66526426882133) (lf 7674611229068567592982) (lf 66526426882133) (lf 66526426882133)) (lf 210014640652350)) (node (node (lf 33537319477275) (lf 8633995046589074866204) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 1035940071327088716) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340830) (lf 7969786161343779700768) (lf 123160269340830) (lf 123160269340830)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 11543461932) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 7453115184498247565320) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 8191291221909447508030) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8412670159695316156468) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8191327223218675843084) (lf 5704933395) (lf 5704933395)) (lf 2023669)) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 3691405335) (lf 128656551526476) (lf 3691405335) (lf 3691405335)) (node (lf 123709622493337) (lf 8781532967083465801750) (lf 123709622493337) (lf 123709622493337)) (lf 3244301)) (node (node (lf 990879889489035404) (lf 8855446047466539712540) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 1080976068808933452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123709890896033) (lf 7969930276531855818784) (lf 123709890896033) (lf 123709890896033)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 1008889885857349643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 954857685043019820) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 7674593206973476683784) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 8191291226307494019142) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 1053958868151468043) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8412724202890844700724) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 7969786154746709934100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2007253)) (node (node (lf 7896026205551422750854) (lf 1026906483658653724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421721) (lf 131955757547606) (lf 3691421721) (lf 3691421721)) (node (lf 12765570287405265141786) (lf 8781370839695903424538) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293467)) (node (node (lf 12819095707) (lf 12214255656) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 7969930278730879074340) (lf 15772459235) (lf 15772459235)) (lf 3440987))) (node (node (node (lf 81000833945388945089052676) (lf 128652189450280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 8634103141776224976940) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7969669056758351577100) (lf 14966972619) (lf 14966972619)) (lf 131407411994831)) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (node (lf 131953275011216) (lf 12214550582) (lf 131953275011216) (lf 131953275011216)) (node (lf 103367511432038939215151126) (lf 7010483406417541988374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147481)) (node (node (lf 119307817394327) (lf 8412535038512355262492) (lf 119307817394327) (lf 119307817394327)) (node (lf 11946770586) (lf 128658296356966) (lf 11946770586) (lf 11946770586)) (node (lf 14832803997) (lf 7969885237237047148570) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 88521223381137) (lf 112158239719464) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489704943750) (lf 1035951066443415642) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676901) (lf 8781623047872106397734) (lf 15906676901) (lf 15906676901)) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 8633886968994110799916) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 8855491123045232099428) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 7969885249331675054128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 1008906381418037302) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 131953475846196) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 7453250294686092181516) (lf 16174948557) (lf 16174948557)) (lf 17248952529)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074917) (lf 1026920777310224438) (lf 4094074917) (lf 4094074917)) (node (lf 66526426882073) (lf 7305703369191469744150) (lf 66526426882073) (lf 66526426882073)) (lf 17248944352)) (node (node (lf 33537319477269) (lf 8265096193911231774748) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161600707) (lf 8486511192379956658252) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 7969849211738563002400) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 128654404042796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 7969669054559328321544) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 7969885260326791331908) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 954862085102796852) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8781325800401094754324) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 84023517546404981246148614) (lf 8265105198911463276568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7986405399) (lf 14227816532) (lf 7986405399) (lf 7986405399)) (node (lf 52233044189267) (lf 8781541974282720559126) (lf 52233044189267) (lf 52233044189267)) (lf 3211535)) (node (node (lf 6375612447) (lf 8855491083462813499420) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 963886876543598676) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005191888) (lf 8781623044573571514400) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342673))) (node (node (node (lf 106507) (lf 1053925882802143243) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 954857687056285740) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 7453250292487068925960) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 7969930299621600002122) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456905) (lf 125351037190155) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 1008905280631341108) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 7969930269934786052116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147495)) (node (node (lf 48930482233367) (lf 8633850931400998748188) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623129) (lf 15435874394) (lf 8120623129) (lf 8120623129)) (node (lf 6241869901) (lf 7305676349792728727578) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 14966841503) (lf 14362001448) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 8855491114249139077204) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 6494019617145101828134) (lf 15504007363) (lf 15504007363)) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 954857684640038923) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 8855491092258906521644) (lf 15772016811) (lf 15772016811)) (node (lf 16040845519) (lf 7453178237092054122508) (lf 16040845519) (lf 16040845519)) (lf 1080995317913600174)) (node (node (lf 14161240211) (lf 1053925882802274328) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (node (lf 122609976631495) (lf 8191075027137100775446) (lf 122609976631495) (lf 122609976631495)) (lf 892989)) (node (node (lf 7969714099905612644488) (lf 10469720092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094009373) (lf 15704457322) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 8781559990880253329434) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 725166411895472272) (lf 1080980466318344232) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14564335813) (lf 1080989262411497562) (lf 14564335813) (lf 14564335813)) (node (lf 61029808136231) (lf 7305793452179133595690) (lf 61029808136231) (lf 61029808136231)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 8053801000) (lf 1335331) (lf 1335331)) (node (lf 1777873) (lf 128650914381914) (lf 1777873) (lf 1777873)) (node (lf 16040911015) (lf 7674755355251759988778) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 1080958476085461003) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350187) (lf 8264961099116549947444) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716473473078771788) (lf 7453205258689818394636) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 62129722499121)) (node (node (lf 46732801155093) (lf 8633850929201975492632) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 8265060179407863906358) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 7231871356900223533078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105565)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 8634031101774372962380) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 8781623041275036631066) (lf 6376087631) (lf 6376087631)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 8412535047308448284716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053955576127045770) (lf 1080990362460094566) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164155175485482) (lf 8781587024572645507120) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 8412634130898297126964) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 7674737324360576057356) (lf 16175079633) (lf 16175079633)) (lf 974947)) (node (node (lf 117108525670533) (lf 10201530392) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8634103147273783115830) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 7674701301061115166742) (lf 123709622509781) (lf 123709622509781)) (lf 3482023)) (node (node (lf 86322065875085) (lf 954848890963263516) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8191237162221244547104) (lf 53332689952801) (lf 53332689952801)) (lf 3195211))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 918828888023990316) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 7453223270889304653832) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 8781587035567761784900) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 1106040) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 963869284357554228) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 7231862348601457147924) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 118208171548823) (lf 1008889887468552216) (lf 118208171548823) (lf 118208171548823)) (node (lf 855784546461073558) (lf 131955623329876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909905995) (lf 8191327228716233981974) (lf 52232909905995) (lf 52232909905995)) (lf 3211543)) (node (node (lf 6375596055) (lf 94564040146984) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 116556286345300) (lf 15369609413) (lf 15369609413)) (node (lf 9445746396616225063072) (lf 7453250307880231714852) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3490133))) (node (node (node (lf 1269899) (lf 1105960) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 1053936877918961708) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 7449960551) (lf 8191327260602071187536) (lf 7449960551) (lf 7449960551))) (node (node (lf 7674638256168252833928) (lf 123153356161035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030849709) (lf 1035926878395613236) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 6493947550754970746902) (lf 1761367) (lf 1761367)) (lf 974903)) (node (node (lf 2214797321) (lf 8264952078723155656732) (lf 2214797321) (lf 2214797321)) (node (lf 1405189058061565976) (lf 126458870415456) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6241820749) (lf 7674638252865355120666) (lf 6241820749) (lf 6241820749)) (lf 3457315)) (node (node (lf 10625473221738958618640) (lf 15704342568) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430036163) (lf 8486511197877514797142) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 7305766428382346068006) (lf 1876069) (lf 1876069)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1080990361923141672) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8855464099248444571744) (lf 1663051) (lf 1663051)) (node (lf 16175128805) (lf 8191291210914331230250) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046280383705464964) (lf 12080021515) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078771728) (lf 7453223273088327909388) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16175194349)) (node (node (lf 99516071190675) (lf 8264952076524132401176) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 954863182601158710) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 6494019608349008805910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140753864851676)) (node (node (lf 711654513434574986) (lf 8265060165114212745244) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 8634040108973627719756) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 7969741125347505913888) (lf 123710025162911) (lf 123710025162911)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 112161729380396) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 792724801734443046) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 7969885257028256448574) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 15033491552) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 7896161325630509187124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 7969930265536739541004) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 7822122132367603810436) (lf 8412634115505134338072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152566636692) (lf 123158993305676) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709622509721) (lf 7305793441184017317910) (lf 123709622509721) (lf 123709622509721)) (lf 3260681)) (node (node (lf 990879889489084564) (lf 85769960767516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 1035940072535146572) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600452128) (lf 7674755349754201849888) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457357))) (node (node (node (lf 1368199) (lf 10201686040) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 8855355984270085161004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132620) (lf 6494001586253917896712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 7969903275824812474438) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 1053954470104891403) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1053941275965472820) (lf 12819226795) (lf 12819226795)) (node (lf 51132995510293) (lf 8191093040436098662420) (lf 51132995510293) (lf 51132995510293)) (lf 958549)) (node (node (lf 6715326495144419672198) (lf 918820090991149084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 125358687682646) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765570287955625000986) (lf 7010483408616565243930) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195163)) (node (node (lf 12819112095) (lf 12080021544) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 8855446078252865290324) (lf 15369543813) (lf 15369543813)) (node (lf 7181492323) (lf 8191147092427720228900) (lf 7181492323) (lf 7181492323)) (lf 3490135))) (node (node (node (lf 42334217707533) (lf 116557561364520) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468587) (lf 8634085127377715462188) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 7305586270103599759372) (lf 14966989007) (lf 14966989007)) (lf 132507192090831)) (node (node (lf 3422773267) (lf 1080992560946429963) (lf 3422773267) (lf 3422773267)) (node (lf 1080961229026328720) (lf 112162400469046) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641470535) (lf 6125039690877872898070) (lf 52232641470535) (lf 52232641470535)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 7527091322972686172188) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752142506) (lf 128658162139236) (lf 12752142506) (lf 12752142506)) (node (lf 15101305037) (lf 8781532969282489057306) (lf 15101305037) (lf 15101305037)) (lf 3506477)) (node (node (lf 88521357631641) (lf 1008918473160097832) (lf 88521357631641) (lf 88521357631641)) (node (lf 15503909063) (lf 8855473100950141190230) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 7969885243834116915238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1053965466160939104) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108011748) (lf 7969876242132420296752) (lf 16108011748) (lf 16108011748))) (node (node (lf 385041) (lf 12214255623) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 125356405981236) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 7969741114352389636108) (lf 15101206735) (lf 15101206735)) (lf 16175177937)) (node (node (lf 117110136283283) (lf 116558433779736) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 954863184614424630) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 8781415873493153955862) (lf 48934106603545) (lf 48934106603545)) (lf 210014640521278)) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1053954470105006156) (lf 14161584323) (lf 14161584323)) (node (lf 123160269275294) (lf 8191147090228696973344) (lf 123160269275294) (lf 123160269275294)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947084) (lf 5903633718300100444168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742821) (lf 8191327250706466537534) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433735) (lf 15301640203) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8486457135990288580660) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8781623033578455236620) (lf 6107619411) (lf 6107619411)) (lf 2007267)) (node (node (lf 47832447000599) (lf 8265096191712208519192) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309031) (lf 131955086458956) (lf 4228309031) (lf 4228309031)) (node (lf 14564368537) (lf 7453376400973216923670) (lf 14564368537) (lf 14564368537)) (lf 3260685)) (node (node (lf 2214846491) (lf 1008892086491807772) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 963886874530332756) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 141302345441489) (lf 8191291205416773091360) (lf 141302345441489) (lf 141302345441489)) (lf 3244369))) (node (node (node (lf 10268778629) (lf 1008889888743620632) (lf 10268778629) (lf 10268778629)) (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 7969741112153366380552) (lf 5436465227) (lf 5436465227)) (node (lf 15906676941) (lf 8781587036667273412678) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 1080980466318344203) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8486511179185817124916) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 8781505944386189901844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007221)) (node (node (lf 1253401) (lf 1053928081825529884) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 14362280022) (lf 8120623157) (lf 8120623157)) (node (lf 1810525) (lf 7453223280784909303834) (lf 1810525) (lf 1810525)) (lf 3326235)) (node (node (lf 14966579355) (lf 100063611633704) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1026937271326900308) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 8191291207615796346916) (lf 15369789635) (lf 15369789635)) (lf 3473755))) (node (node (node (lf 81000834017446539126980612) (lf 131948911853579) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 8855464070661142249516) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 8781325796003048243212) (lf 16040714443) (lf 16040714443)) (lf 131407411994799)) (node (node (lf 14161191059) (lf 10200875032) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 7305631311597431685142) (lf 119311441748119) (lf 119311441748119)) (lf 1693419988264583256)) (node (node (lf 88520954912905) (lf 112160655638556) (lf 88520954912905) (lf 88520954912905)) (node (lf 104465551409306) (lf 131956831289446) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832738461) (lf 8781541976481743814682) (lf 14832738461) (lf 14832738461)) (lf 3309873)) (node (node (lf 123705863938201) (lf 963886874261880872) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630405) (lf 1053965465221333082) (lf 1630405) (lf 1630405)) (node (lf 15369543845) (lf 7305703380186586021930) (lf 15369543845) (lf 15369543845)) (lf 3408231)))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 8855247897879028072492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1053967665184194660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355938164705535475786) (lf 8191246178216592326704) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385055) (lf 13691314252) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 12080578612) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432081) (lf 7674611223571009454092) (lf 14027432081) (lf 14027432081)) (lf 17248952497)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074901) (lf 1080963973643976758) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769429) (lf 7674638250666331865110) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 8412670146501176623132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 8634085144969901506636) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051161) (lf 8191210140623480274976) (lf 53332690051161) (lf 53332690051161)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 131952938975276) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724082829) (lf 8191029983444245594120) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 8781541999571487998020) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695919) (lf 15704342539) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 963869282344288308) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8781343814799604269076) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 84023517546408279848181766) (lf 963853891194765336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841255) (lf 123159530176596) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189259) (lf 7674755344256643710998) (lf 52233044189259) (lf 52233044189259)) (lf 3244303)) (node (node (lf 2080595991) (lf 1053928082765594652) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1008922871206723668) (lf 117111747289283) (lf 117111747289283)) (node (lf 8302034753247350751392) (lf 6494001601647080685604) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375445))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 963864884297777196) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 7453277314084833198088) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8781587038866296668234) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 128649974726667) (lf 14026940553) (lf 14026940553)) (node (lf 62125695639569) (lf 8634103146174271488052) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406036) (lf 8191291198819703324692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147479)) (node (node (lf 1677910025) (lf 98966515908636) (lf 1677910025) (lf 1677910025)) (node (lf 3557105689) (lf 15704342618) (lf 3557105689) (lf 3557105689)) (node (lf 6241869853) (lf 7453250302382673575962) (lf 6241869853) (lf 6241869853)) (lf 3178785)) (node (node (lf 1318945) (lf 737320) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1053958869091172436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 7010555472807673069606) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 94564040146955) (lf 112710479126669) (lf 112710479126669)) (node (lf 15771984035) (lf 1053936878858616876) (lf 15771984035) (lf 15771984035)) (node (lf 8781650092566125297862) (lf 7674539165976971395084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317645164718)) (node (node (lf 7748434236364146507923) (lf 83570937102360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289650596080848748562) (lf 131953610063926) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 122609976631447) (lf 8781370837496880168982) (lf 122609976631447) (lf 122609976631447)) (lf 761917)) (node (node (lf 972865490711134356) (lf 123155772080156) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1423171020843745308) (lf 16107110512) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 6510338139) (lf 7969930273233320935450) (lf 6510338139) (lf 6510338139)) (lf 3391797)) (node (node (lf 1008894837821505688) (lf 116556286296104) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1712325) (lf 125352379449434) (lf 1712325) (lf 1712325)) (node (lf 13208400242012121219142) (lf 8781532978078582079530) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391851))))) (node (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 1053967664244621352) (lf 3422904355) (lf 3422904355)) (node (lf 1712265) (lf 131949449314394) (lf 1712265) (lf 1712265)) (node (lf 16577781927) (lf 7969903260431649685546) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 819754097288069172) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124898341) (lf 8855256909476329340980) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396644407632502292496) (lf 7674566187574735667212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1657386792662171728)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499315) (lf 8633995060882726027318) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571222) (lf 7305658333195195957270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007277)) (node (node (lf 10404098780955983101962) (lf 10469965852) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 8855392030659290234956) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 8781650062872800903194) (lf 6376087583) (lf 6376087583)) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 8633895976193365557292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1080992561483350122) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690250) (lf 8191327243009885143088) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 1106010) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 8633995059783214399540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 8781541968785162420236) (lf 15101206673) (lf 15101206673)) (lf 974931)) (node (node (lf 117110136348821) (lf 7822338305145354944536) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751396) (lf 116561923440716) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 7969849206241004863510) (lf 14564384981) (lf 14564384981)) (lf 3514795)) (node (node (lf 121506572230805) (lf 1008892084881145884) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042086981) (lf 1026932873280389196) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332287299617) (lf 8781532972581023940640) (lf 53332287299617) (lf 53332287299617)) (lf 3244363))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 8265060173910305767468) (lf 100617059360931) (lf 100617059360931)) (node (lf 8707854109071898132676) (lf 7674584199774221926408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177963) (lf 8191327254005001420868) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 983051) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 1008905279020679220) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 7305649324896429572116) (lf 48933972369477) (lf 48933972369477)) (lf 1108019663920054450)) (node (node (lf 118209782161559) (lf 1035911485232824344) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 14228062292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 8781623039076013375510) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 6375858207) (lf 1053936877918584872) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 8412724220483030745172) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 7969759141945038684196) (lf 1859683) (lf 1859683)) (lf 3359063))) (node (node (node (lf 1400971) (lf 327691) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1080958476085837868) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8781316788803793485836) (lf 7449862223) (lf 7449862223)) (node (lf 7449960527) (lf 8781623070961850581072) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 1053967664244621323) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 8855491096656953032756) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721043) (lf 7010456384819777716246) (lf 52232775721043) (lf 52232775721043)) (lf 7986798647)) (node (node (lf 5972959257) (lf 8412526031313100505116) (lf 5972959257) (lf 5972959257)) (node (lf 12819259563) (lf 128657893703776) (lf 12819259563) (lf 12819259563)) (node (lf 6241820701) (lf 7969786158045244817434) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 87046200935750735069642768) (lf 16107044904) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 8634085150467459645526) (lf 15503777987) (lf 15503777987)) (node (lf 13134604257418382426180) (lf 7453340380972290916390) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 126451891093544) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1026943868396666976) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892581) (lf 8781623050071129653290) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 12080734260) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448525) (lf 7969732107153134878732) (lf 14027448525) (lf 14027448525)) (lf 17248952559)) (node (node (lf 117108257235091) (lf 8486313005409049673752) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466515) (lf 8265096208204882935862) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 7010528442413815775254) (lf 1777753) (lf 1777753)) (lf 7449862207)) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 8855401037858544992332) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 7453250305681208459296) (lf 123160269340878) (lf 123160269340878)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 51132727140421) (lf 999895882152001584) (lf 51132727140421) (lf 51132727140421)) (node (lf 1071985919098699946) (lf 8781541996272953114686) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 15033171979) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 954862083089530932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 8191291194421656813580) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 7822230218758660702340) (lf 8633995044390051610648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 125358016593996) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 7453367393773962166294) (lf 14564384921) (lf 14564384921)) (lf 3178765)) (node (node (lf 990879889489084556) (lf 8412724189696705167388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868503918561476612) (lf 8855491109851092566092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944727638820388896) (lf 7969903254934091546656) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490125))) (node (node (node (lf 1630343) (lf 918817896196046872) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 918828890037256236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 7010510420318724866056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 8781560015069509140550) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1080976068271767563) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 1080962874132348980) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 7453232284685629177876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958517)) (node (node (lf 7895918115861830975622) (lf 954848888546983964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 126458199326806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 7674566195271317061658) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244315)) (node (node (lf 14966595743) (lf 98962086723624) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1008922872817385556) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459491) (lf 7453340379872779288612) (lf 7181459491) (lf 7181459491)) (lf 3359067))) (node (node (node (lf 42334217805837) (lf 125351036780555) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 8855446056262632734764) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 7453160222693544607756) (lf 16040730831) (lf 16040730831)) (lf 132507192090799)) (node (node (lf 10134659219) (lf 128650914381831) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 116560447045686) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 6272613643467817746454) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871)) (node (node (lf 119307280507029) (lf 7822239228152575868956) (lf 119307280507029) (lf 119307280507029)) (node (lf 12752142490) (lf 131956697071716) (lf 12752142490) (lf 12752142490)) (node (lf 15101304989) (lf 7453376403172240179226) (lf 15101304989) (lf 15101304989)) (lf 3522861)) (node (node (lf 123705863954589) (lf 1035940071326973992) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023044291) (lf 1035945570093285462) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382180388) (lf 7969930279830390702118) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 7527082324569524437036) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1080987063925211232) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084387) (lf 8781532981377116962864) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 253963) (lf 12214919222) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 126455917625396) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 7231889365801174908940) (lf 132506252353743) (lf 132506252353743)) (lf 16175177905)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187605) (lf 963870381855916086) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 7010555464011580047382) (lf 66526963769431) (lf 66526963769431)) (lf 210014103650366)) (node (node (lf 33537051025429) (lf 918820093944234012) (lf 33537051025429) (lf 33537051025429)) (node (lf 15235326147) (lf 1080976068271882316) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 8781442900588476366880) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 125355869110316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100344827939107644646129676) (lf 6124994647185017716744) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 8781623061066245931070) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695879) (lf 15436144742) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 8634031088580233429044) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 6493929535256949604372) (lf 6107586579) (lf 6107586579)) (lf 2007251)) (node (node (lf 84022336846697872777953286) (lf 954846691940007960) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309015) (lf 13691191372) (lf 4228309015) (lf 4228309015)) (node (lf 15101272217) (lf 7674737329858134196246) (lf 15101272217) (lf 15101272217)) (lf 3326221)) (node (node (lf 2214846487) (lf 8634103132980131954716) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 8265105231896812109908) (lf 13758931139) (lf 13758931139)) (node (lf 141302345441441) (lf 8781587015776552484896) (lf 141302345441441) (lf 141302345441441)) (lf 3260753))) (node (node (node (lf 10268844169) (lf 1026904284635267083) (lf 10268844169) (lf 10268844169)) (node (lf 22542605918217) (lf 8634031084182186917932) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (node (lf 15906676909) (lf 8191327255104513048646) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1053959967663112203) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 8634085131775761973300) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8781541973183208931348) (lf 117112149942421) (lf 117112149942421)) (lf 2023543)) (node (node (lf 18143619768341) (lf 85769960357916) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691323417) (lf 15033172058) (lf 3691323417) (lf 3691323417)) (node (lf 6510321755) (lf 7969732114849716273178) (lf 6510321755) (lf 6510321755)) (lf 3375389)) (node (node (lf 12819095703) (lf 13690830888) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 8634112170965712289876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 8191327236412815376420) (lf 15369789603) (lf 15369789603)) (lf 3490139))) (node (node (node (lf 81000834017453136398098442) (lf 11543085067) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452195) (lf 1026915281094344748) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (lf 1080995317913796814)) (node (node (lf 10403111059) (lf 963853888912687128) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 7674566193072293806102) (lf 122610110881943) (lf 122610110881943)) (lf 958525)) (node (node (lf 119307817394325) (lf 116558702215196) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074925) (lf 15436021862) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 7674755346455666966554) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326257)) (node (node (lf 123705863938193) (lf 1008922871206674472) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777863) (lf 123153356161114) (lf 1777863) (lf 1777863)) (node (lf 9003074083391570215076) (lf 7453277332776530870314) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424615)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 810742498980167724) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 1080989262948466788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355938164705535475754) (lf 8781541988576371720240) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647215) (lf 13690830859) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 7822338320538517733428) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 8191120057635816423436) (lf 132506252353741) (lf 132506252353741)) (lf 16174948529)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 100063611928630) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332377) (lf 7969786155846221561878) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 8486457122796149047324) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 8855446073854818779212) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051153) (lf 7453367399271520305184) (lf 53332690051153) (lf 53332690051153)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 11543707692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 7969714090555602108424) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7969903274725300846660) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574581133446) (lf 16107233392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 8265105214304626065460) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 7674566191972782178324) (lf 14430134467) (lf 14430134467)) (lf 2023603)) (node (node (lf 84023517546408279781031942) (lf 1008889885857890328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189211) (lf 7969930271034297679894) (lf 52233044189211) (lf 52233044189211)) (lf 3260687)) (node (node (lf 4228112411) (lf 1080949680529866780) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1035944469373599828) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005191840) (lf 7453232293481722200100) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391829))) (node (node (node (lf 352267) (lf 819740903416971292) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 8634040091381441675308) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 7969786148149640167432) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 8191327257303536304202) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 131948912263179) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 8855464075059188760628) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 8781587009179482718228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147447)) (node (node (lf 5972893719) (lf 7527082315773431414812) (lf 5972893719) (lf 5972893719)) (node (lf 8120606761) (lf 16107044954) (lf 8120606761) (lf 8120606761)) (node (lf 6510321749) (lf 7674611231267590848538) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 53328528793625) (lf 15033172008) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736550504384708614) (lf 1080980466855444564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772442819) (lf 7453277330577507614758) (lf 15772442819) (lf 15772442819)) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 1008900880973791243) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 1080958476622889004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8781343810401557757964) (lf 1712209) (lf 1712209)) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 12214796342) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 7969732112650693017622) (lf 118211661586583) (lf 118211661586583)) (lf 1711431637323710524)) (node (node (lf 972861642219094152) (lf 125354795368476) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 954875277229064268) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8191291202118238208026) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 1008894837821505680) (lf 1008923970718318632) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777861) (lf 1080990361923141722) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219110) (lf 7674737340853250474026) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003))))) (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 1080989262411497512) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1777801) (lf 8486529217773582450784) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 8191264189316566958122) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 12080021511) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 819754096281436212) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 8781370831999322030092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1657386792662171696)) (node (node (lf 46732801122309) (lf 7896017195049270280216) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 8855355989767643299894) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 7674593214670058078230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007261)) (node (node (lf 10671595675) (lf 7822338307344378200092) (lf 10671595675) (lf 10671595675)) (node (lf 105015575691422) (lf 954875279242330188) (lf 105015575691422) (lf 105015575691422)) (node (lf 105784551419033653416149022) (lf 7453223284083444187168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 8855256905078282829868) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 792710508083281932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690218) (lf 8781623053369664536624) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 737291) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 8855355988668131672116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 7969903243938975268876) (lf 132506252353681) (lf 132506252353681)) (lf 974899)) (node (node (lf 117110136283269) (lf 918817892907712536) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 117661435084876) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441764505) (lf 8191210135125922136086) (lf 119311441764505) (lf 119311441764505)) (lf 3383707)) (node (node (lf 88521223348365) (lf 1053928081825939484) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412128261) (lf 8634112166567665778764) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944728738600517712) (lf 7674737335355692335136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342667))) (node (node (node (lf 1122439) (lf 3506559) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8412634126500250615852) (lf 127005875298467) (lf 127005875298467)) (node (lf 8117504253868195217548) (lf 7969732104954111623176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726117) (lf 8781623064364780814404) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 1138808) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 1026919677798596660) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 7453223277486374420500) (lf 51133264076869) (lf 51133264076869)) (lf 991349)) (node (node (lf 118209782145171) (lf 1053925883742339096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 14362034262) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 50033349713947) (lf 8781650060673777647638) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 10805829787) (lf 1080958476085461032) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 8486511196778003169364) (lf 15369674949) (lf 15369674949)) (node (lf 6913040483) (lf 7453277329477995986980) (lf 6913040483) (lf 6913040483)) (lf 3408215))) (node (node (node (lf 1663115) (lf 1138728) (lf 1663115) (lf 1663115)) (node (lf 58827026571307) (lf 94566053789740) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 5903633720499123699724) (lf 14027448523) (lf 14027448523)) (node (lf 7449960495) (lf 8781650096957661364312) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 1080989262411497483) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 1053941276905127988) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 7674539171474529533974) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575)) (node (node (lf 5972893705) (lf 8855247889082935050268) (lf 5972893705) (lf 5972893705)) (node (lf 12819194011) (lf 131956428636256) (lf 12819194011) (lf 12819194011)) (node (lf 6241755165) (lf 7305793443383040573466) (lf 6241755165) (lf 6241755165)) (lf 3375405)) (node (node (lf 10625756950164884619280) (lf 983080) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14430101703) (lf 1008923972329013334) (lf 14430101703) (lf 14430101703)) (node (lf 13134604257418382426148) (lf 7969849215037097885734) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1080992560946429992) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1035951067651424352) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974503) (lf 7305766433879904206896) (lf 1974503) (lf 1974503))) (node (node (lf 7527046286980775231620) (lf 1035926879402246196) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 12080332852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085573325) (lf 8191093036038052151308) (lf 123709085573325) (lf 123709085573325)) (lf 16175194289)) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 8412670160794827784246) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 7305676347593705472022) (lf 53332287348821) (lf 53332287348821)) (lf 210014640652382)) (node (node (lf 18143888236557) (lf 8486421093999130017820) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1008918473160212556) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926440472734) (lf 7305703374689027883040) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162629) (lf 1103503968992739416) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7969930293024530235454) (lf 1941613) (lf 1941613))) (node (node (lf 1695883) (lf 15301640199) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8265096207105371308084) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8781587004781436207116) (lf 6107603027) (lf 6107603027)) (lf 13651122103079349665842)) (node (node (lf 7822230220957683957892) (lf 918817894920978456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309043) (lf 126457528238156) (lf 4228309043) (lf 4228309043)) (node (lf 15101272277) (lf 7674728322658879438870) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 990878240020267148) (lf 8634085118581622439964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940561512599404548) (lf 1053954471044661324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490593) (lf 8781559994178788212768) (lf 141302345490593) (lf 141302345490593)) (lf 3178833))) (node (node (node (lf 79790579942186610048679940) (lf 954846693215076376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 7896161321232462676012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 7453232278088559411208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 7969930297422576746566) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 1008922871206674443) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 98964100300852) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 7453250299084138692628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007269)) (node (node (lf 7896026205551489900678) (lf 1008892084880736284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421737) (lf 128657222615126) (lf 3691421737) (lf 3691421737)) (node (lf 12765561280206010400794) (lf 8191075029336124031002) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277083)) (node (node (lf 10671579287) (lf 98964099989544) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 7969903257133114802212) (lf 15504023779) (lf 15504023779)) (lf 3391835))) (node (node (node (lf 80999653353768227677749252) (lf 125353654517800) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 1008900882584829996) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 7674521151578461880332) (lf 13893198023) (lf 13893198023)) (lf 132507192058031)) (node (node (lf 10403094675) (lf 128650914381835) (lf 10403094675) (lf 10403094675)) (node (lf 131953275027600) (lf 117659958689846) (lf 131953275027600) (lf 131953275027600)) (node (lf 103367511432038939215151174) (lf 6493974572352735019030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135805122822326)) (node (node (lf 88520954929289) (lf 819740900128636956) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752076954) (lf 15301804132) (lf 12752076954) (lf 12752076954)) (node (lf 14832804045) (lf 7674737332057157451802) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 123705863954585) (lf 1080976068271767592) (lf 123705863954585) (lf 123705863954585)) (node (lf 127008023109831) (lf 1053959968602800214) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676963) (lf 8191327237512327004198) (lf 15906676963) (lf 15906676963)) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 8412526040109193527340) (lf 12013887651) (lf 12013887651)) (node (lf 129206509478091) (lf 1035953266674679908) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076801099) (lf 7674737344151785357360) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 12214255627) (lf 385035) (lf 385035)) (node (lf 130304007577771) (lf 128654940913716) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206733) (lf 7305676342096147333132) (lf 15101206733) (lf 15101206733)) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 10201284632) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834773) (lf 1008906378532306998) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 7231916392896497319958) (lf 53332287348761) (lf 53332287348761)) (lf 17248952545)) (node (node (lf 33537051025421) (lf 954848888949997596) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 112158239834188) (lf 13624729795) (lf 13624729795)) (node (lf 122609909481630) (lf 7674701306558673305632) (lf 122609909481630) (lf 122609909481630)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 126455380754476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082885) (lf 6493929528659879837704) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 7674737355146901635140) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8855392017465150701620) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 7674521155976508391444) (lf 14430150867) (lf 14430150867)) (lf 2007219)) (node (node (lf 84023517438318590189256710) (lf 963853889181499416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691307031) (lf 117661971955796) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905638552) (lf 7969885235038023893014) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162383)) (node (node (lf 4228128799) (lf 8855464061865049227292) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 8634040113371674230868) (lf 14295802051) (lf 14295802051)) (node (lf 141302345375905) (lf 8191327234213792120864) (lf 141302345375905) (lf 141302345375905)) (lf 3293521))) (node (node (node (lf 684626317392527492) (lf 1026904287253135384) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288670247) (lf 8855392013067104190508) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 6494019600652427411464) (lf 6376005711) (lf 6376005711)) (node (lf 15906480301) (lf 8781623065464292442182) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 123151745499147) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688745) (lf 8855446060660679245876) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311307415701) (lf 8191264177221939052564) (lf 119311307415701) (lf 119311307415701)) (lf 991351)) (node (node (lf 2214797335) (lf 94568469331996) (lf 2214797335) (lf 2214797335)) (node (lf 8120623145) (lf 15301640282) (lf 8120623145) (lf 8120623145)) (node (lf 6241869909) (lf 7453232287984164061210) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 14966579351) (lf 14227767336) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1035944470581657684) (lf 1630279) (lf 1630279)) (node (lf 15772475619) (lf 8781623046772594769956) (lf 15772475619) (lf 15772475619)) (lf 3293535))) (node (node (node (lf 86321394720901) (lf 918828887084204043) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361715875) (lf 1035922480349102124) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 7305604284502109274124) (lf 16040714439) (lf 16040714439)) (lf 1080995317913796782)) (node (node (lf 14161207443) (lf 1008889885857480728) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415255) (lf 7969714098252183502870) (lf 135804250415255) (lf 135804250415255)) (lf 893021)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074909) (lf 131957099724906) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 7969903251635556663322) (lf 1826911) (lf 1826911)) (lf 3309875)) (node (node (lf 123705863905425) (lf 1026937269984591912) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630345) (lf 1053967664244621402) (lf 1630345) (lf 1630345)) (node (lf 1892455) (lf 7969786166841337839658) (lf 1892455) (lf 1892455)) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053955576194228362) (lf 8855491124144743727206) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13355938164705535279146) (lf 7969903263730184568880) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81605370723245044590002182) (lf 14228185172) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 918833286070501428) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 7305703363693911605260) (lf 123709085556881) (lf 123709085556881)) (lf 141303419117745)) (node (node (lf 117110136316053) (lf 128653061865496) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 8412724203990356328502) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 8781442895090918227990) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 88521223397525) (lf 8634031075386093895708) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1008918474770874444) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 7674728328156437577760) (lf 53332690018385) (lf 53332690018385)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682631049348) (lf 7822338316140471222316) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793849485) (lf 8191075019440519381000) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 7969930296323065118788) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 16107044875) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 8486466143189543338036) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 8191075026037589147668) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 100615582834835) (lf 1053925882802683928) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 126458065109076) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398278219) (lf 8191291199919214952470) (lf 51133398278219) (lf 51133398278219)) (lf 3293455)) (node (node (lf 6375596059) (lf 11543085096) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1053958868151517268) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005126304) (lf 7674593222366639472676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424597))) (node (node (node (lf 614411) (lf 94560953106443) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 963864886311043116) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 8781442887394336833544) (lf 7449731147) (lf 7449731147)) (node (lf 7584211051) (lf 8781623067663315697738) (lf 7584211051) (lf 7584211051))) (node (node (lf 14027071633) (lf 1026943867054456843) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 1026919679140855860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 8781623037976501747732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974951)) (node (node (lf 18143619751945) (lf 7822230220953321111580) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120606745) (lf 983130) (lf 8120606745) (lf 8120606745)) (node (lf 6510321741) (lf 7969759136447480545306) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 53328528777241) (lf 15301640232) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504854511622) (lf 1035945568885227606) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772442787) (lf 7969786164642314584102) (lf 15772442787) (lf 15772442787)) (lf 3473761))) (node (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 6272613637970259607564) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 46732801122323) (lf 7895981166252251250712) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482931) (lf 7822338321638029361206) (lf 1482931) (lf 1482931)) (node (lf 135804116066455) (lf 6494001593950499291158) (lf 135804116066455) (lf 135804116066455)) (lf 2105589)) (node (node (lf 972865490711134344) (lf 126454307012636) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309039) (lf 8265096220299510841420) (lf 4228309039) (lf 4228309039)) (node (lf 53332690001951) (lf 8781587012478017601562) (lf 53332690001951) (lf 53332690001951)) (lf 3522869)) (node (node (lf 1008894837821472912) (lf 1026938369496236072) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564237449) (lf 126451891093594) (lf 14564237449) (lf 14564237449)) (node (lf 13208400238163494748198) (lf 7969885246033140170794) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p29603 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c3e547c38fc61f0a3d6c7e30f591d5e3f18756840f203c10347f7901e1ffa3f8c80f0fed1eae40787aa8fd7203c3f5471d907e1c723ecc83f0ff11ee641f87f08f171e2c3dc437b8fb20dea17dc7d905f51d7e402875e8e3720b438d4791905a1e4237ec83b0df9206e41c86fc903320c437e4813905e1bf23c1c8370df91dde41a86fc8d5f206c357476390321aba38ec8130d5d0dee3c1837a85f71ddc17d42078ec6081a004c71d00111c6e38d8008818f031c0208f189ecb06f415c83809dfb03a40218efc9d9f15c47674f63819e00b477d416f808e05ba761c0651d85106e033841a811f0184047408b80c2022a194c6d30651092e025824a883b019c20e442180ce1082127c04b049d0936025824c84fb019413e44db8da2136a0a5c0490295053e024814e82a301240a8408980c20222043c061010d0236030808c829b01240a645f58d9e17d2270c6d109c1137636884dc89b31b4426c44df8da2137a193c6d3064d0cae369832a864b1b4c1924e7180c639c20c5c06303153ac63698eb09e370b4c78d4f199e32013a77bc1c9009205a477b4f618bba00927afc7190e151da640787689ebb195c22243f1809a0fc23c4c7d90f113d6e12b825b18b51e9e3c587a69d7300c475c4057805e015a7acc49908893d5e19b825713a13d56203817a82ab03940aa81349ea727441ae8a7e9ea305ac2834f4f827e03ea7a6c20904713d2e0a185069e930fac2834f4781b20b0c177473d8dc63a1a2a3c5470a823a1a04fc73d013d3d1629a85c29e8712cc7464b8989da2e22396c72d00e53d0625185c280af05ac02b4f3f8d02121a79ec57d17bd3cee3cc87a3905a1e8a20fc067083d3ce617280bc9e03027c78081368847019c2114a0b9416198c5074f37893602f279ac0a905dd1cde04f873710561ebc24347418e82027a74bc5a31d2d3cce39b809e9e630fd4282481590662054357469d8d3a0bba797c5a309151e1e40287869de7027c77981e69e5b06f402d8f2c8f2720743c9479f8f161e7a796c381030a1e243ec87508e5b1cb404f4739813e1ce40c24e97813e122c74b87369e333c640f14f2b80723ca610482349e4f155425985790a953bb60258eec84d301741344f258f721e2c39a4f238dfa208441988309e0b02940588f048e4b1c943e14eed85863bb2790c8410f9f20cc3e74823904a208a39fc73f013d3c7e3e587e3108d1ef641987bc9e3b1b842be8712907b20fc41e8eda82df035c0b74f1b88da02f2786c0cf1e193bc605280ab1de13c663ae8729903a1ca2397c82d0e5d3a1e35786fd1d0e204a78bcf110e253c563638f139db63c4637e8e8710793c3e73987e480e306cc0c7809f00e21cb639b882b0e593c36030802d010d1cee39d809e9e17027c1ed873b0f3720743cd4f0988e2165a783c0e91dfd1dce06684590ee53c1601780569dff3bfc04f4745903a1d12781cb770cc62dca780c745103a1cea77fc73d0e8e04d23b9c09f0d021cfc16f871f8e3e1dca3a7c8050e9d3bf60dd813482df05bc02b4efb808e015a3a5c82d0e951e5e41587968e731d2c41687389df3078c04f8ef39de61d6a77bc0ed02953a960338ea49deb0b3c1a447fb908208fe41987fa846f08dc008823e9de720ac39b4ef18066021a777c04b059e3bb6104824a9dd7012c16782090499203642286870e471c8c4064ee98dae1c4473ace750de51c9e009802304691c8641e88430e4e1c8440387f50d0e095c2fe4ee7945a14445174ee588fa1112771c4750b2d085636883c10ade1362109c213042a1b12392c72510513b862b081df0b513b7e0a283489dbb01ec2274edb8dae1c4a3bdc8330ef53b6608b8ed18da60bf419345ab8dfa16ac76888309daf3a9c0124ed5806a08e2769c6e30e253b4641987da9d9f07c408c81aa9d9b1b4425b85270ae2046426d48178da20bfc08f83268f9b205c35747bf904a1efa3aac7cd107e1d523ddc7bb1d9720fc3e64ec98f9a20fc40f4ec78d5e1f4441288168f8b20fc3e24ec586da0dbc185827c8efb20943be46e7803e00842f041338dce145c09984f09d870b2413e4ec18ade194c1e684449d7f1c3c342883d107e201a75ec5a70fbb208c41287dc841b083410583709d770db41b8806504160b2c13e4eb9808e036402b4509872e142275bc06708de0e5c2114eb5814a02a42c94eb38f3a1d1e40287469d630bfc1924eaf815e02d40124ead8c723aae36485ed1d531bf43f4882510693a9e106820f0d893a9623884229d4705bc0fc44c181e61302750c56b0895122622984889d3f00841c98395025e0c8c3624e9d81da04aa100c56b089d07ee10080a503f53a6e1778e99816e07f274bc82b0f5d16de0858227004916c6163867a8a13019c237841a8a07142435d85028b2316dc2d8870a8b1b164405c858c9d2b11ac2c94e93846608ac0124e918cae1ad4747c5730e153a362ac840d0c6a3a2e2a48e898dfa1f34743c83f105d3a1631a840d0c3d3a0e41087e790661f9a145c28b1d031bf43b4880f106d39fe35a86571cfb15ac3854e7b8d861aec0e781d1068d39e62ac840d0a9d39de2aa854a81f303cc07c81aa8927124c25280bc9ceb207c739c83f107939c607c818a9cdf0de451d4e6d897212ec0124e6b8aaa15e425985489cd339a41ab8aef0a2a2bca734c9d90a2a2772379c6c70de5) (q (ReplayFast.packedGroup 6 0x93400d80bca16f1b6437950b5896e42ce37686c4a16317242f250af8ada16fa856c1cb206542a6318857b21521aa435290ab8c361fec38750a98af618c4811909ca14f1b5c379500b8aba402a852c5d104da189a851c6ed0a01428631c865f0b923fe430d509f821a07e284ec5550af6152284dc65d0b96186a84cc657010a0aa284bc3b90796009274dc06700ca3a6a84ac7e91015424e03080650caa08bc15550918c323782847c2210bd931a68478c6f084e31a2847c429085634ba81ad0350b514236357908b8f861332844c40d1cd5421e2b9844a8c5b18ac31686450cf5421629984daa107196c388508181fa06ba83fc6e91e9141f62b485231fa1066e37e8759033541ee2e485e6a0f314747b4c4af099d06a62568513099d00360308019001a018c7b481a8a0ef1e0c3918684a0eb1e0c3f585e49e233c443885073895e15ec74650718f86133a837c57b0a9541b603080630ada07cc0d6506b8e4a133a834c7230f05419e25790659f5a1dda831cfef09993c8e3638f22a0c30b24108824ca0bf0b0c829505d806e022a82dc6370cc61f8c4209050842f085c10c86c4a0b31bfc18590578d8a08641b850559cd614542bc87cf0fb616a2829c2090499368e829859f0b4a368a829ce450b463682828c6df0e21413e010902d1cda04aa826c0d700623bea825c639202d412641e881ea08f0f8c012503b809240ea822c5c90bd5410e81980bd00c60dc2820c687207f1c8c413503d9e42152a81dc04d0a0540e630c8412a06f06ec0748184a06b1f8440d503380ca0b2c05e50318c92189a780c0431e0140be01e8024a05b176437586c4a05717d43298655011d05460e780f502a140a630e902786fa4096132836aa0471f5442387d30fee197c30d82f18d461c3a174c2f1014e0ba2810c30506d5160e2c186650e1d407e2b9808503614076739870ea037198475f5019866a342280bc5c70bcd4056256850f099d404e2fe87b98f721f92805c4ad2015404637d850f0afa3c74807c5a9201b1f84423500b8a1e3c7426787bf1085402608b8326a00f15a438550058ad21362801c65f0e2140061e084e09fff1fdc7e04ffd85960e1a7fdc6450e153fe62f28ff78fd21ff27fac7830e461a227f9c0d501153fc636085f49fdf1f0c40d4fed8782137a7f5c2ff06e13fa63de87e70bca1aa42664fc18c623f027f3c22f06513e860428fa09fcb0bfc1934fe3879a137a30fc63710261f6430f4fe1828a3f7e376850a9fbb1bb41a34fdb896e13727ecc3c709c13f5e38b870a9e831c5c7a04fd58f063f4e3fb86209fa312dc26d4fcf8fb21d9a7e6c52f09b13f2e1e685f49f931bb40a283469f8f08bc7584fc584e60dc27e1c50d0b713f0632f861e9f7f17443124fbd86fa0db27ddc6ed028a14b42824fb98fb6169a7dbc6ed028a149c2824fb58af615327d9cf871f6312bc7d7c7d11f5b1efc2674fab874617927d4c12309bd3e9e2ea85d300493e963ec88129f47146c26784cd01fa0e8c7d0c1b1089e076c23e85ac9e730b8c79c4f878aae3e1a0fac1f503da02f27cfc11909b53e76082819a9f371db41474f998a5e16e27cbc2730c4d3c8e79186f29f2b09cc1b54f93841609f27c5c05f00b23e2a7c8c05f00ba3e227c7c6f31f1b208c3fe4f8b88fe10ca7c4c5c90c413e1e257854e9f0b003c11a47638bfa1fc43b14f83806e02227c0c41f08460e441004f7f8e5e1e627bec2b507013dee36986cf04753de62eb86248e7f0ad439f8f778f120e02061c0c3085600a4039472d818610ac014872c9b3b15b40d84c83990610c46ce4f75805a02227b9c6570899170629a85bb8b821c0c2dd4f718d8a3a9c01285d30479031e0db80c689eb052c0a884f503013dbe0628029086201ca41ac64710693db629485b89ec3177c7b0439b878211121ccc39b07321b1239cc05d05721ce27b5c56b08893da6096857103593d9e25785489e670bf4192469d81c21a72797c47507e13c6e02481d501791a7e324862a8d2f1a7c34b870a9e3315bc3854e9f870e1cce182837080df01bc399875f03c53a6e2eb862a9cdf149425b82149c0b0e2c1ec483f8cd602f241dc0ed02a120e60ea80491e3520de23c8824906b174431548338c8a18aa418c5570a9120be09b874700111a4e34c86930e1520b63ea854885470a8c385482b9d4e08e2412c2d30cf520761c583da872b0754076814a87270e541c986c482e7035c0b9802f1df5206640d87e10b4d1e1e2038e0486971bb41a2434386861af41a547658eca1e1c1c0480f8e520102396c0590e5901c60608070900b00ec74f45b7823616da3ffc4571e5d0b8615a82e082ab037474d4051836a0552020c04100a1013e020804e8bd31b242f445eb8d9217aa0c2c05b030901ce02c807287bb01141ee43db808a0f6a037c05900dd104e02f841287b301141ec43df808a0f7a09ec043027904de02181368273010c09c413b808604ea09ac0430269104602f841080eb016403a43218d9a0c82269c6cb09a5134636584d0899f1b2c26744cd8d9613323fcce6f130517b636485ec8bcb1b242f245e78d92179a02bc04900ad1f3641287cc8feb20943fa47c9904a1f223f4c8250fd11f8e41988188f0320743c047a190563cca3c6c82b0f411dfe3c6877e8edb1e343b647598f1a1d623f0c7e30fc11f563f187d48f97) (ReplayFast.packedGroup 6 0x167c3c3485191160a3444e842510a202a420f4851913a10943b587a990da022a10fc223043e21fa3b5c651117d1d9e44e87090c5e017c02c805d11d61ea4326837511ca089414787670ed63b2c3d6843508660e8c1d2847d11a2217c428885909b212dc46a486d8026108242fc7090e023e62128c28d111618bc02d805f00b201742bb88a704a223ac3d4864d11ca089414787671d96153446d48598a662162128c88b051a15dc45386cd0c5e016402e88e304a2217c10e86fd1f36220242fc05d00be370c02c8c990d9a227445d842510da023c019885e90db017c02e805b1ab6016464c81a310bf0c74667425191c6222c14688e10d9a15dc45388bb1d860944053827d0022082c34a82558c9a017c02c825510ea322a12ac64d113a1094317805b00be033c047825503460d9c42f425191161b341468577114e22ec76188e311c219344368695046e016402f8c8b19221934650825111dd21d6459887490db3b0c326889d084a18bc02d805f011a022c008802d006a00cc13e82cb0582217c12acd571aa60954477485f831a017c02c805d034223a412a886d10be3f3c477c86d044a217a12ac255188609646e3425584a2095462d48e99b7a37946668ddd1b12313c12f802691c7222c44e842508e2107a470c6cd0aee229c45d862f1106232e3c1887380b201743b4828f043e21ca45dc62f0caa19444738fa51f21229e1ba87a9110318bc02d805f1102220c326887f1f2220043ea854d10f52206317805b00be195432888e71f2220043ea854d11b91ea6475865111010a36445828d0f51215623f85a6851b0a3446585770c5e016c02f88bb0c96191c42a87671d96229a465c8a10c9622ea3d4c7a91115215602c805d11c621d23d4c89d0d9a18bc02f80590f522384325864711421e0c46588a10d9a18bc42a878291430dd443a4855851a2144384870108fa16e444e862f00be01643d5843511420e9442a48e1851a22ea3d4c28d113a18bc7c587a90f563b2c45d864b11c1238e14788b3844a22ca46ac05f11aa39ac46d48e18d9a18bc47083750f05238602d805f1f6a21ea46bc6bd06d5216e1bb837510b5233e112828e90ab14d4474835f10a92166477835f10b1214644e87090c5e017c02c805d11c2192c323887d11be0dd4112828f0ece1dac76587ad086a0e8c1d288cf11ae136429988e306be214246bc05b00be12ac2a788d691431c2438088a111590a36317889d051a451432a8874a28b2274317805f00b201748a2862110021eb43ea8f8b086a10cc23e9147116622b41d287090e0222862dc852f1141451e02d805f0aee229e2a688a6a28b1724459513d9d96153a30fc6cd1f490a36366805f00ba0dd430f805f00b20174740828d0d0223363c188cb8f5610ca44ec8cb0ca62272465d13d1165200e7c8822506ea3e6c4014877a28a18bc02c805d119a21dc322822506ea232c7e7c28f1f9e3e428a2c6510cae233289ed145227a195c44e51458d9a18bc02c805d044a0dd48a1ce81051d44f6366862f10ee19244408f910b921ff43fb87e9227945061828344a27f088c2f3513d8f060c642f3513b8a4a136289cc52d0a0544de1108641202d44d600f800f047544ce104824ea26318e42f240c78d860d22013c15f004e031a794c0311e5144be17f836c87bb0e2c1ee414f829e20ec0c0512d81aa0232895c1d90b2544a601c812e9313155c4c45127874a41125d1cba3224e18ec31c8ba0a24f2e8c60c863f17592e8e31886350c662e8a892ca550c7a2f624c4c5650ac62622891c56909b5448607080dd0b75447e3e887d50fd2211c2f386a30e25036606c82eea23b0dc41498eba9dc72f5c1d28baa89f313e4771511b8c7217b488cd0950d0d3dd60678f74a22f082c11c51158d8a0e4c889c5db004939d636b8e750e1d44462ae910f8a363c8a0fac1f303ea16240a64ec384223b0a886c4710b25442e32485dd08321892884c56d21df1c5c8775107a20e2cec2888b68a20f143c28a8b448cef07541c346758cea02ec33b504b84e60a9a809c5c72096198480946b38d721acc35f8213220b0b0c12651038a26145c28c8bcca20318fc2f250ff8952102287ec573036143ee2b784dea1f3068404450f78aae12bc266406f818201ba648c05900be3242159c53103f1027e159809ea1eb0a6404350f38d7e137a392c7250de543c635e850aa1df19443854f698aae3da239dc71d103d000e3ce879b0e8e1cec0018136a1db172431985e6a1d71afc35c8506a1d31b4c7474071856e016c03850e78b8e17927f1c4b70ade3f8a872c6d70e1d438e32b8085089d10461c78410a1c3089432085eca1bf15742d450dd81fa436e0ed8176a11f1904847488f895a1332442c8850486223a86cc25104aa3172619c04d009212dc283415d82ba30ca86bc30506913fc614982e69b7719541178ff10649312e025804905fa0d22620c04b1882098c1308dba9883012c0238c4b04ba31027bec1b71ef94356182836c901f203c3d950d38026005c00e80231cda13721d6c453084e10441d687930f49434621e90cf8722106a77cc1b71df14336109824aa197021c747808a827b06ec074813ca19303440d08086a18f12f4862c39f0d89430e0b4814ca07714a42dc903b0925430624f81f5215d42fe3c187f70c3542f63fb87d2a177091c1a250b98096))) (q (q (ReplayFast.packedGroup 6 0x42b46de4f918d9a3e4442d837712f2261482a89769f232d5c5b79055169523ae5488f8b10071ea440148bb819a1cda3b8cf8b0ffe2a443b8878686d3108c0108391073e0994205818306d2062c0e388bb052a0a4c70185f51f22126436685f504ca3ecc7da88b311d53ed67d98021002604bc1328c590ee23e6e7cd88e49f670084009812f1f4b2d044c08b6516d62d6c4f1857b020a088c6654f9d86ae278a7c8c021002604bc1c8839f073a102c24c844f0e0e1b1436a8e07156a2b2c56a8ae71f0e1dc476486f2917722ec7c84f9b8d9a0ddc082885b1f662d5a43cc44f0e0621e27c8c423055a09bc3088f8f802608ea7c5c8b3114d381e3ff8dc71515380e24e8f809177108c010818b038e060c0098391073e09942058069053210ec21f902b117616fc6facdf51c061be41bb8c5912f225f46e182dc9c071b3442d875596c225f459e875516ad16fe38b85be9beb23546f2c98116ca2d045ad875585ba1d547ce4dcd8d621c2a45dc26518c22a5c45d86f91166371e5478a931f0e370e2e48fd30fa536f635b836c9b470b2c860903291f30d7c1ae88f89b1b12641464d899fee18826c3c8d91685188e2e586630c45356e32f8e748c2b18543874d57841617d26a9cf1d201a437a66dc511099e333e3e18829214d333609884f0998f20a43794cbd8cbe3ba2653c85b11b230725e8c85b11b22f42650cb6112fa041464ed00b1695326e5a08b65130204148058b4e992b3c745604c91908a1c420ccca9112b62a3480581992021322e1e88c89846217d263fc6cd11b5318636386cb1571302e330905090eb21d442d87831ffe302a62ccc5918b70ddc4bd4c5996c21b3442d4c43878a0092618c6611ce92f4e36b8f8e95cb1f8c498c821214d23be7c690b691d7216c4fb835d17a523a643688b310b61e0c7ff8bd091cf3fdc2f348e5930a238e1ae894891c3277c1ae8b6e91bf2de446ec35d13c5236e42d8b6d11b33f043188fa491ab0ddc4c048d38cba3992468c5f30559233641086f29197077c48d48c98d9622ee54b885b15250ffe0bd83ff02ed22ce545837712e9229e5588ab511431b2442d489d86ee216a441cb6f11030d4c57a487f86a62c4243ec0ef025d21ee1a186ee90f31a84166860b0cf921de28a893090eb18c43198c0a90e72d0442d8b3c90db18c43198bd090b718cc2e48fd483371b2c1bb8105033521665bc885186a62be2407cc250c72306a3b8c50d0ee2167c2d28da3099232fa3b8c7711c8216846cf48038f0e1ffe54b863315251ea628d850f15851e1e54d8a9715261dd685385c91f1a18823b8c4c919b6168465e476b8ed62b6c3188adc8ed718e43198ae489eb075c27a4739837a1ce21d6c38d07591d9e31c913e8e5718cc89347298c96412a359c55720f1187e32f90a8885b1b4485a42e18c62408a16ec5551f690a8e06482e0854315a47e6429d83a6443214bc1d303150a362b990e284ab192c85242518392430a10fc63320890266318909a812f157480a405180860142048c2ff06d501de3238fbe809f1804359404183a639c2000c6450c9e108401386510c8a193c445800100820954384870500b201741c88c95085a1a4c64d40418c9a193c33f88771191009e32886450c9e009c05487a8804f1914327841e80030004322828d0c8e239c445864b1106089402c862f00ba220c1ba828f0eda1b3437e4001851a222c366862f00be01641288767004e01dc654821f009e016402e805f1932227431780910002026404b827f0caa0a6c14b88e7191632847c8822305ba20043b887750f5a1ca43c584330082122c618859f080e329a10fc02700ee016402f864d0ca2222c10f82371915087e326865110e901de445828d0d9a18bc3b58077009d057e1c884de80ef1934445828d04a21dac013889d084a1c24380805900ba01dc12a821f08ce057c02c805d1936016c63a8c9d063a31840cf8c7f0b7e168c43e822511bd087e013805d00b2222c44e8425051a1dac12a864d083a008c009821e84ab107c05d827d0046108203bc88b051a1dac42d8076843f08f443a8c8882bf08dc644407791160a3412887670c5e017c02e860f116e187c2e58620804f222c14682510ece1b343178851053a009c027c88306ea232a013c02701aa1c2438080d10b7e033c06980a70ece0a7444e84250c5e017c02c805d0c9a013c03b815f1c0e380c6c685a310fa200c46f415f814e1d9c761827d0416228412a409580b6017c02e8ecb0fb23e4431088d90d52153a027c0910002017c02e808f002200d413e8e071b8631647018d8d043e203c3ff40278ece0a7444e84250e1218bc02d805f20ba022c019802711060dd443987d311ba153c7c384ab09be234a013c89d084a022c019905d0e1218bc02d805f0c9a009c1ba887f1f2221ec40087d50a9e3e1c25584df10f1009e212808b006600d4016808d031a1b340488001012a016c02f805900ba009c7038d5b1b86316466781a1043e36340af804f0e561d7c0f285a31199009e212808b00223b0c13e82cb05821094046808b005a00d40198875031a016c02f8d531b8e310c6638dbd1b9a068412c80271b0d0a7644e87090e0a1c0431780910002026404b805f00b2017413f86550ca20a8c150829d11ce381c6e18df51f22088c40082dd0f5a1dc43ba84330e521e2c020848b18b2) (ReplayFast.packedGroup 6 0x23262b988c8992315cc03383bd07a2108c01280a9017206240d781ad021207fa464c82110521ef43f08fa2914f099420588c9114d31fe257857311d61f443e787bf0fb63e8a608cae70ae62b54441851b11d61dd41d187cf01fa1f6c7d04bf9830e02f25f2c85b11b22fe25ecc2530bf92c8626886f58f861fb20e4c8d9159900f6132840b039200f445986f516420ddc46a8979150618344bf4bd1895e146c4758abf0fa12c8637a8a97151e2a0c3068a94935f269454d403d807a099420589af0d9a2c846c38b40979f12fc0124b21935e1b3401e81c904ca102c5908bcf11b23adc306887516b612bc5e888210f7a133c5e9c10513012f4685b8b70979f102c5bb860d0d9a2d745418b7296431b34132840b16f623645bc4b118d7e1ae42804a838dbe198c31189b713771fdc1be8c90936f12bc2e586df0c461ff440087cd0faa0bcc7cd8f869363236455b49af8816099401e8c61152e236454c49a98cc23ba24a0c1cf11d303d40c548e18d5a133a197c6ab0642134410e8311874617d20e4c03d1d6e099420581c911c2250436689a911d21b3419788d912f20c444be49a98d9a329c4d2c377130925063188c611f163f0432f87fd0fee211454d86d70e220df45498a8f1b8e172425781831c05238654c8983065f0ddc63f41c9865e2ddc54b8b4111aa07245b588d50d9a18e457288758a1a144428f8b4f0a06247c1a9814515f1203e1c3836c83931b342b5880f180626ec25781050eee204c3df8ecb099e13442a4850d074616045f784970a06113c2dd8409039201f4751432f865e1b344a0887517a20ddc470899890eb1b344d4887506ee26cc4d689b1134a0c467e086d70b9212bc3fe83110f9926a64d48631135e26dc28d8a82957f1efc18d84ce95072f4c7e049b78c3e26aa4d7c6cd06ee04146538fd50eee146c3548fac935326bc4d489b6935f1b341bb8105194e216c28d8f3917f12506366894117b22f245ed8bbf133e2f3c1bb863910262b94765850d0a2a42745db83530956428c58849418d9a2a0c6098c09135e304431c837715ca1434288851f17ca25041a98503028a2c82541ca83157e269c1b489ba957f1b341bb8105157e3f367da851b15c93ed67038c02957f18e4407877517ed2a0e6008997184a1dd647584af0a363eba197cc610ed63ed41978abf15590cbe7e68ad115b22b5c56285c91f82197c36b8775095e1ff43fb87cd0a1a144428f8845157a242c3888503065e05145414fcd9f9a3f3c28d87750c3e2b1a7e7c61f159d3f365668add1b87370c4754fb595ce2b2c56a836915693ece366885b12f93ec686384229f4b0e8c2684f9b83060db279ccfb111d5381e74488ea9c071f346fac2f306d9362611f88090d0932fe2e58fd4993b1b7c330870e957f2adc30f8aae93531b3431985c910b618841bb8801157e26a2070c0e105dd310e1c2834697c72ddc3308b7097670ddc4bc49b986ee260a4cbc9b9020a2f62470c9970c3e268243ec57b0afa2eca0c8c65f0cc62b8201ec2650816064401e856b10fa184456488e111cb1b3442d837711c92b265b28b7916820da45ad4abf8faa23ae257909c90fb2a3c5458a9115360da6257909d0a363b248534295897e1b1201ec473082a124405c80a9016a00f414a844f06d21c5c401c3fd0b710da601e8295089e09ac75b8265081621f41b488df0786200a3ddc4af0f763e1a401c6cd197e3164186880306da03d4475850d220e146c2818b5290070df41c38771100523ae0c18f9a91a339cc78e4369852a113c135826507863e2c46883870ee20da2468c3a31f16220c186836d0306381a441cacb15aa2b9c257851b213a1eee3dd84cc90fb0a54227826f00ce310a172c5c91b12179201ec26f1d6e019c20586a10dfe1c5c0fe803d089e020c012861105c921e62c08be290e703b41a448598dae1bcc77488210cc61f3c55f8e6b15910d064c2834112fd1dc625f81471fbd0d063318ee885cb0c3414c826b04ca0b941b6837d070e1dc41a080f301da3f7c64d88038d9a3164472837710b221ca1a0cfa50d9a0df462c88e506ee21cc4018859097e0d0242cc6cd06ee041442d8c9c9007183c373434181f60d0436247719f161dc407980ed1fbe0da64018a9085cb01a4132818310fa37d43b8403d887a2344156803d0475064613280670816108c00b839f07220da40c8829505ca0a4c79c8e030bea21e421c88eb10b20e147da485984ca102c86a888321aa2162475c4230042004c0978391073a005c75b826500ce102c3b88fb311d521e62118391052a36f20c8c42307220e7c0c886cf0bea0a647df843910f13efe349844e832309bc2118013047606427d9c26b017a42b40e490f106d936f624c844e8323108c1b4839d002e09ac75b826500ce102c156843b00fa10fc05e8dbd0322076c85681c906da435435e850b1f6621647c88c589f672a445478a9b20aa2a320c8c40b0846005c0108013025e0da4156843b087e019c135807d017a36f41328fb3070a06447dac88310b122763118c0691071b3444182f515ea22744b4419184ca06427d9c26506da4354179819110b2220e3668c59110632fe459887291071b344418979130a25f425786d70b923b1c84e48838d9a0ddc42d88828323318454b8a8f12b62a4c5488e070af6216c0c88195197d36f638b85bf0e16)) (q (ReplayFast.packedGroup 6 0x66e59c8b3d1e2615ec319837d10360dbc3ea81830a99066601e90110172108c009839d00463adc20586cb0332326c3aa8ca103360df40e881d506e21af428587fea02b071c0e5836e83371d541b78183033532863aa819b03060dbc1b8837d03aa1af428590150c66328280ac6cb1036204c3ea8e7311d63c745a347558eaa316a64dc03d11aa326a6f2c305070a0daa64dc0b908460e7475b8de506fa07440ea83710d7a142c64d4de58172108c1c8840b06d60dbc35b81830876113c0348de48333404405c8423073a00f475b901506fa07440ea83710d7a142c0cc501588160dac1798a9715221b2c54985c915362a3c36b84af1d8e23aa808c03d20220dbc1b8830b060a0e1c05d82e308463e3c1535011807a3adc0c18e0303160084186842306d602ec1be83870ee240444598a8b168240545dd8bc5179a2ed431985811e2940563668f1396722cf45a2857b0c663c4a808c6cb0332404462d8b650fff2d545a48b610b021b843ff5011881600f40cc801f1936066c3aac377130a2f444bc419b8d9608ec15580690eaa18cc40d819b0faa3e1c4bc419983322a423ffc6331e2d06663658a8f151a1ffc2bd86e103323c5a7ffc3711fef0dac34bc1d1031510ee21d869705513fb62e486331fc33aa42f34fdf8c1e2a527d1c5c90c6642fa79cc0a51e7110de2b7843708ce3e8c26c4fb987820a327d4c6e90c113e8e25c84229f2322845b7485990b22fe42b7826f068202147a784d70807100c1464f8b86be24627a7c0671cda136426d83910222009226bc0670722135c0128189035d0d06137806717f221647368341079a0a841a0856f0da21c2c308871891972a643068a9511de02621a0c26f119609bc0338bf910b239b42b786d10e160d0438c48cb8a5e232a541c6e10b023c5a465c06717f22164736856f09b2136c7c583910846009405480b9213d227680685a690b315bc00983cf01061b9e2118467089d057e03380250252057a1a0ca830ade09bc135840b1fa63e8c10a850d1f521b9c4d8830d06da0df4307885906ee0d0242cca9b10b22a42373c56f04d609bc54186d11fa609947d182151f52143420588a1152626c4010830d08460db405c83871e9e183c37386c50daa2dbc3798821047e227445088ca9e9f04347a748cb9f22232c4be4fa3952e3e8c10a4fa997f23adc2938fb91f513f4e2b78013079e020c2118491089d3ea60948fa89f733adc010830d0ee2108c1b68fad81720e1a7d4c06709be0e44012830d01f61dc433b836c9f4714cc47c8b788fbb16a43ee86f2950709bc5fc80671c0639b47018a829f43197c2c08e749f1715bc26c84370b753e265ad8e6b169d235646a8a969e73062c05480210845380e0078013194f062c05c8422956315bc1e78fa8950715bc4d880ef1fd926c62b783c1042a137c2998128865f1b2c3bb8fd50efa1efc2e2832e91b702ec211486d83e623e22d9c7cf1f7107261ae89da81bf26c4547403d807a15cc5fc8265081609ac13781c915062ac465388db10da1b3c06f870b0b66371e1af891290db21b45a18e0316792f961a98aec91b7329c55881c904de09ac2b98bf904ca102c46d86cf01be1c2c2d98be51b8e3f04751c35f12412f961af891691b7102c5f28dc71f82102c36688da9b870d4c5784d8795c22d5a653cb45156209ac132840b16be371c7e08b7a91b7236c5b686f91f112f963668be50df22d747018b5695632ac45a04c9187860a32558c1c916f209bc13580850ae62fe4033840b16b631fc5b2835f123e07cc2d981ad156242ba2d9c08500ce07cc80f8c91022a04242d9802507220a32648c57300ce06b455885ba81bf15cc137826b010a2fe403380de97f3005c6534ab5897a0092541c03d039209bc1358eb704ca102c6c38a83156a2fe46488b3d010a15cc13286330b9218843fe88010fee1fa43ea88451b862cec24e8fab0519370e2bd909d05ba39ac8728edb0956060c59b866306fa06bc0d68b3f21aa1ba477b850a992302142058dc718fe2b841af8c90980f183c6034c918ae62d8448d849d03e616fa5fccb450816371c5b78ae18c663e2256ec14522712ad61378d8716be2ce42b98eb7156a09942058add0df22d545ab851b0b9218843fe8abf095612b41a9835f168e2bc47f0891695bb1b34132840b10b62d5a541c03d16b62d042b98ab5010a102c5bc8c7f16c90726137826b04ca072437c8a831b0e2a5c5478a8b0816371c31085cb1f8218345704acd95d23f3c56c4ab188ce127c5fc40df99220a3423384230042004c06f81871e6d2a0e0e486f904d609942058a83152e2b3456e823f1b8e20245588dc3156d2b7631085c91f822b72566cac7159a380e7e08dc30fb2201a6e3c4af010a15cc033840b0ffa20043df87d51f0e060c0d780fd09a20e8c14684670846005c010801301bd370e32f90a10d0a0e8c23e828c81bf06bc0d6812d01be07ac05e4a8383921be41328a97151615cc5418ab5893a1c5c401c80305192a0e042840b151e229c4d8cc7f1521229e56f8dc315b122460f8812c839309bc13582650816229c6c3889118c207244d8860d0d9623645418ae0912315cc367808500ce102c4488ab507860a34247849f0b2202f40c381ac9b0f15cc367870b010a1c5c60883bd1922329e05a842298231b3c04285731f7d2ad65658c111569) (ReplayFast.packedGroup 6 0x9944db8ad2886b146c54985c905f212bc0ca8a8885f33fbc54f41958c660e9426687c10fd61eac3fb872b086a2b8410e806904ca0aaa0c9c19503260be484d8423081642a438b8a9716f22d9408285650eea2d6a1d5c49d083d0be60c6819511aa064c470887485ef1b2c32082250eee33246628cc319961df43df8457008a0eac19086ad05f20bdc267871b09ce1e6470248e18aca0414365840b11c229ec60d8c030c82427c25787771f6a2ebc3df8c13099e1c5c2b5914891c31594082840b14322f4c24e88e114ed2f4e5b588e10e2e15ac8a648e191c22b06531877514d5286675b840b1742441c598909f16d521d60c688d50aca1b2c2058acb15b6286485284af0c82204c76588eb0a922b542c087170ad612747b68ac0832718440ca8b79081606542b2818d0332107c46a81930842008405d80b90ffe099475b8b6b10ea2f4a407c6bd101d29de5fb87751811064e2b286cb15962a9456d84af0c7e0e943bb88130f061efc76587ab09a23e1c0c98434832f09940cb4a61a13642a4211432f83060dba0cac565031a0cbc0cc819506ee1b2c2058a6114ee426c21190a90c161c5c51e863710263b2c3ec90c7181e23ac5ff4a7794c215940c6832f033206541bb81050d96102c6c387170ad612742dc850d1c0e18cc3bb88130fd21f648aa8a769c0f1b2c53a8bfb0c6e419a6c3c3770aca1b2c6c3863310261f6486f840b14ed361e20586cb181a29d45fd8c598c6e381a530c565032a0ddc197818d0332301c3088a60980f438c534c35d137d29860828565031a102c62c8c0708ce1274440842314c2008431b8a6904ca328618283711bca062a603c377020a15943658c070ad616e42868ae518cb18dc51a4c078d96298431b881315ca1f6428d90c7180d31661bb81050aca1b2c38b8881060a298431b88131d9629a41328371174b060c7c38b5694d31594365837710261f64082818d18b21dd46c34a6194c21dd4534432f883e108405d802300420cbc13e80b9017606343ff432f88420e441cf8021083e02e405d819506ee15940c6840b0ffe09941978ba51c060a4c2fa8f90974b102c38b861106ee1594450818d0d962e945fd907318b10cbe20583770aca063420f84730842008405c80bb0ffe09944508013025e02a4044818b07220e7c19787171c060a4c2fa89ed86ba277a197c265020a15940c6840b03fa3194650832f0c1618d4331835d13d932861bb856504ca22840c68ca10a363162631c56b228d065e0c182f306e106562b2818d081645a40ca81990c1e159436590c1202a3e8a0cac18d0816107c21080bb015202e4010801307220224097819504ca1ffa0cac56515c222844008a8f0faa3e1c5448195032e0e9463147ff83161ffa8b4c61115251ffe3ff836ea2cf1ff43f49016a2cb09945705163894617028b0c7830eee1fac3be915f86421aac2f3509f86ee159484f51078aca441c53d50a58aca42928aec4ad0e393c4e78987eca2b7158c14351599f1a186a8abc353143d455611290ec942f18cc31b8a16a2a71bac1a44d538afa354a831c6cb20c5454656c8f1d1585255e1ba8956a29f15744bd48918f061fac876478784ca1e1a03dc07b035a22440d7514d8b720d7c29a891e91c3089432086cb16ca146c3bb877d0f7e2384190514b8dda05142824a778c66183c53b5149893a3f0a8a3c49d0b7145161be836aa283198c57151279d86450284fc06d213d44363f590b090b700d4047473d85ea1cf2143c3a50c6a1b2c40d877710b61eb43f48435050e1caa84fc6cb074a427a862c39d2189441e5d0810506ee1b2c5248a71074a206c1a987c3144a134c268850d0a2212ac8518a5c94ef431c53b50f18f061fdc86350e38d96437e1128fec948f18cc523509b8046004c84d50a9817602a485450c78b96198c30d50c3874a4402860c379142542fe3bb87e9220142d61ba8a2ca15b1fa43954ba19742190431f8a48974329c43218ba0948f18dc31a8a46a14b28641bc90a4a1530b9c70150a58d96286456d8aa50c860e94036909f90361eb421a509b873e0e444ccc2350be9262e59d856112e9261e4c5909b130e157c4cc509b8ac2159c5bf498b8ac615742b2898aa0ab262482a50799346159c5c35055964a159c4ba504b968a2f965f28a8aa08b088c4f3502ba1461d52811c6350c662cb2551c35d13b9235e31a863315451d563aa8501070e235a46fc8df152d40563318a94a02318d43198ba49fdf0e948808fb39d06429a4c6c6350c662632789c7c309a533061d28fe9126132ee53f83571395319665d8cc1031e3192197c6cb06ee04147ea86a9065d3b261ae89d49c07119c23986a0997f102c477862297a7228459883a50c7e2f4c366843e99432cb45b586cd0c6a3f5440d86a90f86133c0828fb2993718d465f4965894616e221fcfef09a50b964ae8965074a0b92171c8210a221bca0fcc30520590666308803d033210fc15482ab05c644d40fc87ff01720744211820d1f1d1ffe0c58e9e83f30dac1b7830b1c0608ea0ccc03d0332127438b85bf0b721c2c80a86b706e23ce429a81f883373b247c34199807a3adc20590110172108c1ce8de5033222cc54586cd16821d540cd8bbb178a2f345868bb50b9218cc36b82f509663a1a0cdc6cd03351d563aa81d103aa43c41b8475586d60dbc35e81cf0a15)))) (q (q (q (ReplayFast.packedGroup 6 0x9f4009864d004202e4013862f0816000454b87ff0b7214345b586cb03e62d6c0968557035e060c3dd8f87074a1f54524837510350006004864f020e00f4004862f0e021c2432880270c9a193c0cb841f08ce16fc2dc850d01761084011827d002608f41c88389004202e40008eb708160dec36587ff03e604b40d7818303360dd40ca881b05ee1f540818f87124d066e0cd87bb074a28aa0cdc19b14850dee01e80090c5e1c2432880270c9a193c0cb841f08ce16fc05d8421004609f4009802101721b2c2058a3506ea206c3ea87ff03e604b45d281ae807b102c004862f0ca2193c20f84210176008c13e84670e12065c013864d0b7e1c141ce80b91526172400980210d961ffc547803d03e612bc0fc8a9b025a0e1c36b81af06d6060c1798ec71f0d0c5e1ba82251d55066e0ca8a30807b2a3c01e8a94832f0024327871b0c9a1944317840b032e0c5c0cd82f914d62e6c6048375044a0dea0cdc71b15b6220c1d28aa4832f0024328864f083e11cc21080bb0e3602e4382819683330d4c5804197804609f41cf839d1d6e26dc0c9c1f9070e0dac35e809584961822004c1970e2e02540cb80090e2e0b940cd87172152107a004c1930012065c5ad8b790aae0b9454b835f0b9a15ac0cc886d0b7d173617287170b9a42bc0f9891e8b9b23544da899112a618fc1d282231d5516162ea8d5686d3102c1b4431794c62fdc32083168757190451c437b874a3aaa18bca631596300c5f983750dae444217cc6cb0eaa29ec1ba8fb4832f00242058ac881cf03f4190403d895e1b2c2e586630dbe431c0cb87fd10821f344708710801300f438b8009012b298436787170e1615b42b5841f084202ec05c8e0300420e7c1c887ff052617d2004c03d05ca064c04a800901cd0b9623383aa80131c5c004819b8ad616fc85481848013102c20f8421017602e40118021071209f408380090d962dbc1338a3c8013291c38b819b001214342dc856d0ffd066e52387170d9625e42b685b90a1a2b940b0c3751461039e04a803d0e2e102c073856b093a16e42868a9b0e2e0584547418597f2019c2118f810026034486590c9010e1adc1b8836d03da368a0b0ca17214e208438587cf0d6e3e1c0c1878706e1039e04a803d0326102c20f84210152119c010801301162a3c54d871712b615b485781f30b7204b428681af214e060c0cd4095807a1c5c0c980e7012a15ac24e85b90a1a058437b855716be429c41087e716ae276c2e4913e82c32b8c0cc40958816107c21080bb0172119c0108389012a041e2ab85631651025638b809520222d7c2578b6f166a26140b0856d1f85025638b82e505f2002428685b90ada1ffc13288e512f9002625786d70d962b948538abf1042207c3e887bd012a15247c384cf0b0a041c07f8317030a20543a785cd0b9222bc00442f98e2e21d428685b90ada25e2172c6350c662634857835f03e624aa073c03d0e2e064c07386f70aa6155c2b18ac7159e258454f8085093a08042dc83a30a1a3ecc85840e7807a1c5c0c988030e2e102c20f842111ae02ec05c846700420b942b685b90a1a039c56f8acf155212bc0b040e791ae09fc36582f901ce2b92172c8d70ffe099417240e7895e429c41087bd0f9e133c2a48f8701ce16140c2837b0ea10be638b8ac712c217242b68fc305f1200e2b5849d10060662571c3fd051929de2ab855d16a926de20589b716be2da4475857b0faa211c4858b74936f102c4db86cb14ee28cc1ba86370c471e0c3fb90c716c5065e2e584af0d961f3c11f88151f0e065c3114ad1830609941b84a778d961854453ca3106ea18dc3c187f7114d28661be9020936f2a3c54888eb0af626dc3ea8ae3108e242a4dbc8eb0af61f54423901521c90c5640d8e870f860c54267403d8c2200f2485c6630dbe1c3a453d0c716b11eae25790628d5f0e947f44615895e155c36b86cb11d615ec3ba87550faa0c5442386150d5d19de1be88a70f99160e25785c90dae1b2c475857b0fa21f4c3ea87cd0fee211c1798ae1204e3b6a133c37521bd05861d2910d0f82133201ec03d03261b2c205816104ce155c2c18a3d16d20dd462c45838aae160c31987550cee28ca3aac5570d9623ac5e88e888b07155c3658b61146a23ac5e886371d11099e5188b5f16aa2d5c1ba855d180d05863aa8a8f14262a4c54d888b110e2a4436b88eb0af6146c3ba87d30faa1f3c3fb88470fb62b842c18edb0b52169c133816101963be233bc375180d06561ba915a81bf3a7c762403d81be065433b8b69081615740cc803d010a0aac10e8b6f16be1eac47546778cee2a8a470c37d114f0bcc1b54677881615740cc808518fe07220caceb70816107c21080bb073a06545b48b6f16be23ac3e887e9166a411439541958e361b2c4538b55095e0d7c5b08b2b123206542868511169244e48a5902b0cee183c13289b716c5229e365851b10ea2f4447587d52046206a43acb57086b17247f78b2881bf102c21a8755033200f406f808515be2b3c56c82ab11d608743d5c7d10fd2087c1d18d8c8eab155c2ae8ac481bf102c0cc808501bd10d675b840b083e108446b80bb073a1c6c21a8adf15522b3c56c84af114e0654132850d20561ea238dc5570ac615745c744358d9610d45688aa1158a12bc0ca850d0a22147c55e890b2272428c3aa86770c1e) (ReplayFast.packedGroup 6 0x1ffa1b9c001087a007c0118423017602e4248837304de3ee43ff4373887a008c211849100020614327837322d20f0418586330da23a3c011842308e602e405d856f1d6e113c4718ab10d761afc3aa8a9495c73b0c1b54ab180ce137c0d18ec520b20e1c3758a94936317247fc90c68eab18242758ec30ea9238e033840b0e0a235c286837d09c2068c76244eb8d7e1aec5d2443d800215bc3278bf9087a3f4c275808509ae36f2275c00100ce2fe4327843d1fa639b42b78185114e238c42c84eb0bc62c2c26f89bb0f0e108c01089b089d72a4c327856f0da2019c5fc8fd31cda0f3430584d909be14344dd8787084600841cf815f0a4e1bbc85386c5104e207c17987f1152a39cc36b86c70b96198c485871d0bf613ac5464a17a18e2a524ddc305194203bc1b8443d800206142b7864f17f2019c1b9896115c61264549866f1cda3d3c286843c8cdf15bc632443d88161c1436b85c912c2285c2b78bf915622a54337843d09ad19be558856f0c9e2fe475b80670816113c26f8111034600941cf8c7f0cb619bc30d89bb1d8931fe4bd86bd0c12025476182cf06dd2b8e2b7864f17f2019c182849912f606245718e6d18cb02041e7844e95c715bc0338ab1004a0e4422781a309bd25ee1b8836d059609f24b0c56f0c9e2fe41e684392136236c4b0844f08460c14040878692c315bc32783cd0872426c46d844f08460dc404081891d5d0dce0008185114e102c56d812d142e238c54988a104ca25ec4b084b906e6108c565c0bb1f59258600088a712c125ee2058001030a04b445388e315b6285c54988a104ca258425d8ca092c304b457188e391c6258c2ad8ac491c715542b089608b370d4c1af890e830b166c2108391073a008c20f8467017202ec00086d100ce0614159c5690e2e16fc15980df89be067c385865104fa037a0c2c59b08420e7c1ce80130046107c23980b9017606145fc8eb70002102c4bd863311c615c47a7850d18122a8c565893100461b4411f8ae104ca064c3e78b591cd614945a64c5986be23f24bdc59b08420e441ce8185000225ec2b884df023230461ae835f11e530266038b2b0ab22d52603c5550abe2ca25f9c6ad213925ee205897b12fa25e44b9860b0af618d42e6897e8b37166c5f9800097ef216421d8fb897e72fcc319835d08162b2c30789e097e7229c551855503912f4e74186f2938708944e14bbd8d8612ec1b9869706e1286635685ea8b3700042cd88a78ade193c3688fd68b3700040c2859b11c6229c2ce89ec914f1b1c20588a716ae2d8451a8a9f0af60dd44098f151d960df416e909d03061aa45de836e914f193c363840b079a182c46d88a706a60d745e9857b137e0dd431b85cd1e2a286457b4bd394662d8c57983751432416a2cdc0010b3619dc2ce8b570aaa2d8233bc9790aaa25ea2cec64f079a30422cdc6f70c9e102c33b855516ae10e484d860b08462d6423986630b9a15f42ce859b168e149473246778dee193c363840b16c22d541e6860b11b61b5c5b185cb218e173446b87fd0a7219da46dd09b11b616125e8c30508592e96123860889af135c7a74341803e0c2c88a836b0dd60e1a0c2c6c70002102c0c68377030a18cc2e48ba5083e108405d80b9068200843ff8bbd84ca3f525d2c0010da2193c2b78fd7030a172431983770d8e102c56f8fd5103609943ea835d13ba276c2bd82dd1e2a060c5c7c37d06dd2b8e1e0856f0d8e13642868ae486e71b0c25c84bb194e0dca0c2c18d0002061420f842115c60ace05c856905652b8e0c680b9017600843ff826506820ddc363840b0c222d845ab8b2d204615ec7ea86a91d190d0605c818d0aa6156c2b3856105662e3a0c2c18d00021b44327856f030a1c2c38b8adf06822b8c585835f1102246c65084bb021a137a585c64f072210f421182ab017602e489a87fe95c7193c2b786d10e163f4c0c68bf900ce0f3434d82a7045239b426f835306ba0d7c4e888f3021a328256fc55b0ac22d520c2c001031a061456f840b15b62a7c1bb86c710361f547378b5716c239ac5a541858ade193c38b82e50b7e061405c82b295bf00040c6855b16ae2b6e2b7864f079a10e484d844f084602ec05480b90b0a021c00787fe936f1ddc2f5c77d0fd20c844db85ea95971b1c3318acb06323e8a42fc4a310bd2b2e8b390c6936b26d45b44ac986ba218a563c63515112afe1af891a954b1ba43624a9f8c663192530c35914fd0ace38b80a908ce16fc15985b8936f0e8c07e84de936b15844c2498d860a0e0c1b5495792ae26542af89b292af159c2b08b9e92a7431c607492b92562cac2b3897a9257157c2b08972924f1ff43fa85fc91df3b6c0c18fbc91cb193484d48e1977a15645c048d78cc6431c3fd90508b0b161413e48af8c6e1a62441cb0b0aaa2c32436c431191d1a662bd85cc8873193436784390d321c2a3aac38706d50006000875510da2d1243acebd214d21b6000880386ba275a3c3c067017602e420a8025070e0c341b540278a2a009a3aac00115151c1631988ef218d173686387fb12150dee84587ec8663155c13342f7895e066e2568be0832f0e9459a4195844a088c4df412da182256a083c37712ad040e2b2914e807b15cc76e40278af239ac3e887c90f9a002619884f080030024380864f083e119c38481970b7e194405d84210046)) (q (ReplayFast.packedGroup 6 0xbe636687770f061df43b48321051e01a4840406b8876102c06f806b05f210e45b28b410aba1b347e643739f7a3c7217cc0df06e601ac2058b6505f2135c892859d0d3218f44ac810515811a662ce89970eea300217ccb650b3a102c17c45518d9e194c2b98f5e89af309431e8a7a86e7037c0358b6509ae102c1b98573047a0be226bc55d0aaa2efa1b9c0df00d62d94367840b0e321c2c317865306e60be65a082f916b5119e012830b222910ce2be8ee0847b10cc5d6864314f101ae06f88dd00d6154420f84210152119c0118013047a022c26b8c128aa30f042b780df11ba01ac5b2855109be300c07e8439081615543668a7b18360dd4112877710261df47658bf30641154606f843908162d6c25586cd0aaa10ec2a8406b80d60f341c8842080d7102c6098699083e108405d845108ce008c1b9806b180512d640986df0cc215f480e406b84fa1b346128433087601aa219c63b0c7a2922035c81b0f5a204c7658a7b11da2ebc23f857b213a0b742198e0b0d4a12d4035806d0e723c5a34ccc1318061a642b7875509be03f46128a7b0c7a0dd436688131d9639cc3bb877d0ca6102c2bd909d193a1ab4190821d1f96173c5b847798f921f423aac56f0ca62fe475b8067081612ac35d86bf0d8612e42fa84230176119c2398585089e00d47368209041a0dac304818306fa153c3ea8847184a302c61046998aaa300a337c81b0b0220b221cc4390c7a18e4538455190361f5484e44399832190453c41938066021a06fc06700021b445fc80df0326025454b4193812a2de43088193012a2d942108391073e0e7404a80010816154421c88d48aa30dcc2a88b310c7e2daa2a8c6cd10263b2c7c48bd110a1135e1b98ba1180629ec60d8baf044a0c5c2bd886d1ba510e62b884df023223e21b9c55f0aaa2e4a0c9c095152e02545bc80010872193c7e984d706e602542b785510b3a21640c984df137621422a8c09516c9135e21c80010ade193c368809509ae300c609855517ed135e21c80850c9e00047e980950ade2fe420586d709320a3426b830b04de0dc41b5818306fa2d945ad857b0aa110e63088095000210ec21c459d8ac215544d3443b86ea28e221cc40b08722d942ce8e6f087516761d58b6a88771b344098ecb1f1110e65b2855516b50dce5fc8067177a09bc73642e586ce0d120c2c375146d057e1ba8a3282530dd411289b6812b0004368806717f2025406fc5690e2e0b942df85b90a62229c20f8421017602e4011802100260e741c880df02bd025604a8129081618448088b5f0c1e06121a0c3410ab215545cf434197ea157c5cb418596d21a645ba4129812a2a6c000812906e6061425c842309223ee20c2c12906e6021432780011fa615bc04a8bf90da2019c20581850c66126414683a30722135c211830b04de02ec05c82ab06e20dac1a08387043a060c21c8b5f043e1f9476587d90a9a15ec4a94439810a193c7e9856f17f21b44205830509320a3426b826f0e0a10e20c2c0010b3a02143278fd30ade2fe4368840b17f630340c2857b10b210ec155828d09ae0c2c753820d06d61b540c1837d0aa31c4c79082dc86e704a400086cd0c9e02545fc80670816203c1b984ab0d8612e425b8423017602e4248866f1cda1d543bc83871d8a0dac0c1826515c220043ea8b5f056615423bcc6330972108c23986c30d7612ac75b840b09d6236c1be87870ef22b4445048dba24e0daa3aac0950eaa182c5b74755812a102c30887548ef3204c89e8778887345143c34373901e1b342b7840b06e62dbc31985c908721ddc4098ecb16be2da45f985eb115f089451e443996be15545b44373887225841858372901f0dd451e47878ef2155446b8c0e8ef3235c5ff475597f6303453a88af182d1c1637585db0d890dce2b7864f079a236c26f844f03460dc20c2cbfb0aaa3032094c0010c9e025420589b5025218cc0c28859134a26d436688131d962d7c5b4857b213a0b743528183171e3c5a0c2c9b50816041c4508265177a26d408386cd0c661ddc3f487e30fb617240c28fab136a15bc327806709b2137c5af8b6906e6113c0198ef1010e029c79c843d870e3b121b9c50d08fa15ec2d34185881626d408388a104ca1b3431987770fd217247d5856f1376137a094c095136a0004327818510b22ef45b7856f0326137c4dd80fd09b2193c368870b1fa626d45fc840b0c161a6c153821d04521e1c2118021073e04a429386ef0d8a0bcc5af83730df20c843bc8e731d960acc485854909662fb21b9c2b30b9a2dd2159c5810af62f9a0c9c3cd16150616000809515b62dba04ac37308420e441ce8023083e119c05c80bb00021b4403382b3030a0dcc210801300462fe400086d10816064c04a85711e9e14343828fde812b10841cf839d0042008c20f8473017202ec75b840b03162a3c21e8a9503f2203c04a443d8c6617342bd8a90832706141b984210026008c5fc8001032615c47a7850d15262b1c36b840b0c161bcc410823f142d064e000818506e6107c2108021032602e405d87ff08420e441cf839d083e11cc233843d0c162a4a21eca9304ca19442fa82930d421c0c26c850d197e2a520c9c18506e610841cf839d00260084011841f08e602e405d8bf91d6e0004368840b11ca09f4549843d0ae23d3c286870503262a5221ec0b90176) (ReplayFast.packedGroup 6 0x1c641e180008fbf1b042ea897a8b0b15742ab8bf488d70a741a7cafd069e279a14ec35d06a627420ccc351120900062b986530d9e00047df869300c2020422288e50b0a0dc4360830b0fbd00062b98653001a061c0008593053a11ac22240018ae6194c36780010d261112055c0ab03311eee2ab87ba94c70c341b54a5b802a086c13a80bc949715545e1401b80c6006c4bd49a580023d622c2c585016609d44d2400d878e0032513c57102323b3c82e81ae942f3c9c2bc85b2934f172c32e861c920f1b7436d8a80910b0bfc43dc125064d17be2be857b157500362b8859d001901ae2068320801b292c08c85710bde1b0c26c8125060a0c2c360806b136e184451389070d9e1c64385800d024604442f883f50c1a429c1748821047e2a6454a89cb10f62214620487b804a0e842058099152d17be36785710c221c643858a4b024a046408889b700d617bc4d3837d06da0dac0c181871d86285c0a686c50c1a21ea4d3ca27134e241e4838a90934f269c52d90a7103e39cc64a8cbd1531285e52584ab00d618440928119136e298c52d8a17120f148428a8906942f01ac4db8a4b024a18442558a63142e296a531cac5157a2a8456a8ad714c610342c082e094c72b145508e7915a9292e2b884e111b2137c36184ab0a1a26dc308806b0d9e1c6438588dd0306292a46ec8dd06da072c0d54a5b95d22b9c5678aa9081a3f3a525c5f10652285c513cae7159e2aa42068acc942f0dbc49849b78c2215424d3cac5157a2b5456c8fa115ad0dbe3e78a97151239e454741ff80c601941b7400d814202ac0ff800c934b0c340128999831225ea4cbca671e4e297a4b0c9611c6216946cd49618b42167c6cb49599b3238bc2d18e32861b0c2c1868024927f018c03081ae83e307c40d880cf02f124062ea821a91db2bec57c809915ed238e36e86db15dd23760d581af01a207fa46dc1190ae206bc4bd8ecf0022022a450c55f0aaa2c021a8c59b15fa0d4449146e78dce1132436c2c104f90d36571834c907b0df441e47df8c9a2662317c65f21c901ae1e3806b0b1a12dc2b8913a8b57103430f459d896e44ea11ec23d0c6a18dc3188a4a8a9f010c783406b878e01aa1cfc5cb0cc640a4828406b80d616741cf854f09af135c31b863114f9153e2a7853d8a7a18d431b8a4c8a7b29ec3218bae873f0e7c2ce8b5e873f167429e806b0aaa15ec31785ab06ea10ec1cf8ec110da11f43ef87231476197c34245ab8c5e15ec2aa86cd0f06204c40d87f71ce63b2c3f0886d0b560c842068bb10cbe1c3c38a86a30d4a0df430e8e77065f099419745ab8aaa1b3440d87e10af615c46128baf08fe16ac2d3850d02ca138408c894690db15c43298ec1089a11f42d3850d09b2138435f86c303463aec7e5462f8af61554366860b0a9e203c4098e7316f20c84485840d1755167629e806b0ae21b3c2ce886d0c5e3d7a44ec6370c62289a436c06b0a7a167443688a111b61bec1ba8a6314ca290c32f847f113a296c766835f120122762be8515113a439246dc8db0d9a2d7432f88dd0afa43944208c070fc523761af89171d9a2d1a46dc8d906be24fa450c8a106ea236c1cfca2b081a0e7a46dc43b114123662b881190a661382450c57b0aaa1b344098e7321ca0d7446e83210cbe10344f7486d80d614f42a8859d8a9e16743bfc77f10b318d431b8a2a9003298c3218b928eff28e43218b308b3b153c30588dd0b3a301c0b086cd102639cc1af891716b23b3448585cd8afa2d1a2cec57b0b3a0dd45158a37081a17322cec57b0aaa1b341908813081a39cc4858b2e8a7b2d541e38b650efe1674035853d10020dd4537480190021b3460a8c090f06204c3fb8e731d962e7c2a0c65f081a3a1434c861b04ca0df4354836f030639e229ec6cd02be3b043298571089a216423e8801182a197c29e81a31fc615043708be68a7b14f483b48598c1a19d22a0cfe305663afa29ec5411cc214f46bc45418a7615046c2477f8b3a20043bf482d881a156446c8783102609943fb8e7306d60df434c48018c6218dc536477f82be1dfa3d6c4ab09b11dfe2ce877e8f0f197c410881f047e39cc7e0853b21c91dfe38c80df0d9a0d7c48c8b6718123b3432f8813169239cc2c090e48eeb1984342459d96aa01ac2a78b65146616742068b2a8ed32da4311c35315e5167631b83750d9a182c60486228a9f15c436786931d8101ae033806b08e20a742c98199816e0764762406b861e01aa06fc6cf0ca63a3a035c1990a9e01ac06f8a3108160e7e30f8a3a864315543ba419981be01ac2a7839f0c6e0dd42b886cd081606643c186fd0fee1c8c3bf87750b3a197c46c87690c361084355839d0722137c07e832105021a1a3bac8131d961e0c3fb857b05ba42740c186a90d4a188478b8265171d06662af85550b3a1da40cc83408ed339bc32f840b0ed20d4c5f0857d0b9a18345ff4769963a2c542be85151ce9167658d835318090e7e182863706ea15c436786cd08161c643858653083e108405d8023073a0e7c13e81f90d8a2f441b586d506fa167446b8f170af63cf22a7c06b01be153a3aacb170ab22c0a2a7ca330d9a102c1ba86370b3a1e0c40987f71ce63b2c5b38b550cbe3f0434c861b04ca0df4354836f0306153a39cc30511b51a6632f861b0d461c422cec5710d9e1c6438586531811))) (q (q (ReplayFast.packedGroup 6 0x2de20f0c4bd2059077676c855d05fe319446288c116be248c2bd851d05e2078489780910306099453587d30f9e1fdc3ed81dd1739078617f8b5f1db2248c178851d0af62304462855d06fa28fc0c18a6b0faa1f3c42387db0e2a07762d485a70cbe199c33281dd03c21cda632c6410c6629ea3fdcb4515fa2de417f8c65225e02440c182650b9215745af857b14d61fec3e887d316f61fa43df87f715c2102c2068b350ae6193c63f8329043a087c1d18f5898ff03f408b86b31245319617f837d1d623aec0c18b5f0aba15ec5358f211da51fee32f86150ff61872620d157142530666e18a8e95431eec51542858f823032141c6410d920a0c3f188131fda20243ec868705022e72141c28310121f9c11f907b050a2e7230fcaed06b2187a522cad522ad285e2bc855d142e29145504adb8d922b6a39dc73b0de5305e0c18f2716bd3056320863314a930363798e8320f5302628f85111271301e3798821174b1f9c3de907b174a133a602c64f1d1d3006489835915d92fee3e2881e97f30bb406980dd03591bd637a872a8ef31de42a54bf78dea087a5f9c6e10966160481e87129333007c4cc415f82be2a42040c08121f92f463f188410dc63b4c743837d1be9270e11189c2977f19846eb4bbda01e1c4a5d6c65f0e1e3c3c83d45478aaa204c76587e310821b8478e8f27175a151a5dbc6c906ea2a5c54685c9081a1b842598e6b0fa21f4c3ea87cd0fee211c1798621204e3c725d6c37d030637d2143c40d050d2e9607e8ba1843a0ca2539c57b0aaa0dac1b8837d03063c5c473c6a51ced0bc628e87ba851315ec36587e305122104178432f843a0c92144c57b0aaa1f8c40988411d961f6438a8a6b0c3a0df419742838b921a1c141828911ce2e7221cc4390c6218dc3198a7285f3089417c49378af615f449b45cd8af617325cec5c90c392e4e1ba8a34851f089414787ef20f52e3e82b897a96ff3aa485847ef8eda1fba0d7c115010206ba556c55d0aaa2ab25bec5cb0dca197458ec2430bf92c6e1e088d88ef31de42784b1588e2163a585c48d1e6d2c1685e861a95c7134437a90b0954321fc5504adba15a1dda3e0c21d1d611eee20683a521ee1eec3e081830fee45941b84ad7967a2a2c5168ad58d92099a523ca4717412b465968a2b04ce2a22566c39907e12b1e3648fec958b1bd42f64ac18a0a141c23a859294a718c431b8a3a948b0e8c7724a1181fa3e92436c4bd1d25187e80489128aa30d84488454186ae243a26bc86d0b4d003616c89d6800318442a886110c3e2d5430f8b650c3e003459d861f148a003438d84d700020bfc5b39009095e0bfc2a08a53136f147c48c45418fa21ff442185411655187e308855109ae0004006861f16b629c45a0461f8c22003426b823d0c3e2d7459c851b165211fc15f860d16b1187e00684d70c3e0002406c2ff2011187e5388ac089af187c5b2861f0c1a308453d8c030af618445088c2509ae0b64330880d1939187e5af861f16d116ce2aa85b30a91187e4db861f0c222dea30fc61f081a2cd2560cb250b562d0a55dc2d90d0d2a962558aa4956312f43624a718af612bc2ae82ff0a36294c3e8884314d63b6c0c1837d225d294e3df8a5294df102c1d1844494a7232c2674a3f85fe3aec75849539d96152a465c0fd064d21fe3e887bf21ed21b63f0881090030dc47fe836c8fbf158c5ce46999012201c11f8e730e1e1c5435190288c470f0c22246179012201c11f8e731f82409c34c46158cbe1b8c387453d8fc6210438740ff88e21072000c0ff00022a3a15fc775207e42da0b0c8270fe217f2000c0ff1536000407f8a91001a2a5c545851b1512103430888ca81ff000407f8b5f101e003438d816116f21b3429e88131ce6206c3ea82bf14d6185431186168c2b14f440d87d50c4618545264623881a23aa30ac3050a7a204c3ec887f0c1a2eaa15fc00d0e3614f440987d9173e1034306895282c300345a240ff800203fc0b08b55057e003438d851b0d9a2004572434b841621b215fc00d167103fe000834b0c2a188c006871b031a1f7c558851b095e1b3440d881306a61f0c3ea8e73099e29ac36b857b01fe3c5c38782bf1e591f7e3ef861104791f7e182851b095e1b3440d87ab0f861f541d184cf01fa1f7c0c18a6a8c47057c3118305001a1c6c3668a4510361f545b284af1656103473c818306e2099464d8a6f0c162d8a43fd05b0cc6172c814434b94e2294c0068a3f069621fc20686cd0642187c1ba861114ad0d2e5388a53001a28fc38d834b081a1b3485a832086970c143668a5506ea1b5c2bd881b1e2e1f541be836d06d6060c7618f2706962eda538c00d1649294e0068a3f0d9a1c6c5298b7f06ea206c40987d51ce61f640068bc9081a15048638bcb0c162f1a38dc71b14e1185e3668baf16120c84371857b05ea151c30b870e95630d4c55886430c6a2892558cb050c6e288251fca3f0c8618d452a4a3f970618dc51f47df8fbe3aec4bd85f500221c245404aa1895e39da540c1ab035e03440454a79895e39e2538ca710abe15545be4a7196fe15645dd4a438d4a418a30ac37502be10ec5158a31081a1852400c8010c6a18dc5214a6b895e41ba522ca6b0c6a18dc5224a6b9736190c5354a6f8d9a2d945b38b2b105a2d52536c3bd0be929964078a9a91cb0fbc7d4400181be) (ReplayFast.packedGroup 6 0x417c8129153e1bb43638a3515262d5c1ba86d70af60bd478b42fb8012000417d83318aaa2d5a17dc001153e009c363800900020bec43d80270012000454f86c705f20bee5498b9316962d5c2e687c885f32cf45388b5682670c1417f812991022a4a013c00116de00260138009060a1da400482ff004e2a42035c557162d009e004802700d604a418288508253009c5bc407b82324212035c02700120bfc54b4027804e01ac004830500f63b341a8830505fe29fc76682ff06b2241203dc00900d60c1403d915700f60024035830505fe1b2460c855504cd01ee00482ff155a01ac18282f3183201ec28d8a8a80f7172436486d70af6356c54c8a8b095e160c3e6908d081a1f441d183ef1511009e03d857100d617243198009060a0bfc17986c3004e30642aa91570d9204a2013c07b00d6002418282ff18320bec013407b80d6002418282ff00f6155460c407b80f601ac0048305148901ee03585c90c66002418282ff05e61b243d485ef1516356c54c8a13183204cc5db8a890ae62ab448386c9183212bc3e6908d0fa21c52035ca3d00d6203c03d85710b9218cc00482f30d861b2411285eb0eee057e2aa8b5e80d7002417f8a9a801300245b2833102be3b34443806b00123e2a0afc88700d60cc42c6830f0012057c5aa85710d922d2425985811d1a2cac17c85191636246217ccd5b05f22d9a443c00916d11fee37486c50bb3176488947db8c9e0f047ac47c98966206c54187d506fa3e6c2a5433180122d9403580090d922cec519833116a901ae035800915211de6382802480d721ec0048b65001201ac54843ef8ae60fba3b6c557050501ae3b6806b001240243bc87ad86c224623bcc9f50a3e23da3b6c06b0c660a2636b82890649103e2c0873687570e8c3d642e58776137a035c00900d62b620f1cf1f09e101ae43d807a80130b944cb85550012078c28a85210a3601ac2bd839b14ba240c7668a5487371b5c3648641044a0dd478b877710360df43f487d506da060c2a586a90bcd01ae17281e30a36148400489970aaa2b5403588fd1d9a28b2035c57b0c66148428a85550d920e6c2c688ff11b2046458d83a3144e0edc52084210306103403588cf063e335a190c0fd0ff5078e004899705ca078c190857b0aaa28e421d864106a61f2478a8af906fa3f22190c6c908760eac2bd85551e2a206c5a7837d0faa3e6c79341e38012265c17287790c660d743b68153137e1554319857b1ab61b240c683750fc60c840358f15206a1f6c20781b70b4e032c0f184870fa71e2c3b0476d8aaa15ec3b687c99e2a0d441be87d28ef315542bd8779145e12cc39b90a68ef3155456a476d86ea31623a8c4af0e6f208440f87cf1ce623bc2a5466784ca08fc5ce42dd8c660884606400985ca0024290876d05ba0bec766890485f7145454642dd85ca002428d876d151500263b68a9700120bec25b86d1132e0b943b6857b0a8e1bb45c7818305ba0bd476d42dd90821f3c16e840d1cde2a222a3cecd06e7298448242fb932e0b943b6857b1ab61b5c2aa8a8b110e222c54c85830f76103c544857301d61f6c42085a70b523b6c38781b70196199c39b40eb951612bc3de87cf0e2a1332004c99705ca1db4004832d0b92155436485ef0dae2a3425980eb06fa0dac1b68ec303061de4101c131068503ae2598555031a2fcc78e81831082210c4bd88150f92080c07584f105f61d4481b41338642151c5464009932e0b943b68009004f29fc48385c90d922a342bc84b3004e103454486f3103e2c6c3e28133120900262e4899705ca1db43648a8b0bde160c3dd8d5b15122a642b9864f0816241c53f84af151a285c004818306e500264208843102a1f2400447a98a2a1ea4555499785ca1db40e4c1c9151d0e6e28a851b149d0be624c864f012a0e6a172c07b05f212dc5af85550da231943b686c9132e1bb45c789a5101e206c3ea8a731d860b924d2cae714ca01ac7378aa8932f01ec17c8ecd0eda1a9e1a88a9a85f32d7c2aa807b0ae231943b686c91536203c3bb88131d9615ec539826505f2060c4cb8e77044a12ac3548a1885f31b243f1884106da0df4541871314be1a9c17c47fb874613821a0cb1b06811db643d807b0ff61db2472c6331819233e10f840d0fca3b2c2a6434d829a2d4c5f9837d06991fee5388b5b0a361b5c142c63305091db63b68b408fa71bb439c476d80f6187c76c876d0a42244a3b6cc150dae0a12395cecb0e2b0e8c1f7c64f0932269422285770816152217ac37d0e710a2610e8c0c80f7000403d8b6e843345743f2407b80f62da20eec2f50dc61f3203dca3d168a0774632807b05e60c145bc855d16be1b2453288131d9629ac0c184af0b920864743857306420a24371861905f22a1a03dcb79168a15740ee8219168a31940ee8a650d9215744098ecb00f6060c5358b5e80f72d140ee8999003631941b88ebb12f63b0c03d421994ca2d7c1438b3480f71724364855d14ca204c3ec837104ca187432d87e310820db41be8f1d043200441cf857300f61c541c28a5b0e5615ec78b86d50d4e0be48a883ef22811cae5ff88e517c10fbe1f786088e2b0dc4132836d0d92157453286fd0eda20045af81cb095e15ec0d68bd100d2233c54346658dda3b7a0eec1dd16d10bc61d28f130e550a0e32f828283bb2d1463287fb03ba)) (q (ReplayFast.packedGroup 6 0x2efa10fc6c9069a1fbc198822514ce20b453e40eb80121ea204fc7c9060a0a3c53284390d9203ac09980950f920c14075828f14ca10e438a86c9000215b43f7853b013e13841d1821f0fd61e0c5af85591669027e147843901d61f2418280950d9229943f7853b0cb2266438a86d1000215b408c8123013e123c0c181870e7a099c26c86eb0746087c3f28e730fb20e7c5ba448f860a15b41b681ad070a3fcc04583ef0b75027e000856d0e160c144cc818d0b2216bc0d3819f04a23aec1b683711aaa33f46ea8dd1191a0e0c761805b037640dc0218457018a2fe46e0874f013e3722075c0951636025438a80010ada400440780010ada02543e4871509aa061c0d180eb091e085226ac30513320db41b883851d8605343fe448f8972135437340eb8ada1c0424780ea901f00042b680950f920c144cc871503da05348008305033e0dc476187fd86921aec10a47ef95d22b3c4168aa88f9b07b40cf88008f93025414787150f9107c6000856d0232236c27081b102a207c482e47c98f921a9e76686a68f9300042b687c90f9a054435387d1823205ea3e6c43503551f2600087bb83e61a9a3c3c173081110ee21d8a968e7b0c1435d82668e771b7c5f6472b95862b3c2c08ac3159e3d0c554453b94ca14ea38ac0950ccf14bc00046218816188229fc0a7014a0e1a099cc0317de04cc5d7453b8d920cc41128a5f14ce04ce2ac8132894f067c7a04443800215b44bd8011150111060f985c2886b046435340eb8ada03ac0cf85bc869b37146e786191bad0cc6526822515510be624a84a720850b762e4861a851f221404a4267966a2d7c2ac834c81d7138422085b8812b025407582ff060a099c14442818aae158c5804267850203ac18282ff05e6025462086c91832155c25782670b921b2453f86dd0e750a0604a80eb05fe0c145f240eb850202540758b41051e1b2454b8a3916b60dd4320855715c90a3e00087170da6301459883a516b6333c87b40eb8502025414782dd00021c5c2b680eb14260cc41af82f911f903ae04a8281051e0b7436484350aae1eec56885570c660004364856d12621f8c1ba80ea886b18cc18a8a8e85bb000438b86d3180a0cc421a87bb0dae0b744ea4331954228c2147c28f01290c7e1c29042862b1b5c1128c0c851f28b436b82dd13ad0a264288a968503025421c828905021b2454c8b430a762ddc51d83750aae12bc36b85c906290a0604a828908721b2429d82810aae12bc19886c90506284c36b8ae5214e303418f906a850310e45a08a2d05020a3a198ca9708762b92147cad716810a2621c809505120a3c29f853b08863304598428f85121b2414786fb0661160e5e0855917090cc65928b39168620b45a0428f851e2d02144c331051214fe2ab853b96b62d7429cc65f1dd2429c1be88210cce0daa144c53905122dda29cc0010a722d6c85384af10421cdc3de87cf1fd2160426783a3169e03f42948329092e1c5475d4539850628c4221c6d7095e301a198cb410b920a3c1408a5114ae356c32f90a70a76456217dc65f2082429a140cb391686160c36b865f214e303434382810f0d0a3e516819785062d0a04ac095032e0a3a143c5351e81065e00086b70e2e3014632830505fe1b245328351168a0a1c5bc85c905f612bc0cb873d14510bee5338331172d0a1e5328286832f08940cb87cc851f0254632830505fe0bcc364828f14ca0d44221828716be12bc3d583a5175e2c245d885c905f50a1e5548ae7143a0a1c567444398ca1b2452c8bdb15722c4c5ee8bc306ea1724371865f05f6110c29f85392155110e32f86c90fc63e8c42085430c290bee32f86e303ba3a1c3fe88430c3614ec30a428f8002319418282ff0d6e1b242b68a65168a2a6c5af8557095e1eac40d83a30f861f5426780fd05f606ac87e81830a963e1c2bb840b051e1c0424b8444851f15b43858443215d02565bc8095051e2d12198c22515b50a3e1988b5e812b0a3c04a8b788e2b12bc2ab856d0306152c7c38577081616ec0d08446812b2d1438a80010c9e1c5c60290e9012a1f245328c650ada1caa3e6cbf721ed1cae25785570d92204c39587aa8f93299c5678225000215b42948f411852068475d476794ce29f450e85570f061fac3b389c88e2b1c545a247a98b76170c2c487010dfe3ec475047158c2e28f234cc5770b75185e5af876d16f517be2c18684851f0a3c5a28b5f166a1eec5bc40ab830e02aa2f5c95310250a3e1478b78893f155c099428f98ca000424f87170c9e43a404a87170c9e43a4532849d16be0a3c5618bb90aae297c11285ea851f29945af86c90266155c03487170ada296455c8a65044a0a3c0c381a10b7e165c23c86a105aa41ec3f78290851f0dc4132828e8bd71b24448449f98ca2d145af8b7b0aae197c5a986e1093d0256327849d1d4202542388f808b07197c34c853b0c2d123e2cb848f0b85127e2c0849f0e1e060c420866706e1127e3708581096640f438743ef8152165a1a8c3510aae15645c343519786158c5cb43318f762cd217dc1f306a10be60f982f5892e3d12013c4af09662ee2004c49f091e02f2000c0090002009c5b041338b021f22013c027001200045b5412984163b52013c02700120004099800900020cc417d8027001200040948ecd05ea2afc54942f590f604a617d80270012) (ReplayFast.packedGroup 6 0x66c5e14111869a04440c480fb035605c446e44359d260ffc21a44678dd60dbc362444b89ea05da221ca8d087b0d744ec443990062a2a07bc34901ee1b1221ac10f064d10863768294882b043c01243ff86020c0c012436f860e0dba1cdc4f709e61b121b9c13f02f10dbe184802485a30b44126435b8afa2f82144c87d051103ae0cb8a90813f027c075434f8dda12fc18486c4869b15c473680250222136a198c56d1fad0c56042908685f305141a142f5822e0caa14ec6c306890a3e0f985ba85132ed42c08bba850724dc49e8581127109d654d89e706b6248a0facafd13ce0d5449141f196be15ec5b441dd81e203cc36241a38ae63dca0d0c357112906661ae89e4832f2a8c5b440df8af616ca03cc0ab032d005e36785d10c9609cc313862b08e6037c20d839d0722005c2fa822f00f2065e1a78a9a81bf174432582730c56019c31380850ae6037c645909908320aac163869104520bbc05180dd004a06240d640798ba2192c13986270c5611cc367841b07220e742fa822f0156005e00b82730c960c146f2902d06d60e0c41290430d1e01e415440ab853a32ea04fc1f10a2207c428f8914812b002c00b8047009a0f54204401b812a1434000856d03320c1400d8999013e1c5c327849d180a170c2dc86b103da07740d0837112f63b0c13a801503ea0d2204fc0950a1a00040d3809f147202540cc809f060a00040558b41032e147c2868a9716b6247c2ab849703e61a641cd41979682147c76c891e81572de404fc199013e10e404a80ab032e28b428f81a304cf29a450941a39db223f20cbc50d0002065c0d1826716ba0be454c42678a3e143413381f3092e1a6414141a38a3e3b64490851f04cd065e376819716862a2c11286d720f61f9439c8e7306fa400a0cbcb430dda0c14000856d1672065c32f85ef08fa0c941938ebb0346067c3d440ab8b92066421c80950d920a240558a5914ca1d9a055c6171689027e21c809503320c143648289013e10ec055821f968214445a7409f812a066421c8289013e3b9c10f8511051e155c56a8a8c851f14445a3421f967217245458b43166e089436b865f0b02179c787870e813f10e40cc809f012902ae5ed8c03093e2fba04fc50d0002125c1448a650d9215b45af8027168a155c3bb87bf013e07cc17a85bb0e0215dc0558597043e11c40c18445142206aa144c3050a1a00042b68497064a0c9c75d819f0346170c2dd8701035f06bc7504199812a1434000856d03321c5c327849d180a170c2dc86b703da20040d081dd889606be7c084151d49066604a81dd03322214000850d084214342b6833106e506660ee828f18820a3c0ee809508720a24000819920da07cc286856d092e17042bb80ab062a2f941a68183100210f40d581af0d861af4059830d076a0f8c7a88408869b1b24141834d16ba2a141ba821e85070a0c31784c710821f9c858434d86a62a6218ac0010ada07cc17a8701092e1704055906d0b2e02ec238843d1d4211140a881a307fd06660cc8c0085f3155c56a428f85fe402414781dd012a28b428f88fc851f02540ee82ff20120a3c5a0851f123d0a3e30f851f1242099e3b6891683e307c459b41998a3e06620f8c5191225077621c809503e2143400081a716f2172453286c9168a2a6c5af84af0aae1ddc0ee8afc843f12bc2ab85ea842f05440bc41f1910a0bfc04a850d0002125c0f885bb168a15dc055880116f2060c5af8557095e152c3ea884716f6185457e41f180020bfc3e6832682673e4c04840eb968a027e5a985131245025604a80010ada027c07586c3060a1c5426d8119043d03ae38a8133012a1b4400083150e2e3014523856d0e16027c14786c9042e07c407581ed10be128c2cb8475214e20843f382f9074642c4870843b16b6099c52442f98f0e138210bc715086a04ce04a86d100020c5438b8c05013e0a3c333813303e203ac8538821103e39cc10b8183033e448c255836e842f000407581ed0e2e15b41b6897b06fa0e0c00a82f90b7215dc76d41f18da200042b6907d096e085a099c5470da2000438b8c0502660dcc00081f303e104ce0998000862b027c04a8715069a10e4000856d062a13841d190a710421f9c85885ed21c2088c4e24315812a027c1a68439062a025408c834d11f2027a18ac11906be0c5447e4435813e025400084218ada166c198cecd023207cc3e881510355099e2ac8ae4834f15b41e08497042a138425c82670e02113c22281a706610d361478a970872027c147853915310cc675285ba84cf15b42e185b9034e3a94223421f851e166c1b941338a620dca091c2650c41027e1478095000215b438a809f0d860c1421a84da813f02543688001013e1c542b6812320fa12dc09982178dda129c5c74133851e02543538123812a1b44000809f0e2e30144cc8a470e2a0a3c36480eb03da07cc0a68a6502661cac29d8123042e448c22181830e79085e00081ed0cfe16640c681a7033e3aec1b6897b1aaa323467e8383002a008c81b82f908421d4c6e88dcf0f1603142148488824700043dd80eb80021c5c2b685bd0b8602ac24a8596813f1c5414780950da200042b6843914ca1f24182801b1332027c83e84b70dda10b409184d9171e30cc1c984670bc2061c0cf81a31ee219d410b836b070603ac210821f14f62b9c6128c21044a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb04175481d85823fc2109c2130499001622a81b502b213a440e8005153d20760ac81b509d2000a382c455103913ae2e885f4837306e458243d9860e13ac382400380060f6258ec4e9153d181e303824c962f1d243cf83de96273acc09d42eb85260baa23bc47707e12c263c5874891771a0445d4b0588ae3a5a273c4e716910ad60db82b50f412b9e1c9902e92c311c44b04adf864a3b4456dc0390255167e4888a8906be2cd20b3ccf50b3e33e20aec15d187a056c67b415d82ce05722ffc5c70bfd2b5e5a28985020a2a6a56ac36f1fb92b460a48abf8dda141255cc57308892ac636786d3041208ea3e5c4f10f96331a556c50f16891ec60da84e902750ae602e82b88827109c2f586190f621e8c2094aa9807604ba2f5c4270bd52a8e09f817c9543418482f82aa953f3c04001800707b12a161b881d106d52a060f785ba8a9312bc7d7854894ff15742b0894c94f7272c0ca89de94e715942b38b8094e315b40f98286824b04942b8893e8b5b11fc2d64a6b895a14442674a678ca6299a534c52f1e81299e2b783cd0d2116761e3859c94c3103431a8b050a910ae615c872a94bf195c747473380ca018c399462d815e02b403380650c592976624861918a907960c781e494b701940318fea94b315bc1e690f30e79295e31a85670fc529564c18c0b12fd29465e9873e9367268c2ae89b2933715842ae899a8cef2b7c33b4a4f8ba200841398769106a2926239841a948f01940338834948b19541e98c888e5309cc39480898556034c0444a418baa08a439e4a3f9d623f9401c89a4809f4184027862694530de42b087e2944f0e9439f443d887a2d4a508c3e70a0d04e607281388e0f1b4c03c46ff8e0e1bfc50880bc9433171c83a4a178c662dfa474c8e9100128462c4903a9393400c78790ec938b192c2eb8626934b09cc13d82388dcb1b9458e498b8c12262c19d86c493333bbc7584997844243b24c5c2cf219925861ce842292b30774012408f9fd22332019c033011d254e2b783cd09b1108621080248b37074c2cd41bf837606cc0df8cf8927b28dc6058a3a9273115422c8e1c926f1c240d64931896e241e37681450a0d240e2bd90e483c71b840f1871291ff14c427048f98ada062a067c709055100b601680ce91df00d47f948eb896e3eda473d07d0ad2148c01d84d891bb11e444244df8ae2137a46dc49d1ed50a7635d829c919f06dc0658740912315ec7398ecb11ce1c3a445c56f09c1221e36585650fc52216169867882cb055c0b18165187109de33982770c4d220615a8ef290ff06dc672438f871e116c1ed480f8a5e448a3ebc05d00b631d23e6c45908c6328a3bac3370f99075e0eb8e948ecb25844ac42c984220b24125414b81da3c140a5454790aa00c40538efa81eb03d42a3446f88de0e5c1f845b1922a077c4bb42c7858e3cd42d84391809e417c2fa40ff872203fa232c46508b2169a3b1c647101d1c8657583531511187637483eb0c1117be0a2817e8bd7114c243458787fe009408583268a8715a425187171f3113962568cda88bb0bf42f7849485f71b2479186a31fc10b5e08f853309b909a60928ed0840b1b4c2f541c58ade113a0b0c535051d02662e5865f0dae0d5c3908161200618bc0e282050d0e2024405823f0fea026430e85fb0572139c1c087850f36210a102c6d70cbe172c39090030c5e07140b083570d8e0b6416b82570bfa1fcc3fa823f1016026430e877508ba167c102876309ca150c2c38f770fad0816102876504d105862e5865f0dae0bec379825702c121f66c4861a90f7306c31f8bae90db09e4135800090bf033479f48558412092a428c45509d23812423c065059202f2421c45b071e0f62416c0f5052d203e2e886269007175c3b447fd8f3a1d1c09b47ef8fde0df41a147ef9aa6437480547db8ae23e7a3e8c55f10a901ee2b8807a8f9b0cd46f147c98b8e18fc85f47518af61d423ddc04b00921b0435c83488f570bcc38e47a9a0d61bca3b6c6eb18951da63258f968ecf3b4411d47538dbe404a0d1c08503450b7631982dc8e9f18cc5ce412d8ade1f6a081c1031315041e083812c8e9b195c645473f8c6642c239ec6531f95094607682508e77008c827472b80863bfa224c1b70e7d000e0218002888f112438484468e2b1b243f146e78ab21dda35bc4271b611ac629891228d4f128c3504699a092429a348c06100ce1132210c36f08411a3e09f834889db05148a586c31fb904f681b84ed0e9a1d1409e40cf819e022a2f0c5e11652158c59c46678ed22a422dec5570f55129e36086b9068d0d6e36b84a6861b15dc2de4111861a15c4736811100490ace159835b17e9196625e83a08c430c14332461f8dda2ac213ac48904e915062be8818886b08cc21a43598a8227441ac88f28a830d842a041cba25e072c40046179d922a2230ac87f11d508d611a85ef841219922f5c2fd205917862ab8559164916ce1df84b909bd0a5637482948b5f018c032837089ef019c27b459b83b20db22c8c2c1058e189a2a3c1cf029914ee0e780f5029514e600f8f8489ef0e4401244f5873a106a279c349068a07540a644d58d9e066c367842110d90fbe05283ee898f1b3463044a78dc21cea24fc58116a512560a286651fba123e167824c89133044482836113950d36169867c83370bf48594027804e) (ReplayFast.packedGroup 6 0x42bc03a4c7180623bec05390530c060fdc2a380311df6029c82985f701b602fc7b1904d08022ac410480470c1a3d3411d827f05fa3b446e1838903c2081439d84b9073a063414681ad080e15b439a807580ea31a46038925886234ea03ac075124a34f46cd8730924b24d44924735813e31c2398c7310e6a1e6c3c583db090a34dc2d28cf29b87151c0188efb014e414c37580a11562082430089589b7b18346cb4d4f8cae24ea0dfc131036a06fc0e18d4e9b0b361409a41e59c32363c6b08c9f0b4a07926d5c5110a3627f26d1c03102e6365a6cdc45508b2114c7264d99800a38726cbc209064e08ea6c6c35715f5362622c86810915361e2318b168573070415c4d8589d22c5a6bcc16b01da3c140a64d578b8607342dc4d558ab2172c32e8a609aa73d0425187869a9744a455485f499e317441664473970e11cc3b44ce195120ddc4b940e383ee038a43fc64b0bbe09c431341bd800a35920d9c1b3037606d40e08d4a836721fc0d981bd19e121fe43f8ce09aa3354467d81b319d135460dd81b51aa1325664a861b9efe3dba217c42f084e186a4d3c6d11e31265685b8f8d134d2566023802f12b122ee83c85650ac62652421c459117511063848701088110462088f3b108531962b183a51e26430a60dcc6514ea18dc60d4d2d8c8218fc5154cfd84e2086a672c9530d7e1cf266dc5331115285e3648a169937326c4104cc988fe1a22078c52d028a05ec664801f097e03c43d88494887f18d421f4cd7878613aa568c58b15a133361f58930999718c431a8aa699871bb46614cc9828a05ec2f7802f025d331e2ad8b5e998b156c48b45098a1213d42834cc38a0e33065e082cf018d32fe2958ca107e624c2653c0ad06de329a65dcd650d02360a653c6ed1dea2b52650c4b72009326e3de8f6897f705143d849638aba258a5fbce7320a1242e4f0890b13c5142e798850a89df1b6c25985790de62fec2774a5f821a047401241e583660792357c63f0d5d17f636f85fc8e4f1c9c52f47b18dd22fda002c0cb000905660ac87b08a93155c2a445ff8db217fa42fc45910bd006e2f1801a834f14bc0d3441188b61042624c53318912c562528b14992b11547024129853204a2172c56f05c9236e32788da84ef176c13b414b82d6052a498c5271261211e0258846838f067c0e347d780b21f5a473c4b711cd1cee00e873a81ef0c2407b4bad8c662eb2572c6c715c91126064844885e3158c17849b18c6626c20cdc6d3033503460688f82991f034487c4c8d80723b5a645c1b502ae079a0f2c0c103c9093e127824d065a0abc3954c898ad6170c380844480c7012403181cf092532160e980ef034a062a063c6bb018d188e2b58653092e188a631c71718c531fe20284010519023e2af83a50a36023a5ddc11f177531d62ae8a43221d31862b8811918b314cc7ec4c5588fa102c55c45ad8abe16b252fca5f0001312e2558ccd1781233e467879f0e09312608e83c909b92f9631d8be49887091c10d4c418d96419261fc3b709b130f608c81808d5f158c35741018d96040261dc3eb0dd212dc2804c398cae1c2a612c52b0a052f7e3688bde83531f9c3de85e70dee06a2611cc391846198c6124c398cbe19846104bef8b0e046c76845fd8b96198c2fe429186f201b42b38e81052118ae16c8bee859b18ac31282cd0cf530ce2b784d885c315641704c2984f6086a109c34706920b3c10941d183a20e1a26ac2fd09a91c9e3248e8e89d7191c2754235828a1c9c5e8836f046930562bb8c9c98233b44799811b1e991dee32082250fce1dec8af4c0d8b8a1a8c84186269813145460648339ec220ca55fcabf2146051c823443f8d9610fa5adc45f16b5301e6348d2c8023004400f812a980b048408785d8811b03440464ae38846111a55ac3a515c5293e0798ab488d316242dd84690a05005e1398a4f002e3ffa3bcc2fd040a1de2601cfa7045e2e4a600c0ef03152ffe6d5842b1909071e07781c703152fe638b8ffa97ef14b47a44bf58c560aac23990d097e3007c007823897df18f43309119226d2f9e325827305552f9623f868497c3193c38b8e7c97bf1c5c803483f82820c1462146698cd2200a336c66d107d2f761ff832897a70f3c87d4bb985fa0c947ee822d028e00921f6c1450a562ed41238eb1177212f41f6850697732ee45e8c039006205f25dcc02502161d9a5dac2fd0cc92c560fb85c08203159408049438a52140a080c10120c924d688189350a3e14845da4935a20624d45f3493b892e080249ad1030a3a2ee2497cbdf0afa2fc243bc877128624d4287893a9253074c58a487790ee302449948778a3621da492c9251252146c497415b97a233e40ad8c3e97a3058c0ab8c3a97831aec3618346924f431c2e589268a9b02dc12642e1881a0b842a641658c72171c34290950bc905760b2815c977f0e8c5284bbb8a4e3f425dbc303021e3f9a5cec3790c8601b42b39142972f1b4c38549a78c62269a445c3c111152e4e32a85f4881f12cc2074b8f8816068a5c4c511099b12b41d2856309992e1e32582730c55292e1168127065126ce4d985650ac22f322c2c58514962f3206ac0d5010d0c5632b83148e1f0acc3874b7f8d821ae41a245458a8a2e225b5c70303612d6e1c6903896ab19d433d84730c552cae28a851b166d0b0616082ee85d7)) (q (ReplayFast.packedGroup 6 0x214466e4453841205bc8998031049a02b4038813115620ebe02383ae85b71bb416d43af8dda0fdc16dc50721d61b0c16f424f841205bc1689061226600c412680a71df61d9c3b185e302a60cb4247910500e2100420283f70c22114c2bb824f05b63c0a127c2d1091e41847328e271c6a337c7068e5708aa03340e080e500ba093a16dc48f20c2308c36b86f3103e39cc241848508c607041d78cd91c423824072805d049e0b6c48543af88c641843408df719a2384c02e80e500560e2c127813509021d0c3c883ae890b38bc3408e108907393c3408e1888a7114c781845309061a04717870d1cc5120e708870d1c49114e7328e271c6a337c7068e67019a039422b82b880e700a42298429090a3c94039442180ba016402f8c98883f14bc2b484e0876338442748e0e86730e2c02242df8c3e108216bc93510ed08666cc8d9482df0824018860d0476365c0b782fd0a8d05be018860d1b2e1b0c104823b1e9a180c0388131080208743b382c9138a1ec416b816e8373393c6b88e571c32016c421416f85e624940b781b395de2d4c1ab89d882df1b240b7833903662de45a285c9043243b20d9c35713ae278c28888e482df2be45768afd0a221b6c472416789d23252022c04508c63c2a03ac6eb076101c61048405080e01c4899824d016e02ec0b78599036601d435e86ed0b2a06e43088da302ce33e469f85a51a8506e61048071049a02ec0b780b7226601d437681b3015a0b442479061080e00c42cc8595037101d60d9816f041201c41269133080e0fdc03a8599017602dc661858e80eb0824018807500e244cc24781b3076208ec308816f080e0fdc89c82de87630bf41a342df84120b44247824d015a418401881b9808e06e43098763052e308c5a9857d1a8d0a5e59585151cda254c5a88b47169e16ac59341b99a8a34943868d42836705bc1048071049a02ec05b80ad05a241848998075080e1004018804702d604fc0a28767004a1d8c30890d30b2e06cc36b8b2b0de6207c73987c5052e06e425684b316710a5e5a88b4d168e198448141b98b9a13c20d9c59918462d145a981f10a1e399a0b7c20900e2093405d80b705a241848998075080a00c40d987670ec618440dc816f028a165c2e081e996ce2d8c4ee8b6916ca0266318809883cf132401583b0837301c48998031041206cc3b3861105a241843b1848f220a10140f38d231a2a06e469441e7841201c4168906100ea44cc01881b30ece1d8c2f1824d01760cb4882840707ee1014200817b03ce346c68c8d1d196a342c68b8d1f127200ac1c584c907621e543c787930f121e5c3d98f650e0a338c0f486610905079e0389133006208240d987670c220b44830876307ee10140f38d35037234e20f3c3f700ea101c03891330412093466181b302f60b4483080310ece1d8c2f180bb065a101420081e71a8234f46978d11196e0e2c264802b07621e543c787890f1a1c347b28d3f19ce07a45ad8d3b12523a940f98021052d07a62128c8f083e1cd20f3c1b300ea101c0bd8071226600c410487670c220b4483087630bc60cb42008455019a06e465c8d451a62344c015838b09920ec43ca87930f121ecc7b2848519d210942188c8f18e506e63408f0283670824038824d055e44cc168848f20c2441403a840707ee10140a9817302d6330c0dc84e7008a079c67a8cef19f633e46768455019a1a0402e8d890f6e1ebc38f87a105be06cc13f80ef052e045c79441e7808a079c6a08d1b1a22348c23180c900ba06dc44041e78196115402281e71a2a34a46868d271b1201743d787b50f421d7c0d981e901de063414b41e7819606dc0f3875b0ec21e843c5805d116e122c3308d1289cf34d469c8cf31a42346406581b71b121f4c0f341b98aee17042d188ad09ce34e46798d191a1e1a04065805d115206e2456cc6d1a45168e69e8cf71a8a34dc6928d1d019606dc02288ad0d022c122d0cb490a222cea0b3c5770b4616840b345a38b4634f2038cdc3041200c4306823b00ea1d9c76c8f4d00e21cc614c89ba8e031b6c6044071841200c403a860d1e9a08ec6e1876700e20a6c76c89ba80e3370c10480310c1a08ec20280750802011c03884470b87019c1028bee80e308240188ab1080201d420283f7080e1814307860d0c02180c7a6823b18d2370c124876702e601c46e18075019f0824018860d04763b643b3811f0c1e2ac438c80c38aea1c2a038c2fd068e3b6402a85c103b21b1402080d904fe01c40328061019e0aa438085c280e3166476c85f702a6011c5f780bd071208142288c891eea1cd40618cf51a82346c69a8d2f19ce31bc022802900e1030e06180c50196319a061c731090a1ecc3da879b0ebe0f6c0f28d2b18d6030c6994dc380621834104823b1b7b0b24638ceef0121168e2d18cf698db1c346a04bcf8f6212f45e74c69841200c4306823b00ea05ac7f24c078ab62ce2492caf516de0d5c4ef433d929225a41ab898480eb00c455882090a8e3bec05080a720a61bac03a833d0c1a18046cb8d7903c22562102c39d04091cd66348c07124a31b203ac54700623bec05390530dd617dc06d80bf015202940508f631d7241342008ab10412011c638840707ee183430086031e9a08ec13f82fd1b7a0d1c077898b004a39b452783890e760e740c68c7f06ce0aa438087350b2e) (ReplayFast.packedGroup 6 0x35841758d58817f03a477e8d850e861d14397875d03ca0bac64b8f6f1bf1017e02f8efd0e921d143cf875d00ba07941758dfe80e704a44c5405f9aca0bac6af405d8e0a0e3c71e405b9b0e04ea021c32d0bee027404d8ab1131604a402e82bb056e016c1758e171c42010c6b1405d9afe39940218e5280b738246ae8dfd008703a46c24007808a000c157905310aa0824018860d0476011c2e14003805608240188007091e180c3008eef06760cfc16780030aee0fdc202804500aa2ac402380c508f60c7a003c07102620824018800720c20b2430680750475001e0188209019a40848994003841201cc015804500622ac410486050c1a180411d811706461b14001812905923bbc1b5400380ba1094001803115621004038802b02e6101c0228153080a0fdc2fb86050c020824306823b022e0c8c7ba80bf08b204c406081b5019e032c7a6827f0086011c003832d05923bb412587d7015a02dc05d8bcf0b2e1dcc09c40078086016c02f87410e561e7c00383db1ada10a463b405f80b2017c63c405b80b6153a067c02b041200c4306823b064618043028ab1018903060608c83018b019c362839d12b103062148427190102fe21280bf1b3e36cc362800517fd02fe0da80bf19461f346568cab09d204dc36280e9008231ea05fc1b500b2030405f8e3f1c6e118c58e40bf80b2109421583391ca23924362800588e213d2001c05d084a0fdc202804502a6101c015817300e210040188ab1041202fc302860d0c02180c11d811706463dd40028e651ca636d47218caf0d8a13a40da838b018210ac0018e5b08a213d2002c0c5019e001472384311965033e71d8431194903166d28431190d02fe1048073818a44ca02ec3f7080a00ac022840702e601c40988401041200c4023805d00e6033c19680bf026a09341688cc1198639947298db51c4613a40ac80c916a62c9c3a282150eba2cac645413582a608243068603047639947298db51c46390c2e184e9036a03241c58e5b08b6000a067c03104120b247779133019b18340b740bf80ba01cc1fb802b008a101c0b980710062082402380bf018b41842479020817f0cb40a98131156208242fb86050c1a1804301823b022e0c8c36285c30252366c6a880c5019a02fc72f8e4d000a36ba062c2191c4d02fe02f80430e821cac3cf80e9071e35ca039d05f0586183c06c405d87ee00ac022840702e601c420080310412011c05f86050c1a183c300823b00ba01cc7a38323156208246388459022e17dc0a9832d0d8a170c0948135018a0f7c1c7870509d238f2062c0c51ada359c1c680ce825339ec60040cf88b204f46ac8d6d1ace1a040668412818b1164021805b037603a4421872b0196363a039c45900560824018860d047601147a6827f0c02183c30285f707ee101402a8153080e05cc038813100861004558804700ca0bac164829b0252256419680750b86111c1c48367019e166409a83db00e6016c0dd80e910861cac0628c9e80e704f46b68d6718ee033403941358f3a1e6c3a387b31dfa217c09e405d8056082401880bf0c1a08ec1918045022e042c7a6827f0c02183c30285f707ee101402a8153080e05cc038813108022ac4023813500ca0bac164812912b20cb403a85c307120d9c1c2884708a201741ed879d0e8e3bf46bd81591a99017602e8e36826b17dc32d89c51fee06e40de81bb026906f66bd8d5d1ade35a427484630d8a0f7c4b08799037a35d209ac04300b603a40df8dfd1c6e369c36289611c92117c5ad87a50f4e1d143a0813501920cb47768e16837f118c09b84e91c7e3824362838b12c20f6c72c8799037b1e8c5ad4137962e04da0dcce511cc639046be81bf09d20f7407487fc817f08240189061091e02fc308816f812208ea05fc407005644cc038813107ee08241268cc3017602dc056848f20c2441420281730062184c05f85970b7504f66b081bd1a9102fe32d87631846010c023859503d21d940e080bf0272210c34088be8273386c71280051b2502fe14b8e62808b151c0188efb014e414c37580db017e02a4050832d00563c147b18eb9080e05cc038813108022ac4104804707ee1834300860305b63d3411d8323068e262c4ac8e6d073a0e2439d818d008a03961f785ba808b09fc30185f70b1e0b5c09e829b084205bc0228e2502723642022c0451caa399c722868101c901160e1828302ae36a40228db882df36c409c8e62827b111c1548367037e05bc09e805f03ce06e473280451c9d079e7238e39008b0adc022413d9c96397409e8d768373010c21381e7071e395c15b81b883cf1e643cd874b0f6640dc42f8d8282df38647098e251c3e38846b284270a8904e60ab828281cb1c143cc879b0e5e1ecc7b785eb195101760218e17194639246d382b708be06d4396402b880e00ac229824f02de44cc01882090ece01c409884010c223b4410482d120c244cc3b38763091e2f0426e8c2311be10e4331865f0a222faa015c24f041205bc1689061226600c412680a71df61d9c3b185e302a60abc05d832d091e44140388401080a0fdc02e8e531c3a33547168e011c76033407284c90056070415c81351b361d0c3c881e707660e24212841c80bb13a409c84811c5238546fd8e430382033402e8455153d04e609c813b0382334a240c38b0e861d243c8879f03ce))) (q (q (ReplayFast.packedGroup 6 0x15942b189928dff15942ae894e8d6f0de44df43df8da6402408b83df05e91a9e1a98a928d3b155c58c469b805a06c2161d06105851a3e0ee812a8cdb332c54b445388a6257c2b08aae8c3f1b0410945d98bb2307c31a8ba88c370514612460586ee295a2fbc51116a117ae5bb8635166517a6182839e8bb318c431d8ba68917122c5cc8563178d170e2e18bcb0abe2e122e1c55d0fbd148e09485228b6f2d543b145ab8ac62e520bac1750b7116968018a0b0e21168e4f48567129916862b1894a8b3305ac06345958ba6175422542c3849a0b0c1534591814e02ec25444679b56119a2c7cdc71515148e19c86b08a0b12dc2918ad089ef149427b8504869f1b3c2e8834e8b0f2c943218a2c831f32c46c0818f1b6d153e83082d10c4d151e518837912f115160a3821289ef076456044f58a5a284212ac24d05a209521c2c141070a0d0a1b9c10906e5139e59585a089430d844a44491821604da0fec4a1092202f205cc0a9017207f226ac91d06be2a52261c563131d124e31a840d21e1122e2ae855f1701078e256857d0aba078c8058bbd01fa04c486d44858c8228a2241c023002608e207ac0f5068512062ae856313d511ee4e189cc88e31b4409481e488cf27cc28a89f488c70a24872445f87060e1405e415980260562225c12708950eee2b783cf09b613641dd8338879f15bc25c812906720f3c27043db854e0f6c154445b83de05fa229c56512c511460f98c3c8523190c148444b82260092080c4ad020110d61f78b1488630c24347442f8c761b9a215c377152510a607b84f2884f266c2b289ac88430bf4768841d82720c9220ac4bd052d104e077812a87ff197c5f243df86060f7a1f6c52319410f7e2b681f31b3a44245f088ef005a112c2df40dd8ad603721eec6710ce602f21edc03504750ece16d8eba873b000c0bb438f84320ca21c6c7e50fb21d3a1c5c4b7052d0dee0538e9886df368435b8dac81a70a9c15580d305dd0da60d0832685b7062c6008bf10655002e00582da85bf002c16f43678016170a19fc00b179d0cee0058c8c8673002c52f431f8016329a11ac00b04690bb60058bee85d7002c41942c180160fb215dc00b17b90ae60058c02856f002c5dc42b18016293a157c00b0bb10a5e00587fa8507002c602425f80162afa127c00b0ef1092e005866c8433002c57341e980162b520f3c00b0dfd079600584668387002c7d341bf8016298a0dec00b0b0d044600581108377002c27b41b9801610d20dac00b09a9068600583fe8013002c004416f80160dba0b3c00b1615056e005909682b3002c39d413d801640ca09cc00b0b6d04de0058e92817b002c05e41358016124a012c00b004904a60058e6c81d31b4c5f040dd8cae2e5a067c0a30ed1033610e90ec818b1bec1d280bf0d461a941bd91308183045c80f40478ac60e9402386a30d4a0dec88040bf8d5e233205ac657010a0aaa059c59101a60bb2058c6c50147002c7b0409d8c961c2a04dc64f040102561dd8c328127002c0908414811f0374160407381da053202fc4ad1881012e19486c32245012604286570559011e31f808e802b1c5c4b2400b80e6002c45a8047117a012c024886311860d5c1b0889510920d0c06387bb03360df445189a9102e144444f400b8016005430688c310c6017c11d876d034101c64d28090808f011c30788b4808f230c431804700bf3ac41ae8888809b19445cb40478c2222c4431805f1186002c00a821d047608e43288071008e226c02688ab0e2e1a9a026c63f202e1fac413804b009242dc1ab8515112a228c06387bb0335011e038800b002a184411c86511ef6087445885c700be230c36c80b50162028c0268049008e2f8424c88ab0d421c0c049889f078239bc204828d1146165429981fd0afa056c42440938a361bcc41087e70bd20e8c2228369114901c600580150c2208e4328823b1ef60874458805f11861b6405980a30d3a207434d8b9700e2226c5f0856f1156229444f851b11ca1bcc45c88210c4e1ef436088cb1ed101c630888b110c6230c05880a30092011c31f90170fda1fac3e1882700e2227c2b4857103fa42dc1b0850d02fe2122038c611116218fc21288c30db2130c0478b89012a22ac29488a280bf230c024804b00e20df41a1805f112901c62fb8071112a024c039c0731111024e3dd80490096031c32d88c3016a02cc0cd88a30cfa3ba432285150a2222ac5ef889e80e72b2446140719186017e1ab886280bb1dd469083331a09016e3198ba4808b097c62940438ad229a2018c57109c100ae2178684800f14ac540400380622ac41048047080201c4098802b080e01140a98055080a0fdc00182af0136027482988550bee1814306860f0c02180c1968f4d0476045c03a804300e6001c030829f05323dd42db84250712081402d805d09d22c4c1ed405d80ba387415d8df280bb0ac415b8e0080b70274049805b00ba38641588dfe80b71e743cd87470f663bf465d8486800f00c41048ab1005601141fb8003055e414c42a86050c02180c306823b022e01c4098807500e6101c0a98055080a183c0218f4d04fe0cb42fb809d013605cc200800700b6017c72b8e471966186c02e405f80be03a477e8d850e8638ec652872f1edd017e6b98d6b02ce31f202dc09d01360aec15b805f017e0304274805a8183) (ReplayFast.packedGroup 6 0xd647668799078e0d4a215c5670ab225e21a9c3530e421a9c4ad8567142d0da6180803107da0e8c2b483591d9a1e643688ce106d20f1c21545b393722a621b4c35321de2a64850840d18310c06055830106b2205c1ab89d70607146c4ee430180621b741ac83030b66216435b892b01560da479186cf0dba1f4c3eb86f314b60bfc41088270f7a1f3c3f8872f06520c0407e811b0216193426781c3154a1b32397c2ff1d76060c53c854686d302ac181803106b2149c08f8fdb14b60efc1e983688d6f00042d9c3031f8e02aa1e8cc5b15210c4611782f4860702ac49286dd050900fe029803e818307cc060430194b60cac07e811b0216134c0e18310842f0a6422341258ca60c943608303060217d41de83d10049012e2b48531023e04940f981b10356012c01682168b5f049408f82e50ef6402219cc6530a6a18341e18623092e24ec2378f0d08110c2e3c88aab0a2a2aba02dc1190b5e0c2c19c40318dba00c402d872f0f4e02ac2d9835713ca06cc19e89d70c6215942888f231f8e1ada3a7c55712f11b363668a5310f2221c3fc86b716fa1d3a2d9c359026f14c42b4811f224616cc36184bb14b604dc194487996862cfc5be89d6879f299c52083cf12a51e9e308872f924a165405586dd0e5e0d5c4eb472f8e5e1cf63f387c121d91cbe41086f30a2206ca197c5c90fce205487682f3065d1cae23784088b2b02ac40b8358875717242f283ab0e3903361e6859505ca1cbc87d405b80620d6405586dd06ae016c40b810309ce1bcc410873d104e1fc441087bd0e5606ca02dc359019a139c08181b30de6207c41086c7124a016c4eb40cd823e336c06688211cd21bca066c7e70f9e033444a472ba12608bc3958fe70d820c0c44d472b81fa29ac44c46cd9292260c5be897e86170c2c13786af86e22a14600403186b200c40f9856d0156045c0d581510a6a05ea025c41f0f4e089c025403186ae27741ab803109ce1b741ac86f310421f9c3de86af11121b344eb91110c6e01e444f89be8d9b1b7436691110c662492366d04b167a0336066832a8d5f1b7401884e70de620843de835713ae1abc00081b3012e03f444f80788d5f1b7401884e70de6208411f87e706b21abc49290ed0e56087417a86cc8d5f1b7401884e70de6208443c86af169521e6018835713ae1bec36e84e70de620843de881f06a61b1c492805b10f1227e849822f176e3f9c360889b8602056c5c948998c222d0c4eb860d16fa2cfa444c0fd022e0d4c545809715191abe59386af166d00c6734835902321b7437988210f9e222401883a314a22c6c6308895965a2d845a5908916ad222629983589107281431c8a0e9103087411790ed15e921f60d083248e7b1b1c4a489dd0e7a26fa0ddc28d03760c520cac19514f608845094879951a2a245c48a8a90ef275c53589d88b3b15a42ce48639706157c5e4472b8c661caa42fc635160d168e2d187e30f6b18dc31a8a208e5723942e48a51043a0e8c09146e78e5625ac373896e8e7b18dc51445958e7a299c2ca8a588ef71b0c3da46cd8002041a302c6cd0c090f7e76c83de88a314c422840478a36011a277c51509dd162e1ba877a8137127404d40078b16001a172c4b905c921762ae88c890ab146c63a485197ea189a160c6e90581212631f8ab4908f198c493424f8da6093a421c2fd15bd0ad6318887c8193032415a48338ab22982394c64b0e510ae617e849483ff424c15c41bf83fe06fa0dcc1b90e91048e05a81230345203e47287ed0d4a41c23fec8f106f223f23fdc96906f2287a3efca2f06f225da02dc5c900b51eae5b28b41012e2d3a02dc4ad0f56016a3ebca2d06f225d23e9c97306f228aa1c9ca3906f2260201dc39300760f523e6c7a705410a5e36984b720fa239c08982968bef17dc5a147bb9ce220023dbc9710ab62c623dac30108962f4c0d047b388fa3fd23d7c88300d71574035479d8f3a244a3d3c3c9076e112c094880e8f4b21742b088988f47272c1ba89be830b061454a47a1a16a2a2a3cfc1190ae206aa3a8c6fb0ea11e7628d89b6890312044fa855f13d11e6e569855d156516ae2ab85aa8bc32ddc59985e116ba124c5b94799823e41f23cbc52518751d7e6c689e4843709bc10d44c38ebe29cc26147958f2a257c2b1895c8f2b15942b38a9c8f131e244cf856313211e262b2856717051c0e38187888f27041453547918a36144455e478f963e15844b8478d952a0ddc4bf478b830203b40bf442b885625f23c4cb850ace268233cc46d0cf11de622583268eeb0f2401c84e089b714cc26d8533187e0ce23b9c22d02360caa20ec2ff083a3f923a1c3eb0a5a1d0c361876d8286166c89c469d8d3a2c3a3b3c92f0af621e23b2cb8916991d8659f851f12391d7e539899c8e3f1c7c4be475d8d6e25223adc97f0e9f0de451b43b39d620bfc1d9428185022bb23a5d04b0aba199a3a4c325065604840d041d983b2075428147478342024c19347438dd20fac7a5474192d21594576473b8e76288c3198a248e7718dc3208b2283a30bfc758873b03a23aea39dc2ff1d623e4c1b54735864a0c9c5f88ada8b47168c57f856712d9168e2b2856312d516862d185650b41109e4cd842717891bfe37f8a7f13e91cbe25d81368e5b195c4d3438b8da20e2a395c5670ab62c0238fc37914691c1636b87108e07)) (q (ReplayFast.packedGroup 6 0x1a7e294907e8d3b049c314468987323abc56645fb8b8e17ec3dc85e68cf3029c054867a8ccf07dc0bf427984f2168a1f0c59b15010e5e64e8b7486230f8c3b642a7872e0f84166408981120a9a0d3c3111786156c4d14125824a069a062c7f90e3e1f4c06287d68c6f19845ba4201892e1924100463586f226120efc1df16d118b63208639147518a609487cc8c33159c755460b8d923f8229dc9170af624621cac53b072a0db217bc2f7188117961f884088bc30d6c38745cf98461a1a2d7c1d7081116ae31682de8b47106434f45958c7a190460e450b8d7a1b0c285436990d221bc43882f110d50cae3a48227045a1d1a14ace9b052909861b4832a84a7094c130825b1b7d094e622825318a10a562eb82948b0710344234295852a10540124559a19e0b322a3c6330c62281a27cc4d90e1217d226ec221052106860d08778889b15bc22644d7a22e096220ecb550c4d0966313862900ce028a022c04521b2311c12c8dc8808b377c0228dc086d3095c12d841c86570cac1318368898b131412b825b18b9131662982631bbd10fe21f83370666349221fd0191bcd04ae010801302550d2e149834a88570774421441d9eb6317c30c8c5686d337648488ddc86572974627432791ba19e42dd43118aca155c4d542f589ae1a22177c325064e00e474e42e58b8e3192171c5ab0b050b760e1816f0859039682e8ff301c90aee2b5871718c6127446d8d571e1107fe0ff8b3c850b15a427090050e2e128c2a18d531aae13e2140cb270a3224420ffc511169507962158b290ab625ca0d3cc0712e9022e3f3823f0e7e29bc16e406ba05a0abc0f2404b8db6145479140318f3a148428f8b3a803700c457c801b00620aec1b48740803701ac05583590096006c32983690062022c363860d0786188c49d840b034e1fec44e87830fee23b20d3c2850106042c0ff404b8062022c025836901560aec00d86c70ebe3f1c3fd85a31012197c3438a1f05b22742060c4971921022e308801a809718c442f401b80d600c41ac82e30156012c34e806b01560b8c1ac803100961d04060801b0115030606082808097154c37b86fb0d8e14c408f84e10746012c3db873f0fd2336c373404b8f32069c02542e380622bd405582bb00620b8c563821d142e1b1c31988130b920c941798aed06561314378871c85c701ac1ac82e301561b4c15d803105de0b943fd80e914b60bfc3b98fe5083a1d7c4e8810b082a026457b42ef80622bb45758559095e2bc2171c92501560aec471803115da2bbc39e82e285cb030400d42bb80d60d6405580ad823e1ac4361832680d700c41ac82ef015a01ac3d780cd00f101ae177803106b20aec03580650a8d01ae056803105ca01ac2ca42e5857602b4177803106b20bd408f88e305ca16bc3c787a511ca1dec5d042bb815a0bbc01883590e96199c2b08b1b12d102b6177803106b202ac21f80cd0a8e02b41ac82ef015610fc15d80310622287c31b8f230d4a310407e8fe4887f00c436384dd0e7610fc3bb87e9124a43b40188a1f04422742056c0ad0b2b00c457644dd806202ac05684dc865718cc5638f23043a1a9419580fd188113765768af30a362bd47588fe5043a220407e880e815b02ac05682ee887f00043fd42ef8062137401885950a8e00c417785cf087e1ed479186d90062183457b443f80620bbc2ca85cf015608bc6dd832b074603f42f08b0d087e2c0a2f0cdbb074600c45758aed0c6a21522e7c2ef00620d64055831186223f1c3fd4311862200022a3caf30a362bb226ec8a10ea90bbe01884dd06b2205c17744dd95e62bac57a804715d90bbe0188f52819b299c08f80cc8553218c2b1855d173502b61ac8065823e336a030c06500c2028405682ef05510f7e29983c70bea1afc26e43538fce1ef4181c5e50d521342018c0311f390aae28880be83a312b442e413380ca0184155403181560bfc1b4803103a20c947f280b718023aea018c359026602ac01882bba12608bc142811b021607fc1de887c850b08bc32b8329050a1b045364285845e424c19482bb0d821d32092c5650e9d00c60558359026600c40928285092e001c17f8fe518022002142c359006204cc05582f50dba0d5c4eb8303050a249217ac56f177504962b98117127e0bd4117812485eb030476686dd06ae249417a89dd13ae087428d88e486032ecc547413380620c0405583df06b20d4c04586cd0dba08f42a383570d8e204c73987830fe204cc3cc860d0bc2400c19985fd13c1151e0998031060202ac1ef835906a6022c36982ff0c161ba42e787430f761b12099c3df00620c04055835906a6022c366823d0f321b1c35387d30a8e1034099460b8ff21d6c04c875c82671f5c3e987f90e3e0e94850408b83e6045c6ce832b006a022c053853f02650f7e1ac8031060202ac1ef87210f32415436383570d6e276c4ea84930c16278235bc35310b21b1c390830100620d64055879907be1ada390c30100620d64055879906a60f7c82a87d70fa6151c25785590c221c7a372c5cb0cc61b92366c3590f3241521a9c0ab1f8e0d4a326c35713a90d4e055864d06a60d643639023101a1ade82a86a78eee0d5c3f4892513ae289c4ea464d81563f1c05586fb06a60d5c49289d713aa276c25785599fca03f4424436986b22034055435386d20c0401883ed0746) (ReplayFast.packedGroup 6 0xaa407cc16f0cc903963da8037000a184407d407f87960ee432a8a470ba2184420083fd02de034c67e815b02122a8a002c037000a01fc00040b988722154075407f80fe184400280370f6a3ac40c380b9013e163c28f84d50b3e1dfc376873906fa039421d88d7081a245a072c58f0ac6147c26a86f10d8e05e478886611d4502e6399850d0ada3ac40f980f902b606c408683be80ff184475880050efe0e8c3da830500fe429c10880b880ff184400287b5006e061c399856d07963ac43bf83a303e614d407c815b036215dc08686d70de6207c73980e51b3a01fc07e81ec821b14d40f986210bde16241228055217102e62c7859f021a158c05c40058ba2191c1d187b51d62066430883f307fa09d421c80eb000a157428d82a8833300dc32383a30f6a3ac436783310796066421c83bf0b6e0aa42b189d483db1bcc41087bd09a61e847914005828a241c28180051781061e2b680a503da061c82e81ac81f741b407d41b187f60a3a03fc685193a0b8a01fc07f022a00fa069c0d3058503ee2b681f301f203ec5c981c3022a06c207dc655060a0f2c0ad81c301a6086a07cc3050312042409f80f901f506c60d581b1031201fc0e14211903e39cc410823f08760e7c0c24199860a1744367834f0b5617442758a470c8e0c143d78211083900de01b823c821b167c3db863b1d4500de01b87b50c22122c495810d07be0662276c6cf096e149c0a283c70c3e13e20ccceb103321b5c24084430a2a03aa0ccc4b70dda149c0a283c709ee129c27c410d891600dc3da864703320432261c9e106ba2a52245c7b5060a3ac4308848b07be00dc2ce86d70d8e0f1c15088df08861aec35f81e51726041c39c878310260df43fb8e7315060e7c8018bfc89171d2401b42dd911a0d744334199948e13ac1a782dc82d7066454c40379d6200dc30883df02d61b5c82a87b5077e12063798821103e08fc739835f15c905ae75884391d621ed401b861102d61bc4286848b0901124e1f3845e89170d7446f894913aa18140c844819d621ed401b861102d6147c1ef86f10901064642087f3032209d2240ca97120a2a545448621151e09042c143df8bd618ec3188b3082d70c1482a83df15ca1b1c2ec90b71042207c739816b1f920df43e58a5516ee295c599416b8cda05ac75143df91aa1e342d98995204e32f205cc6c70fc6208452186f2806f02e401b84ea86bf1be446a85e90f1902e605c823d9d6212220bcca97121a124c48440b981723ac408387b50d8e05e44c38611047a0d7c28686d70f06204c3f88e7309ce3ac40c8435f9d6202e40bc8611047a261c0838ae482f33ac40bc83bf02f23ac43da81070172184411e86f10a6a1b1c261878310261fc4739819191be0d7c1be85a50e220d740c8435f85f213b412085770bfa18bc5b941798172184411e8eb1020e130c57240b99d6202e413a4005906e001431240b987be174427586470f6a3ac430887cd07fa0d7c1a781450ab2352c05c817886bf0f7c273835e87bf3ac413a84eb0f6a0fcc30885d10c8e3ac41ef86cd0c350f7e1af83bf88721444221435f89d60e8c75887b50b6e1684154c4390886333c447416b8cda0d7c1df40998b860aa42408099091504362998611078e1b3c1ef85f5023a043436086b90baa174c30f81c31d5e1a240b580a121fd187e35f861e8f9b10042fa47cb981617621e9c5f505862dfa1dfc6310c7624b216ec3d3077e0b723cac5a106ba1e523e4c30718851eee25b85270dda051456047b985c626a4342441d848a1072088c27b02211ede3db8a1b0c862a9a3c5c40107fa06043c58aa88f6f18ec31e8a14806f1ca401b8be6849707bc0fb824a8f6b3ac405540d3a0c2091406947af9852056a2dbc5d10c8e18441fe840105d20114830854f048a16da3c4c49d02e9145e1b0891f123a026449044338a2e10ca381c9d706ae2bb2261c4c30b421c0c04c87888f4f043c17e86d3044e024c10c820503451e96429884f109a011c42b427184e221423afc75f13cd1e7636d87ca8a8f151c441444f82ce113a347c6010d1d0a563258294808705cc021479985b237223c8c5670c15021e01a808681c31644070478f8a4e3f6a3afc75f16f51dee20b80bc8ef3042c08d8024871b0e348764773826a16ea16dc2ff06e22a1416d476d966a2de42068b5e86b3404443d41f586b207d23afc2d914791d6e110860a8eab059c223474f874a1f223a6ca4b064a089c0d0474b93ae277402389d48e7b1cf44e3864313dd1d261e384ea8e871d0c290851511e91d0e4fe851911ed1cfe00d89e689af2fc426b471f8e3e293431d8a7c8e7b18f431d89c08e772f341d28b9e8e5f09cc357472b97da2f5c2878c0e8e43171c35e42e596ea2cd41728b448e3f190c31e8bb0899b1bcc41087bd0fce239480b8be9174e13345ea40f581ea0db22dfc6b9086105d60ba85be8e3b1f5c28887de8dd33ecc2f3468591c2155c2b18b9081ab0354222408b8d0a11f404546e78e56111236ed017167d1b6636c863d0c822db236cca3b0c7228d231ac635147909f64bd827d1801077e49181df1309071632784990782071213ec0b704fa2a12366c5890ab11af61d28b2121851ade1f189428b37166c64288008d6302141da8d4e8d4f3e4c1c3c36b150a0e1a225c3b7089516562ca8a7d0c7229d21c7c6d3071d)))) (q (q (q (ReplayFast.packedGroup 6 0x21fc335841a8033178c309806100d60fac09986d305fa3ccc768821d045a089c07e829503a2075c00c8067108600740d183fb062900760508efb015e00743d283d509520d84204850d06d1075e2f1861300c201ac0998f33044e08b476882b103a2075c087824e83af3ccc113822d1da20ac417e83eb108604ac1778771056e41fc2bb837d075907461f586eb0a4a12dc3cb81130a0e3ad40a481d71df6164c20483b71d5d01ae0358f33026501ae03085e30c261bac09986d305fa08b41138ed100d603cc08784f30492181c30080030d8a12ac0e8857303761e9c32b83fb0d21074629b80fd05fa1b4c37585e30076102423e82d7214e20a43f088210f7a1c6c267834f05120d8443a893281e70bf436986eb05de210c8a980f30c021b12035c1331da20bf403085e30c261bac08984f30c0208b41138ed105fa044c13486d300d60564433847080d70d84425812900d504ce24480618bc6184c0308ccd07d614b40a28add120e330c25f84bd1782031c0ec824703a20eac32b8133067e059c02983c508110eae799804683a32f44757859280c30184799845300b6195c1d580850616110c07584390db6074437943ab842e0c2c22180eb08721b6c37988210f7a29ac1f38ae50afa39d42d9831b1ab60eac54b445380c2178c309800f1db2011c0f5c11911b215c449f83c903d609bc10842178dfe0d7422941398a8e0d743b540c386fa0a72030c5e30c26030c32b80610bc6184c06186eb0926128476882271db204e41da883f137609ac1b38167042d12862738657043a178c89a844301d610e436d8179095a1bcc46f84a1010a2172250c305107e062c7e244938bc6184c061805b8a66336c04a82150d86016a061c493008e3b64768871901860a6c4dd40c39db21b4c0614047821a03ac02384388927124c08f8ed0892708742f1843b088603ac0bc88df0bae038a1b2c2f906ca1992045c6390cbe022a245c2730ffd11ce885802488cf033c2df8768863f0c7c1f18cc287cf040c31c8a9913062d443c98b4283cf14a405e81e70b120f9c12f8b110d860b7a0f5c12909b5020604081eb08e502062b9808083132ce42aa8b3a810302040c4827a869f27d44fc89f3069e27a208ac1150357126c01e4189831204240d544038c92105c2368ab8854f0f9415343e98c260fa420443fd87fa100a13dd10b206209ec012411587ba11ca040c11501010c2e233835d061511ce32490310c4a21b43bd443b80463e3a20ec5e3082b006c17180aa87df19043ad43df84ae1d4a1e8c9670aca2ada1d6c50d0d310eae083865b0cc2200c3c643a98cb60994818437784e6200c3398386869f15f43e843018c9a2baa142c52f0509008617f82731f8a038c54280210315061e010818685c73f9451f82ff0d5d090680b8bf70fc903961d1878e8057277c1b0891a801f3ac4002800f002727b4549400f8f6a00ac0078f3319c1003e3da8f330f6a00ac18281070df6003c12086db0556004c46a80e507a2145452886f30752207c7398821047e14542be840f1e3a21d41d6837d204a2b82072c2ab11661b44083856921de16cc46a85c90cbe0c042c080e485571b6c1554241951a0ddc4bb400f80561ed4399800f07a2011c45980b904e9003e01581070f6a003c46a8301081a090445986d10ad20fb487783a3214216ca120c40d074a42844d885b30c1e1e3211ecb2709ca2c92015ceb10055065e2a889d4805700ac30b404b9936429a015c02b12563ac402540b9999a0262025c02b0c7e02e411e81970096110a11eca9100962a3205cc6c70c7e1f8c3f987b515ca143411e8145017212dc49888eb07ae15dc78a837d05f209042ff907f098502e6015863f08720e9405c42c38a2a2452154c4a111e100ae758802a848b18fc36387770fd20aa451689d7226e2cfa073c3a509a100ae0f282450ad2039c36b863f0d8e2b943f187771026143440487e90fb2237c2e48a17158e0eac01583a306260a1454c40e783ca09143da800f0586130c30780e6858718fc572850d0d8e28641d1828501cd09163da83050c7e4154572827505ba0efc7e4837d1e2a03c42bb81f70926186a073c63f0d8e1ddc3f4877d048a0d7407389be848b256c5098a99048a272a154c63f0d8e1ddc3df874f0ec9003e18287291f8a3e54007869684f3171c3f487f517b2405a122c2d909b9039e11290e10c160e8c35580e7083d086e28f8ae48427171c3c84071845e01c2108c5db0f9107b62ee827883c717742d14095897202520d8c6e103c506662e680ea830f007420a41018a2604020bcc6330e01043630b8b3481f7158c42440f985b20a42072c4b31065004e1398729001e004c07186c11fee3f12071cb8708e6106a015c65f0055026636884b70dda05144988c49042601fe1f1816e807f129402a80e2806f0fbc89040058c1a3ac413a800518c200da002ceb104ea00fc00280370f6a143475886cf08720efc28d86ed028a03ac30f81f30bea17bc2028440807f08f400280370f6a3ac4308807f0caa2e4c01f80d305ba1ae421881c280ff1ed475880050c2213ac21c88df07be0c1436b90a70422208440f8f23047e39cc2b1839f165d0016758827500fe001432a87b51d620ee41e5861105ba034c07c83be80ff3ac413a87b5006e001403f861107960ee432a83a31d62039404c82dd01a6) (ReplayFast.packedGroup 6 0x5e6054849b0bc9059658d80c48267178c0ca411187ba40c2062c019022204cc76c9055001e087469686d7018a059438e860b0b8e183c1228b2e818b4154007821d1a5a1b24062871d1d5617dc0068511074a2c9a006c975145a2c94006829082cb178c0a3c8e505f60b8c1c940c5801e08742f180c505f504ce08881328273198487381650fca11f47398c1502c104ce221810d055610e2088c8170222178c00c812d046e003a096c56903e6046434d84508223205c00c85e3046e006400788d901d6110c1db83c90db614543798001022206fc40f81991079048e2f18612817f3ccc1138ed1007218a2050c65b08c5022e1da81e308320a641368754810730cc2cc84e080f7000c063405191d624c423a85270f7644ac0e682f9000617ba010c8d900f60edc35f80e2803b19445ef401980a200842f18019003a01ac52d852907d63ccc11386d3045a3b44158800b028e093a035c6ed1e66089c11682fd0da6184c3288717094601ac1a4814714b618a4198884280a3008452d805100423ccc113822d1da2007400c86290106065c07986b10e8d020e00c80211e66089c116862900a21bac00e86d7043a3b4417e80f3021e1d1c279860300ea027c09640758c9608147bc4051804200747998227043a3b4417e80190bc6184c328871714b6128c34e806b00ea0374028407585fa15b40878dcd09e501ae168905f0d41014607e872f013e01d2010c489003b00642f1801d00423ac422e8a5b0581008600e80190bc60b7401080498a5605143d883eb0d6a2f040638cc115ba07641238589001602f40298666804302e429581450dda184c0288717094629c4007800701e2016c73f81f7063e13d405e401d8042183c00e8a5b0032007401085e30a6a3ccc76882fd0842012403583b5057501ae36b8651043a042c08f80fd0da601d40358535094643bc1b683e111f101d636b8725099a239437b8061168101ae1be84a30e2e087408f821f21da1f9473987050e26196c2bb86a122c6071c88e40499db20b8a010c01d14b600642f18613003a108401086570ad6125c1da82050889008600e85e30c263ccc768811b02160abc210821d023e03f476c802100ea0df403586d70092239405f898909ca2e2a035c6d300d501d63098ed900ea250486a406b8de2178c5d180490a2226240358b8d13922e2a035c3a50bda1fb43e181f90956039a024cb4113922d0a010ced900410076221801d077e01243078443003a0efc0248439095a1b6c16e80190bc61bcc05f8821021a08fc32b856b00b601ac04180a10272237c04585c9177e048a050c6eb014242ec099408b8de6209c3918439017e043441086c90bc604e446f85c90116239440a85b306260f44572413380b61bac0508347068a04fc301847281430df4774865b1005020e36486c305e61b040b7881507ca0ed42e483a10832237a035c0190bc6110c36d801d08720efc05f810d00b60b7402486570dd6087421d88e511be08ec0b7824710fe09dc8a98345086a19c478d405b81060f146a74049887212b436d80190bc6184c3288717094629c429a90a7017e208440f810d047e39cc63185770d3239d43ce837d0cb604c43508343009e237c1af81250c662b9200ec2dd0032178c00e804903d6016c00740498ad214c421d87750a4605bc123820b0092114420088d88093454c4a08370803b00642b486d10bc643bc30940198032183c00c801d1da20bf41928227009201ac0508a5b0dda0bf41928227043a3b4401c86d30562032c08780b1026612640dd41338dae065c018812d91ca02fc5a040cb8dda0bf419282271da204ac17782b71dd60d22050ca5b00fb149425b82fd064a00e436981a10896097c1f18eb500163bec2d7406b8032183c00e82fd064a0874024801900d60b5c36b88e5044e3b4401c865100fa126405080af821e06ea050c2d7214e20843de80fd05fa0bbc050869906fa0d0c253854f0f55028607e810300c20a2203ec2d7214e20843f386d7032e18fc05f86dc80d70064307801d00920bf419282691da200640358731038901ae03390a710421f9c13482a905fa0c9410e81970c7e159c37490170d521d9c39b8b5880cf1d0c1b082c31231012600e82fd064a0064024860f08b9012600e8a5b003a1084768811f1db20bf4192821d01fa1b5c024810309ce1bcc4728821103e1ef4739806108c6196c88587aa80c33da45358b4680930074768811f0dae042c17e8325043a00e407e84e70de6239441087bd0092033c3d54049803a3b4408f8ed900321a342ba804c803b09d400c82dd0bc6007405c80470c1e0b7405c86510a5a014407584390aba146c36b8061010a012405a8aa106c90186296814501e2076c3ee85771f762b7428580c707ee4184357817c80a3051421d8bd103d205bc7758664803b007402384250616006433f832d088603ac21c86d7095a15743798821103e20a43de87c50fc2025c2be8e750b52169c278846500a2032c5848486803b006416e860f0a66006400e8cdb0782085424c812d038a1aec361846f00fa102402b8347088603ac36b837d0a2a1bcc468881e803b018400e800e80c314cc08c87db11b212ac200806102f9007600c801d0a6631245e884ab00c304c422180eb033214543ce401d8bc610ec89a821d0476082c00e844301d605e446f401d85d6)) (q (ReplayFast.packedGroup 6 0x279c04e8b4516f61c640898b7506360c6431c80eb000e2d7c0f884af017204341d28ac501cd02e62b98c3901be3a445fd843d0b1a143c6174081860a001c5bd86390102088c38a8ac71082237c3258f9504e60df4088409d81d6001c3688ecd0ae210f404e815f017102760038b7b063203ac38c86e10afa2eb404e88de8173001c5bd8639017106262af8b1b0219059623f810c829b001c5bd814d02c9061646f9045158d059631c89af208a051a0a6c0eb000e26142b08b7b0c7226bc01e80b98d92178c07587190e5a1f8c086880917ca33241ff865b05aa237c43f864b04e60f6a040c00713cd00f60038a9b0172001c2f18595115e29943af8b7b028e16140038a6501d609d43648ac70e2a182c7558ff511be20242e283a308fa11fc343810d0cb6192401e8080828f26cc56b80148173001c2f1823704ea051c57489cf15b2287416c822105d202e45618acf0af216346e54147800e178c2ca8275115e03ac532875f16f614cc0a383411369051e36480151fea03f423f888b021904ce31f813281bf12bc286814708fa0fe45c780de828f0a3418a83a308161852099c3a500c9044e31c86df0cc209e4405868704ba0f7a088cc0d0c1503b62798eeb20a60d1c05b814c81d30bf47998ed10242043c7a684f280230044039c073091e21cc2794073868e0d142a6807281ab198c37c8241204e0e32062c193088d02f632482a708320e82059c6f501cd02865f98b5e812f155c5af40658d923aac3bb831d0fd21efc181404b8282116a022c56f01aa1132003c00714b60b72018c22500a20c8400a4019844a00563649160800f00640038015055201941b089bf0eba190401889d70aca086a018c019008a005403283610eba001c154803105fa1b4c04b86ed096e239c83e83ed02260e8c05889db0096278a04bc01900ca0d844df8641002a1d7400382a90dae276428c8f230ab6276a032c007008a0054154803105fa00642f188fd11e61ff4320822100ca1cd41f683a3198a3aaa032c01911fa190415486d700ca027c059406591fa23cc11086410ffa0bf42f1856900ca14347998bf10eea3d3427986bb054208541d186190501019647e86410dae3314791404b8ab6285a00ac031000e011417e80190bc609a41928ed1043a120c5f880fd0072024c88b8f4d041e025c376834506920df40a4801506c2275c4ed851f009500562b688fd1226245c2ab84af0096143403288411db61c142bb865b002a23cc490861d0c561d82032c8fd0c821b5c36487e70f7a0cbc1a9806501ce247c1d18197022219240d540978032027c27990a70dd620843f3806506c2275c4ec89e10b8e06a2032c8fd11e644dc48e4031800e011400c8065012e0aa40508821214e02f401888fd123223cc3fe84b70c821584110860b0b8a066a05ec3610a422772050c6c901420d844df848513b9028636488fd090a246204bc0650dda001c02282fd0032178c13483251da203f401c8f4d068a0df401890a70d32208429d87bd06c2021e4eb8f6913b5019600380190d92019c853882110521f8403282a9010e190451487ad13b9021e5178a33086623f2032c007008a019c853881f1ce620843de87e70dae0bf400c85e304d20c94768821d09062fc407e803911ca024c88b8f4d041e13cc37587ab008e0194818806101410196696874b202e0d8448e4055a2a603b427940518c820c5a022c489000f011400c85e3000e003e6088bb4800f0064022805100ca001c08381250266099c320860b0b8e021a003c00f00ca0114295814503e611a42f7817b005e125c02a831f000e02f2043c0490985019600c804500a210e4075855d0a3604cc133864105f60dd418290a70ea22a3a023ca770311003e2f18019008a01440a286ed1a5a08dc08680470872003c29581f30ac60e9423485ef02f61424016802f01fa042436b835314e2012418f8055032219ec05e80a30c4a2b4473d893680a339bc7668cbf00a2003a022c045018a00642f18065012e021c07486d8810f03140228065012e1b5c76c82fd00321b24059871d022a04943c187eb028e14445178997211e021c5a74147945a265c8478b41010f0e8c1928201086a021a08ac9d70a222762059c0190bc6049405940978dae3b6417e801909ce1bcc410881f0f7a39cc3e281150dee19045168a33145e025c2be84ad02ca03f43ee84f10652076c098839c822b00642f1810301671f040a34065808a01940624045808a031400c8443077e10e436d8115032a061400c84390db6065437988210fce178c11b81331426272c47285ed202e179c46f83a309861714324893b0a6a183c05987991531065637988210fce0d743d189bf0c8243842c584cb1e45045622186db008a0efc37988210f7a10e400c80eb0aba025c0ca8115030b19045094115803201141df843901d6157422186db0de620843de8097032a223c1d187e7018a04cc472818505f6237c37585d7020e192441f8114832b0d7418e831b137e190417d4185a02e06143cd82fa82cb3c742be837d04061e72022c0c500320594022853319b607141e080951e1a064c3078178808b178c30980c50a66085435d83bb060e0f0400c82e90886178c11b862d02ca15bc123821122a60d1404182cb0282059c20483e907ae04f421a85e3046e041c07586770a2a13bc17d804508f5) (ReplayFast.packedGroup 6 0x2f8425580fb1669013e00a801d000215b436985e3009d007600a8043003a032c2f1801500930bf439a401d8002001c028801d0091014600080510086141400a85e30765010e00080150da6001c02182691e663b4410e80fd00aa01245f08b79166a2d1404f82f080ab178c00a8043000215b4369804e8087000401e8051000e005407e86d3008601243288be117be009c5bc8b3501f62d12021c007002a0bf436985e30c6a306c30987171e661cd410e803917e215a40218f4d222e13cc6e68be100aa2de434a868b0a860a1407f826080ab2554506821313e1014600a85e305c5013e5fc861280672dec3af85ce803f280408089fa8003005436980011da23ccc1168227003e0ac4019842103f21172019c0330c1e00540008f33044e08b4768801f05621bb410e80fd05fa1b4c003804f0196043c05884e316f243b43f687c30fca1f643198923168a2da45ba851d0d661b7c33190c705e210442fd404f802a000479982271da201f400fc01f0c1e00ca00fc01500023ccc10e8ed105fa001c00f8ed9023e26cc3978b79158e03545ba401f802a00047998227045a3b4407e8033000e007c16b804f05ca1b4c2b98693015d013e00380151da2279c16b85371e660bf411681fb082604ac7e28371223a418414c84c5080a3bec20080a915c6108c59a81df06dd007e00a80011e660bf4768821d000e09a43978b7921da1fb43f0892316d22d4c2198984800300542f18001001e00cc307801500023b640038031102e26cc10e86351fca03f451e8641003d0006019801505fa001c2f180010dda013c1348f331da2120c09080931e9a0d141be8585043a28f43208b4516be083425781f10306447c2a5404f80660004018801505fa178c39a821d000e18d400a82fd136a28f4320860b0b8a10b2000c0150da6178c0278f331da203a401c86b90472445c000820d0c8a189c0d2868d0e15013e00a85e31d623f9401c911705b500ce00a82fd0da6001c2f1803300a2013c1348f331da200e45bd805505fa1b4c19581e10245015610e85e31e9a08e488b820f0dda0d240a483450ebe178c2ca87190246187432d82d30d0e446c74f880703061c9c39d889116bd01460a2800f08423ccc25e87b108b9013e0198015009e3b44799822700a201f407940519e66089c768807d0195013e019801505fa178c01e812300622fc401c838b108500ce00a82fd000e178c0198ed904d23ccc768853705ae013c19586130dd600842c682b30c061e9c10280750eda3972027ced901d21bac3094033802a1c6417e86d300663b44799822702461bac027810b023e20fc357836704320a6c14c826b172e1d542ba404f824600540198ed105fa1b4c0ac874d01e501265bd89e702262dd2019c0150da6178c018848317e2048c3758033007a047c260833a807b3f9400a40338dd6178c5f8801505fa13cc7a680391fc900c6758801480431bac02a401f8d92182c3bb86a90b8e1efc5eb872b099d005600388c7002900660198180802b001c54d8007003e005413a8a7116f618e400c8021168a00c40868563074a04cc09c831906362dd42f680490fda10f43e184ad01cd00c629a856d03e6195c042901f092e016c3588d4f1d4206b4084828f004a06bc20b81d30bbe09c42cb82090c4100865388b7b03e62c6c766879f021a008421e818316be237c2c082e08033001c00f827514e22dec31c85350bc608dc53288af147a0ba43af8dc900622d1404b801909920142018cb1b0259005613a801f0062001c4c289af007a2d142b28133021a15ac32b849700b600545bd8717050e183c0ed80650c66237c12586a1009e119a032c565020a1b2403286fd07461d6403440158aca04140038639208a005201ec031000e26144d7801f0d9200f45bd8285114e0e8c086863f0ace183c7558a190446283201ec01f0ad209d429a8007130a26bc3648639007a04342b38081002a0c847564081800e411201ec5690a6a0f047378215092e3d745af843d0956102c2ad866e8063001c00f8275007a14d451e8641130a26bc04086410ad2229c050803080d30674034809a8143159c086403d800e28f44578985003e09d4364875f052204342b58535000e28f43208985135e00f4040cb45020a159400c403d8c82001c6638030803f001c54d808101d600f413a8007003e028446f8305017239cc76580b5087a1bb43108fc9107e0b3c1be8b5f0af61c4c352909d0816103408681fd062902e631986c90fca43b411183191026155450140b5860a001c7398ecb1e3a0df460b836c8143007c04080eb007a09d400383050cd209cc7e28f9503060df45af855517e610f431084951dd6008c2ef80b501c5007e01e808101d6001c4d789850ac206141828007130a09d433482731bca26340508495003e122a050cf9506fa3f140c18561014210f2040c007153600f40038a65010216140038a3d0c8222bc30585c7013b183c5ba408184ea03ac0408007147a29947668119087a15f40c486e10ae21904364871500a200c478b87c7074614341be8c4b09bd02060038a3d115e2994075803d04ea26142b08ac711be191407589850ac2190438a8841158e237c364881b0c16051c3ea85c50d461aa4040870f0cb61894205909d16bd020600a8eab01fa039201ec007153600f413a8007029a02742c280070102))) (q (q (ReplayFast.packedGroup 6 0xdec0b8824d21ad010e0b78042801701fc005403b8d9e1afc2e9803a80ab3d540bb4051842e26ca027c0370caa0f4a021c025027e10c4247834680771bb40b78545004900de32a85d5045217d2017c6bf148a04a2009c01316dd00b600080130041009e3418e248033000400c8275004e00dc0094027804e000400c86110025009e00c84430db600040098275004e14d40178617007615b463081f308720efc2b184ad0f521bcc07e881f030205ec3e2802d02622dac18684f0807700640178275004e099c0b5863d020e110c01d83bf0f2a2b9201dc1070002004c00285350d8e15a462c83c71e5607940e4900501862a0a017c275004e14d400c816b0002004c24b83390086183414783bf098615dc618401980320084013803b14ca09d451e8a710a56051411a81f31d9a1d7c5bd85ef16be05ec2638b450c7a00bc257855701fa04240e1881b0f8613441d185f50f66110201dc0190042009c13a8a7114ca28f43af8b7b0c7a00ec096810d098e2d142b1860d14e22dec02785770f660582027c7e310820e5a01dc02704ea28f400c802114e22dec31e8b5314ca00ec2638b45095a125c0b086230aee102c5af85571d1500ee2b68119079a23fa00cc0210c1a008430880210d9e009c13a8019028a1bb430f803b0a560ba43af8b7b00aa01442f7817b005e07740974019804e008413a805b0c22261451e810705d21d7c5bd863d003211f419c810d225a01b42b3804e803328f45bd863d0ebe0ba41ad8985020e0ce4086806d0ace14d42e080190aee309c31b853c80b7008401382750c220ba43af8b7b0672014651e863d03b62614083808d021a01b42b38c2710360a443ab819d063a2a6a01fca7d137a0a445d840278002009c0098611004e09d40008013006e03ac0b580510872157401f4051804e03ac13a8001002600dc22185150db61bcc41186c7008631840868107085e072201fc26702d618f407584430a2a1b6c3798ae506ea00fa01bc52d00aa08d4002402780022dbc308803704ea00045b7805b098e28f402a810d0c8601440758b7b08fe009a02dc6ed199a00ea02ac3c30c1a194c36786ed028a14b430f82350be900de0008b6f00a2184401b405181d609d44da855d18c22d1201bca3d16f629940758051098e2d1401b810d153611fc31e843d0a1e150201bcb45098e28f45bd863d01d6015454d800116de194c532843d16be143c2bc803680ab2d1451e8b7b0c7a03ac54d898514ca10f408284ad0a1e3102028ca3d16f618f4174875f00022dbc53280eb04ea31842998043130a043400c806d08fe013e6138ff480333c3404680188093204c73985e10cb6308c2e8864709d6189c10e804584ca0a2a021c53318c20f1c3298ce519b615bc30680950a721dd479580450086020c21b86e6808714cc66d856f09b20eec08e8083053a031c105825902f220e4373403f951a0c142078a8e807b12d45bd403b89da149c11a4037895e16f440c8e8b07463152018c2d90c7a0a2c3f1826510122aec32d865f0ec6304a013c67f0ebe29947fa402180022dba00ec63d20d22aea00ac57d0013169c8068c9c800f08242a740018002001c4634001802a178c000801d00123ac4160845c80130054000801d0042002476c8ed1023e108479986eb05fa1b4c0fc86af107e20141cc826b0a6a04d42048d7900f50026010801d00020054018860f0bc62fc42418ed90dd60bf436982e9015a3b4460882ed22a60d141058d7902da0cec004885b007600fc106898d08be018c1f44009a2a605b40a08251041608344c68041001216ea010c015003a3b6400082fd000e00c410e80371da203f408f803d0246069c01380490042010c2e48b450d7a03545d540438bc60d6402140498e2e037201eced11db20bf439740378062005400e8ed900021b4c2f18483007a046c08f80490c2600dc05380b70176064c1f8804f0ad60f542cb853509460142027c5e300aa0f5402740558e2e12743c4864f035d00de2f186130e2e00dc33e847708f211b40ba856b07aa14d4028c78722c500de2f1861317c21c5c2f183d50a6a128c02787090d4200dc173404f894614d438b804f1e5e16e2027c5351aa501262f1911717e2120c091864517c20bac52484d6808722ec755860b0b8e3b8a010cbdb18421c845d7401d8002005417e86d30bc6007401080430092078419540499da20a0c090810f1e661bac17e86d30906445c11c8f4d22a60d140a486eb06760e6c27e84fb07b20b4c74f819f0ee5010e010801d0002005417e80431da23ccc1168227056202fc177869e8087178c00a8001003a008402482fd052d008600e86eb0002005400385e3008600841348f331da2043c09080e9043a089c07e8025004e2de43588b4506a20152010c01d009e016c00a82fd0dd63b44799822d00a2008202dc015009e3ccc11682fd003a3b4401082470c520002027c01505fa178c027873480ab02cc59a401f91f6007c4aa40518da61a3a027c01d002a0bf42f18ed11e6600840938f4c80870074375801505fa1b4c2f185d70852091c0218ed101d2024c1028b868087007400a86d305fa1bac2eb8429048e0004021842b1da1010e36985d70d8a04a425d8127071e107a00ec001002a178c021801d04d23ccc768812101fa013c03586ed002a1b4c00385e30c262de45a285e31056) (ReplayFast.packedGroup 6 0x1c17e800105d2005401585350022454c6bc800c80233044004400d802e1312003c009001a3b6400386110015001e0088009001a3b64134800b0372027c7998ed900160bf4768810f01da1b5435c86bb01fa09a437988210f7a004c0cb80070a2e21dc2b189d6800f0bf476c82691da23ccc08780ed0d761ae436a800b0de620843de801301fa191c00380f506fa1ee437980371041004e07e83bd017a145c04340118012003476c800b0c2200240068ed904d2027c004800d1db23ccc17e8ed1021e03b400581b9003208ac07e82690be2056c51e8b7b0c7a1d7c17486b90d7600442b68dcd002619d461180331c4e202420385b507ea08fc62f8d950742058c2058945218e251a009c2a70742102c5a28b5f093e1522008c53705661634712400d802618440098009005e009c00c821d002200b401890550dae1b1c07e801f022a08f42fb800d0a2228bc07c8976803f415400f86f310421ef40304031801200b40098019005e004401382330456087408f8629032e047c03390a7103e39cc15482fd0d8e018c4dd80f504ca0df45ce893c805b004c308800900260064008802f046608ac01889e7003208743af802c80631d7c174871f0c6a18a41e38a3d12ae01242c682b31859007e82a87d70b0e2b92008c027001200bc009822b00320bf41e1803d003e00443bc861100c60e1413e81ed0832442c0b386790189004636b83c30ca608cc07e801905fa004417784130c2200c4311893b092e11bc7b181930812029c28690530de60d0c092882106fa00de3de8061167e26a45a14031855214dc16b81fb0e321bcc6e688210aa61ef42c68061051200dc7b1818e803f00f40098027001200bc10e8019003e0ce430889b305d218d43af8a3d16f618f42c682b3137630b4022401f87860064329821d01fa18441748635147a1d7c5bd863d003e2d1401886231276125c2378f63081214340d382f680631b2c31e853705ae26cc0fd803100be16c46c8403d8026194c0138009005e08cc11582fd023e18a42b780730c221c646e6403783f60574081891314d62452017ceb1001100b65a286cb007e2cd44c280f914790086505865f17c500661178f3280270064000802701fa004c010402b8002109c5b78b4b09ca2cf2013cfe50011006600488170015004e4be8b4b00262cf200bc1ff16dd00564ff8951141227dc009c56509c9002e000802b16dd00260008019001209d400986cf0a6a002c0f9860d002e00540a285ef006e014c1d74017801209d4000801300163184028805b095a00640608a71008500561e583b902de195453881f30a6a17cc20080d306e6056c1378900801709d400485350032000400986550d9e183400a81450016005c1f680370bea03c411881ef03ee0c7c0f340178c2219541e383cb0786009c3c540158012005402d806900320004009803d00ca00b40178051095a005a021c06500d2005e182810d0086005c2c08d5511bd00be01b802f054100f60008611002500b613a800100260f1c3c58019002a000400983cb0caa009e06885f300d6022200ac05b001209d400080130a6a00641e78051095a1844311840b002a1604021401580ca01a464e88410f9e20c4021400b8d72187a004c00904ea05143768019005a1954367860d0a5a187c00a80370bea1254118800a802b14b4308860d028a19542f983f3120e034c063400980121834016400984ea00b40048c610c2203ac02d8069004e0144032855d007a00541be802d04ea00246308051004e016c075801918fe06c201ec019005a01b401b807b01d609d40048c6100a215743088065004e01a402d81530caa063413f804f046200f416a8391053e0d0c0a0813f00ea0434070863b08fe332471f8cab05ea20441d3857f0fc201bc2d64075804a022c0dd81a311be11f403a403d805a00640368009006e01ec075827518c201442ae861100ca009c034805b0caa00f41a18141002a02142b9844f04d6426201ed061213200f2036c02d01d609d40048c6100a215743088065004e01b203dc02d01d609d40048c6100a215743088065004e01a402d801907fa0056086847f002901d6205865d0b960ad2035c08f0559002601686110011016e2218b528013006401686550012175411480370c1a1f341e383c307f603ac13a8065021a1e2c23f815501a20a94830805a801300b4306800880a310e45a2404383922d7a004c275003200b432a86cf00121bb40a284950a5a187c3618309120e02641fb8d4b02f900260358027001100f60758065021a11fc0348255049a0b4446f859111a5009e075830b155a2d4a004c06900ca1984021806b00a203ac2c681990012399c73a82c7004e00f202dc00504a6279a021c06b0a1a01a403a8407021a010c35d805a80eb0194075863b08fe0afc01e405b805a006413a80eb00ca01ac028806d00ea13ac11882550ba201a433080bd0332009473a813f16a61fbc5a24043805a006413a80eb00ca01ac028850d00da01d4275823104aa174403486550d9e016c07b80431a9605dc0cc81410012022c0b2407586b60144034806511be18c4240803d80a2131c0758b53135e00f2036c0690786043431d847f057e00545a9406b84ea00b403280eb003214cc1e7810d0c7611fc034819906b6406a034c4c316e901960b58b7a80c74184247836a80b7)) (q (ReplayFast.packedGroup 6 0x12b413d80431669002600b800300023f9452d8acb000e00441ab88250016205c406810b0011002e00b800300022b2c00388250a7e3ac401a801106aa013c015891d045e090c330800b1bc100267588fe5007208745bd8b45130a184c01d86cb0aca3f1c0078a3c800700441ab802f15363f940048007000205cc011808f00050026009803f003a001c008835700aa0024306801516f626145ba8fc7023e090c33082e9147a1d7c5a28c2b0aca003a004c01d002201040bf843f07ee0022020c015080e01240114009807e007400a80070c2614340bf8401080a002428187b1008244ba004c50d003a004402e835716de001c5bd81131182005401e84e9008a095c19980490011011602c8d071a02340c675845506fe233a01fc01d007d00ae003801106aa0004015804e807f004c00a811700a9008e00e801100960cdc19a80228057246c089891c804731341318dda803b005c0098023022e0072011cfe5002d00764a0912e800f005c369861100220d5c0008013003a14d4251871705fe3f947588dbd000e1c2c5fc811b00560a1c026805116f205cc35384831d4a024400182d304c1007600b8013101a005c00883570046011c3088b6f013a3f9417f8985003a28f43978b790c66016a011c8170025005e0088357005e2a6a008c0110c22008c000805715e9004600b80110026203401940118026008c36380170002063400d8afb008a00142e88fc7043a287c3fd863d01f200fc06687410021003620c800c80933ac40248090802f00bc0008017150d014614d9116803b0de4028401185b2004400e405b8dca1fcc3f8823f108a0e7a02cc8c50002225c1ab886480af000420e8053802e203400940518b8e0fba021c3a5158a010a027c92106aa2bea025c04b04ae096c61b404b986a098c67f4049947e0d2a022c0010829010e2b180e6807f0004180403d800206ca019c001067900c62ab8f66805f0004235402b8e2e05d2014c5dd054d009636980148047000457e400599ae0012010c02101223ac47f2803900460d2c14989a50c220ba2011c021005e008c7088ddf0666274401080231c2200bc6ef82bd06663f9407e82ff061e13140b9814b1b2234740db81570702243c3c2881720121d143c08aed0e8204ec272836280473f941878021005e008c0148025098a095c06b814b01b6362c21f8d091bda3df40ab889711261e14224878108b2115c73a8362804b02947f28eb10072008489780ef14b60244105802505fe00bc383886113a22194199843f072a3bdc41d90091b160ac40c3882d1bde00c438684ff1be237ac33c84610cfe00aa014c02f0042008c0528fe51d6200e489780ef14b60244105802505fe1c1c6f382571eae34941ca883b20120ac40c389e1105a00c427f80291c5617e4774403187321402011c02304ae3f94010912f01de0bfc01789d1087e0e540e790090315008e7f28021005e008c014c9e715fa13140a5843e8047296c7f28eb1004202441058039225e03f4009881705fe402401184e3067a054c077802507120874132802f00361c0c8538071134a15944108827032617cc3de8c931bd2133c02c80290d521ab425882071282379c21f8d09112607044174023804200bc0a881b3087e2bf4576874109c900860178acb0a7e00547588fe505fe00d40099009004213140a580230c1e18342028925083a00c412b875f1bda0ddc4428b7b0d0200ca018cddf1a3a0cdc57e40238a7e0054758802f006a00842628fe50026042c17f9009102e00e410e8a5b1596008c3088925083a2dd401e8031069a0b4c4d28018807b196c3318b790c8a033c26b402395962094019802300760d5c5bd403b8cc2197c4bf8b3f16e21b2c05180cf04f628dc07c8b2e80472bec3308af68043005417f8fe5002614fc010805702d207540a790090045008600a82ff002640247f280210e5e1cfa010c0210076005417f8013201214fc7588035005e249420e875f13a6377c19b8d1c8043005417f8021070e0b4c3b1873e80770054009861105fe402401d4021802a004c17f90090042184401dc925083a279a010c01500421cfc01bc60d147d008629f80151d62004c56582ff027a296c7f28039041606f418880350e0e20943778037218a008451f864719e100de0178df11a8a3d5c7134035903a000a019c031058a0362018cdf104ae389a017c2c900f200b64cc809080570a8c064876e804f00043814023828623a200fc0011249006617f838680070bfc0014017800202aa00ac00100f1004e00081f480230ea4145400f86f20072006c3c309d61744308860d0ca60b3441a8077015212342018447006a43d2005c8fd05b22482004c3b11a29001e2cd85bb038e072a001c387058a0242000c00300020b74463400394b60006003860d0002002417e86d3000e0784001800a800f00240038001005e003401c822b007606d2006c2fd0da60ca4115823300760b7a003c0010012002c15c80230007108400740018002183c0034001800e18340058009004e042c003811b055e047c07e8ed90dd60bf400084210056000c8a9834502da09441f286090e5e0e0c19340038012002c76c8027023e03f4015810b000e000421080231e661bac17e86d30492000c006804b07ca04d410c8408801b3b6408f80fd0a6a00aa000c0090016009c08f80fd1db2) (ReplayFast.packedGroup 3 0xc4f380151fca014c0198057003e004c0008009026e009c2b280030c2214d4005875d003600142e88a470c8e1b1c248832300420ee400680290a221cf4003803d103619643ea840b00623e1c2bb81830d6e050c40040098002006c02b801f000a014c523864700263f94248811f001a184438c85750011002e02b801f1f8e0052004c0250e15001e4ed80038002000c164802d002d000e0098009002e000c0008acb000e002c1698885006e0062005c009002e000c52d8eb11fca00e408582af102e03f410e837d000e00441ab8b7b168a1b8c3068b6f0c3a18e44e4803d16f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29603 : (runProg 6 (evenMask 217) (s29603,get4 s29603 0) p29603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h63 h64 h84 h93 h94 h96 h100 h109 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u96 96),(R (R Z5163 u84 84) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5832 u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2643 116),Z7672,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,Z4239,Z291,Z291⟩,⟨Z1077,Z5318,Z1077,Z1077⟩,⟨Z2046,Z6938,Z2046,Z2046⟩,Z2888⟩,⟨⟨Z453,(R Z4776 u109 109),Z453,Z453⟩,⟨(R u121 Z1270 121),(R Z5456 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z7218,Z2236,Z2236⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z598 u92 92),(R (R Z4987 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5712,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u63 Z2413 63),Z7392,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z5211,Z877,Z877⟩,⟨(R Z1922 u109 109),(R Z5864 u124 124),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2744 u61 61),Z7723,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4431 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5366,Z1118,Z1118⟩,⟨Z2072,Z6986,Z2072,Z2072⟩,Z2928⟩,⟨⟨Z483,(R (R Z4835 u32 32) u96 96),Z483,Z483⟩,⟨Z1313,Z5490,Z1313,Z1313⟩,⟨Z2261,Z7258,Z2261,Z2261⟩,Z3333⟩,⟨⟨Z680,Z5018,Z680,Z680⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,⟨Z2461,Z7464,Z2461,Z2461⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5259,Z917,Z917⟩,⟨Z1962,Z6793,Z1962,Z1962⟩,⟨(R u62 Z2790 62),Z7809,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5386,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),Z7081,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2962 121)⟩,⟨⟨Z525,Z4885,Z525,Z525⟩,⟨Z1386,(R (R Z5613 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2304,Z7286,Z2304,Z2304⟩,Z3390⟩,⟨⟨(R u7 Z722 7),(R Z5062 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R Z5765 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2505,Z7497,Z2505,Z2505⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z984 28),(R Z5286 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2830 63),Z7841,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4659,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),Z5409,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2188,Z7173,Z2188,Z2188⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u28 Z558 28),(R Z4944 u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1414 28),(R (R Z5632 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2364 62),Z7346,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3475⟩,⟨⟨Z776,(R (R (R Z5122 u32 32) u84 84) u96 96),Z776,Z776⟩,⟨(R u100 Z1792 100),(R (R Z5794 u109 109) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2556,Z7587,Z2556,Z2556⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5181 u84 84) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z5839,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2665,Z7678,Z2665,Z2665⟩⟩,⟨⟨Z295,(R (R Z4262 u32 32) u96 96),Z295,Z295⟩,⟨Z1087,(R (R Z5341 u32 32) u96 96),Z1087,Z1087⟩,⟨Z2054,Z6947,Z2054,Z2054⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z467,(R Z4791 u109 109),Z467,Z467⟩,⟨(R u121 Z1277 121),(R Z5462 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z7223,Z2240,Z2240⟩,(R u126 Z3207 126)⟩,⟨⟨(R u93 Z631 93),(R Z5004 u109 109),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1659,(R Z5717 u109 109),Z1659,Z1659⟩,⟨Z2432,Z7417,Z2432,Z2432⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5220 u124 124),Z897,Z897⟩,⟨Z1928,Z6386,Z1928,Z1928⟩,⟨(R Z2769 u125 125),Z7775,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4441 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z5371 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2080,Z7024,Z2080,Z2080⟩,(R u57 Z2945 57)⟩,⟨⟨Z487,Z4852,Z487,Z487⟩,⟨(R Z1339 u94 94),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2273 100),Z7264,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3353⟩,⟨⟨(R Z699 u94 94),(R Z5033 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1731,Z5744,Z1731,Z1731⟩,⟨(R Z2477 u64 64),Z7470,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3998 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z5264,Z961,Z961⟩,⟨Z1973,Z6806,Z1973,Z1973⟩,⟨(R u126 Z2806 126),Z7818,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4531,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5392 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z7090,Z2151,Z2151⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z538,(R (R (R Z4908 u32 32) u84 84) u96 96),Z538,Z538⟩,⟨(R Z1391 u92 92),(R (R Z5618 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2316 u61 61),Z7296,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3430⟩,⟨⟨(R u71 Z736 71),(R (R Z5071 u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),Z5770,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2512 57),Z7518,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩⟩,⟨⟨⟨Z247,(R Z4148 u84 84),Z247,Z247⟩,⟨(R Z1044 u29 29),Z5292,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2010 71),Z6909,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2852⟩,⟨⟨(R u1 Z398 1),(R Z4687 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5415 u124 124),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2198,Z7187,Z2198,Z2198⟩,(R u121 Z3058 121)⟩,⟨⟨Z573,(R (R Z4953 u32 32) u96 96),Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2386 126),Z7372,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩,⟨⟨(R Z784 u32 32),(R Z5138 u84 84),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1797 100),Z5807,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2584 u52 52),Z7608,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5188 u84 84) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5847,Z1893,Z1893⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7701,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4298,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1102,(R (R Z5345 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2059,Z6965,Z2059,Z2059⟩,Z2913⟩,⟨⟨Z473,(R (R Z4827 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1289 28),Z5469,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2245,Z7233,Z2245,Z2245⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z655,Z5008,Z655,Z655⟩,⟨(R u65 Z1692 65),(R Z5727 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7440,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R (R Z5239 u32 32) u96 96) u109 109),Z909,Z909⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R u62 Z2774 62),Z7788,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4446 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5376,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z7031,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2949 121)⟩,⟨⟨Z493,Z4859,Z493,Z493⟩,⟨(R u28 Z1344 28),(R (R Z5604 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2281,Z7271,Z2281,Z2281⟩,Z3375⟩,⟨⟨(R Z704 u94 94),Z5039,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1736 u36 36),(R Z5750 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2495,Z7479,Z2495,Z2495⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4023,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z971,(R Z5269 u109 109),Z971,Z971⟩,⟨Z1977,Z6813,Z1977,Z1977⟩,⟨(R u126 Z2813 126),Z7824,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4575,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5397,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z7124,Z2161,Z2161⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z545,(R Z4915 u84 84),Z545,Z545⟩,⟨(R u28 Z1397 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2321 u61 61),Z7306,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3447⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z7557,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩⟩,⟨⟨⟨Z269,(R Z4176 u84 84),Z269,Z269⟩,⟨Z1056,Z5299,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6913,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863⟩,⟨⟨(R u65 Z421 65),(R (R Z4738 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5435 u32 32) u96 96) u109 109),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2212,Z7193,Z2212,Z2212⟩,(R u28 Z3081 28)⟩,⟨⟨Z579,Z4960,Z579,Z579⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5643 u32 32) u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7379,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3547⟩,⟨⟨Z795,(R (R Z5146 u84 84) u124 124),Z795,Z795⟩,⟨Z1817,(R Z5818 u109 109),Z1817,Z1817⟩,⟨(R u116 Z2599 116),Z7629,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5204,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,Z5857,Z1903,Z1903⟩,⟨Z2735,Z7714,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z4344,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R (R Z5349 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u100 Z2068 100),Z6976,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u116 Z2921 116)⟩,⟨⟨Z479,(R (R Z4831 u32 32) u96 96),Z479,Z479⟩,⟨(R u28 Z1299 28),(R Z5482 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2252,Z7241,Z2252,Z2252⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z664,Z5014,Z664,Z664⟩,⟨(R u65 Z1700 65),Z5733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7457,Z2454,Z2454⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R (R Z5243 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,Z6760,Z1952,Z1952⟩,⟨(R u62 Z2783 62),Z7799,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4454 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5380 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z7052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z517,Z4869,Z517,Z517⟩,⟨(R u28 Z1351 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2296,Z7277,Z2296,Z2296⟩,Z3384⟩,⟨⟨(R u7 Z714 7),Z5051,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R Z5759 u124 124),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2501,Z7485,Z2501,Z2501⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4035,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R Z5275 u124 124),Z976,Z976⟩,⟨(R u7 Z1987 7),Z6823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2821,Z7833,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z366 71),(R Z4627 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,(R Z5401 u124 124),Z1195,Z1195⟩,⟨Z2183,Z7163,Z2183,Z2183⟩,(R u57 Z3020 57)⟩,⟨⟨Z553,Z4933,Z553,Z553⟩,⟨(R u28 Z1404 28),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2356 62),Z7336,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),Z5783,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),Z7567,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩⟩,⟨⟨⟨Z287,Z4215,Z287,Z287⟩,⟨(R u93 Z1064 93),Z5307,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2023 71),Z6926,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u65 Z431 65),(R Z4764 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R (R Z5439 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2226,Z7199,Z2226,Z2226⟩,(R u62 Z3192 62)⟩,⟨⟨Z594,(R (R (R Z4983 u32 32) u96 96) u109 109),Z594,Z594⟩,⟨(R u62 Z1520 62),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z7387,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R Z805 u96 96),(R Z5154 u84 84),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1855 100),(R Z5825 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2632,Z7660,Z2632,Z2632⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R (R Z5170 u84 84) u109 109) u124 124),Z811,Z811⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5833 u109 109) u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2646 116),Z7673,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z292,Z4243,Z292,Z292⟩,⟨Z1078,Z5320,Z1078,Z1078⟩,⟨(R Z2051 u36 36),Z6940,(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z2894⟩,⟨⟨Z456,Z4780,Z456,Z456⟩,⟨(R u121 Z1271 121),Z5457,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z7219,Z2237,Z2237⟩,(R u126 Z3202 126)⟩,⟨⟨Z599,(R (R Z4988 u32 32) u96 96),Z599,Z599⟩,⟨(R u93 Z1590 93),Z5713,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 Z2415 63),Z7394,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,Z5216,Z879,Z879⟩,⟨(R Z1923 u109 109),(R Z5866 u124 124),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2745 u61 61),Z7726,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4434 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z5367,Z1121,Z1121⟩,⟨(R u100 Z2073 100),Z7017,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z484,(R (R (R Z4836 u32 32) u96 96) u124 124),Z484,Z484⟩,⟨Z1322,Z5495,Z1322,Z1322⟩,⟨Z2269,Z7260,Z2269,Z2269⟩,Z3335⟩,⟨⟨Z683,(R Z5019 u124 124),Z683,Z683⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨Z2463,Z7465,Z2463,Z2463⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z5260 u109 109),Z926,Z926⟩,⟨Z1966,Z6800,Z1966,Z1966⟩,⟨(R u62 Z2792 62),Z7811,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4462 u32 32) u96 96) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5388 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z7087,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨Z526,(R Z4887 u124 124),Z526,Z526⟩,⟨(R Z1388 u92 92),(R (R Z5614 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2306,Z7287,Z2306,Z2306⟩,Z3424⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R (R Z5766 u109 109) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2506,Z7506,Z2506,Z2506⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),(R Z5288 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2836 63),Z7843,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z386,(R Z4667 u124 124),Z386,Z386⟩,⟨Z1212,(R Z5410 u124 124),Z1212,Z1212⟩,⟨Z2189,Z7177,Z2189,Z2189⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u28 Z563 28),Z4945,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u28 Z1417 28) u32 32),(R (R Z5633 u32 32) u96 96),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u62 Z2365 62),Z7348,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3483⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5123 u32 32) u84 84) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1793 100),Z5797,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z7598,Z2560,Z2560⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5184 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5840,Z1871,Z1871⟩,⟨(R u116 Z2693 116),Z7679,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z296,(R (R Z4263 u32 32) u96 96),Z296,Z296⟩,⟨Z1098,(R (R Z5342 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z2055 u36 36),Z6953,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u116 Z2905 116)⟩,⟨⟨Z469,Z4792,Z469,Z469⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5465 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2241,Z7227,Z2241,Z2241⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z647 u109 109),Z5005,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),Z5721,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z7419,Z2434,Z2434⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,(R (R Z5236 u32 32) u96 96),Z899,Z899⟩,⟨Z1931,Z6405,Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z7778,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4442 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5373,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z7027,Z2083,Z2083⟩,(R u57 Z2946 57)⟩,⟨⟨Z488,Z4853,Z488,Z488⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5601 u32 32) u96 96),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2275,Z7265,Z2275,Z2275⟩,Z3355⟩,⟨⟨(R Z701 u94 94),(R (R Z5034 u109 109) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,(R Z5745 u124 124),Z1732,Z1732⟩,⟨(R Z2478 u64 64),Z7474,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4000 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z5265,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1974,Z6807,Z1974,Z1974⟩,⟨(R u126 Z2807 126),Z7819,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4539,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5393 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2154,Z7092,Z2154,Z2154⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z540,(R Z4910 u84 84),Z540,Z540⟩,⟨(R Z1392 u92 92),(R (R Z5619 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2318 u61 61),Z7298,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3443⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),Z5771,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2518 57),Z7519,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩⟩,⟨⟨⟨Z263,(R Z4152 u84 84),Z263,Z263⟩,⟨(R u93 Z1051 93),Z5294,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2012 71),Z6910,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2854⟩,⟨⟨(R u1 Z404 1),Z4711,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1231 u84 84),(R (R Z5432 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2200,Z7189,Z2200,Z2200⟩,(R u121 Z3059 121)⟩,⟨⟨Z574,Z4955,Z574,Z574⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5639 u32 32) u96 96),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z7376,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3533⟩,⟨⟨Z785,(R Z5141 u84 84),Z785,Z785⟩,⟨(R u100 Z1799 100),Z5808,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2585,Z7614,Z2585,Z2585⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R Z5195 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5848 u124 124),Z1894,Z1894⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z7708,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4317 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R (R Z5346 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u100 Z2061 100),Z6967,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u116 Z2916 116)⟩,⟨⟨Z476,(R (R Z4828 u32 32) u96 96),Z476,Z476⟩,⟨(R u28 Z1290 28),(R Z5471 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2246,Z7237,Z2246,Z2246⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5728 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7441,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R (R Z5240 u32 32) u96 96),Z910,Z910⟩,⟨Z1948,Z6749,Z1948,Z1948⟩,⟨(R u62 Z2777 62),Z7791,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4447 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5377,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z7033,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2951 121)⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨(R u28 Z1346 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2283 100),Z7272,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3376⟩,⟨⟨(R u7 Z707 7),(R Z5040 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),(R Z5753 u109 109),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2497,Z7480,Z2497,Z2497⟩,Z3691⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4024,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u28 Z972 28),Z5270,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1981 7),Z6814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2815 126),Z7826,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4579,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5398,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z7144,Z2162,Z2162⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z546,(R Z4917 u84 84),Z546,Z546⟩,⟨(R u28 Z1398 28),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2348,Z7314,Z2348,Z2348⟩,Z3449⟩,⟨⟨(R u71 Z746 71),(R (R Z5100 u84 84) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5777 u124 124),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z7558,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩⟩,⟨⟨⟨Z270,(R Z4179 u84 84),Z270,Z270⟩,⟨(R u93 Z1058 93),Z5300,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),Z6916,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2864⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5436 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2219,Z7195,Z2219,Z2219⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z583,(R (R Z4980 u32 32) u96 96),Z583,Z583⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5644 u32 32) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2394 126),Z7382,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550⟩,⟨⟨Z797,(R Z5148 u84 84),Z797,Z797⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5819 u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2602 116),Z7636,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z5205,Z859,Z859⟩,⟨(R Z1919 u109 109),(R Z5858 u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2740 u61 61),Z7715,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4426 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1109,Z1109⟩,⟨(R u100 Z2069 100),Z6977,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u116 Z2922 116)⟩,⟨⟨Z480,(R (R Z4832 u32 32) u96 96),Z480,Z480⟩,⟨(R u28 Z1300 28),(R Z5485 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2254,Z7243,Z2254,Z2254⟩,Z3319⟩,⟨⟨Z677,Z5015,Z677,Z677⟩,⟨(R u65 Z1701 65),Z5734,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2455,Z7458,Z2455,Z2455⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z914 u84 84),(R (R Z5244 u32 32) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1954,Z6761,Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z7802,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4455 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5382 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z7067,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z518,(R Z4874 u124 124),Z518,Z518⟩,⟨Z1378,(R (R Z5610 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2297,Z7278,Z2297,Z2297⟩,Z3385⟩,⟨⟨(R u7 Z716 7),(R Z5052 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5761 u109 109),Z1743,Z1743⟩,⟨Z2502,Z7490,Z2502,Z2502⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),(R Z5277 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),Z6833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7836,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R Z4635 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1201,Z5404,Z1201,Z1201⟩,⟨Z2185,Z7164,Z2185,Z2185⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z554 28),(R (R Z4939 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1408 28),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2358 62),Z7337,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3469⟩,⟨⟨Z758,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z758,Z758⟩,⟨(R Z1788 u36 36),(R Z5784 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),Z7579,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨Z288,(R Z4223 u109 109),Z288,Z288⟩,⟨(R u93 Z1067 93),(R Z5308 u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2024,Z6927,Z2024,Z2024⟩,(R Z2876 u127 127)⟩,⟨⟨Z436,(R (R Z4766 u84 84) u124 124),Z436,Z436⟩,⟨(R Z1256 u29 29),(R (R Z5440 u32 32) u96 96),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2228,Z7201,Z2228,Z2228⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z595 u92 92),(R (R Z4984 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1521 u29 29) u32 32),(R (R (R Z5650 u32 32) u96 96) u124 124),(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩,⟨(R u63 Z2404 63),Z7388,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3564⟩,⟨⟨(R Z807 u96 96),(R (R Z5155 u84 84) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5826 u109 109) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2634 u52 52),Z7666,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R Z5179 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5835 u109 109) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2648 116),Z7674,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z293,Z4254,Z293,Z293⟩,⟨Z1081,Z5324,Z1081,Z1081⟩,⟨(R Z2052 u36 36),Z6941,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨Z459,(R (R Z4786 u32 32) u96 96),Z459,Z459⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5460,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2238,Z7220,Z2238,Z2238⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4989 u32 32) u96 96) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),Z5714,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z2417 63),Z7396,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z5218,Z882,Z882⟩,⟨Z1924,(R Z5869 u124 124),Z1924,Z1924⟩,⟨(R Z2766 u125 125),Z7727,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5369,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2074 100),Z7021,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2940 57)⟩,⟨⟨Z485,Z4849,Z485,Z485⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5598 u32 32) u96 96),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z7261,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3337⟩,⟨⟨Z685,(R Z5029 u109 109),Z685,Z685⟩,⟨Z1729,(R Z5741 u124 124),Z1729,Z1729⟩,⟨Z2472,Z7467,Z2472,Z2472⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z5261,Z954,Z954⟩,⟨Z1971,Z6801,Z1971,Z1971⟩,⟨(R u126 Z2800 126),Z7812,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4463 u32 32) u96 96) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5390 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,Z7088,Z2138,Z2138⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z529,(R Z4896 u124 124),Z529,Z529⟩,⟨(R Z1389 u92 92),(R (R (R Z5615 u32 32) u96 96) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,Z7289,Z2310,Z2310⟩,Z3425⟩,⟨⟨(R u7 Z725 7),(R Z5069 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z5768,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z7508,Z2507,Z2507⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5289 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6900,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2839 63),Z7845,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4679,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5412,Z1224,Z1224⟩,⟨Z2190,Z7179,Z2190,Z2190⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z565 28),Z4946,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u93 Z1484 93),(R (R Z5634 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 Z2367 62),Z7349,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3522⟩,⟨⟨Z780,(R (R (R Z5124 u32 32) u84 84) u96 96),Z780,Z780⟩,⟨(R u100 Z1794 100),Z5798,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2581 u52 52),Z7599,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z5185 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5841 u124 124),Z1879,Z1879⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7684,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z297,(R (R Z4264 u32 32) u96 96),Z297,Z297⟩,⟨Z1100,(R (R Z5343 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u100 Z2057 100),Z6955,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u116 Z2909 116)⟩,⟨⟨Z470,Z4794,Z470,Z470⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5466,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2242,Z7229,Z2242,Z2242⟩,(R u63 Z3231 63)⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R u1 Z1666 1),Z5722,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7428,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R Z5237 u32 32) u96 96),Z907,Z907⟩,⟨Z1935,Z6521,Z1935,Z1935⟩,⟨(R Z2771 u125 125),Z7781,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4443 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R Z5374 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z7028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z490,Z4855,Z490,Z490⟩,⟨Z1341,(R (R Z5602 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u100 Z2277 100),Z7266,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3372⟩,⟨⟨(R Z702 u94 94),Z5036,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u36 36),Z5747,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2480 u64 64),Z7475,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),(R Z5266 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z6809,Z1975,Z1975⟩,⟨(R u126 Z2809 126),Z7822,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4543,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z5394 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,Z7101,Z2157,Z2157⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z541,(R Z4911 u84 84),Z541,Z541⟩,⟨Z1393,(R (R Z5620 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2319 u61 61),Z7302,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3445⟩,⟨⟨(R u71 Z740 71),(R (R Z5080 u84 84) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5772 u124 124),Z1755,Z1755⟩,⟨(R u57 Z2525 57),Z7533,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3733⟩⟩,⟨⟨⟨Z267,(R Z4167 u84 84),Z267,Z267⟩,⟨Z1053,Z5295,Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z6911,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2855⟩,⟨⟨(R u65 Z415 65),(R Z4713 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R (R Z5433 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2207,Z7190,Z2207,Z2207⟩,(R u121 Z3060 121)⟩,⟨⟨Z576,Z4956,Z576,Z576⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5640 u32 32) u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7377,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3534⟩,⟨⟨Z788,(R Z5143 u84 84),Z788,Z788⟩,⟨Z1805,(R Z5809 u124 124),Z1805,Z1805⟩,⟨(R Z2586 u52 52),Z7623,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z5197,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5850 u124 124),Z1898,Z1898⟩,⟨Z2720,Z7711,Z2720,Z2720⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4318 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z5347 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2064,Z6974,Z2064,Z2064⟩,(R u116 Z2917 116)⟩,⟨⟨Z477,(R (R Z4829 u32 32) u96 96),Z477,Z477⟩,⟨(R u28 Z1291 28),(R Z5473 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z7239,Z2248,Z2248⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z658,(R Z5010 u124 124),Z658,Z658⟩,⟨(R u65 Z1695 65),(R Z5729 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),Z7443,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z911 u84 84),(R (R Z5241 u32 32) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1949,Z6751,Z1949,Z1949⟩,⟨(R u62 Z2780 62),Z7793,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4450 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5378,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z7042,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2952 121)⟩,⟨⟨Z514,(R Z4866 u124 124),Z514,Z514⟩,⟨(R u28 Z1347 28),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2286 100),Z7273,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3380⟩,⟨⟨(R u7 Z710 7),Z5043,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),Z5754,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2499,Z7482,Z2499,Z2499⟩,Z3692⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4027,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z973,Z5273,Z973,Z973⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2816 126),Z7827,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4607,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5399,Z1182,Z1182⟩,⟨Z2171,Z7157,Z2171,Z2171⟩,Z3018⟩,⟨⟨Z547,(R (R Z4919 u84 84) u124 124),Z547,Z547⟩,⟨(R u28 Z1402 28),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2351 62),Z7316,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3451⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5779,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z7561,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩⟩,⟨⟨⟨Z271,(R (R Z4203 u32 32) u96 96),Z271,Z271⟩,⟨(R u93 Z1060 93),(R Z5301 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z4759 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5437 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,Z7197,Z2222,Z2222⟩,(R u62 Z3190 62)⟩,⟨⟨Z585,(R (R Z4981 u32 32) u96 96),Z585,Z585⟩,⟨(R u62 Z1518 62),(R (R (R Z5645 u32 32) u96 96) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2396 u109 109),Z7383,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3551⟩,⟨⟨Z799,(R Z5150 u84 84),Z799,Z799⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5821 u109 109) u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2611,Z7637,Z2611,Z2611⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5206 u124 124),Z864,Z864⟩,⟨Z1920,(R Z5860 u124 124),Z1920,Z1920⟩,⟨(R Z2741 u61 61),Z7717,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4427 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,Z5363,Z1112,Z1112⟩,⟨Z2070,Z6979,Z2070,Z2070⟩,(R u116 Z2923 116)⟩,⟨⟨Z481,(R (R Z4833 u32 32) u96 96),Z481,Z481⟩,⟨(R u28 Z1302 28),(R (R Z5486 u109 109) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2255,Z7244,Z2255,Z2255⟩,Z3323⟩,⟨⟨Z678,Z5016,Z678,Z678⟩,⟨(R u65 Z1703 65),Z5735,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2456,Z7462,Z2456,Z2456⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R (R (R Z5245 u32 32) u96 96) u124 124),Z915,Z915⟩,⟨Z1957,Z6789,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z7804,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4458 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5383,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z7077,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z519,(R Z4876 u109 109),Z519,Z519⟩,⟨Z1381,(R (R Z5611 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2299,Z7283,Z2299,Z2299⟩,Z3386⟩,⟨⟨(R u7 Z719 7),(R Z5054 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5763 u109 109),Z1744,Z1744⟩,⟨Z2503,Z7495,Z2503,Z2503⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z981 28),Z5281,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),Z6835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z7837,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4639 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,Z5405,Z1205,Z1205⟩,⟨Z2186,Z7166,Z2186,Z2186⟩,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z556 28),Z4941,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1409 28),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 Z2360 62),Z7338,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨Z765,(R (R (R Z5120 u32 32) u84 84) u96 96),Z765,Z765⟩,⟨(R Z1789 u36 36),(R Z5786 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2550 121),Z7582,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3760⟩⟩,⟨⟨⟨Z289,Z4227,Z289,Z289⟩,⟨Z1072,(R Z5310 u124 124),Z1072,Z1072⟩,⟨Z2030,Z6931,Z2030,Z2030⟩,(R Z2877 u127 127)⟩,⟨⟨Z440,(R (R Z4771 u32 32) u96 96),Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,Z7211,Z2230,Z2230⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z596 u92 92),(R (R Z4985 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1553,(R Z5709 u109 109),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z7389,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3566⟩,⟨⟨(R Z808 u96 96),(R Z5158 u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5829 u109 109),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2635 u52 52),Z7668,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z833,(R Z5180 u84 84),Z833,Z833⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5838,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2649 116),Z7675,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,(R (R Z4261 u32 32) u96 96),Z294,Z294⟩,⟨Z1082,(R Z5325 u124 124),Z1082,Z1082⟩,⟨(R Z2053 u36 36),Z6945,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨Z460,Z4790,Z460,Z460⟩,⟨(R u121 Z1276 121),Z5461,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z7222,Z2239,Z2239⟩,(R u126 Z3205 126)⟩,⟨⟨(R u93 Z628 93),Z5002,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5715 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2423,Z7405,Z2423,Z2423⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z5219,Z895,Z895⟩,⟨Z1925,Z6057,Z1925,Z1925⟩,⟨(R Z2767 u125 125),Z7729,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5370,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,Z7023,Z2076,Z2076⟩,(R u57 Z2941 57)⟩,⟨⟨Z486,(R Z4851 u109 109),Z486,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5599 u32 32) u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2272,Z7262,Z2272,Z2272⟩,Z3341⟩,⟨⟨Z689,(R Z5032 u109 109),Z689,Z689⟩,⟨Z1730,Z5743,Z1730,Z1730⟩,⟨(R Z2475 u64 64),Z7469,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5262,Z958,Z958⟩,⟨Z1972,Z6802,Z1972,Z1972⟩,⟨(R u126 Z2803 126),Z7814,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4464 u32 32) u96 96) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5391 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,Z7089,Z2147,Z2147⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z535,(R Z4899 u124 124),Z535,Z535⟩,⟨(R Z1390 u92 92),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2313,Z7291,Z2313,Z2313⟩,Z3427⟩,⟨⟨(R u71 Z733 71),(R Z5070 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),Z5769,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2509 57),Z7516,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R (R Z5290 u109 109) u124 124),Z1027,Z1027⟩,⟨(R u71 Z2007 71),Z6902,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2840 63),Z7850,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4683,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5413 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2194,Z7183,Z2194,Z2194⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z566 28),Z4949,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u93 Z1487 93),(R (R Z5635 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 Z2368 62),Z7370,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3527⟩,⟨⟨(R Z783 u32 32),(R (R (R (R Z5125 u32 32) u84 84) u96 96) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1796 100),(R Z5800 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2582 u52 52),Z7601,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5187 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5845 u124 124),Z1885,Z1885⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7698,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z298,Z4294,Z298,Z298⟩,⟨Z1101,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1101,Z1101⟩,⟨Z2058,Z6956,Z2058,Z2058⟩,(R u116 Z2911 116)⟩,⟨⟨Z472,(R (R Z4800 u32 32) u96 96),Z472,Z472⟩,⟨Z1288,Z5467,Z1288,Z1288⟩,⟨Z2243,Z7231,Z2243,Z2243⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5725 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u109 109),Z7437,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z5238 u32 32) u96 96),Z908,Z908⟩,⟨Z1936,Z6690,Z1936,Z1936⟩,⟨Z2772,Z7787,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4445 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5375,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z491,(R Z4857 u124 124),Z491,Z491⟩,⟨(R u28 Z1342 28),(R (R Z5603 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u100 Z2279 100),Z7267,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3373⟩,⟨⟨(R Z703 u94 94),Z5038,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5748 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2490,Z7478,Z2490,Z2490⟩,Z3689⟩⟩,⟨⟨⟨Z162,Z4012,Z162,Z162⟩,⟨(R Z967 u84 84),Z5268,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1976,Z6812,Z1976,Z1976⟩,⟨(R u126 Z2812 126),Z7823,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4563,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5395 u109 109) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,Z7112,Z2159,Z2159⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z544,(R Z4914 u84 84),Z544,Z544⟩,⟨(R u28 Z1396 28),(R (R Z5621 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2320 u61 61),Z7304,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3446⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨(R u121 Z2535 121),Z7553,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩⟩,⟨⟨⟨Z268,(R Z4168 u84 84),Z268,Z268⟩,⟨(R u93 Z1054 93),(R Z5296 u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),Z6912,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2858⟩,⟨⟨(R u65 Z418 65),(R Z4715 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5434 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2210,Z7191,Z2210,Z2210⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨Z577,(R Z4958 u109 109),Z577,Z577⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5641 u32 32) u96 96) u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨Z791,(R Z5145 u84 84),Z791,Z791⟩,⟨Z1808,(R Z5812 u124 124),Z1808,Z1808⟩,⟨(R u116 Z2587 116),Z7627,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z5202,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1900,(R Z5855 u124 124),Z1900,Z1900⟩,⟨Z2731,Z7713,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4319 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1106,(R (R Z5348 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u100 Z2067 100),Z6975,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2920⟩,⟨⟨Z478,(R (R (R Z4830 u32 32) u96 96) u109 109),Z478,Z478⟩,⟨Z1294,(R Z5481 u109 109),Z1294,Z1294⟩,⟨Z2249,Z7240,Z2249,Z2249⟩,(R u126 Z3304 126)⟩,⟨⟨Z660,(R Z5013 u109 109),Z660,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5730 u109 109) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7456,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z912 u84 84),(R (R Z5242 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1951,Z6753,Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z7798,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4451 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5379,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z7048,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121)⟩,⟨⟨Z515,(R Z4868 u109 109),Z515,Z515⟩,⟨(R u28 Z1349 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2291 u124 124),Z7274,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3382⟩,⟨⟨(R u7 Z713 7),Z5044,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z5757,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2500,Z7483,Z2500,Z2500⟩,Z3694⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4028,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 Z975 28),Z5274,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z6818,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2818 126),Z7829,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4623 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1189,Z5400,Z1189,Z1189⟩,⟨Z2177,Z7160,Z2177,Z2177⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u28 Z552 28),(R (R Z4924 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2354 62),Z7326,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3456⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5781 u124 124),Z1765,Z1765⟩,⟨(R u121 Z2544 121),Z7563,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3755⟩⟩,⟨⟨⟨Z284,Z4211,Z284,Z284⟩,⟨Z1062,(R Z5305 u124 124),Z1062,Z1062⟩,⟨(R u71 Z2022 71),Z6925,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u65 Z428 65),(R Z4761 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5438 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2225,Z7198,Z2225,Z2225⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z593 u92 92),(R (R Z4982 u32 32) u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1519 62),(R (R Z5647 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2401,Z7384,Z2401,Z2401⟩,Z3560⟩,⟨⟨Z802,(R Z5151 u84 84),Z802,Z802⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5824 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2613,Z7639,Z2613,Z2613⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,(R (R Z5209 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1921 u109 109),Z5863,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2743 u61 61),Z7719,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4430 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5365 u109 109),Z1114,Z1114⟩,⟨Z2071,Z6985,Z2071,Z2071⟩,Z2924⟩,⟨⟨Z482,(R (R Z4834 u32 32) u96 96),Z482,Z482⟩,⟨Z1305,Z5488,Z1305,Z1305⟩,⟨Z2258,Z7247,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z679,Z5017,Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5736 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z7463,Z2459,Z2459⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R Z916 u84 84),Z5258,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1959,Z6790,Z1959,Z1959⟩,⟨(R u62 Z2789 62),Z7808,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z334,(R (R Z4459 u32 32) u96 96),Z334,Z334⟩,⟨(R u7 Z1149 7),Z5385,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z7079,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z522,(R Z4879 u109 109),Z522,Z522⟩,⟨Z1385,(R (R Z5612 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2300,Z7284,Z2300,Z2300⟩,Z3388⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5764 u109 109),Z1746,Z1746⟩,⟨Z2504,Z7496,Z2504,Z2504⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z5283 u124 124),Z982,Z982⟩,⟨(R u7 Z1993 7),Z6838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2827 63),Z7839,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4651,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u32 32),(R Z5406 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2187,Z7169,Z2187,Z2187⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨(R u28 Z1410 28),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2362 62),Z7339,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨Z771,(R (R (R Z5121 u32 32) u84 84) u96 96),Z771,Z771⟩,⟨(R Z1790 u36 36),(R Z5791 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2551 121),Z7584,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3761⟩⟩,⟨⟨⟨Z290,Z4231,Z290,Z290⟩,⟨Z1076,(R (R Z5314 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2044,Z6934,Z2044,Z2044⟩,Z2878⟩,⟨⟨Z450,Z4775,Z450,Z450⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5454,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2235,Z7216,Z2235,Z2235⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z597 u92 92),(R (R Z4986 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1571 63),Z5710,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2408,Z7391,Z2408,Z2408⟩,Z3570⟩,⟨⟨(R Z809 u96 96),(R Z5159 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1859 100),(R (R Z5830 u109 109) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2637 u52 52),Z7669,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29603 ok29603)
