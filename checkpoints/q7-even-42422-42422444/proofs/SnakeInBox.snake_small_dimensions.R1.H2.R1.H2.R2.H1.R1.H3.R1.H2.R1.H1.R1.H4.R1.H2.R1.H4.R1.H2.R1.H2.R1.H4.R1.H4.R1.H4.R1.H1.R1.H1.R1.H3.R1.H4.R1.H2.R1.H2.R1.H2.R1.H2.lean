import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s29232 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123158187737099) (lf 90117) (lf 90117)) (node (lf 103365704237196) (lf 8486367063997741006900) (lf 103365704237196) (lf 103365704237196)) (node (lf 12396716465226540187664) (lf 134700912115744) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 206716307161176) (lf 7674539170375017906196) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9887652990688889487364) (lf 963872585039921210) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 1080983769819512890) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454455960) (lf 138001863180336) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211543) (lf 7969885235038023893014) (lf 3211543) (lf 3211543))) (node (node (lf 1243022085866012676) (lf 102266795671606) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35738356162593) (lf 1053968771272491110) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911075) (lf 720657306387382280) (lf 16040911075) (lf 16040911075)) (node (lf 3162443) (lf 1071961172301299760) (lf 3162443) (lf 3162443))) (node (node (lf 158331889238032) (lf 15301853284) (lf 158331889238032) (lf 158331889238032)) (node (lf 48933166964745) (lf 137998104821772) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 118753161773064) (lf 69826438291535) (lf 69826438291535)) (lf 117656804573195))) (node (node (node (lf 1204359) (lf 136354475335800) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 8633913996089433210934) (lf 7449600047) (lf 7449600047)) (node (lf 712787) (lf 16441983012) (lf 712787) (lf 712787)) (node (lf 1941693) (lf 882786895388786708) (lf 1941693) (lf 1941693))) (node (node (lf 1433745) (lf 1026938372986011734) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 900825487046672448) (lf 1531963) (lf 1531963)) (node (lf 119861130412190) (lf 1130514569895690302) (lf 119861130412190) (lf 119861130412190)) (node (lf 3162407) (lf 87964151758880) (lf 3162407) (lf 3162407))) (node (node (lf 100615985488019) (lf 125356808634426) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570617411) (lf 9150666049822886068324) (lf 5570617411) (lf 5570617411)) (node (lf 1892553) (lf 882787994900283400) (lf 1892553) (lf 1892553)) (node (lf 3391845) (lf 7674737355146901635140) (lf 3391845) (lf 3391845))) (node (node (lf 3422871587) (lf 7379517379178834346028) (lf 3422871587) (lf 3422871587)) (node (lf 1486230763019452426) (lf 1103464382010146836) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1974385) (lf 972888576092618760) (lf 1974385) (lf 1974385)) (lf 11543085067))) (node (node (node (lf 2483134469) (lf 13423018056) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 8412679167994082541622) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 134706147213348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 7969849205141493235732) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 1117021360649863274) (lf 5435957261) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 1053947874377547840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778806307) (lf 1103496271203270726) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 8781532972581023940640) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 14631370824) (lf 1269787) (lf 1269787)) (node (lf 13490495683) (lf 134700240912392) (lf 13490495683) (lf 13490495683)) (node (lf 131407546245347) (lf 882793492458504200) (lf 131407546245347) (lf 131407546245347)) (lf 3309935)) (node (node (lf 10846928735012479320070) (lf 7896107278036934131756) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906513093) (lf 1130491477466808342) (lf 15906513093) (lf 15906513093)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 15704342539))) (node (node (node (lf 9740205138888510980100) (lf 1080958478770372652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347856932) (lf 1116992771602710582) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650839) (lf 138003205521446) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 891795194289356822) (lf 3227913) (lf 3227913))) (node (node (lf 5570224147) (lf 131952938975276) (lf 5570224147) (lf 5570224147)) (node (lf 69823216705591) (lf 8634112164368642523208) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 666609712007053320) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309887) (lf 1071975465952673828) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 1835226) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 138001863180296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 107756703236104) (lf 1941733) (lf 1941733)) (lf 3506553)) (node (node (lf 6862972516324592599178) (lf 1053936879261270060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1130517865746268182) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 972854491231944716) (lf 2007269) (lf 2007269)) (lf 864790088797028363)))) (node (node (node (node (lf 155659) (lf 1116998269764829248) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 900818889976905780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948559) (lf 1130496975696117792) (lf 16174948559) (lf 16174948559)) (node (lf 2040025) (lf 720657307461222420) (lf 2040025) (lf 2040025))) (node (node (lf 11610988677) (lf 963875883574804544) (lf 11610988677) (lf 11610988677)) (node (lf 12953510041) (lf 8634112156672061128762) (lf 12953510041) (lf 12953510041)) (node (lf 1126020317460381850) (lf 138002265882672) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 720660605325017114) (lf 3195163) (lf 3195163))) (node (node (lf 810731505810817156) (lf 14631223350) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575613) (lf 1117021365079048298) (lf 12953575613) (lf 12953575613)) (node (lf 16577781959) (lf 855765297221763080) (lf 16577781959) (lf 16577781959)) (node (lf 3342667) (lf 972886377069330480) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954585) (lf 15436071014) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933703852041) (lf 134699570036748) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332299202606) (lf 936853181466918920) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 136348502523915))) (node (node (node (lf 1335435) (lf 1117019160485757030) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 7896071254737473241142) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 16844718116) (lf 14430134467) (lf 14430134467)) (node (lf 210015244697662) (lf 1071938082556919828) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1695883) (lf 117657945751638) (lf 1695883) (lf 1695883)) (node (lf 1414164371814563866) (lf 119859653361728) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821457) (lf 1130534361105285182) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 7969759139746015428640) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551489900678) (lf 12483280954) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13624713411) (lf 9150639029324633423974) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 720660604922314760) (lf 1876169) (lf 1876169)) (node (lf 3359079) (lf 7969930296323065118788) (lf 3359079) (lf 3359079))) (node (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 134700106907668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723467824) (lf 5682263784414951669772) (lf 202317723467824) (lf 202317723467824)) (lf 12214255623))) (node (node (node (lf 4630814725) (lf 15302066276) (lf 4630814725) (lf 4630814725)) (node (lf 3959840803) (lf 963870384271835190) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 16844718118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3285391) (lf 8781532965983954173972) (lf 3285391) (lf 3285391))) (node (node (lf 3288604689) (lf 136349643423864) (lf 3288604689) (lf 3288604689)) (node (lf 12953559221) (lf 8412679177889687191624) (lf 12953559221) (lf 12953559221)) (node (lf 7181459491) (lf 1103512763877933126) (lf 7181459491) (lf 7181459491)) (node (lf 3391797) (lf 7969903254934091546656) (lf 3391797) (lf 3391797))) (node (node (lf 102815008776339) (lf 128656283091016) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369543813) (lf 137999446966280) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498250) (lf 972865486348091400) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457393)) (node (node (lf 1400875) (lf 1053962171115716652) (lf 1400875) (lf 1400875)) (node (lf 129756332376260) (lf 137998775926806) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056439) (lf 720652908609404940) (lf 2056439) (lf 2056439)) (lf 16643981323))) (node (node (node (lf 1138699) (lf 1053941279052611636) (lf 1138699) (lf 1138699)) (node (lf 12148170901) (lf 8486367067296275890234) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 1130507971483648042) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 936831191234166806) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 102266661453876) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405495) (lf 8855491107652069310536) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676933) (lf 76968229961736) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 972885277557686310) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 16644784248) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 138002265882632) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929895) (lf 118753161691144) (lf 62129856929895) (lf 62129856929895)) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 7084369478396991160372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 137999044345882) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7969876222341210996748) (lf 8121147479) (lf 8121147479)) (lf 1035926879402246196)))) (node (node (node (node (lf 548883) (lf 123159664713814) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 14027399313) (lf 1103490771094913056) (lf 14027399313) (lf 14027399313)) (node (lf 2105595) (lf 7969714097152671875092) (lf 2105595) (lf 2105595))) (node (node (lf 253963) (lf 1035933477612863552) (lf 253963) (lf 253963)) (node (lf 1581237) (lf 8855491099955487916090) (lf 1581237) (lf 1581237)) (node (lf 15101255887) (lf 138003205521456) (lf 15101255887) (lf 15101255887)) (node (lf 3211553) (lf 972862187813339162) (lf 3211553) (lf 3211553))) (node (node (lf 10256632915856606773254) (lf 128655075131446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197744801) (lf 136354072608888) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175128805) (lf 936830091722391560) (lf 16175128805) (lf 16175128805)) (node (lf 3342673) (lf 7305793463174249873470) (lf 3342673) (lf 3342673))) (node (node (lf 864779649745617040) (lf 136355548954736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 119310502125765) (lf 1103490769752735756) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090799) (lf 909834881834975240) (lf 132507192090799) (lf 132507192090799)) (lf 105563317919808))) (node (node (node (lf 1597603) (lf 1117024658043895920) (lf 1597603) (lf 1597603)) (node (lf 62126769446929) (lf 8633941017687197483062) (lf 62126769446929) (lf 62126769446929)) (node (lf 680005) (lf 138001863180324) (lf 680005) (lf 680005)) (node (lf 17249018049) (lf 7969759133148945661972) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433759) (lf 1035953268822163556) (lf 1433759) (lf 1433759)) (node (lf 103916399648939) (lf 9150611986836148224064) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622460577) (lf 1103496271069052996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244331) (lf 972865486348222496) (lf 3244331) (lf 3244331))) (node (node (lf 119307280507029) (lf 15033958464) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161600707) (lf 9150666053121420951658) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664420122824) (lf 909811792090447880) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359083) (lf 8781623067663315697738) (lf 3359083) (lf 3359083))) (node (node (lf 55528894275589) (lf 8633913990591875072044) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772246211) (lf 1103489670777962516) (lf 15772246211) (lf 15772246211)) (node (lf 16175177937) (lf 6272559594774731063308) (lf 16175177937) (lf 16175177937)) (lf 12886007872))) (node (node (node (lf 1105927) (lf 16644243576) (lf 1105927) (lf 1105927)) (node (lf 12550856883) (lf 9150611981338590085174) (lf 12550856883) (lf 12550856883)) (node (lf 16577667287) (lf 138001863180326) (lf 16577667287) (lf 16577667287)) (node (lf 3350935) (lf 8781559987581718446100) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 105564659515436) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 963880279876485192) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1103500669518282826) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 936853181466918948) (lf 3359031) (lf 3359031))) (node (node (lf 837756402512576650) (lf 14631485526) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56629748359235) (lf 16844636168) (lf 56629748359235) (lf 56629748359235)) (node (lf 9224444022773874507946) (lf 104457765683208) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3424627)) (node (node (lf 90068884478223274941366282) (lf 8634103141776224976940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756332327052) (lf 1130507970141470742) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056419) (lf 7305631306099873546252) (lf 2056419) (lf 2056419)) (lf 810742499986800684))) (node (node (node (lf 614411) (lf 123157517369398) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 864793391492759610) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1103496269324222506) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 936831191234248726) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 14631206964) (lf 12013723795) (lf 12013723795)) (node (lf 105015911309471) (lf 1080973870188331080) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808365607) (lf 882782497342062600) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 1071975465952673830) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 15705309290) (lf 10671579287) (lf 10671579287)) (node (lf 8486466157489772093574) (lf 138003205521416) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574823) (lf 891806189405683720) (lf 69826572574823) (lf 69826572574823)) (lf 3441023)) (node (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1130507970409906202) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 6272568606372032331796) (lf 8523800631) (lf 8523800631)) (lf 864793387331960843)))) (node (node (node (node (lf 1138821) (lf 125358956118027) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 7379535399074901999670) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 1103496268653133856) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105581) (lf 936830091722522644) (lf 2105581) (lf 2105581))) (node (node (lf 647215) (lf 963880281621315656) (lf 647215) (lf 647215)) (node (lf 1581209) (lf 1116994970625966138) (lf 1581209) (lf 1581209)) (node (lf 1008926177661403294) (lf 1130511271360757822) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3178789) (lf 882793492458536992) (lf 3178789) (lf 3178789))) (node (node (lf 84023517546408279781031942) (lf 105565599039546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 720658405899026440) (lf 16712081639) (lf 16712081639)) (node (lf 3490135) (lf 7969885257028256448574) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1130517865075179532) (lf 14564270277) (lf 14564270277)) (node (lf 8855513644349823500462) (lf 936857579513495560) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 15033630855))) (node (node (node (lf 1409359877) (lf 11543969836) (lf 1409359877) (lf 1409359877)) (node (lf 91882494649641645491191824) (lf 8486403093894271664182) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973254165) (lf 138002265882660) (lf 5973254165) (lf 5973254165)) (node (lf 1157561459784024256) (lf 972858889278455828) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1187857) (lf 1053968766843306086) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 9150620994035402981440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325))) (node (node (lf 10805780629) (lf 131954281152576) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 134699569741832) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 87963480621064) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539307)) (node (node (lf 10773348927598900822020) (lf 8486367059599694495788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027415749) (lf 1130517865612050452) (lf 14027415749) (lf 14027415749)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (lf 1785995))) (node (node (node (lf 581639) (lf 963864888458526764) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 9150639002936354357302) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 138002265882662) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 15033794604) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 1117015866312949832) (lf 69823350956091) (lf 69823350956091)) (node (lf 8634112179769926238370) (lf 1103500669920936016) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 936857579513495588) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539877081226) (lf 128657222615126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630687883331) (lf 16844718088) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906726061) (lf 118753161674760) (lf 15906726061) (lf 15906726061)) (lf 3408249)) (node (node (lf 102815948431523) (lf 8855473077860397006892) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 1130512368188047382) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 765688905285812236) (lf 1859763) (lf 1859763)) (lf 1053936879865249836))) (node (node (node (lf 1663115) (lf 1080963976328511542) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 9150485882748046737466) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622395033) (lf 1130534359763107882) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 7748434236364146507923) (lf 128654940913716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144299262110) (lf 1035945570495938646) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 972854491231649800) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 7969876238833885413418) (lf 3293511) (lf 3293511))) (node (node (lf 1302679) (lf 126459138850916) (lf 1302679) (lf 1302679)) (node (lf 48933166964805) (lf 1130484879725854732) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 107756703318024) (lf 61030076833871) (lf 61030076833871)) (lf 94567060045835)) (node (node (lf 1351106279510458380) (lf 8855274923874838855732) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843385361) (lf 1130514567479771162) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130775) (lf 8781325800401094754324) (lf 16712130775) (lf 16712130775)) (lf 1053944576446644282))))) (node (node (node (node (node (lf 155653) (lf 1053947873035026443) (lf 155653) (lf 155653)) (node (lf 129754989961386) (lf 8633941016587685855284) (lf 129754989961386) (lf 129754989961386)) (node (lf 1513271052884049936) (lf 137999446999072) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 25233924214) (lf 7969687075554907602964) (lf 25233924214) (lf 25233924214))) (node (node (lf 1206988890263601156) (lf 1053944577587494970) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1107989974220161174) (lf 119859250708538) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698569931) (lf 134703462531120) (lf 14698569931) (lf 14698569931)) (node (lf 3227927) (lf 7674755344256643710998) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 105565330604086) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 1080990369036763238) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007367) (lf 81366276538376) (lf 15504007367) (lf 15504007367)) (node (lf 3195211) (lf 891820483057057840) (lf 3195211) (lf 3195211))) (node (node (lf 1297071879269629968) (lf 128658296356966) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 48933703852101) (lf 134699569954828) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 882809985133166600) (lf 69826438291503) (lf 69826438291503)) (lf 15033491467))) (node (node (node (lf 1335431) (lf 1080989262411497483) (lf 1335431) (lf 1335431)) (node (lf 12819226795) (lf 8855274924974350483510) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 16844636196) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936815292) (lf 891794094777745428) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1695889) (lf 1053959970750283862) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 8486466149786613104704) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272273) (lf 1103496270666399806) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 882793492458553376) (lf 3211559) (lf 3211559))) (node (node (lf 118209782145171) (lf 128655343566906) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644359235) (lf 1080989263351119972) (lf 6644359235) (lf 6644359235)) (node (lf 16712081637) (lf 891795194289242120) (lf 16712081637) (lf 16712081637)) (node (lf 3424613) (lf 7969885260326791331908) (lf 3424613) (lf 3424613))) (node (node (lf 6644097059) (lf 7896026213243641315372) (lf 6644097059) (lf 6644097059)) (node (lf 12175328513094792527882) (lf 1103469879568367636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856716849) (lf 972891874627551240) (lf 62129856716849) (lf 62129856716849)) (lf 12080021511))) (node (node (node (lf 4630618117) (lf 14362542166) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 8486466144289054965814) (lf 3557187603) (lf 3557187603)) (node (lf 47834326425623) (lf 138004682096676) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 128653062029418) (lf 2214731785) (lf 2214731785)) (node (lf 12953559227) (lf 9150666030031676768320) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 1130517868967493702) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 7453376406470775062560) (lf 3260721) (lf 3260721))) (node (node (lf 10404224882845061103626) (lf 15034024008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15369543875) (lf 137998775795720) (lf 15369543875) (lf 15369543875)) (node (lf 131407411962059) (lf 891800691847462920) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 10847144907794593103878) (lf 900814491930394668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027366541) (lf 134700241027094) (lf 14027366541) (lf 14027366541)) (node (lf 2007267) (lf 7305586270103599759372) (lf 2007267) (lf 2007267)) (lf 16107044875))) (node (node (node (lf 9740205138888510980100) (lf 1116987275789402156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347856916) (lf 7379562422871689527354) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076770979996205891734) (lf 134706147213350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 936831191234150422) (lf 3260681) (lf 3260681))) (node (node (lf 3422773267) (lf 136350985551916) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705567) (lf 8855473093253559795784) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603336999258325028) (lf 675616911396012040) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 972881979022753830) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 15302606948) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 134703462531080) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 108856349081608) (lf 15906676909) (lf 15906676909)) (lf 3539321)) (node (node (lf 8633859947400709554314) (lf 1080958477025542188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 1103500666028621846) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 7305766414088694906892) (lf 2007221) (lf 2007221)) (lf 963869285364187188)))) (node (node (node (node (lf 286731) (lf 105562176995392) (lf 286731) (lf 286731)) (node (lf 129754989961356) (lf 8412679166894570913844) (lf 129754989961356) (lf 129754989961356)) (node (lf 123709085573321) (lf 137999447097376) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056427) (lf 7305631310497920057364) (lf 2056427) (lf 2056427))) (node (node (lf 774698310208405636) (lf 119859653574720) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499289) (lf 8855473085556978401338) (lf 1499289) (lf 1499289)) (node (lf 15101288663) (lf 134704133701680) (lf 15101288663) (lf 15101288663)) (node (lf 3244315) (lf 7231844337501482516506) (lf 3244315) (lf 3244315))) (node (node (lf 98966046916740) (lf 15033876534) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115691421857) (lf 128657491214442) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 882786895388639240) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 972888576092618800) (lf 3178833) (lf 3178833))) (node (node (lf 106113677861009) (lf 131957099724906) (lf 106113677861009) (lf 106113677861009)) (node (lf 12101460473106039095364) (lf 137998104920076) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110621361574202983892762670) (lf 972881979022753800) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060728843))) (node (node (node (lf 1597579) (lf 128651921178730) (lf 1597579) (lf 1597579)) (node (lf 35737416605713) (lf 981890284097372214) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 134702925594660) (lf 14430134419) (lf 14430134419)) (node (lf 210015244632126) (lf 765693303735009300) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1302663) (lf 14630977662) (lf 1302663) (lf 1302663)) (node (lf 1414162721943142426) (lf 123158188245056) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101206689) (lf 1103490773510832196) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 882793492458635296) (lf 3326247) (lf 3326247))) (node (node (lf 7896026205551422750854) (lf 109964048269376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161584323) (lf 9150666050922397696102) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 84665616777224) (lf 2040049) (lf 2040049)) (node (lf 3408231) (lf 8781623064364780814404) (lf 3408231) (lf 3408231))) (node (node (lf 124256760709283) (lf 819749698637578284) (lf 124256760709283) (lf 124256760709283)) (node (lf 14698537163) (lf 137998641790996) (lf 14698537163) (lf 14698537163)) (node (lf 16175194349) (lf 5903624713299868942348) (lf 16175194349) (lf 16175194349)) (lf 12214919222))) (node (node (node (lf 10000375941) (lf 15436284006) (lf 10000375941) (lf 10000375941)) (node (lf 12550840499) (lf 119858982273078) (lf 12550840499) (lf 12550840499)) (node (lf 14564384979) (lf 134702925594662) (lf 14564384979) (lf 14564384979)) (node (lf 3293443) (lf 7674737328758622568468) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 98967589650476) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 8634040106774604464200) (lf 12953559213) (lf 12953559213)) (node (lf 15772459235) (lf 1130534361642156102) (lf 15772459235) (lf 15772459235)) (node (lf 3424565) (lf 7969930276531855818784) (lf 3424565) (lf 3424565))) (node (node (lf 120407194820755) (lf 131954818023496) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026930679425286276) (lf 16441966600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498218) (lf 1071944679626637320) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3482023)) (node (node (lf 32438747504683) (lf 119858311184428) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362766885004) (lf 1130496975025029142) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023651) (lf 720652908743622668) (lf 2023651) (lf 2023651)) (lf 16644137080))) (node (node (node (lf 106507) (lf 837769596450062390) (lf 106507) (lf 106507)) (node (lf 12685058197) (lf 8633941019886220738618) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882121) (lf 1130511270018580522) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 972859988790001686) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 105565196386356) (lf 12013707411) (lf 12013707411)) (node (lf 106115691405487) (lf 9150639012831959007304) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099008066820260036) (lf 76968364179464) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473729) (lf 936857579513495590) (lf 3473729) (lf 3473729))) (node (node (lf 10805829783) (lf 1785982) (lf 10805829783) (lf 10805829783)) (node (lf 7896134315035445444742) (lf 134704133701640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574827) (lf 130849265991688) (lf 69826572574827) (lf 69826572574827)) (lf 3359103)) (node (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 137999044362266) (lf 1695947) (lf 1695947)) (node (lf 8121147447) (lf 7674737324360576057356) (lf 8121147447) (lf 8121147447)) (lf 837769590141796363)))) (node (node (node (node (lf 548899) (lf 1035945571099918422) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 1035926878798266420) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 1130512368859136032) (lf 16175079633) (lf 16175079633)) (node (lf 2056429) (lf 8781370836397368541204) (lf 2056429) (lf 2056429))) (node (node (lf 253959) (lf 1080969473886650432) (lf 253959) (lf 253959)) (node (lf 12953493657) (lf 9150639005135377612858) (lf 12953493657) (lf 12953493657)) (node (lf 15101255839) (lf 134706147213360) (lf 15101255839) (lf 15101255839)) (node (lf 3244321) (lf 7969849208440028119066) (lf 3244321) (lf 3244321))) (node (node (lf 10256777031044682629126) (lf 131953610063926) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559201) (lf 1117021365481701482) (lf 12953559201) (lf 12953559201)) (node (lf 16711999717) (lf 972858889278226440) (lf 16711999717) (lf 16711999717)) (node (lf 3490133) (lf 7674728344649111994430) (lf 3490133) (lf 3490133))) (node (node (lf 1008894837821472912) (lf 16107159664) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 1130512367516958732) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994831) (lf 936856480001851400) (lf 131407411994831) (lf 131407411994831)) (lf 109961364430920))) (node (node (node (lf 7158066364012550996100) (lf 131950456062064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215908654132681342992) (lf 8855301946572114755638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 679957) (lf 134703462531108) (lf 679957) (lf 679957)) (node (lf 17248952545) (lf 882786895388868628) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695903) (lf 1080989265095950436) (lf 1695903) (lf 1695903)) (node (lf 103916399583387) (lf 1026926276613275712) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441441) (lf 1130517868833275972) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260715) (lf 7305766425083811184672) (lf 3260715) (lf 3260715))) (node (node (lf 10805780631) (lf 125357211287616) (lf 10805780631) (lf 10805780631)) (node (lf 15235342531) (lf 1080992561886003306) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 936833390257324040) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 8781623070961850581072) (lf 3391851) (lf 3391851))) (node (node (lf 10773132750418740527108) (lf 9150422824656682041388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772377291) (lf 1103490770289606676) (lf 15772377291) (lf 15772377291)) (node (lf 17248952529) (lf 666609713886167052) (lf 17248952529) (lf 17248952529)) (lf 12885426187))) (node (node (node (lf 73735) (lf 1245310) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 14564384919) (lf 134703462531110) (lf 14564384919) (lf 14564384919)) (node (lf 3449251) (lf 7969930269934786052116) (lf 3449251) (lf 3449251))) (node (node (lf 14027071633) (lf 109962706092076) (lf 14027071633) (lf 14027071633)) (node (lf 35738356244535) (lf 1117012567778066504) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1130522267282505802) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 972881979022753828) (lf 3424567) (lf 3424567))) (node (node (lf 981871590588432522) (lf 15034138710) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47834058006599) (lf 134701583253512) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 107756703219720) (lf 16175177963) (lf 16175177963)) (lf 3473779)) (node (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1103489670912180246) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 7453205258689818394636) (lf 2056403) (lf 2056403)) (lf 819749699241558060))) (node (node (node (lf 1155211) (lf 1026920780799967286) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 7896107285733515526202) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 1130517867088445482) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211535) (lf 972859988790083606) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 15033860148) (lf 14161207443) (lf 14161207443)) (node (lf 7084410014100092207262) (lf 1117002667207360584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 56631493189671) (lf 891789696731021320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 972870983906361386) (lf 3211591) (lf 3211591))) (node (node (lf 12819095707) (lf 16107962480) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 134706147213320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574799) (lf 936842186350477320) (lf 69826572574799) (lf 69826572574799)) (lf 3473791)) (node (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 1130511268944838682) (lf 1958095) (lf 1958095)) (node (lf 7986798679) (lf 7305586274501646270484) (lf 7986798679) (lf 7986798679)) (lf 119859250151435)))) (node (node (node (node (lf 1204357) (lf 125359359058020) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 981886985562439734) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 1103500666699710496) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105533) (lf 972858889278357524) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 123158725328968) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2040001) (lf 7896107289032050409536) (lf 2040001) (lf 2040001)) (node (lf 123159933796510) (lf 1103490773108179006) (lf 123159933796510) (lf 123159933796510)) (node (lf 3195173) (lf 891800691847495712) (lf 3195173) (lf 3195173))) (node (node (lf 100615582834835) (lf 109963645616186) (lf 100615582834835) (lf 100615582834835)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 16175128777) (lf 82465788182536) (lf 16175128777) (lf 16175128777)) (node (lf 3318163) (lf 7969903271426765963326) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 7379508371979579588652) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1103500665357533196) (lf 14564335817) (lf 14564335817)) (node (lf 1080995317913600174) (lf 972886377069330440) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 126454038847590))) (node (node (node (lf 2483101701) (lf 12080840756) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333678096) (lf 8855337975369133785142) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 565269) (lf 134704133701668) (lf 565269) (lf 565269)) (node (lf 3162371) (lf 1071938082557001748) (lf 3162371) (lf 3162371))) (node (node (lf 1140957193) (lf 1080990364607578214) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029082) (lf 1035933475868033088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 1130534361507938372) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 7453367399271520305184) (lf 3522861) (lf 3522861))) (node (node (lf 14563877013) (lf 136352327729216) (lf 14563877013) (lf 14563877013)) (node (lf 4899512387) (lf 137998104625160) (lf 4899512387) (lf 4899512387)) (node (lf 1630363545429098538) (lf 765699900402040840) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3162479)) (node (node (lf 10773348927599370608644) (lf 8855301941074556616748) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15906513099) (lf 1103512760522489876) (lf 15906513099) (lf 15906513099)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091)) (lf 1835143))) (node (node (node (lf 1237127) (lf 123156846280748) (lf 1237127) (lf 1237127)) (node (lf 6863008549520194945170) (lf 1053942376819408950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134423) (lf 134704133701670) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 7969687076654419230742) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211743) (lf 123158725115976) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 972886377069330468) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 134702925594632) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 93461307244552) (lf 16175177957) (lf 16175177957)) (lf 3424633)) (node (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1103492969447112726) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 891789696731234316) (lf 1728691) (lf 1728691)) (lf 1053936880133685292))) (node (node (node (lf 1155085) (lf 1116992773347541046) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 900822188511789114) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930329) (lf 134702925594672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (node (lf 864796144030826654) (lf 9150639020528540401750) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 13208400242012121219142) (lf 1071933684510195720) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 7969903260431649685546) (lf 3342663) (lf 3342663))) (node (node (lf 1564831) (lf 128658162139236) (lf 1564831) (lf 1564831)) (node (lf 40136939708425) (lf 1130488178260787212) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 108856349163528) (lf 61030076833839) (lf 61030076833839)) (lf 100064618266635)) (node (node (lf 1351104630041640972) (lf 837768495193604148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252492816) (lf 1130517866014703642) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781975) (lf 693635709025861652) (lf 16577781975) (lf 16577781975)) (lf 1053944576715079738))))) (node (node (node (node (node (lf 286725) (lf 1053947875249963072) (lf 286725) (lf 286725)) (node (lf 129753983303820) (lf 864790092957876276) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027448521) (lf 134700912132128) (lf 14027448521) (lf 14027448521)) (node (lf 206716307161176) (lf 720657306790133780) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940485) (lf 102264782962746) (lf 9731940485) (lf 9731940485)) (node (lf 1499317) (lf 8634103149472806371386) (lf 1499317) (lf 1499317)) (node (lf 14698569883) (lf 138001997414448) (lf 14698569883) (lf 14698569883)) (node (lf 3277079) (lf 7969930271034297679894) (lf 3277079) (lf 3277079))) (node (node (lf 83572884127876) (lf 109963377180726) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028256) (lf 126458467958886) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 81366410756104) (lf 16577847527) (lf 16577847527)) (node (lf 3244363) (lf 972885277557686320) (lf 3244363) (lf 3244363))) (node (node (lf 1297071879269629968) (lf 131956831289446) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 44535120437257) (lf 137998104838156) (lf 44535120437257) (lf 44535120437257)) (node (lf 110620845065368920025317422) (lf 891817184522125320) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 126452897726475))) (node (node (node (lf 1597575) (lf 125352782102539) (lf 1597575) (lf 1597575)) (node (lf 16040452267) (lf 9150422830154240180278) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 138000118136868) (lf 5839151123) (lf 5839151123)) (node (lf 210015244697710) (lf 909808493555662868) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1302667) (lf 1080981568514555990) (lf 1302667) (lf 1302667)) (node (lf 1414164371814629418) (lf 8855401031261475225664) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821465) (lf 1130517868430622782) (lf 17248821465) (lf 17248821465)) (node (lf 3227943) (lf 891800691847512096) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5570650179) (lf 1117018060370149476) (lf 5570650179) (lf 5570650179)) (node (lf 1974501) (lf 936831191234035720) (lf 1974501) (lf 1974501)) (node (lf 3457381) (lf 8781541999571487998020) (lf 3457381) (lf 3457381))) (node (node (lf 3422904355) (lf 8412535047308448284716) (lf 3422904355) (lf 3422904355)) (node (lf 1486246156383641610) (lf 134700106809364) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 202317723713616) (lf 1071975465952673800) (lf 202317723713616) (lf 202317723713616)) (lf 12080021515))) (node (node (node (lf 2483200005) (lf 1786008) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 8855401025763917086774) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 138000118136870) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619))) (node (node (lf 3288473609) (lf 1117024659184746608) (lf 3288473609) (lf 3288473609)) (node (lf 12685107381) (lf 1080969472141819968) (lf 12685107381) (lf 12685107381)) (node (lf 6913024067) (lf 1103500669249847366) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7674737335355692335136) (lf 3309873) (lf 3309873))) (node (node (lf 1270031589404983306) (lf 125357748158536) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369576645) (lf 137999044263944) (lf 15369576645) (lf 15369576645)) (node (lf 131407411962027) (lf 909815090625380360) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 10847144912193109417990) (lf 963864886713696300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906513037) (lf 137998775910422) (lf 15906513037) (lf 15906513037)) (node (lf 2007251) (lf 7674521151578461880332) (lf 2007251) (lf 2007251)) (lf 16643981319))) (node (node (node (lf 1188989884648439812) (lf 94568201568300) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 169328347742228) (lf 981890284365807674) (lf 169328347742228) (lf 169328347742228)) (node (lf 1777753) (lf 138004682096678) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 972859988789985302) (lf 3293449) (lf 3293449))) (node (node (lf 5570256915) (lf 11543756844) (lf 5570256915) (lf 5570256915)) (node (lf 96111964126363120197550110) (lf 9150620998433449492552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 693631310173929480) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375425) (lf 1071961172301299750) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 15436824678) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 138001997414408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941677) (lf 111055640772616) (lf 1941677) (lf 1941677)) (lf 3187075)) (node (node (lf 8633913991695816810634) (lf 1116987274044571692) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712335) (lf 1130534358420930582) (lf 1712335) (lf 1712335)) (node (lf 8523817079) (lf 7969849200743446724620) (lf 8523817079) (lf 8523817079)) (lf 119858847449099)))) (node (node (node (node (lf 548875) (lf 109959619084295) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 963869284760207412) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1130507970812559392) (lf 15101206729) (lf 15101206729)) (node (lf 2056411) (lf 7453205263087864905748) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 123158188458048) (lf 253969) (lf 253969)) (node (lf 2039991) (lf 9150620990736868098106) (lf 2039991) (lf 2039991)) (node (lf 15101288655) (lf 138002668585008) (lf 15101288655) (lf 15101288655)) (node (lf 3277083) (lf 7305631313796454940698) (lf 3277083) (lf 3277083))) (node (node (lf 98966248267908) (lf 125356540198966) (lf 98966248267908) (lf 98966248267908)) (node (lf 12953575585) (lf 1117024663613931632) (lf 12953575585) (lf 12953575585)) (node (lf 135805726941383) (lf 891794094777597960) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 972891874627551280) (lf 3211601) (lf 3211601))) (node (node (lf 123705863905425) (lf 136355146301546) (lf 123705863905425) (lf 123705863905425)) (node (lf 12101460469257547055112) (lf 1130507969470382092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507192090855) (lf 1071961172301299720) (lf 132507192090855) (lf 132507192090855)) (lf 1245319))) (node (node (node (lf 1335443) (lf 128651317035019) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 8412580088802280210486) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 138001460477988) (lf 14698569923) (lf 14698569923)) (node (lf 17249018097) (lf 7231889370199221420052) (lf 17249018097) (lf 17249018097))) (node (node (lf 1433735) (lf 136354475475064) (lf 1433735) (lf 1433735)) (node (lf 105016045559979) (lf 8634103152771341254720) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821409) (lf 1130512371275055172) (lf 17248821409) (lf 17248821409)) (node (lf 3162411) (lf 891800691847594016) (lf 3162411) (lf 3162411))) (node (node (lf 88520954929301) (lf 117660629778496) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235326147) (lf 1080990362862747750) (lf 15235326147) (lf 15235326147)) (node (lf 1974473) (lf 882790193923571720) (lf 1974473) (lf 1974473)) (node (lf 3424615) (lf 7969930297422576746566) (lf 3424615) (lf 3424615))) (node (node (lf 55528894275619) (lf 7084387488397454164012) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772278987) (lf 1103486372243030036) (lf 15772278987) (lf 15772278987)) (node (lf 17248952559) (lf 666609713080860684) (lf 17248952559) (lf 17248952559)) (lf 12214255627))) (node (node (node (lf 13221601413) (lf 15704719466) (lf 13221601413) (lf 13221601413)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 138001460477990) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 7969885233938512265236) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (node (lf 12685058221) (lf 8855401035659521736776) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1103496271471706186) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 108856349081636) (lf 3473717) (lf 3473717))) (node (node (lf 120409073901723) (lf 136352864600136) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 16844619784) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 93461307228168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359091)) (node (node (lf 58827831877675) (lf 1026943871886327852) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756332376204) (lf 134700241125398) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023635) (lf 720652909414711308) (lf 2023635) (lf 2023635)) (lf 1106046))) (node (node (node (lf 221195) (lf 864791194214334518) (lf 221195) (lf 221195)) (node (lf 1098981675319574676) (lf 8855301948771138011194) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901705) (lf 1130512369530224682) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 7674611229068567592982) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405471) (lf 1053952272424058952) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 765688905285599240) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 972886377069330470) (lf 3522881) (lf 3522881))) (node (node (lf 12819112095) (lf 15302656100) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 138002668584968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 93461709930504) (lf 62129856929871) (lf 62129856929871)) (lf 3383707)) (node (node (lf 26941055131685) (lf 7896026217641687826484) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1130496975293464602) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7969885229540465754124) (lf 8523800679) (lf 8523800679)) (lf 123157517230134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010364392734806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 1053941277307781172) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 1103492970118201376) (lf 15101206673) (lf 15101206673)) (node (lf 2056381) (lf 882786895388770324) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 1116998270905679936) (lf 385055) (lf 385055)) (node (lf 1482905) (lf 1053944575842664506) (lf 1482905) (lf 1482905)) (node (lf 14698602703) (lf 138004682096688) (lf 14698602703) (lf 14698602703)) (node (lf 3277089) (lf 87963480653856) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044238822162438) (lf 136351656640566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17248559265) (lf 1117024664016584816) (lf 17248559265) (lf 17248559265)) (node (lf 15504023753) (lf 1071938082556772360) (lf 15504023753) (lf 15504023753)) (node (lf 3359063) (lf 7969876249829001691198) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079184) (lf 16644030584) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027399367) (lf 1103492968776024076) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317913796814) (lf 972885277557686280) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 117657945825366))) (node (node (node (lf 1089541) (lf 136347898544135) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333678124) (lf 9150449851752004452406) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 729157) (lf 138001997414436) (lf 729157) (lf 729157)) (node (lf 17248952513) (lf 909808493555744788) (lf 17248952513) (lf 17248952513))) (node (node (lf 1695919) (lf 1117018062114979940) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 8634112159970596012096) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345375905) (lf 1103500669115629636) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309867) (lf 7674701306558673305632) (lf 3309867) (lf 3309867))) (node (node (lf 119307817394327) (lf 126456722931776) (lf 119307817394327) (lf 119307817394327)) (node (lf 14161633475) (lf 1117021358905032810) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 972862187813158920) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)) (node (node (lf 10773348927599370608674) (lf 837764097147093036) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129207314768067) (lf 1103492969312894996) (lf 129207314768067) (lf 129207314768067)) (node (lf 1153054011731837136) (lf 7010429357724455305228) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 13422878792))) (node (node (node (lf 188423) (lf 819749700382408748) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 9150620988537844842550) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 138001997414438) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 8781587009179482718228) (lf 3482023) (lf 3482023))) (node (node (lf 114359947894924) (lf 117659287601196) (lf 114359947894924) (lf 114359947894924)) (node (lf 35738356244527) (lf 119860190232648) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 1103512764146368586) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 1071961172301299748) (lf 3522871) (lf 3522871))) (node (node (lf 981886983952621706) (lf 125358687682646) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 56630151028807) (lf 138000118136840) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726117) (lf 108856349065224) (lf 15906726117) (lf 15906726117)) (lf 3252619)) (node (node (lf 102816082665643) (lf 1026915281496997932) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 1130511268676403222) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 7969714092754625363980) (lf 2056371) (lf 2056371)) (lf 864785695515344940))) (node (node (node (lf 1269899) (lf 1035927980054724662) (lf 1269899) (lf 1269899)) (node (lf 65424633159703) (lf 981894682412384314) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441666201) (lf 1103500667370799146) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244303) (lf 7305766419586253045782) (lf 3244303) (lf 3244303))) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299327662) (lf 1080987070233444438) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 65428391780391) (lf 909804095508938760) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 7969849217236121141290) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 16644833400) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 138004682096648) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 972870983906312200) (lf 69826572574767) (lf 69826572574767)) (lf 3539327)) (node (node (lf 11068262641749675245580) (lf 819754096684089396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1130512368456482842) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7453160227091591118868) (lf 7986798647) (lf 7986798647)) (lf 119859250815034)))) (node (node (node (node (lf 1335429) (lf 126458870685798) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 8412553067204515938358) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906933904) (lf 1103512761327796256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007277) (lf 765693303332323348) (lf 2007277) (lf 2007277))) (node (node (lf 1187975) (lf 1117002668952191048) (lf 1187975) (lf 1187975)) (node (lf 2039961) (lf 8486403099391829803072) (lf 2039961) (lf 2039961)) (node (lf 123159933730974) (lf 1130512370872401982) (lf 123159933730974) (lf 123159933730974)) (node (lf 3227941) (lf 936836688792289312) (lf 3227941) (lf 3227941))) (node (node (lf 100615985504407) (lf 14631256122) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033730115) (lf 9150639028225121796196) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 82465922400264) (lf 1974503) (lf 1974503)) (node (lf 3514795) (lf 7969930293024530235454) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 6863008545114027376684) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211819716) (lf 1103512759985618956) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1080995317645164718) (lf 1071965570347876360) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 136349643497592))) (node (node (node (lf 4630585349) (lf 12483493946) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9150485880549023481910) (lf 1466419) (lf 1466419)) (node (lf 1531272257321074708) (lf 138002668584996) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3187075) (lf 7305766418486741418004) (lf 3187075) (lf 3187075))) (node (node (lf 2214731789) (lf 1117019161626607718) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150619963546) (lf 8855491103254022799424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 1103492972668338246) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 7674728328156437577760) (lf 3178801) (lf 3178801))) (node (node (lf 14563942553) (lf 12885934144) (lf 14563942553) (lf 14563942553)) (node (lf 6778560579) (lf 134700106678280) (lf 6778560579) (lf 6778560579)) (node (lf 1630363545428901930) (lf 87964151709704) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244399)) (node (node (lf 30239724199971) (lf 9150449846254446313516) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027415693) (lf 1130534358286712852) (lf 14027415693) (lf 14027415693)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059)) (lf 15301640203))) (node (node (node (lf 1630343) (lf 1035922482496585772) (lf 1630343) (lf 1630343)) (node (lf 1482805) (lf 9150666024534118629430) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 138002668584998) (lf 16577650887) (lf 16577650887)) (node (lf 3178761) (lf 7305631311597431685142) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 9150611991234194735176) (lf 69823350956087) (lf 69823350956087)) (node (lf 55531981545509) (lf 1103512765085892696) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522875) (lf 1071965570347876388) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 136353804124246) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 138001460477960) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 3221536776) (lf 1974509) (lf 1974509)) (lf 3449251)) (node (node (lf 129205167038635) (lf 1035922480751755308) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 972854491231862796) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987274648551468))) (node (node (node (lf 9887652990688889487364) (lf 100065759707190) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819292311) (lf 1035947773545726010) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570696) (lf 138001460478000) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195157) (lf 7969876227838769135638) (lf 3195157) (lf 3195157))) (node (node (lf 3556941843) (lf 136351522422836) (lf 3556941843) (lf 3556941843)) (node (lf 860289795624386718) (lf 1117010363788755030) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219110) (lf 675621309442588680) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 891817184522125360) (lf 3408201) (lf 3408201))) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1130491476795719692) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 111055640854536) (lf 69826438324303) (lf 69826438324303)) (lf 105562176487435)) (node (node (lf 1351106279510409228) (lf 7379562419573154644020) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716465226540187664) (lf 1130522264061280282) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 693635709696950292) (lf 16577781943) (lf 16577781943)) (lf 1080966172666970123))))) (node (node (node (node (node (lf 548869) (lf 1080969472745799744) (lf 548869) (lf 548869)) (node (lf 1062952877763674252) (lf 7896107282434980642868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206735) (lf 137999447015456) (lf 15101206735) (lf 15101206735)) (node (lf 25233924184) (lf 6272613642368306118676) (lf 25233924184) (lf 25233924184))) (node (node (lf 11611021453) (lf 900825488791502912) (lf 11611021453) (lf 11611021453)) (node (lf 1581239) (lf 1026922978078392378) (lf 1581239) (lf 1581239)) (node (lf 14698504347) (lf 134703730999344) (lf 14698504347) (lf 14698504347)) (node (lf 3293463) (lf 8781623039076013375510) (lf 3293463) (lf 3293463))) (node (node (lf 98966248267922) (lf 117659958689846) (lf 98966248267922) (lf 98966248267922)) (node (lf 175926222913568) (lf 1080992568060018794) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911047) (lf 81367081844744) (lf 16040911047) (lf 16040911047)) (node (lf 3293515) (lf 936857579513495600) (lf 3293515) (lf 3293515))) (node (node (lf 158333969637392) (lf 136354877866086) (lf 158333969637392) (lf 158333969637392)) (node (lf 48933166948361) (lf 1130496974353940492) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332567638062) (lf 909831583300042760) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 131950455947275))) (node (node (node (lf 1204363) (lf 1053968763756265483) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 7379562420672666271798) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 16442064932) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 936830091722539028) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433739) (lf 1117010365533585494) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629402) (lf 963875881829974080) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272225) (lf 1130522266477199422) (lf 15101272225) (lf 15101272225)) (node (lf 3260711) (lf 936836688792305696) (lf 3260711) (lf 3260711))) (node (node (lf 7895918115861830975622) (lf 136351925076026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13356277955) (lf 8855491124144743727206) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 972859988789870600) (lf 2040037) (lf 2040037)) (node (lf 3539301) (lf 7969903274725300846660) (lf 3539301) (lf 3539301))) (node (node (lf 12013887651) (lf 8633895976193365557292) (lf 12013887651) (lf 12013887651)) (node (lf 1486246156182241290) (lf 134700106825748) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 202317723713584) (lf 5534689831825006821388) (lf 202317723713584) (lf 202317723713584)) (lf 12080734260))) (node (node (node (lf 4630683653) (lf 1835160) (lf 4630683653) (lf 4630683653)) (node (lf 3691405331) (lf 9150548930943806783542) (lf 3691405331) (lf 3691405331)) (node (lf 12618104419557713788998) (lf 16442064934) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675))) (node (node (lf 5435957257) (lf 131951596912752) (lf 5435957257) (lf 5435957257)) (node (lf 12685107373) (lf 1116998269160849472) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 1130522267014070342) (lf 7181459523) (lf 7181459523)) (node (lf 3375413) (lf 7969885240535582031904) (lf 3375413) (lf 3375413))) (node (node (lf 10404224882845061103626) (lf 126457259802696) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13490495621) (lf 134700912082952) (lf 13490495621) (lf 13490495621)) (node (lf 131407411765419) (lf 936836688792256520) (lf 131407411765419) (lf 131407411765419)) (lf 3441009)) (node (node (lf 88859811120685952352403462) (lf 1035947772606201900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906414733) (lf 134700241043478) (lf 15906414733) (lf 15906414733)) (node (lf 2007219) (lf 7969669056758351577100) (lf 2007219) (lf 2007219)) (lf 16644104312))) (node (node (node (lf 1188989885118226438) (lf 1035926880543096884) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12685058227) (lf 8412580091001303466042) (lf 12685058227) (lf 12685058227)) (node (lf 5973401673) (lf 138000118186026) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 891795194289373206) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 1035937873914544200) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789637) (lf 720652908340805640) (lf 15369789637) (lf 15369789637)) (node (lf 3408193) (lf 891820483057057830) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 16107913328) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 134703730999304) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 114354578309128) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 8633913990596238000266) (lf 6863008549512073887796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 1130491477735243802) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495)) (lf 1026919677798285323)))) (node (node (node (node (lf 286739) (lf 109959619084299) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 1117012566435889204) (lf 3288719403) (lf 3288719403)) (node (lf 16174948553) (lf 1103489671583268896) (lf 16174948553) (lf 16174948553)) (node (lf 2056379) (lf 7674566191972782178324) (lf 2056379) (lf 2056379))) (node (node (lf 647185) (lf 1026926278358106176) (lf 647185) (lf 647185)) (node (lf 16711606425) (lf 1035930177333149754) (lf 16711606425) (lf 16711606425)) (node (lf 15101288607) (lf 134704670638128) (lf 15101288607) (lf 15101288607)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785))) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559295) (lf 131956026097776) (lf 17248559295) (lf 17248559295)) (node (lf 1108016365720846534) (lf 909808493555515400) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 1071975465952673840) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454617) (lf 15704506474) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455614661) (lf 1103489670241091596) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192090831) (lf 891820483057057800) (lf 132507192090831) (lf 132507192090831)) (lf 94568201642028))) (node (node (node (lf 1597587) (lf 128652189614186) (lf 1597587) (lf 1597587)) (node (lf 62125695672337) (lf 8486367065097252634678) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 134703328296996) (lf 14698569875) (lf 14698569875)) (node (lf 17249018081) (lf 7305676346494193844244) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 15033630846) (lf 1695879) (lf 1695879)) (node (lf 105016045559963) (lf 8855464081656258527296) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441489) (lf 1103492972534120516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 936836688792387616) (lf 3195179) (lf 3195179))) (node (node (lf 10268893333) (lf 14631305280) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 1117019159881777254) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 891797393312530440) (lf 2040009) (lf 2040009)) (node (lf 3457383) (lf 8781623065464292442182) (lf 3457383) (lf 3457383))) (node (node (lf 55528894341157) (lf 7379535393577343860780) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 1130507970007253012) (lf 14698504387) (lf 14698504387)) (node (lf 16175194321) (lf 666609713215078412) (lf 16175194321) (lf 16175194321)) (lf 12482723851))) (node (node (node (lf 13221666949) (lf 16107372656) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 134703328296998) (lf 14564384967) (lf 14564384967)) (node (lf 3326211) (lf 7969903248337021779988) (lf 3326211) (lf 3326211))) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 864795044787683500) (lf 9150548940839411433544) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772475619) (lf 1130517869235929162) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 118753161773092) (lf 3522869) (lf 3522869))) (node (node (lf 120409073868947) (lf 13422805064) (lf 120409073868947) (lf 120409073868947)) (node (lf 47833655337027) (lf 16441982984) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224435015574619766954) (lf 3221520392) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3391859)) (node (node (lf 90067113590792198824411146) (lf 1117015864433901612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129755929673868) (lf 137998776008726) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 7231844329804901122060) (lf 2023603) (lf 2023603)) (lf 1032203))) (node (node (node (lf 352267) (lf 963870386016665654) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130514568553513002) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 891795194289455126) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309487) (lf 9150666034429723279432) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808365639) (lf 76969035268104) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 972891874627551270) (lf 3547567) (lf 3547567))) (node (node (lf 1319071) (lf 15436873830) (lf 1319071) (lf 1319071)) (node (lf 8486466154191170060422) (lf 134704670638088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929839) (lf 882798990016725000) (lf 62129856929839) (lf 62129856929839)) (lf 3408255)) (node (node (lf 26941055131661) (lf 981884786404933684) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 137999044444186) (lf 1695943) (lf 1695943)) (node (lf 8523800663) (lf 675621310516346900) (lf 8523800663) (lf 8523800663)) (lf 1053942375476805643)))) (node (node (node (node (lf 1106053) (lf 117656804900950) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 1080962875072053300) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 1130514567882424352) (lf 16174948497) (lf 16174948497)) (node (lf 2105589) (lf 891794094777729044) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 105563317846080) (lf 647199) (lf 647199)) (node (lf 2039989) (lf 9150666026733141884986) (lf 2039989) (lf 2039989)) (node (lf 123159933796558) (lf 1103489673596534846) (lf 123159933796558) (lf 123159933796558)) (node (lf 3326241) (lf 87964151742496) (lf 3326241) (lf 3326241))) (node (node (lf 10256777044239291965446) (lf 12214845494) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1153027620231151776) (lf 136354475262072) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892581) (lf 693636807732150280) (lf 1892581) (lf 1892581)) (node (lf 3408215) (lf 7674737351848366751806) (lf 3408215) (lf 3408215))) (node (node (lf 8265006124671624741008) (lf 6715425585324827770924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14564270279) (lf 1103496267310956556) (lf 14564270279) (lf 14564270279)) (node (lf 1080995317913796782) (lf 909835981346619400) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 14630977671))) (node (node (node (lf 872488965) (lf 136347898544139) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126800) (lf 864791192469504054) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 729109) (lf 134703730999332) (lf 729109) (lf 729109)) (node (lf 17248821441) (lf 936830091722620948) (lf 17248821441) (lf 17248821441))) (node (node (lf 7600842271574581133446) (lf 125354527146084) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 8855473088855513284672) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214162190496) (lf 1130522266879852612) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391789) (lf 7969849211738563002400) (lf 3391789) (lf 3391789))) (node (node (lf 14563877015) (lf 128655746220096) (lf 14563877015) (lf 14563877015)) (node (lf 15235375299) (lf 1117024657439916144) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 87963346403336) (lf 58830516477995) (lf 58830516477995)) (lf 3457387)) (node (node (lf 10773348923200854310916) (lf 7379562415175108132908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 1103496267847827476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947)) (lf 1785867))) (node (node (node (lf 319495) (lf 864785696656195628) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 1035927978309894198) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 134703730999334) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 8781623037976501747732) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 14631141420) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 1053965471529648200) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 1130534361910591562) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 972885277557686308) (lf 3359035) (lf 3359035))) (node (node (lf 981886983751221386) (lf 126458199326806) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687899719) (lf 16442064904) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941739) (lf 111055640756232) (lf 1941739) (lf 1941739)) (lf 3375481)) (node (node (lf 129204361732267) (lf 8634112148975479734316) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 1103490770423824406) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 972854491231846412) (lf 1859795) (lf 1859795)) (lf 1026915279751708683))) (node (node (node (lf 1400971) (lf 1053942378564239414) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 8855337977568157040698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043033) (lf 1130522265135022122) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 7969849206241004863510) (lf 3260687) (lf 3260687))) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (node (lf 864796144299327646) (lf 9150621006130030886998) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808136231) (lf 936825693675814920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7305793452179133595690) (lf 3260743) (lf 3260743))) (node (node (lf 12819095703) (lf 1835134) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 1103463281961631756) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 104457765781512) (lf 69826438324327) (lf 69826438324327)) (lf 10201653259)) (node (node (lf 1351106279510458404) (lf 7084387492795500675124) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843434569) (lf 1103492969715548186) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575)) (lf 1026922976333217803)))) (node (node (node (node (lf 1597573) (lf 131956428824688) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 8486340043499488362550) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1130534359092019232) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 81367081992212) (lf 2007229) (lf 2007229))) (node (node (lf 1302673) (lf 123159664853078) (lf 1302673) (lf 1302673)) (node (lf 1116998272919437464) (lf 8633977051981774651456) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123159665295518) (lf 1103492972131467326) (lf 123159665295518) (lf 123159665295518)) (node (lf 3309861) (lf 972865486348124192) (lf 3309861) (lf 3309861))) (node (node (lf 118209782161559) (lf 15033909306) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033746499) (lf 1053967665586847844) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 82466593488904) (lf 2040039) (lf 2040039)) (node (lf 3375461) (lf 7453376426261984362564) (lf 3375461) (lf 3375461))) (node (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 936859778536783880) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10201653374))) (node (node (node (lf 1409392645) (lf 12886147136) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 900819989488533558) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 134704670638116) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7674701299961603538964) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 126454038773862) (lf 3288473613) (lf 3288473613)) (node (lf 9224218816401005428890) (lf 9150639008433912496192) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778806339) (lf 1130514570432561222) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7969876233336327274528) (lf 3211569) (lf 3211569))) (node (node (lf 972865490711134356) (lf 117661166649416) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 6778593349) (lf 137998641561608) (lf 6778593349) (lf 6778593349)) (node (lf 1630361895557480490) (lf 855771894291628040) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391)) (node (node (lf 56628540203047) (lf 864785694911365164) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713357) (lf 1130488178931875862) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 7969660049559096819724) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15435874315))) (node (node (node (lf 1188959098322862084) (lf 1053936881006100524) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 29140480991253) (lf 1080963974583681078) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 134704670638118) (lf 14430036119) (lf 14430036119)) (node (lf 3211529) (lf 7674566193072293806102) (lf 3211529) (lf 3211529))) (node (node (lf 3422740499) (lf 128654404042796) (lf 3422740499) (lf 3422740499)) (node (lf 34638576148527) (lf 1026930674659786824) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848542276) (lf 1130534362850115672) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244351) (lf 972891874627551268) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 14362329174) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 134703328296968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 104457765699592) (lf 16175177901) (lf 16175177901)) (lf 3473785)) (node (node (lf 129205167022243) (lf 8855491092258906521644) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 1103496267982045206) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 891789696731316236) (lf 2040053) (lf 2040053)) (lf 94567060717612))) (node (node (node (lf 1206973497100812292) (lf 864793393237590074) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16577388695) (lf 1053962172055240762) (lf 16577388695) (lf 16577388695)) (node (lf 1117012018962432152) (lf 134703328297008) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391))) (node (node (lf 3556941829) (lf 12080627764) (lf 3556941829) (lf 3556941829)) (node (lf 1581121) (lf 1053967671760863332) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 693635708220506120) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 972881979022753840) (lf 3457353) (lf 3457353))) (node (node (lf 1297071879269629968) (lf 136354743648356) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 44535120453641) (lf 134699569938444) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 114354578391048) (lf 69826438324271) (lf 69826438324271)) (lf 109960223064075)) (node (node (lf 103915460059277) (lf 981890283963154484) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513271052884099088) (lf 1130534358689366042) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929)) (lf 102263037575175))))))
set_option maxRecDepth 524288 in
private def p29232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x566815821f00ae183435286a90c8a193433a86f9013605646058f4b20063232816c60f1f9d409630782231f9f3f3c17c50218c1e182c036806f17de319c36a8223005a07a25c5d02b043e015c04d86750c8a1a947e18b8b203d3f0e02b860f0c1607047dc819918ce088c0f44b8b8c1e09bc7e149e39e8640ac624821f00ae183c7f28b8b1f5a01ac63389e3205a40bc812809b05fa029c05a81591816277c0cf821f00ae18348198c8509ee070c7a59021191905660ae815f17de05645e750338c1a40c622f84a0a05f067c035821f00ae183430586730cea190432286af0d4a070c27b8c851ef2322429a81d103e230a2816c9e30c1e0bd45c580bd061a302a4f1cc491fca3eb4633819f17163d0c815821f00ae09bc0e086a50c8a19d44f1902580d6056c0b6809b017a302a4f1d025191a31247f28fad18ce067c10f805704de070435286450cea2e2c035902b13c6026c05e9027181540ae306860b07ba0f7c814cc891ef23212813c60d1e95278e30689e320462fbc0ae8f4b181540966248fe51f5a319c0cf821f00ae09bc0e086a50c8a19d45c5806b01820f6404d815b13c6408c5f7815d2042302a811c07502b1408602b806b07b2087c35286450cea030404d815b0d52193437c86a30c821c0c80183eb07de32246428535063e0e8a801c3d900ae183424e84a1094e10fc22f8c91190a0df427b836293c7056c4efcfbf2005276630589d913be15dc4f1501f981630a45ac8ffb179d407602f8003022108e606683d90471402e80583d916d9406e03e8233203319ac80bc7670d7d405603c83e1016d404e808809aa01b403404d4ac58eaa1a0a55bc60b158a2af42bb8ab6a0231a0c807c7550ce9403633b8f6d0221402e10a900516da08e604d85a30cf208e4362c64d0d894026003835ea00f01b40378beca00b03340628b6c9fff3ffc80081ed20072fbc0b18bcea0032fb40b18bca9fff2f140b18be89ffb1d9433f4ffb80aa00ec0618ff980be3ebe04d8faf0cb93f8e39f868c986330c45a6837b18693d0e6218c650336015c7a181eb0c2a184c3078fe3011a02540ad8c950406088c17e82f91fd309bc17f8fee9fc732546218c6503363fa40398f4303d61854309860f0c16080c11181e9005a3f5c5ff806d1fc63fdc0648fd9183d3f8e30782230c163fa403981e900463f8c1e9817b016d3fde10880570c1e026c7da867505fe191417a86a504de07027facfb905fe09bc17a4ff3887e12827e0cfc10d413fc60b181109fdf08cc7b981c09fdb1d943504feb8ece1a227f4cfe51e853f9e0bd82f89fcb1854309820a9fc73d0c30a86130416021c7a14fe18eca1bc27efc7670ce53f7634781809fb7026c7d7868e9fb3183c0b6830d05f13f5e0b986d49e873d0c7d68c79192a07b46214fd581ce04927e9c6850e7e1a9a7e8c11100be3f1633f8fc18eca197233ec7670cf93eee3b6874c9e873eb47a18c789f5b183c30580771f813d0e7e282ff1e8605ec7dd860d00de3f441068c65192a015c7d64fd18c1e3f3613e82fc9f8b3f147a1c17b1f76183c3068be51fa20be405a8223094231e421f8fcd01ae03747a14fd197ca01547dd860d05fe3f441068223192a31e40378fac9fa305ec3078fce9ec701e47b14fcf850e0bf27e6c0550c1e0bd417c826f041a04646328687033e07047e5c64d0d513f263b787338ed21cca7e3c6a90136193433c4fc58c1e09f417a41598c1e18340ac4fc1844607927ddcfbb183e3f045ff816317ca183c13e8fc3861a0bd27e0c15b1f7f183c3068fbd80ea05527ddc15b0c1e18340ae815f17fe2f9403a8158812702540498fb9833e07027dbc60f0c1a05520acc0ef02b13eb63248c1f1f5a3d2c66d4fb584663ece04d8fb18d7a3ebe3b286709f5b183430580cd04661af431e867101360f541eb87488c93032411986c30307192434a81829f57183c7d4c17b05f91d266658f7919ad195632a87489f4f179432d86269e872ffc36ac60f0c1a01d40ac42f78bca3d0a17ac2f701620bd232cc6590da93e367c686d68caf195c3b04fa59f26196e32d876a9f47179c3004fa18bca18a27c4cf890dad3e7e3028f9d84c63e6e3ac86c98ed21b22329c75b0ca61ba4181465b8cb61d5c3024f998be60d5c2234f978bca18127cac65b0dc93e4e2f886289f230c1413c86e50da31db43684f8f8ed63e363b686c69f1708fc13147518ea216fa7c4c76d0ead3e1e32986d304f11c563b687149f0b3e142ee46cb8eba1b2a7c2c02d005e13627c1c22303c13e062ab83b307913dfe3b5876d0e853df62f882dd04ed3dee6f481f31e0903e622f845901f13de603c83e9065e0eda7bbc0e702053dd611b8f738d421d9435e42bf8c1e0b1c15f4f718c1e0afa7b7c2cb0c453db639f86849ed70db47b4c5030a1217727b3c0a9015e00ca7b2c05d07d20daa7b1c3eb076d3d863048f5f827a12027aec3f3016d3d6e1ea83fe9eb3027405581949eaf12ac7aac3e508393d4e305860f15293d461fd8f4f8de21d9438544b5896a188a7a6c4a90c45126e1f1805d071e0c9c1b64497893602cc24b4f4b82de12ac7a4c3e509393d1e30184e11e8b1d64390c7690e41102e2058419016d3d0e30186271e831d5c79fc76d0ed53cf607b815295eb11a457a4f3b8bd6181279cc56d0ade026a79bc22d0b513cd612282d30549) (q (ReplayFast.packedGroup 6 0xf7c27b8fd7156a209c0e290010d4a191433a873d013608c42c24b938c1e3f9a55ec60f0c1a182c5ee8bcb00f2088c0f482f9006202cc1db48b9957a08ac7a1860f0c1a182c2e885c9172601e47bc850f1172311411181e900620edc14380b305f922e6305860d1ef23f941438fab044631b427b88b89727183c6378223050e3ea255ec30d09e1217e306860b1ef22e4a278c06f045608d47a18159042a183430584f118b22f246038f79170a0f7c62a44f182b2412c037822b046a3d0c10a860d0c163fd40f68bc51872300c7bc815f186a0f7c27a422b82b23f3406480c504560c345a4422b9f9a217c612819f1e8614d402b83dd00e2056410a860f0c160bd4137828d1f721a8c35286410c8a1abc39e81d103da08ac1178abf15822af42c285e50a4a13c47a38aac9f9b3d0c61285351f9a217c1ee807102b2085427a815b02c63fd40f68fbf17d12ade3058ab5156e15c45604ff5833e015c30781d10d5a1abc31e86410d7a1a8c7fa82329fcb183c14c8a1585160bd227ac19f00ae0854307860b1fee026c0f686710cea18f432286bd0d4a2e2c7dc84f504de09c417a82ff05360a4411d8571142a2cd41308f9b9f36180a612cfcd1e860f740388159042a3f947d6905718122d540af8ffb1849415e307816d1fb20c3405082f505160642820c1731f7d3f9630a861304063f9403981eb1f9a217c7a183dd00e20564307860b044607a47ec802d03323f5c8208ff7209703240628b48a083057c0b18be69f9b217c7a183dd00e208d40ac860f0c163f345e58077044607940f48fd903d600b40cc8bc11fae03245df815d1fed3f3603882150c2a184c30581c90a6a067c5a18bc5040603140f6903303a227842b886af202e08da4e3c03900bd217e7a18159046a271c62285350c2a184c307860b1f9a301c18682f50516080c61181ed10bd3e767ce86029f9b3d0c0ac823517920f740388c51842a2e160af8b511ff6308a4e3cbc907ba01c410a860f0c1601dc11181e9005a3f5c6118beb02c63f646038ffb16a108d630781771f9a08d2277cc5909ee32fa11ac9c702ee408c7a18159042a184c3089007208213bc11a8c5920aa403c2b48577209616d41de83b9170a31440f78043046e4064040466b8ece19aa825c60d161d3ece7d98236a01f056482a8f43201e412a82ac0cd017e31741de8b84a0973d0c0ac821520a608dc35e863d2095414e0f68c22a01f182c2d1857118ba0ef47f28b8503de278211ac1772046271c2779041200e403c11a505183da30e211acf4309ee067c02b8159042a183c65f90511396074435686af0c7a190435e86a31f7209bc17a82ff046a08cc2d180bf1727330c1de8b9293973d0c30685690aee414c1de8fe51395414e30986110c1a16d458750519e8613dc0ac81ed18692c261378fb895ff18343058beb17f213dc7bc8bf493932c9c5fa44ef9e8641040bb89c702b20b445848b2718aa13bc29a86150c2618343058aff03da080c4e4504b8d5a07440ce8c2296133d0c820853502ee408c80389c702b20b44278904b03da2bfe306860b161615c4583852b0a4a2c2457f84e11f42413e79f871ea09b2c9c661504b833e015c29a82150c2a184c307860b03a21ab4357863d0c821af43518fb904de0bd417f82350ae2080c4f04fbb8b7e3eec38f504182ee271c7a18c4509ee2c9c636503b8ae215a458549c782ee2c9c4e3503980260e82819c06f00ae067c5c5902783a21a8c810c7670d5d403e0bb8b269733403c3524b8780ae2e2a593c3ef2065277e03989d981a2022a4e3cf4302b2184c30885d10b92143c5c389d9138e07b459389df0b6a0ef45cc853518712e66306860b16012c9e306860b1512073458049df8c1e182c4ef8b26938f18543098b870392080c4e34b7d8ad62c124e3c5c90ba2143c30689c693b32e1c81085c90ba2143c0bb90231e86056410a860d1fca2e644ec8b7d03de271a5bec06f170a2dec5be8b8b019205747e349d98c1a0f4c1ec83df1726330c0f7849d082627625cccfe5170e17242e8850f02b23d0c3098611204e16d44ec81ef1732168c82049d98c16275c4ee856b13b12e1e810817720463d0c0ac8215207231146368b5507be031481d8b87006e40fc1bf838118e631dc82680d3209541365c38bed200e4124604504b82ee04d42588192a0930574823c09b00fe411633887650cd140ee81c8b5518da40ec1bf837b18e60f0c6355043817e07cc11b497991ba23dc0d789789513183c3058a8f0ad62a22820c60d160540fe01b864d00c6070c32e80130c7a1bc41af500987ba0f7c65f46518136194433d464d8d421aa431e864d0cba1be4804503ba07240842e485d10a1e3d0c0ac8215188a31b45aa83df018a40ec1de8c6f063e0d7c37886f90c7a193432e86a900c600140e1503d8cea026a81dc6130c2216d481b503982ee183c7e6c2231f9940de3068c730b462c0a804d00900c540d63aa86f4a05f1aa438d86f8a04b183c3058b271516073411b502180ae016462a501f8386400e0cc81e89717067c0e1415997160562605c4f7063e0d925c5c60d16b2030c06389e398163d2c64649df839a2a2a0accf432056312410f815902b605dc0b9816d17de01b480f415993c601cc6248f4320424094633902d016a05644ef8b8a82b3067c10f805702b2070c27b90331909) (ReplayFast.packedGroup 6 0x82c416c0cf032120165c28be714b62e4c599805b17d62fbc5f8815507460a2c40280b9032120161d1826f00ae084c305880505b20b5c4178baf0d521a8438d87650cf21af411b85a11eea20b404d4f758c160f4c05b859b01a62ffc1ec8bfa975f015c305860f175d201602b860b0c1e201411986c10eaa1a945d7cfb90382400c5f64b8597262fac02b8bef17e2084c0aa860b0c1e058418080c914d6200c56082331f6a0b8436083d30eaa1a940e28b850b022ffa52dcb931666296c0b58be696672fac5f885d50b92182c3078bbf050609cc1d18a2094b72fbc5c98bf10baa1724305860f060229ac1d1817905051fee0648f748daf278417089a68747182c1d182d305c22b021d1c60b14b60b64518424986063e5436b41cb85ba28820aac1cb1ea617542e4860b0c1e09241d18fa902aa31f43fd8baf14d51fee30a86111f550556305860f0ff618543068611166605545354b339f523d4c2ea85c90c16183c5998baf85ba0a0c5104b3383d62ccc6348b7b83da30b21d1cbef0396182c30787fb03d60e8c0508be903da07cc5f68b7b03ce00740454883882616d2434c23b0b4216521d1c60f0c16072c3fd81eb03ca2fb40f68be88493182c3078fe51105072e5c983a318fa21a41d18bf103d62ccc63481cb04921b5c3b686c703da2ebc7e6c24104c121a64348c5182ea3efa599c0750c16183c5994a0382e60bf2434c24504de0e8c12486d70eda1b1c0f5860b0c1e2fc47d682f517da3f941488bef03da098443443a383d6182c3078fcf074609bc17082d3105e20ac5608a0317da079c0f2802d01622fac1398299024a2efa501c60b105e07ac3078fa914062cce0f381e5005a02c436a4a03979609cc62243a384921b5c3b6875707460b6450143a39f9e0b440f5860b0c1e20bc7e68fa917da0e8c52cc19903cd280e3058a03050e0a3456089f1157d280e3058a5b14620a6c52c89f18bca180a124cc5105a23f3c1558249048a09041d18fa91f9a0b6430589f10c16280c1428a30874707ac30686110c26182c3078bed00ee079c0f28031016a083411283b717d22fac5f78bff17f207cc02b81c100e20f745bd86a90e3619e438383a3063a2fcc1e18bfb0b6a03342d1809b05c62cca7e7cfcf17d207b45f74fcf85a21854308860b1f9e0b841698fab15813f3e7d482d11f9a0b647e74155862e05a40aa4fcf9f521854308860b1f9e28c47d5cfab062d3f3e2ea85c905053f362ea85c90c160a0c52d4c51854e0aa4122824103962ebe5d78b5d20822d125d7cc5117e22ebc6068fab82d23efa5d7c0c3175d3ea60b89022975f2ebc029805f0cba1d943508fb918992ebe03a860d0c1e00e45d780e902ad31463078c511fce182c4f8c287052227c2628c227008530c612282e1054d3096305822707ce300e2d7859a8ed71db43b58fa097ab2fb429a8bf89727010c1138b92978b141c2cf4b9387e62e163058ab497030f9c05b4b61841e08446224b198c1e0bf414482f8957b02cc55ac59f0a3a166a4e5c1d101363f7c35746ad8eca1ab24e3c60d0c1631bc7bc8c6c90bf01dc111860f0c1607940f481eb03323fda413c03700fd191602b8fb9038a13dc636463d8eaa1a92278c693046b1d54330422b80ae271a0acc0550136404408c40439e86183c306860b02b2085411a822b008631645e4905500f23de402a8c5507be13c4622806f0c7a0bd41378827180e05b47ec80b5076e00bc7eb8beb02c6037404d86750c8a1a0c7f98118904f01bc1ef8c508c7b010c1158c591e86056411a84f1188a01bc305860d1ef231541ef8bc9042a0c345c28c0689eb1db436b44f180f2183c306860b044607a401883b701663f3a021c05709e208ac7a18159042a183430580431ef230e45b4819b018a00ec27a8827046e15a431e482780ae1b04322866100bd13d60f581ed1f5a31ba021c057045608d47a18159042a184c30885d10b92143c27a8043187230d45a6882707be13dc42f85b5187a168c1bf8ae30c9a14a429781c3038a2c6459581a304ea3d1a42fcb4d186a015c1de83b9170230c481f40439e8605641158057042a066c0218b6909de031401d863d83861a8431e865d00bd010e7a181591fca13c43098611008613dc2b48577118e16d41fa885f03e6272a021c159104e066c2e485d10a1e015c7a182150086070a4ebc0a1032122e619483d0904f031405f9005077a2cea021c6a10c7a1af43348159104e22e41de83b916762d8403581f30086020245ccf4302b2085430986110b6a2db42d18237204a07ac7d68b54904f1a8431e865d0e7b00ec02f464180d607cc04044f580ae08545ee8bc516862f640cd80c507be13dc0e1864d06fe0dec5f083b917a913c611582351e86056410a860d0c1622e439e84f117922f747bc8bd9178a13dc0f6903289e3056411a822b11721cf40e4806f0b92183c17a826f1e861854309860d0c16174402a88271ef2143c2788203184607b480789d689e3182c3068f4302b208ac30788b905ea09bc11a873d00aa209c7bc81c900de08540cf8fb90d46190435781d103da13c40b68c35169a3efc1ef80c51ffe13d2413c06f042a31640cf8fb90d461904357905103a11cf63078abd0e7a31bc1118fe68e7b015430782f504de3d0c10a860d0c1617442e480791ef2143c5c980b504460edc6228c6d005e))) (q (q (ReplayFast.packedGroup 6 0x407e029860b0c1e31546368077044a407a63bc60d02fe0fcc250843f093a014c3058c39063e0d941ae84ed07020dfc2cf822518e6128c63b4c3998de300c61c505581ba09cc0ac505189ee0b92654cf4319513ede0298ccb1f6e32ea822c5691311410611a86b0a07f08ec7b98fb8a04b0f54029831f2049409e029902586fe0d7a811c5a10475407630780770c1608940f480310c1a0fb41db500189da0b9261cc053199e031c61c4c0387ce182c1128c0298730dfc62c821d1872026c01d90008cf719ec04d47498c1a182c3a450098136400633887650cba018a7ffc05302252f560aa8bd517fd3f7e29a83a89f6f00f41bd80629f631d9438583fc9f570a8c00881469eeb402466583db19ad3ce6338809a956f3ec411d48058a0e321236fc6df043e088462646df98ca0874654467989ee2e2a172cfc7038505fe0bf817902f62f440b78bc105ca0c045e742e582fe05e45e4867902f62f4410e816f0baa1724141805305ca070c5e7867902ea2efc0368bc101862f440ad80530c2a184418b88051eea2f942bc8ab68cf302c4052860b0c1e06640cf81e917950b96029817f02f205ec5e88175177e2f240b78bc101860b94036821d0baa1724141815b016602c430a86110c161aa4350871b0eca19e435e8baf062e08ec40285a11e72166c5f242e5843a056c05880a50c16183c7db86a10d4a1d943aa86bd0dbe0b941518bcb03ca07ac1198bce9ea7183430583dd07be3d4a413c82703892ade10f8053018a026c33886750eca1d5435e86a50476070c2d0856909da2ada7bac211016602c4305859f0b3613b42d081c3104f3dcc11d417f82fe209c0b7817b1819301e2588f60971b1da43a7c74f0b7d209e413817f02ea301c5c6466f8cde1aa2603c273043a056c029816f105e1a1439f86a71f552e360b78be6904f05fc0b78c068fdf18343078f7505a60b74541473d8c1a183c5158aa905c229920bfc17b02fd08e6029873c82ff056c0bf82391fce31f40ad817f0472030c10e8f94847305fc0ba882717d603743f7417f847205fc62642df846a1b020bfc17517d6209c061815b01620294305860f02fe2e3434a82df05461cfc62286c303ca07ac1198c48985b00dc03e4b8d81ba01b48008142904f183c17f8fdf04de0bd47ff823984e6209c11c8b8d203a00ec6164faf9f5e019a80ec17517e20374036817d0186056c05980ab014a014c30686110c16018432e87650c7619fc00a8113063210fc1db8497194212dc18e831f193232741c8836a971b209c8118037007a40745c650238186056c02980610cc319843aa8ca78d26060211cc0b1014a182c3078199033e08e2413c60d06ea408c652882719320dec1c38c9d194e113c2518496a0470dfc1c49025193a113c653482782ea2fc406e806d0186056c0299023022619fc3b286690786209c5c65023816602ac306843f092e128c653844120463272812c375016602ac1bf8385193a3264811c32706d540761e18c98a01f030c801c05300cd400634487670d2206027ffc2ff0c1e3f7c13782f5189a3fde16982dd0c1e24a27efc0c302ea056c0298fdf17d620bc33f87650cba3fd639e8c229fcf030c1088f949fcb13b42cf4fdf80a6056c7ef882f0cfe1d9432e80c302b6014c7ca805f042200ec6144fdf818605d40ad8f951fb308445f74fd780a63fe27e8c219041e31f27e7c30104753ede05880a50c16183c7dc81c120062f2a7d5c0b1014a182c3078fb90382400c6044f9580a63e5438d86a90382003c0028fd09f2b014c332868720392e665cc81c49eeb18343078a4b05b2286a7a9cc171ef2304a5d7cc7d04e62f3a5c9cac50d152e1600a809b1fbe18fa35ac71b0d692a465488bfe9667016c0bc8453024d2a461518c788df71b8c37d4a5ba08a026a4e4c673013526c663382a318f9230e3ad830689e313c40bf482f81ba0442415c06f039d200e16c83028ff31dbc36cc7690db11fbe02980c302be05fc0888ac50d251ace39f86b28cdf1c6c33747db831e12da3adc6d70dd1194632887108e271c6c32546578cae1c4a36bc75d0eb50e8e33c809a83970904131415582aa072c0ba87db1f6d08e60f48c6883972e4c305860f17e2200c11c82ff0746072c7a9423982aa2e4c5f888030dae185430982030c2218545c98bf11006201418b82990ff22fbc0aa860b044a2fac5ff805714b6230c109860d0c160b8417187ef047220aa402c60b0c1e20ba401c7f901622fbc5c98bf1042605542ea85c90c1609bc5f5828300ae0a1c1458805044a2ffc4d88be702c20c0406488031f6a0f7c4e449b197fe2fbc109860d0c16296c4d88ac105c63d2c5fd88030471296e5ff8bef0c1a1844309860b0c1e3d2c5fd85b50b462a424d8c60b05b2230a402c05717da401c0cf90271f711fe65c986150c222fac40287f902de0c5a417c3a314d51b5e305860f0dae26c23fcc1550fb62e4c30a8611100a0bfc18b828705321fe23edc6150c26182c03b8073040e1f6a3fccbef17262fc410981550c1a1fe45d786a10eca1af411980cd10573d2c5fd47f98ff22e4c5f881550c2a184c305860f05c209cc4f0882b105d1fe65c98bf102aa1854309860b0c1e26c43fc8a2104e620be5df8125005a07a4101480597262fc40aa86150c26182c3078a5b170a2f9c4028f53136229ac16e8a210516) (ReplayFast.packedGroup 6 0x117c21f8bae81c713bc071851b07e620145b08211178a315228dcc8507e22f14402907518cd038e277817f0c1a0fcc071816502c63274072d03117a1038e277851b07e601b4029860b01c632746268bc5042231a40cf90010b2a16845bd8fb281c713bc28d856700da014c306860b0c1e084c04d86730ece1a243a782a314fe2a0c0a3800f01ca038c56a8a7d098617b427d8b8d0e552b56283900118a91d3e036805309de146c109809b0cea1d5435283f30a6e31b4545805d0a0e0dd41c2836d064e31aa29bc60b044a2f142cf84ed203d146e2b3806d00a61834305860f18fa32140b28f7907e22f146448c671362312482b819f14fe2a0c800809b0a6e29f433985ed0ece13ec344872b028e1da407280e30e9d13be1fa860d0ba2172430886130c160d3428d85b509de3d0c28789e314ee312427b8ad396fa2c02277c3f50c22184c28d85b509de0d3403680530ba2172436f850f15a6026c0b28ca913c631f2569c17f0c1a19d43aa86f51fe6417a4f1c5a314ed146e277837f0c1a182c2b389e305a2089c2cd859f0a36146456a82f715a5278e277817f0c1a278c0b284a1087e32ca4f1c37f00da014c4f18fd11f5d019e3b2865d00cd2a4603680531fa2026c33987670d1219c43b2865d039226c483749e393c62a4482b821118992a464f184ef06fe01b4029860b01362a2c80e82251fca41aa545c06d00a6026c33a87550d4a19cc3b386890ce21d9435e865d0c163114634906100c613b400180050b2a051c0e085a105a608ea4f1cc7d18ce407463b470b994214d458344ef86fe0d341fa85d10b92184430983f30b6a143c4f184ef02ca32a453b85a30e1631f253bc60d0c162c3c583857716051c2e0298c491f8613dc32644ef87e6010c1f989e30e160724036805301360d342e485d10a1e0fd430886130b6a0dfc53b8c4d18ca0fac1518a8b09de2a2253bc06d00a6026c33987670d1219c43b2865d0282418403184f7000632a4548814693c71b7c53b8f428e17184c30a860b016a02a430783f507e6278c0f2820b03d601b4029809b0ce21d9432e870b185231bc5dc8c4298df0dfc1a683bf07fa168c7db49e3869a17242e8850f0c22184c2da89e318f130a66248c29192a066c6374fef816a02a4305860f03d207940cc81eb1fdd41d610b8c489f8705fc05a860f05fa09bc0548fc3189141ce2968a7499870f9c1f88cc2a0e30c7c1d0506f828e000c031506d809e0412835c6750eaa1bd433987670d124094813905119412e665cc809aa0d3085c7dc4cc78c1a0f4c0bf849d1eea330c1dc84a3081a32b4663838712813eae7d583a0a0cf1bcc832c7670e05417e029837f20bd4186029809b0ce21d9432e8063000a0b9282fc34d06ba0d8c18c831f1e9e13bc66b505182ca01b4008831f028e0a8c61c502d99524046113817f2059209e04d9011022520160bf80530c16183c11382f905fa166c2cf82ff04de16842768507100a209c62a4c0d8c1a303281bc60b041a166c2d78c5d04223232669c09b0ce219d43b287550cba1bd482f835c981b32947a58c0c99670dfc1eb805319660834113822518d231340cf8cd306ba0c6418f8f4f1941334e30586f10df21d9438d870b0d5210040e185a109da1652659c3d70c16166c2cf85a109da32ca630c3df069a18340bf84a1087e12740298c6106320c7c7a784ef19a60d8a7a7c60d0c1632de03c83b698c30f7c306817f094210fc24e805306ba0d941c084f718c132ce1b18f4f08012a2e33a87550dea19c43b2870b06fe409427b906118912a263078a8915152ee653b806d00a6414464485a31f6529de10a821f1891278e6338c4509ee40da4d7c0c3018a031c30689e2843301e4306860b07d60edc1948319005e00940bf849d0546072416886150c22184c3078219077a3d2c2518413081a081c18b8bb917c229dc4d7822d14c52f861c0837b196d2ee63078c8106f6246a10cc21900da05fc0298c5d1966067c01e837b00c619743b2863b0d4200547dc80db01ba09bc5dc8be1025e0492535c30114d5305e306817f07a612740b2805307b60f5c6698ccf1e96305c644830109e2019a831d04d17c140060299000a0ab0594036905499a70e041bf8cd30946333a830c5a307f9417e0038062981301e4306860b07d60edc194817f093a0e7c16886150c22271c63583d706f631cc7a5840d18120c5c633830112552f260bf80530c1a315459383ef1792128406e843f02252ebe0298baf022e2f3a61ac6710eca197411c8c34a0a301b4029809b20a23fd2630cc61094631727fac6710eca19740298ff4a0a30c7c03b8053013619d43aa86f502fe1834305860f09ee0d9421f84a1016a07a40cc82e498df014c8284bcb844201b40b28053013619d43aa86f502fe18346378c4520c231b459383ef20be2f2a830c17f00a6183418f84f706ca409421f8c7307ca128282fc4a101ba09cc21f8158988705fc3068c4307020dfc66f8cdb07ca128c24e4c4380a6018c01d8c4298ef05fc1f9816520ae31dc82d8b27178a31145e5905d84e63e5282dd059197e31b41ea8c03198541661ed83d718de300c6675057842608746244c7782fe0fcc0b2806d00a6182c04d86750eaa1bd43528c7720ae31b480f82251fc9415e30683f3094210fc0b2806d164e2f14622905517952f1630582251789)) (q (ReplayFast.packedGroup 6 0xf6c10c8cce8d1331f40718c8d0d0605fc30a860d0baa17243088689190a3d2c593831705061c0e3f7873c8d1313bc07183db04323222341c4ef01c605fc30a860d0baa1724308860b0d061a24381874907be0f747a58cc7062e3d4c7bc8b2705063284180873c8e931854306861119523d2c18b8c1f06021cf4145888a8e0713bc071860d0c16336c1ef83dd198e3de46674689a0563252341c4ef0a6e31a434189c7073e31da341cc0920b114de1e9901d178a416a277c4ef0a6e010a322c0531fdd14de80884ef81c6201403680530c1a182c29b86df013619c433986750eca1d9c3aa865d0d121c0c352864509de1a0c6528c9d189a32a47bc8ca117163f7c276831d0e17126c64c468381c6201403682a3028e19e6001851b80a6017a277c64501c6201403680530a6e1b7c04d86730ece1c0c306860b09de329464e8c4d1ef2328428d849b19320c741d0451b813619cc3b3870309da40e417244ef8c8a038c402806d00a614dc36f809b0cea1d543418bc90c8a038c402806d00a614dc36f809b0ce21d9435e84ef0c1a182c307870b0fea01dc28d8679015a02d42768749186a21a45858569161e3ecc29681eb06da00c40f348698c1a182c30785770ae22ee453f474980da014c04d86710eca19743a48ccb16f6126c0318cbb06ea0e1c1b88b7d19bd1fd6322853718f2271c1cf8bca8e17183430886130c1631cc2da8cdb0cf213b481d8a768cf301dc04d86710eca1af4305860f17320b9413781990fde079c0f582328a3701dc277860b0c1e146a322c0e3100a01b402985370dbe026c33a87550d4a19cc3b386af0d1219c43b2865d09de0d3438586450fea0a8c626867919511fd62e485d10a1e01b4306860b0c1e29fc54187f5028e29f400780db0aee073c5de8fb703d607bc02789d9173d19162e485370ba20d3428786df01c62014277806d00a61834305860f0c8a31346348ca900ee13dc58082e5160a06642b5874f83ce07ac7d9464581c614dc402806d00a61b7c04d8ff501c614dc2e485d1069a143c402806d00a61b7c04d86750eaa1a9433887650d7a13bc305860f0c8a01dc3a785a11f6608ec0f587ef03ce09bc0cc81c08e9f17242e8834d0a1e1834305874f09ee2b4c53b474f81c61c2c1a6806d00a6026c33987670e0619c43b2865d1f6e0ee48388cd68c8b0d34306860f18f2191427b8a7d05c22c1228dc1e90a360792385c5c90ba20d34287860d0c22184c3058c5d0b6a336c27b8ad3160514de071880500da182c3a78cc30a6e3f443858869189a067c80089e290d301b4029809b0ce61d9c357868901c6330c277860d0c1e0a8c5418147001e073c0f68c2300a6026c33a87550d4a19c43b286bd0c163ee480082dd10d11c2e071880500da014c29b8fd1013619d43aa86a50ce21d9435e874f198613bc3058c5d194a067c7dc900104de16543f790228a6f038c402874f198614dc64e8bc518d114de38580e3100a1d3c66184ef00da014c109809b0cea1d543528537138e31142d7806d00a6026c33987670e06038c661860b0b2a40e4800480582ca0574606474f8e9e20147e884ef00da014c04d86730ece1a243578a59189a0a8c0a3800f20a6073a52cc6750eaa1a941f380530c162e2c27689e38b5e1652402cfd109de038c62e8ca5033e059458381ed18791d3e27780e300da014c38583e7180640dc634816501362a2c339837b0ece31ac3448703077241441d08c388e1713bc071860b0c1e31746398ca5043a01dc11281e903ca059428dc19903d62c1a277c4ef008613bc0718c25191913be0718c8d00da014c63e816509de3254110809b0cea1d54341870b190a0f8c63e81650a363122385cc7d02ca01b402984ef192a088404d86750eaa1bd40718c95191a0f9463044ef81c632341f38c7d02ca01b40299057013619cc3b386890e0613bc64280e5178a3eac63344ef98fa05940718c8d00da300c63389b11522051c1c0837b01ae036c06e8c9119022eac5e7813120d9038e0bf860d0baa1724305860f01c60f4c04c83d707b20f543a4880509de3de45938ca118b21c2c63b44ef89de0f641eb83d50e920f4c306860b0c1e327465f8079076e40746048329054632b41c2907289df0f641eb83d50e920f4c0bf860d0baa1724305860f0b3608944e384ef1ef22c9c6508c590e170a0c5ee82a304e6286a277c3d507ae0f643a4860b07a6166c11289c70b2a18343078c9d05462a041fb852114e90396306860b2051038e071804316c21d3c1fa86110c26038c2da84ef02fe183456a870b02ca058c072470b81c61b7c3a783f50c22184c2da84ef00da014c305860f175e32a4626870b0b46278c03b84ed1f660b940f58a58975f038c36f806d00a6026c33887650d7a1d3c1fa86110c2616d4306860f175e168c5878a8117730b6411d4baf81c61b7c0368053013619c43b2865d09de0fd430886130b6a1d3c56a805d16c21d246328b7b00c60dd41c4838519be32ec193836b16fb10fc22b905517c92dee0368053013619cc3b38703000e0e82385c60d0c1632a464e8c690b463de43854b618e9e0fd4308861301c616d427783ef15a92c1e0368053013619d43aa86a51f6a3fdc0e04ad58ba21724665850f13c51d3e07184ef00da014c63e8c85192a0594110809b189219d43aa868307de146e0bf860d0942) (ReplayFast.packedGroup 6 0x1834244436d80ba0db2092c05b024904a602d81288257016c095408b80e6022a093c05b024d13ae2f084ea8a9b182c2a645518c1615422a4c60b0a910b0630782c0857b183c15e42b98c1e0ae2434c0751e79054e03a815282a301d40a8415780ea055a1b7c05d06dd0dc602e837086d701741b5485f865e3d92417c06316e120160318b688feb018c5b247ef80c62d0a3a7c063167d1d260318b3a8e270f14311470b8ac2188a278c05b02d61c2a02fc4f100bd1c2e0998124825b05ac02d812d1fa9050e03680db02851c2626a80328de3016c378470383f61bd636686b98e961ae2378c179024908ae062822a8dc30b2c10146df859a1b562b282028d5f405c35746b38aca0f22354c16500ae09cc41746a589621072350c16f094e064a1b9c05d06e51a3624e849f084e1222342c6b30d1919fe38d86e08cef1b8c38446759f8e071a049cc51012519ce00a87130d5119c606c81108a6f05ac05b44ef864e0d2a049c09300c62d12049c0930135073e112859e8137018c5ae409380c62da40318b5100da059482b81cf09de18347a586110c2616d4339853707ba0edc338805707ba18347a580630baa1724307900516da026c2d186750eaa1bd404980cf0cee0a0c5a1827314460b6452f467780c618347a58b6d00ae0f740b78b2702662d940cb831f09ee0d7c253837d16e119ce3068f4b20ae059403682ff0a6e0f741db867180c62d448028b6d00ae191604d85a3156d13be27781790baa172414186110c2a0c5c38144ef80c62da40e784ef076e19140318b488c8b415c0318b510a6e059403680c900ae0f7404d86750eaa1bd418080630c1a1914250843f20aa2d0c5938c0b16c9191603b80630c16183c05a83e503ca07ac805453780c62dd20e1c057038513be3088615062e073c27780630c16183c5ba8b55169214d41518a6a89df1834305860f0e9226c453f41cf89de182c0e78225157913be30986150c16073c03b82250c1e07940f4820b09de033c0118f5c89df073c3058077044a183c0f281eb0392415c0b2806d00c614dc5ac806316a22d24825805706023ed20e7c06316d218340e78f4b0c22185418b84ef05460edc031860d0c1e2d241808a6489df018c5aa43b780c62d62171c6770135073e82b816500da018c5a88b6d16aa2d6402b80cd07aa0a8c0cf809b0ce61d9c35781cf03da2d320ccc04102ff02f482440e588f212da071c3e5016d024e30983cc8103296c040406792020b7448c40638d0a024c03c8067011a025403180e302fe1834305860f17d62fbc0728bed04460be417e81e905fe09bc0188645076d03960718bef17d6024c031804300ce023404a806302fe182c307822707da0be417e859b05fe09bc2d084ee81271a14033808d012a018c071817f00a6182c3078beb17de024c03b8fad044607a40f582f905fa06647f4409381c62fe4033808d012a018c0bf860b0c1e1c2c5f6822705f20bf417f826f09de024c2d086a90b36165c38d83e707e213b437c8bfb204a2fd2033c68500ce018c0718beb17de0844171804280cf26bc0bf80671f7e038c7ec8bea80cf1a1403182d101c62fbc5fc8beb00ce0f74816406781c62fe4038806302fe014c307809b10be19d43858bed0eaa089c3528b0905f9018e07180630d0a2fc2031c60b0c1a019c7bc80e302fe014c072808d012e0fac2508f4f0de210fc18c83291f52114c5f98bf517c200f433f806281cb415c305860d00ce3de41cf80e30ce203945fa8c55018a3ea43f7467180ce1a1482b82e3073e038c0298bff17de2fac57f83df018a0fac7a7832917e60dec830864d0016070a171c60b0c1a3de4071817f00a60fb480e8f4f005e0ca436a8bf317de2fd45f5900717da00f41bd80c500c619743b286710d42026c5c583d709da278c5fd406780ce1b7c171868501c605fc5ff870b17de2fe45fa8beb00e20f743a78167164e2efa3a7c0c500ee038c0aa80530c16183c04d86750eaa1a943fa8bbf04e62e640e0856903321d3a3fac17f164d1d266448c670a6a3252171c0670dbe1a141a685c90ba2143c7ba80e30c1a18443098bff17de2fe45f584f70e9205845f38f4b0b6a2fec54485a305c62cb23a4c4f700e2038c5f780c500a60b940cd8be880cf019c1f9817f1f7e1d223f7d05d17b11d2682b80e302fe18345f78bf517d60314250845f177e1cf60b3905c80cf1a1403346f182fe18342e485d302ce05845e084a1093a11be253846280cf0fcc0718bf9063e0f6c0718bef018a05fc30a860d0baa17243088beb094212740338bfd08a6128c23784a7177e0a0c5fd831717ce09cc1bf8301144d019e306817f094210fc029838106ba019c378470b81c62f52344c06f02b11a160bf8fbe8d07026c7d886708cff0d7410ccfe10cb9038e4d780e30432010a277c053207d086627780e30c160f4c1138ab481c71cf434184ef012e02641e9817f00a618340718219189a3274250845f087e2f4406e8fff0cfe1a143b2873f0cba1a9c02f8b8b007a13b4385421981c61cf4344868302fe185430685d50b92184430782a31e960c5c3818a6505060c045938c1281c71cf434184ef07a605fc30683db01c6328424e83b9094610345f0894081c713bc0718219182d1cf634180e302fe18342ea85c90c1e32941518c5d0e7a418c82682730506286a39ec4ef01c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e1a7d8c3cf079a10341a54fad89c23eae39286cc9f530b2c103c07300ee081a7d2c2e105ed3e1e03c807308260f32280c5010bb908261668208840f157c1034f838e621b6a7bac4bd09c13d96229812a8f730294013812b1eca1ee27b5cf870ee10b262f182c89ecb01e403a8f5d884e12227abc7370ee13d4e7e281109e8716dc2dd84469e7b069c0d485dc9e7317740d48f709e0701bc10783a29caf129c24f4dd980ae066c31d4b75864e2dd266fc3dd063e13dc1b2436389ee0d8a66dc0dd104d335e05f80c919cd333e0cd81b282e705cc15b8150999714cc0f14cc78bda189a661c3f106e11dae3b58756997f3d143014cbb897a138a659cbe10a7532b62d38ca98caa1d7a652cbef1e7532865e2835c993b38c429a8e569933034c0678dbc992b084410a8e2893af083c1088dd882db0c340b689d705f5324629a83a8818303042d18c69808231a253ac0dd02c629d40894c8d80ee088c05b4c898aae152a642c0c50a35320615a82f498fb036406e8da898f30c7463bc63f0cbd31ce28d865f0cd61cfa637c0390a35209e02a882698db03640b181471726044a357c20f04661abc4154c6b8ac213aa634c1f300fa406411b4c678b4608ea632c17101de04aa630c44f18bb0fbc1b84c2987d230a262cc15f2026045a62ac173056e088c17949af856e26ba626c53b18930b440e482b88dd31b2c3744c4585c23e92621c4bb09c130f6388871e987318c4311410d81d20542083c10d0036041a61ac56b0c4d2d6611182fa8c5b177c3168b58985b154c3114c29865e0db2612c4df0e461cd2367c6cf04c1308e19f84de983f092c7b842a985b20aa260bc06b00de2fa2606c5e509960ecc6068548982718cc3114c0d8ace1892605c23f05ba09e2164c2c90c4530262068f8098070ecc244453d8ad614f25fec08707992fee265854897e717843854bf1858e188a5f7c75b06092fa611681f897cf07742a542ab84820aaa5f2c07100de2f625f0c6d70e692f761f2841b016d2f6625e853e9407088c15b8a0297ab015c37c90351f9640f400581c297a301c41ee871c979f01cc06780b687230c9c1c8836a917322e465b4b0781a62c1a5e5cbc506bd038e0b780d301c52f262678548978b08640304bc1977e3c241c38f02977f0dec1c08f04977b2ef46a280bb1ba52ef606180bd19e92ee6010815290d305c40778150890b12144344aff8146028457f84cf0b352d3603e8b4d0301017e180816100bd2ebe145812a9757059c139811094fb031410b819f14f92d0e2aa8b42973f197403046738ce6070a384c03b00c1143626b87088a17142c28685dc866702c40c8433186660cc42ee4b99a042074a5c5cfc103851aa613986a91fa60702599c13716652df60cd82391f8207025bdc3ef06e52dd61c9836c96e3016c0bb80b688031b8c2004b6d8aae153a55ec217033e01bc02b903d074618f435a8abc8a6f016c29b4b6981762d9601b851a96c318242404b5d854605940a342ed85da02da5acc55d0c452d160bd8b4493b306740e889d9036d2d562ce859b099e153a2c7c58f016d2d460c0807f169b19ac348432b86560d2a5a4c3f315fd2d161138f5c9687132c2a74b3f8aa6153a59dc24105492cb61f1836a964f098436486e706052c3e7b68646961716cc2d88622961312242504b0789560652582c38920052c0e304847e96031c747ee4aff844e167256ac32706e52b4e0cf8fed0d5a2af60e081d304de0a841794a7d83de00dc53e4ab785fe0bea55ac23500c12a461f8832706d92a2e2f185df053d081607381248403081431082009513155c3114a8185420bfc1794a7f846a146a53ec1d12082146a53bc453025129d67e2851a865b1bb4182432b865a0cac2ee4a6b83d6022a52dc5a307b20ff252cc22705f5278e256862293b31a74358476d817e01040f987668ed340bc1af476780d6406a040c06b01010b9602b82e48ecb015c5cc475d80ba3daa326c0590c991d560af8ffa8ea7084c7e74751843a4152338c15f0ce11d360af8ffe8e97057c7f3474187ae409a39fc06b18591cee10b903280cb014c032406180a601820e0c0570381020e035808283a301bc0e8414580da05120a3c06d028d0d8602c836086bf01641af407d80d601f21aec05906b90d9602c836486c701641b141c780ae071a0e2c0570389046602a811882270154089411580aa045208bc055022d044602a8110874301c41d043a580e20e921d3c071074d01fe035807e83a701bc0e943a980e20ea239bc75d0ea11cb63ae872c8da71d7436947238eba1c8a35bc7690d6d190e3aa86428d3b1d5434e471d8eca3ce231dc7650c751c063b2873a8ddf1d9438046ed8dde1bb236ec6ef0db91b3e37786ce8d771bbc35d47198e3a1c62398c74b0e6d1cbe3a5872e8dff1d2c37f47258e961c92327c76d0c9d1ca63b687308e231db439446e38dc61c4238dc71b0e811a7e38d869e8d2b1cfc34a463f8ece18fa34dc7670d3516fe3a985be8c9f1d342df40158c9e0052325c64b0029191e32380148c87190c00a463f8c7e005231dc63b0029017e061805300bd271e02b90689363037402a8ff0828705740a149af80ee3e0a445c0d31ead09b62f1826c8a97182c2a541e980ee07a20f0c07703c1078e03b81e283cb01dc0f241e780ee079a15dc60f0575153e305854e8913) (ReplayFast.packedGroup 6 0x2b40558051004a005c22183231a22390c1eb837d1a263d841a5844b08a2340427385dd02be032c82d8c5919b634241378cff056a0bf221ec05b0cae11cc09f4323887e341402e805b1f7e1bdc68a8d0109ee04f440e85fb0a1e175c231432186420df41bc8d111a16110c3cc819980a2122c32b83b91a02343c68183c3177201c41ed8ce1033233fa190c43f1a0a016c67e8b3d0e9e0dd468983210916195c25184a51a0234440af80cb1c860f5c22190311772188c67f806d01ba1d440ac8d0904de40fa190cc9d1a25038621e87991a0a016c67e86571a02057c33a8d130946344472183d70196182407083570646110c190806b00e233841df8d0e888734141088d06864734140cd8d028643057c17240e19a0a016c67e80510f0220541908443043a09cc81e8159206a004406f80e106ca13e42798810864313dc10f903d206a0d9400883230642056413a8271102318043cac64f0ead19d622087948caf129c2558d1306fa344221ec05b19fa10f4680813d1a260df42208d110956204221ecd0500b633f459e874f06ea01740288025002e05f40af813f08ca26bc25184a508f6344472183d706ee032c1a5903109ce340c311819b0cae345427b821f087a143c2fe903f1a1209cc3bd86748caf016c0be813f094634447218375004a005c1a580cb06ee0f5c23d846519fa195c1ab85170879195e2b38d0500b633f40288781102a416c221c2f7102d10f641488130886111421e86570c011bde02d8cfd02be341402e8d0d00a23efc6838d15192a03241ef84f70dee0d940068011104d1bde37b90351eda40f40048112993b0dd42404c818bae172c2314c6fa0ca1a8a0dcc19b042200ec061874b0a3609c432e865f04c63fb434d81b92076070a5d8c21d20b929f60e1826f204d1f667948fbf1e551cfe31a8fe88e0f389c10880c50336016c6fb80ab0e0e383c0af874b04724174137865d1c7e3fb452c81c309ee3952383c0ab013a41422c2c025002e17841a58bb082ff02bc04e841d0b6616847df85b10e0e38847248e3307be05fc2c28e45077a3fa46db806b1eb232040f98e148b0b388427b821f07be02bc04e841d0b4216c40568023063e161429985351c5a2fc40f1417f9c42392427b821f07be1684056802302fe391418f85850a6614d40f48e2c82ff388471980c51c92087c2d080ad00460ef45858db700d605fc0f08e2d03de2e1c337873e8e0f16841dc83c3161631bc3ec8a7d1c9e36ec728806b07be05fc383813d203129f663780ad004601c41ed817f03c21c1c80c813d1c7236fc64e8a7d1c6105fe055809d00a200840f582cb02a206546408e091b6638ec6fe8037043e05fa640c05b00a203141088fb3046e1afc335873f1b56057c6d347d98156027402d80510042387c6f78e251b5e031464a83db006e1f640f582cb010205440ca816302be3a223ecce291c4a02b401181e10a9a38740f785350fb131be055809d00b6014416382c3032a1c1c7028e1f1bde38946d780c302be325403883db006e02040bf81ef1bf60acc70e470780b601443838df91c76384c7288dc1018a08440af807107b62ef601b8ff88e0f016c02883df18de2ef47068df51c6a36ec0af806b006e1c1a637c4f7043e0f7c056805b00a2008c038831f0b0a14cc29a81e31be236c47158e07006e02ec0af87078a3608d438349af86ea408c23e42938bc2136c21f805d052626bc0f58c6f00ba197432f8ffd0d36044c001800f01b206dc70b49af80ba26bc32e8c6f847231bc70b49af80ba01440118ffd0226045c00480d901ba09cc38e8dff1c7a085c4d78e2e852704f402e8021004602540b3816302be3acc74d8e8d08a2112c5be85dd04de0ad4640829304b5418e2f28624a0bf0ecc2a4505b84e6087462c5059887e11f282bc4871771065e1868196a0ab066c800505386ea11f2828c13d032d413618f8cdf20ce0e827d0c2d91f41412e18f83a0a093058c66d4bb981562ee2820c025002e14941a5503f815a02ac18482faa07712ec26f503984e6403281bc1af09c9408e30490229797004c0028bcaa06710847cc4e4380ba40cc1bf83851c8540ce02e8d0d06ee342a818c025002e13a41a5502f847219740df871c964f08fc593502d80ba0df41c48d62a0571b3c621502985be08da813c0ab00ba016c7428f2d04e613dc78e8a591e65408e05780ab00ba016c24f849d0bf2109c231501f8042005c0824119838e3f4c08c501b8c4616c6057809d0b614066055809d0325405e585841ca0270b747c9901186061e6e37687748f271e6c3c983570f29402e293834a9f7f02bc04e8fbea00f198c37b837f200b0d740038060a0030844172464d8c9a070a7c8c16302ca3e427ffc2c705753fee0cd8ff7843e070a55acab50e1d3d9e7b3836c9feb0fc41b64ea79d4a0dfc7534d73814602842cf4707842a02fc81e45858752161438d87069a6701bc0368d73056e34ca7f9c0cf01151ca639486c69fe318cc20984b69fdf1d6439084de9fd3183c16186229fcf18dc7b74fe5867e3f7e25e84de9fbb0ecc1e74c25897a309429c4fd98ad2130c29c4fd585ba0c127e8c7230e8d3f3e25e84e10d9f1b3c3934fc380e601dc1004b8b971601827dfc5af083916c62d8841c9f733cfc3134fb180f201dc5a18073005600642ab8fb09f6f159c3134f878aba)) (q (ReplayFast.packedGroup 6 0x11c41aa84a9037211421c5c217170d06e61aa847100ba1d3c3dd84ab1d8e030c0dc8f23007a146c02d805d1d0212ac763815f01863bb405680ab0cc61a540c282ff1e121d2c180826f05f63c620dcc47100b601743a78e810f760d542558ec71dda0fd419c838b1db61bf439086c903723c223a7c355070e1eec0708471095612a402e87931d722f0402e805b1cf2057c0618cab1dce018c3a5826f04e63c443a782ff061206143118693078a08d45b28de68e9f017477382111956018c05680ab00a2008c1798a591e4a1d3c31183bb0aca155c1e28f1f03c6379c1ee8ef709f300dc27c474f80ba008400b826b058e0ab4081878f0e9e3bdc0f78de68f270dd43dd847106aa12a403185850782188c33ac67501c11e46062805d1d9a376c01d876783e631ca254c7670f0e12a402e8f0707123c223c3c37f070212a478647678ece0dfc1c087870f1718dc05680ab00b612b42548ecb1d0a1d2c137827305f63c723c3c4a91ddd1d9e3b384a905251d9e3b382110f0e031402e8edb07121cf43178637015a02ac02e879105f61e2c37b828b0f391e2e145879e8ecf08443c380c50c5e18dc05680ab00ba1d9c3c587d507122df4137827305f61e423c5c19b042203143a587930eaa1e243c589f11e823e4a3c3c05d00b63a041c484a91cfd1d9e10880c50c5e18cc31b80970ece1e5c3e887868f2f18dc05680ab00ba1f4c82e87968fab12b476347d380ba016c2568e5c8fa308440628637015a02ac02e83010f2f1e4417d826f16f91e462548f168f0f201c404880b13e217942b98f410c491d9e31786330c6e01741c483d907ee12b4419880710623b1c18082f686ab11c43dd80e100ba016c1aa8787052636646918d550336114431b86330c5e12b46a18d7b01961d9c3c883010f260fdc403479180ba02b40558d8505160bea3c3c7911b460f5c6ac84511ad2066c02d8d27015a02ac02886370c6618bc2568d491b02057c06582110f26362c17d826f038218f481e87890f161e1c2d18fa68f2708440af805104e60c040e0877d1f8d1e4605680ab00b60df46b38d250882114431b862f095a351c6bf87670f2e1e443c988088f2f02b4055880b0f270c0414582fb1b111e4606480510bca27c43ab8f3f0c4a18a41ef83010efa416a3b3c7910f3e1e7418086f78ed627c2228c451096d1aa616381508caf1a6c35f43b786f235ea1aac7bb01c211c42558657015a02ac02e805b00a2008400b83b70ece1aa46cd8d271ad235246ac8d9502be01246c0821101921bdc7a6826b06aa33e41de878f1b42040c0f58fe7058e01c41ed828b1f6a0bcc1808d8a86ab08440cd81f306a91e3e04e801701150d56040807d06aa19b43a8c63d03851bde6b4821100ba366c056805100460eec2b28557078a36840f18cf907b61d42354c0e10f7611c41db87670952195c056805d00461e4c6bd86a90c4615942ab83c503c633cc37b878f052a1d3a354c05d1af6358c1088d55033609ac354805d1af6027401080170206022c67981f30e9d1aa6135862100ba358c02d8d23015a02ac01080171fce0b1c08681031a5e0a2c35482f31b091e4e25580ad0156016c010801706f235846908d411aa6066c0af8d79042203243c98f4d04d61e5c7f382c7021a040c696828b0d520bcc6c14797813a005c3cb81f3011633c23cbc78f05320a2c81f87df0faa1f4c16e8d828f2735841088d53015a014401183bb0aca155c1e28d9103c633c41ed86f7008202023b3c05d16de2d8c1bc8b5e8ea31bdc0404657815e02ac02e805b0ba61724306846309410ede1ba858507820f0c1dc87bb01c211c425584a90156017402d86571fd21d9c1db8f4d061204346bb8d7b1aba360469e8d1f1afa33bc695844107b602f43a8476785fe1d9c3bcc2cb04151d9e3c98cd7015a017402d8051004607843bc87970fa21d9c6aa8d1b1a6e355c0af87dd07b63f6a3b3c0410ecd1f760af81848fa308441078d5a8f2f335c02e805b00a233cc6738cf519c6275c0af83db1f691e4e056802303d6078437b8ce903da33b23a7c7d1053a0a2c3ee87d30e0f17ac7cd8f8a8caf03841ba858507821eec1dc86571e9a19d613586748def07bc0f98d4c8ceb008400b810a8caf02b4055860f05f2024a2c2c025002e17841a544f983de0202279cf4309f511c623880e089cf3ae41bf8ebc88e304ec80f44518272407a221c759087b1b247c5429380ba3bb48168eea82ff3b6c1c48ed881c310f43cc80e100ba05fc725843d00ba34341c48e4d0c12031c721805b1be6388c3a78375004a005c23e834b09ce0a4c1fb8525103d10f6070805d1a1a05fc72583891c9a031c02d8df3094e382c0af84511c2d0c8e245879682ff0c8c07083f506ea02bc04e902310421074292851d1036207423690231042179c300875f0dfe0cfc1c540e181c20e041bd8375087a110c2c2874f02fd110e1c0837f1ca61e6470c82990e0e38da21ec37501c20dec1c0837f00b610f42218df71ca6129c70780c302be3864228c6610471110e02d84a30956391c09f8793004a005c28b834a887b10fc02d848b064637dc72984a71c322ee47078e010186037411c8fc50e990c8e02d84a3064312ac0ccc13f0f1903860708321204611c4689837d06f2110c68881991a150c860708321087a1e0c21f8d0500b633f459e874f06ea) (ReplayFast.packedGroup 6 0x664137874b16fa3a72149c37f1d6a3b443a6819b06ae070a0ccc0ad01560bea0c3c29300fa061c1bf838103323bbc0708313096e3c3477780d9018a08ac108865d1ffa3fb45d58edf1e3a2df40cd830d14f90c4e03e837f07021e2c3c3419981c2066425582938fa202bc04e8375052610742d080e1030e01f41bf837b070203641898bbf1dd21f64115821107be13dc32e8ffd0e022eac37b858886270dd4057809d0526410420e4293830e01f41bf837b07020dd479487991dde009400b834b05320a2c28b87ed204e20720c3c07d030e0de41be82931b260dd418987c7004a005c805431388da061a149c0e1030e06f60cc84ab204611b4410419981f6016c0cc418781c2036403e81bd1a92057c0c383d706a60f6c6d181131b421a041dc866b1b2a011c15783bd19f1061e07080fb00b606f409f87771a9235a4149826f04e6362c0af8d6900a2360410880c905c61a5405680ab030d0a4e3bb815f01b20144256900d04eb03246c041bd80fa038413a8da306ee0f5c6ca84ad05260c4c2738167037a362a273c0d900a24034035807119f20efc6d041bd86ea01f413a8da306ee365427381631a6a111c0de429380fa09d46d180e101b20f5c1498d69015a02ac137827305f6362a273c07d04ea038406c8da307ae0a4c7ac44ad9ad208446c04313819a3602149cd6900a20c346c08d8b042203341398167201a1ddc144877a84eb2dbc4178375015e0274255841d095a18d4189901a837b40c45b7882f13c5061e55b8184820300fc03580d902be0abc05e866d0cd22b14321871d037a0442041c69f036d01f604180e100ba09d4080807d1e120e24783805d0786377c05d8039030e197c28d4187817605fe01c807f8cd601fa03ec10106ea09d40c380e1010600e402e809d004a005c03e83c3052608ac32f869b02fe066c1a584db14d606da03ec07d018a00e402e84e7052608ac32f866b00fe37ac1c48dec89cf0364062803900ba02ac28d865d0cbe3ff43358791175601fc6f1830d160d01f6062803900ba016c74083891cfe146c32f866b0786370c03e81f31cc10406080818686ab0844062873c84eb020c02e818706aa040413a4307845a0c1a1aac4ab00ba0d541ba80af013a16c420e84ad0b660c4c27346a9827a12c480c435586ea301c1aa44e780ba1fd431144ad89563d6213ac27507120e1c79042759e460e14796418780ba061c13a8eac8677059c5d8427581c2061c041805d00b6397406c8ea50456197432f869b0cd6031401c82751d8a12b475c833b00fe374474d8dd900e20ef476144ad80ba0f0c03f8dd084eb017475280c506ea0274012801707ea0e14273834b1d36136c0cd807f036e29ac6e8418781c2020c01c837500ba016c0618275095a025c0af8e671cfe39bc1c2822b1cf2197c33186670d361a54371818700b601747338025002e0d2c73084db03360ffc11681b68d43121c0a9467d8156027401080170d52022a13ac0ab00ba016c01084ad02be05740b08e591cea09d4256815f00b6038407d867d0946066233ec05b00ba2f5c3fa8375015e027480b44ad810603840618039095a29fc34944ad8106068e061818081070174070805b1a4603640d180831a86057c0898ac50d2612b40648d7a895b017402d8d2302be0602228c06f033e18fa18ac03f055f02f403f408380ba020c6cd8101827a0274350408380ba0dd421c8d8f08a240c402e8b630fea0c5402e805b1a4603646b180af015a02ac0108313055e044c3408687204219fc7e580831a5e054422382a1056636146b8821d04e60b9c0cf81d3038e15dc29984ed0b3e3672041c05d00b6348c06c81130d0219f433580171ac60274036808319e60efc1e1808b1b2e36640ff83d51af61d3c0668cda8107036401f8c6d0106040415081eb04ba0b3a18ac623062a12b47ac445180b6119407d8198834701740d187d4888f02ac0108274855f017402d8d23015600840b381631b0a34bc13ac2af02a1064618981908347068c21f83751605068e23287d308f604f40d180e100ba1f4c3ee813d1b32350c065805b1a46057c06c8d6300a206043498ac50ce22eac13784511b09068e070805d1a861f746cc80cb0fbe2d8c3fa83750c4640c46c780e1008e01743ee8d990196016c691815f01b2358c02881810d262b143388421067609c413a84470e2e1c645c687610346181c3c486428fbf017402d8d2302be03646b180ad015601440c086930d222b147f58671175609bc6c2830905e60a8415781431a5d1f7602e87d309461f562338d9a8fa71e6414e805d0fa6366c21f90528fa711ac3e8d02310411e7e02e8d411a8e0ddc6a1479786ee359a3c9cd7906ee35fa389c4af0e251d3e108874e8f1f016c69083771a491d3e10b8d6c8dfb09cc3a546618cc2146a33cc26f0ec919d66b380cb1a71194632883fe89f3066c0e044a98ae213ea238c57105ba331a228c0ad015618dc17d43c1818a084438e88270cba19e21aaccc5070e32aa0dcc19f05c903863dd847106aa038433a81b884cb06bc1328fab09c906e61ba837b0702114425483c1037111462c28cb487830e041bd8063015a016c02880230c460f0473e8ee9177e12ac1dd80c504223afc793815f0aca155c1e283db03c637a427c8ef883730e041bd837f00c60dd466c8f292062188a070c0e10f76))) (q (q (ReplayFast.packedGroup 6 0x15742748531078e13b46e281c30cde190203fc05b027a1fbc03f40af80b61e3c1bd837f1cf5005600a818706ea2d8400a8187015e18243ce40af802a061c1ba85ff08fe005419140ab8cb6189203fc0ab013a0644311406386a2070a00ac0e100fa061c03183c502fe01fc00a807b07ea0dd481883cc802b01f4070818700c605fc1e2807f07ae0fd4256813d002a19d46b28ceb00e2357409e8d3902be0364057811302032b1465340af86ea04f469c8585015e02b4055843f0202084c6af849f094a40c4311871706120be2080c15f01b202b40558051045640340c2826f05fe0c0417d8d5e802b038403e818700c605fc1e2807f027a036402881011a8a0054038831f06ae34dc69e804503360844339410186ea05fc0c3810101c201f403183c500fe0fd481883cd095a16140cc82f300e201b469884a50cfa188a179c0cb02be03640288352833301f407080d9030e1194031817f078a01fc1eb810108e611ec0cc84450196057c108821f05e61a5c0c042f380fa032c1eb86e307fe1f1c65686008333032c0af80510f0220540cc8112820301f4070818700c605fc1e2807f07ae04f423280d900a2040421f8477002a057c06581130f0620840cccac520b6209c3498211030a194c303401587ae036405780ad00a23514038831f1a6e01140cd80150df619dc66f83650752352c27685330b3d04064d7818680ff04f4028834f00fe359c0808d4680ff0d3c09e803f00fe34e40af82f280ff00fc03d80d906ea01440808d3d1a8a335c108831f00fe058c0b38d291a7e128c811847d087e06643798cdf1f7e352a0ccc051004211440b98d3a80ff014401f806b01b201fc0cc4101807e01ac06c815f017a0404157434f827a0364028834f078633d46738ceb00e20f6c18f815f19de03241088199083b41941d0434f827a351c6bf815f1b3e01c46b380d900a2032420e41018cda19ac5628199022602641a78100878b05fc1ba818700fa009400b83c50f0611cc1a5878106ae145c3c243c582fe0efc0c383b900c604f403e80e1015600841e28d471a7a339c1eb80cd0896058c3508d28889700fc69c821100a202040f98d36878b05fc1df83b900c6038406c807d00a2057c1e28cf719d633bc065841d84220d4a1e2c15f01c200fc179c0bd16a105fe0318187027a038406c807d00a205fc1e282f3083a057c25183bd089635846bc8cf10422032418a866b0331112e1ba83bd02be0364028831b008e408c2258099011e0f7c0cc866b055e3efc67d444b877a057c2738ceb19de0844064844a89cf057c02880bd0202112c6ae82151f7e35aa20ec37509463efc1de8d4b07be415c27342f380fa061c031817f078a04f407080d900a20bcc20e83db063e19846b08d411af2360c108815f019240e2330c0d900a2011c3308d391a7e2eac340863f033634da330c04701b201443308d771aba2eac340863f0336353a330c15f008e036402880c90e26357c18082130cc11c4e064815f01b20144108903d201a190c139819b1aa110760288d451aca35f46c3815f01920844180866085e701f40c3806302fe0f1409e80e101b201441798d451aca36446be815f0636011c0648211033218fc0cd8d5685e702b4055841d06121c4c1798717813a005c163808a8e2718841e7470182be0324413441d80fa12b40c3806302fe0f1409e841d01c1139e69c8d3d1a52335c108860902c6112a20ec0d909460dd4057809d083a1c040af871309ce03245ab8b0a8e272c2c5a7821116ad1c065a38b0a89cf0dd41ed84e7104d12b605680ab1632024a1e2c0af004a01c41e28f4f10090f1638084ad00e20dd4057809d077a0f145b386230e2616cc20e4701895a01c40358375015e027459c874919ea2c2c1dd841d0d1f12bc31144ad80da01ac03780ab004212b46728ced05660542256c06d00e219f41de8d3083331a040cc89c882ff01f40318793030e0384256817f042204f43cf80c9027a1e7c14c815f01b201443be866184560612256c06300fa1e4c0c3813d0f3e0c0417f817f042203240af80e1095a0ddc6c1818102be0364028869304562b14037806d0ce235bc696858984de3152256c13d0f3e0c040bf82110192057c06c80511b120d4c17f80ad015634cc179c28b05e5112e06c9059104d0d4e11581808527112c2ee422b8d261a3c562871d03330d4c089417f8f2e3582031c187027a01f4070837506f60664256817f07863aac03183c31d46303c057809d00a2031411582110cba128c20e8fbf077a2c2c7608ebb0cfa2f440b18e8a82ff12b40708039030e04f40bf8dcb01763a543b38ea082ff12b40cc8187027a01f4070858902fe02ec0628dcc82ff0ee409e817f052516c6251841c852700e406c80511b9a0a4c74b417f80720364115865d02fe374c038831f1bb237220bfc22b02fe197a2c4c4ad00fa0dec0708039030e04f406c80511b9e02ec1498e9889cf408c82c44ad833203840c383750946030c01c80d90c1212b20ccc07d01c206640c344ad8a3619747fe90590e990a4e035819b052608e41a78c768527066c03580bb047219747fe8fed1bb2044c1a88095038506661bf813d03320a4a189c7e306ae1fa2149c0391d5e030c1494199853204f406c80c50072146c32e8ffd1fda01740cc8ea70527057c3304199818a0dfc1088bab0526) (ReplayFast.packedGroup 6 0x2a6266dc24d049e00ca66bc25304aa00ca1e0c0570781329e53782e114692c5e653889495b72c5c2368ada94e711b45394ccf85b20a92665c2d31109289616e82d914491fe616c82a50ff218aa65fc6d30ee103ae07580ed0bb932ee16c87669967179c57c4ca98eee418a176c2dd1f4d0bae17582ec994f11a44444c49989230d264ec469114522e645c83cc992b179421ac435103d2b2e2348858938311b423489c0914f11b42348aca913b227423388a68de31bc42314a5f8bca17ac52f4c85818a2df263bc32706dd31ce25e8538989331245fc4c6d85ba0c0a633c56b195a3e5a3c2c5690f091e46390879086470cfc1914c599ef63b5a570c22d15c122e61f588b8989b028c2504a7d881a039220ac415080e02da535c1af14f9134653584e0861317ec2ee84d1061131163bb8ae68c0b179430246cf8d9e32ea39bc23f0be21cda61cc55d07a119a637786688fbb1f745fc48118bd62042606c6011e8a3dd244fc469113d301e7dc874290130b742b5880897ff08b48084bfb873e0f2a3bdc77b17f312f429d47278c1e3ce450146bb8d761c9a5fac7ef1f563dd25f8c1af1f9d1bae1168f3708231bac1814405880a10425f6c0a3093d1bae32a86ea97d70b440e484ac97a315ac56b4bcb873e0ce41e44bbf8ad61f425accf7116b20aea5dcc22d0b4d2eae3af872f09f91ac60ce86430d6220aa5c9cfe30c8d2e1e1168652913711b444d4b659966180a04ec5f101392d8627b900096a32c1c15c4b4d8bca17ac2f38a56964f130c2b4853a93db17ac2f489ec96330aec15e8077160f095c12c8032960717ac2f48a2885f70bec1e74ae9845a0c0a573c56b20c52b8e2618577189a331a570d0110c4d0a26174825105060a240934ad7995a27c255bc1ed0b4d2a9e0d785e514fb202c4f84a6b8b721b3a52cc55f0fc528462618b1a94073dc415d822303c5278e2ec82b893af3d1430049af89a606aa461c0c920a91fb62bb87ed1f92331a419c55f055d194e32986029063159c2da482984a20b02410c2dd164d207e65f8fde902308fc408481d83c60ae240dc1af0976205e7d687ee902b12ec2f38f46902708fc2fa864e90171d6436482610b7a3d1a404d0110fa1201e29688ec900b179c30147f5835e1fbe11f82608ed70b0c3b547ed898615dc29c47e98586094417482ba89b317a45534337866e1362196c32d0ee91f8e3078bf085f732dc1f083d0816702cc17d47df85961daa3eec7350e463f7a208c411016d1f662ef862f0c451f5621480328fa7230c30047d18be20b74313479f87ea1692012c4c30bce00923cec2d913e23e2459d479987da08940f48031196d1e5e3c787778eee1dc23cac46d15ad1e4e2b88fa68f231d142d2478f8bda15c4312478b8ad615dc571478980660964215c42b0bb91e1e16c86268ed7177c61c42ab85563e347e646058ed618123c2c35709f51e0e2b580aa869f0d3c57447819e7e1d9a3bec56b1f4d110e2218f3a8ef71cc43b9862686930d2427547778dae27c23b3c571198d1d860b480b68ea717947a3474f97c214f23a4c2e118621cf63fc86268e331cc47ec4717942215dc50b47138ae23e92379c2250b351a862f285eb13e91a762f88c448d2f02f45a646818aae3032254c5ed095119f606390068cef033463343c78bd20f1a056c5590159190602086408ceb00ec667436387be0d8a339c16f1cad19c60648752830f05d40c3466f82ea1a82336c2dd1f2519860bd8a588cb705bc583464d80aa19c2259c06d0c1618340388bf91ef22fd40378bed17d640745ff85d10b9212ca256c24b095916a62aa8bfa890b05d424245978a3a14b41b6459589d21fda2c2c4f7088913a6036806f0555139e1f98225016d12ce27b850f0f7d0e461f7844f072107ee0d781fa895b0b1415c447b803600bc1a544778b5232a43034451818a1112225c31b06c111261f682250a8e1662222cbcb0c990ffe0bd849c878f11a42108448878b2104236885086a717cc2f485ef165d0d461a78ae70ad22bb21a7c5710ad62b820ccc03703310c8e2728fd10b4d0c867e981168627066c10e81c0821b05d4086430989a600ca055c5e501550bce1938b2c855f18d42da422b85fa0bec1618f70837b141c7fa4199817631ca0c8c27d1405061e1f58487093905fe2ab84d507621522070c039190902be2ca80b50b2d02b60ee8202813b15c431387710da61cb413b85bd09f901fe5c9814680fb013404540638bce12ec7f78602804b1e54301402389ee3fda00ac05b06ea038403e80150046018c1c0803906f60dfc7358e7d1d0a0f0c6e38e73017600947df8e8709ee3994320866f1ff5009602d8023002a01f4070806307020dfc0128e8480c7016c693837d037a3492012c05b01f60c82011c7bb09460054011807d015e0384012878c80a319b434e81b6804b0dd402d8025002e04f42398d190696136c68d8d1f00b634740cd8045042201fc7f6806300a101fe02d8d1d0336011404e80170cd21a6415781b714d6338a028c0511fda070c27683570f0218ec14a80fd0625008e1ba807d002a02bc02d80e1015a009400b802300720dfc734807f1cbe030c1a584db1cc6066c11c865d0cbe1bbc335869b055e06dc6e281eb077e39c474181ed07b60c7c1d48ccb1cd901fe304805b1cd216142598e63033639c4062821100fe)) (q (ReplayFast.packedGroup 6 0x36d46818c65026e10fc22f8ce11b7e36e41c08191206a08d480241918d8236bc632845f032236c46dc8d0319c204dc6df8381087e116c230807500b62de45bb83631b82089c5a2866105fa0bfc15a8db30bba08ec2d08afe86c71da41b180071789368e22f836a9acb13dc18d83df06c91406282850099970e4c0de4a6994d236541bf8f2894d30ddc1bd8da29137226c4564a6794d22a3c1698a56943f294c55982d3150d287650e8a2d05c2299a50ec2dd05b2287222aca6905ba0b6450f444d88aa11342ee499f933a267c4d682e1137d26764ce89ab05a626d2659c86b1996225a435c86b10f928965128cb2956b031c55a8d649c5f3db43234e2d8096042a715c04f021538a621b8b3c9be301346f8486b90d621b26b6c5d90a8a08aa675c2dd19d5353e0278f76975f2ebc09f4d4d80f201dc59f4cef80f201dc03a82c10bb61222124c22d049133b679d8f891e69082603980770abe0822674c07300ee08225aac0cd0d5d1e6e3cd866c814b183405480a48fc715943f141f196aa15320f7cced03de33a40f68cee83df07bc0f88d4e857b01dc03a82c70579307e03b8075058a307a676cced1a9a07cc6b64e2780f201cc20683cc9c4b00bc216815182a21222711c939127a1d9c49a49d793ae3f7a710c2c7168607645a84b438066053c58c46bb80ee01e45a144e3859a080a0fec1fd0d76138a70fc39f18e538762ef88c49c330dfc6194e179ec60f2270ac50f0a61384e18686609c1f031c0628c8a8343066c0d082609c1b17ac7cd87ee9c1716f41304e099f76137a703c1af205538161c383891961380610f8211192537fe0cd8dfd8422070a18ac65f0cd60c526fdc3d707f537e6043820a9bef08640324cff82ce33fa6fac0c71a3d37ce6f98cab07022d7a6f9c379070e2d8a5f7c5eb17dd37c62f084ee8833185c20c818d096d191606686449bdf17f41414ded8ab2133c2a54b65898615a45b24d2f9a5e3cd2241c44f10bd0cd619a8483196d37ae08684889bd306bc2684d19818a08e2685c3f307d62f224ddc1751a1526e64df89b90ece26ea32bc16302ba3462119c0c5041e067401d81ed0466195c0d9476d8602084c3b64d879b0e08e26f3c60d0c45378e7f2846d13ad377e17082450549376e2b5853a8b370fcc2cd4dd38d4619ac3204dd188260f226e7c58d17912e0603b82251701373610e81c494d32aec53482e1145d16161ef85848cf70584065867a9b9708940f4437187c60dc2124cf3505a609223cdc79b1fa937260bc84a08ed3067c1ef876880a301040f980510c81166e113859a9b8b3fac0a24dc381ba044a6cfc0dd0289365e79e81e09b231b8c1fd4d8785be08ca6bfc31f07b60d7a6bec245054d05460ba81509af705e40944645842a1912357c19d03da1aba6b8c4ed0336070a6b7c1791e9134160778d04865f0fa419783729ad72f541af800d801a202e00982e484f7015402b827a8dc3157c37044d1901616dc268480b9016180a6b3c0c5205201826b2c3d507f93576162826c9ab7179c2bb86249aab3d5c3144d539596218a535c9311aa629ac4b78d550aba1e5c4b94a6b9262355428f89750bca0a44479856112da29ac2b288d89aaf0b8437b4d5592620a6c6ab896d0a4a25cc6aa85710a2e25ba6aac9311aaa35944ba4d579262355c4ba85e51ab623626abc9311aba25cc6aa875f0eb21b6416582030392357c4b880ad123e359c59d8d569acf24c41708287121535963ab8f3f20c5357e2b58d309abb35543ac87210a5a250c4ba851d12de357446c829111e60b2c36c820303920a1c4858d5f05c2247c0568fe512e1357e17b8b3b0aee247c05689709abb25d42f28d5b94d6355e14888f29aab27c46a9c29b12e935463b3904f188534c63988d308c6b0b2c31a831688a308442284d4b8be23dac7c94647863a01243234d4780a640226a2c3db063e0d720f2c0db02ba05120d4c1e503c206a42a4431181de19ba185c3110616188a379c5470de5350e062806085ab0b541814be7899e2f9a6a0cf8f039534fe336879b19e534f60df84fc9a770f7c0cd87689a7309041534d378482193a5cfc03b1bb22e7a699c24505a609da698cbf91a5f07241014be78ab22f9a33ec3d70cf919de10a8676869315941a447998a8e1e62056c2c70159190605f86409a5b155c7ee4d2b80ae40ba692c0552019348e0ae8f9095a7085c569476989ee1da40114d2182be33fa68fc385007a0182650c6a70cc6146c00281c2802319f41bf8f6d0e9a00440018ca09a3b01b48244d1b8ace169268ac2cd0c452e060698b8097df2fbc3014795914e122c3ca4d1180e601e41e74cf580ea01e424440a580ea01e4052868c953b2a742bb8a9e899b13340d54ad188da11a4568486b85b221aa084c04f021132ce67a8ac686a70d4c6594d0f9ae616d20fbc1cd03ed2a6e234846d15351ca6394853a9a1b0d5c57e442b8bf610aa680c0791a01342e0bd82ba933b0b7416c899c9a130b641534d0787ca127a682c171024d340e0b880ef02493406194803299ff03640894cfd9e9e024a626c09f1899167e113859e99f73a441808e8e99ef0fbc1b64ce399c62792605c5f1181533d654c82d314c133ce16c830499e30ebc1e44ca78bfa335c2ee4a25944a329a675c2d914312a561698a9499cf0c9c66d4ce581e61772671cb35039a) (ReplayFast.packedGroup 6 0x35c08840f98d1618f40cf8273038103ce07c81191b8236bc07982251b6236cc1138db5138e09bc0778da905461e5407882c11b5a08040f6899d0d5d03ce07c81191b8203bc6d482271b6a08946d882a301e6035c3518feb028d04666d981191b5d048e1ba875c823300bc08c83d907be36f46dc845f1c8d04663ca8ce101e6015c0778da900da368c81e80f9016a00bc0b481191b7213dc7198765070209bc6df836314ed046622f837306d613b41ba906081e703e405a80a101de36a407980f11b4600bc0108027011a05946da8b451b8233846d98daf023236e42c2821f07020dec6de8dbf1b6e114c1dc84891b9104665bc8b77024503e607980f1005e2de45bb811901f236e4091c45f1ed20dca07cc1231b82009c0108169023202dc05c80f91b6a36bc0778da91b4613dc1ef81c71b56057420541c78172326471e858519c1048e013802102d2046405b80f91b6a36bc07780f301e200bc5bc8b770a02150c6dd845b050210142ee85451ada36c41378123138e1a8c83281c6850304640b480ef01e203e46da850105021184584445b96ee2de40b480ef01e203cc07c8db50a02150c6dd84ed0a16116c6dc45438a86151c14085dc8a03046407c8db501e603c45bc8b770a02167a22dc027004205a408c80b7017203e46da8daf01de36a46d183db081605746d58c991c7a1114670440b80da1d946b5826f08b5071e29984cf0752071c18f8db885030a0411543e187de36e208cc11905c733840628db282330f4c07c8db51b46046413e816c82330f4c6d7805701de36a40368da3074640f47e5903507e6370408c83e907c236e46de84f717321d04670411981de36a40368da307a636bc02b83f31b8240f481a8dbb07de0f946dc8dbd09ee409467040f981f20fcc1718fe301f203bc6d482d101e603c4016816916f22ddc08c840b1b6104660b280d70231102e72a85450a8e17742448461094110162028db907ae36f420b859c880b117c0e342e381f210140778da902ca36bc02b806d01e603c46d18b7916ee0b8c20583d707aa36e46dd845f0a160cba205c02f01e203cc07c866301de36a40b2806d1b4636bc02b840505c6009c010816907a602dc36186a705a200b464c8dab1b660c0411d85a1081636e41ed8dbb0b3a13b41c58db10a8e3952205cb7916ee142c7298ff4880b0084013816901722c4c05b83e71b7903e6010802702d203e410ec0b9162602dc1f28dbc81f337040778da902ca36bc02b806d1b46101407c903d206a087421f845f1b7213dc4058364843b03e40178b7b1b7236bc27b805701de36a40368da302ca40f411a9035081635ec1b1821d19c1102e6d784f701de36a40368da302ca19e207cc0f101de0f7c1ee8db91b7603e419744059b8236bc02b80ef005e0084013816909da395c2e585fb0bfa04a4202855107a60f641ef8dbd1b72127c2058b2c8aa314cc2768dc11b520594168806d1b4600bc00d8021005a0e8c171871b1fc61a542c58e5907d6342c2a886210ab22c640f04e5982ca035c010802702d202dc24f818d028e36ac16c8184880b03bc6d4816505a236bc0788da3005a101272bc4ed1b8203bc6d4816505a236bc07980f11b4600b45bc8b770bba133c202ce551b6206e407880ef005e0084013816907b20f7c6de8db9080a03e45964e5583d23ffc0f14dcd8aae2f226d1cdaf19cb08446d94b09961210bc2504c6187e637025c5c50718c101963558fed0df619741af800700c90c8613983211b992c4e0638ce0843b0184003835e82d333840b4817b1b6905a60b481791b4d05a66d78273043a2c4c0b48dab01862df46d64b138d0e3f2c6d7827306270c4c6d649b19f8a400a3cac0c519c105a60b581691b4e26c46d4444b889636da352c45708fd0d9e1cd86a4838f0fc41b941198546051a007cdc107b20334276820d016a10fc1b387951b4e36bc004c16700aa09cc004903d02b218f400781c680130024005811895b7168c066820d044636bc6d88dad07163dcc71d479586d2368a28ccdc101420f641ef83dd1b7a36e46dd844f1b7e14642678c888a330d9c7bc848b1eaa146456d857d0f2a2c4a3b4cda702c636a4276843f033e39546da8db3044e37042fd846319ca1da46dd853517153956106816704e60c840e34ce589da14cc5c5cb8b1b592a060788ce488eb11d422f813e9057083c0f68d87150220aa729c375017235968018ce0961305ec2a38b0899bf337c6b28aff1b75394600781c29c9f0dfc1c08dbd094636fa726c16104261c7208ec13702660472725cfc1038939261f384a3093d2ebe1eb83d507b236e46dd8dc10a0e0cba08ec11f023604745d74e47872a2cb2722c1c11f82400a721c179024d1be66b284f70df23f2c7fd4e3f818e018271ec37f19c138ee0f68236866b0fac19a41b980de06e271bcc551b5138d60ad815f1b4e0f942518453093d38ce27b83df206a18f41af8b998026008a10fc0cd043e0dfc2c24b8b83da1cea57fc3b91b6d1da62438f78862341546d640018002002c5c5430ba0ba369a17cc2f91b6a05940b38da90622369a17cc3eb011a02540ad8b7916ee2d242cf830b05f21684299854705420ff46d88b990e19116e0bb836302520646229819086c704dc0c8cce1070236fa0b6c1911b5613c409980ef1b5205940b68db48323056c0ae81611b52))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc6e0821f19c103e601d80b900c103de3ca8235200503d66db803d07120dcc55a8dbb0cce1b8c32e8ffd071208443ca800d065e10fc22f8da701e636d41b980f5022619bc63e40f5812e0d8a079cda702ce0c2a071c4cb09d5023e7f6865d047102366d78db3011a36ac3ca85af042233846d6819b047219743318fed0d2a070c04784ed169236d2069c1731b51023e0b08301030902360698dbf0f2a16bc1f3808d01c636c432e808f1b5d034e06985af07ce0d9a071cce107ce038c030803b1b59038e1c383811b6e36e42838b74811f00340b48fed0716271c276826f09e2369c1398db5044e0c342cc853315a5023667080d30b5e0f9c0b48077044a2e0429b805d002a369c6dc86a91b7e110480182191a8a36ec22484ed0772112a03fc327199500466d58ce1002201fc6d94011802200a60068029003200ac03c8dbb07b636e428383951ecd01fe04780971b5e1d2c37e801504de36d480186610cc60bfc0c140119b5633846d98daf0022023c04b809902d21d2c37e826f1b6a198417e82ff061e0a840468c7d1b5201fc5ee818516921a542768ca080ff025c1e9849f087e01fc3a6408d87a605a405b800d16f22ddc15a866f1b760f6c6dc808d093e116422e850b0bba3fa42a08d72811b2f745a484850a1500461138daf0dfa36d2006c169004e00840798da7011a36e407a8da9001a0f7c1ed83d71b8236ec6de84871e96061c6d58415044e36bc6d98db50dfa3382006c0f31b4e368c06b8021004e05a40918147001a370407c83f3016e004464c8dab0e0236ca008c14701ee048c0468db901e6369c0718dab00223382071c14701ee02346dc8e3d19c2038c37d86672005038e0468db91b5e38f40068dc11b66338422884ed01e6369c6d180550246051c07b80f919a6059c6da8b490b5635141ae8dbb00260be2006cdb3011a36e46d784f7028e03dc09180f31b4e368c0108027001a057c6d580e319c2087c6de4147824636bc0468db901e6369c6d182e3028e370427b80091b6a088c6d98db115b60e2c6de86ab0df6337a0a3c1231b5e03cc6d38da301ae089c1128db51b62059c139868882470b8c0468db901e6369c2208dbf087e36bc0108027028e057c6d5812319c237040ac80e31b7a087c6d94159816a19ca0a3cdaf011a36e40a38db502b2088c1138db31b623704037819f16c1056621f815901e6369c0468db900aa368c81e8235038e36bc6d182e5033636b20e3c3571ac9051e0798da7087e36bc02a8da304e6051c0e38dc101f240f431e8312838f051c6d7808d1b72368c27b876502b303d46d48021004e05a40388dbb07d6121c62680b6828f03d46d48169016a051c0388dbb090e12820a3cdaf01e6369c02a8da3207a18f40a38dc1044a271c6d84147811a36e46d184f70389048e1f9867281f303d46d4802f005a01bc0388db101f236ea08ac4f7001903e61f6854703d2053c65b400d97aa00341b240f581ea36d40138db301f200840b481c7016e04546e08daf01e605040468db91b4e00bc00d812307b60f5c6dd8dbd193233846d5874b0b5e09bc3798158824703d46da8db301f205a43ca80f31b4e058c03680551b46035c4e48feb024609bc17e82a1028d03d66d98daf01e6369c13980f4838f0454630415985fa2c1c11541239b6603d46da8795022a37040798da702c601b40468db91b46035c010802702d2056421f84411b7e0fcc5a28e490ce6035207ac0f90f2a36bc07a808d1b7203cc6d38021004e05a41e983d7016e326467086fd1b5503e608a8dc11b5e03cc6d381631b46035c11382251b6a36c415180f9028d04566d780f31b4e058c0468db91b4613dc1ef81231b661e5408a8273050236d2091c0f7011a36e41ef8daf01e6369c0b1806d00aa368c1d18fcb0046338408cc0051ff104560468db907be03cc6d381631b4601b46d784f70ec903de010802702d2087207ac0f31b4e01b40b180d71b463492046cdaf19c20464276811504de03cc6d3802f16f22ddc13981c71b6a02340af81631b5636a41f7830d01ea03dc62a8db107163fb432e81232005071e6d980f31b4e33840e3811909da368c06b802f0f2a0c441f88ca11eda044c21f836b06ea000483043119b461e540e3811909da06e46d880f31b4e04541398db5050209bc2058311080a01b417f8e368817046428485031b820454137802f00360084013802d02d22de45bb85a31b7a391c3c482fc880b1e54188823b00161d443604281844636cc6d887950371071e6708281011e025c1e9811909da03cc6d38da301ae00bc801837506d610fc0e381128503025c0798da701ae19747fe8113087e0a045d78dbc850300bc1e980d7012e03cc6d3865d1ffa044c21f839506d5046601783ef06da0a0401783ef06da0dd40798da71626338408c809702ce36d46d983931b6e347c33386e307fa0dce2d085a3169237021b1cb1307f9046601783ef06e603cc6708b1306da0dd421f8da701ae26c4089411587de33846d98795005e04641b684ed06d6368c08a81c79eda32846d741199b5e338408c8f6d0cc61a1c7e583751b4636cc6a18005038104661ba80f31b4e0464046809702c636a407a80f71b5e04540e38281872a36f208ac0f31b4e035c21f8114838f36cc6d1802f16f22ddc1b984ed0a1607146e086ab0b46100208cc0f31b4e) (ReplayFast.packedGroup 6 0x37046d780f31c2636d2001c009000203540058dbb1b5600446dc80071b4e33846d780030cba3ff47f6839510be30a421f84ed1ca21d32005c0071b4e0f7400740039b5636bc0038da719c2000406a8009002236e405c851b00160e540018db709360bcc276843f19423db43a64029801209bc6d78097000e369c00080b91f2a3382008c0071b4e00041eb83df1b7a3264007c0111b8100361258d5c801336bc00480071b4e000405c80a119c200340b48dad033600a432e86ad1fda07041378db3105636c4007830d1b561d5403680d2801f33840b48dad0336000405c80a1001200a432e8fed038209bc3568db3105636c40e180071b4e003c62a8d2b02c636a2014cdad19c200ec00080b90a35003e0038da7000202e4670806f00da02446d88da90b123e52005cce1007a000405c851b19c100266d780071b4e36d40b3800101722ec46704007800e003c6d98daf0422001c21f80090cba3f847f6800b005208640e1801306c100a6003843f001219747f0800b1b6636bc10880011fda00346de80d507ae0d7400981c104de13c2005c191000d002667080070002114c6df838101f236b2003c00d02d204ac08e81268003001c6dc83ef000e36e46d98daf0002002c6d381671b6a05a40b18da900ea01745a28dc1001236f42d18c8d1b6208443ca808d0cca1b1471d8dac8017002c0048dbd0052001c6dc805d1b6636bc1088ce1001a05a4095826f011a19747f689c7038207146d8800509da01dc1978ad5016e36ec6db822502e63702046c00b001236f40038db919c236cc3ca8df5200636dc1ba832706d5002e0048dbd000e36e402e8ce11b6636bc3ca8169001636d46468db1011a13b41c58fed0cba03d422b8b051b7d03d66d78169000e36e402e800b1b6a32346d8808d0002369c0b18da900ea11642278769016d02360058db5001236f40038db919c236cc6d78795089e36fc1c4900316ea03d2007c45f1b71002e00080071b72059c0914001801236f401480071b7201746d98daf042233843ca800d02d203dc6d8800f1b6e00f41c28df51a8e000432e8071001613b47f68dbb18520cbc0e083e904de32346da82731b4e04942788474801f03dc6d88077001236f401480071b7201746d98daf042233843ca805302d20c9c046903d00e236ec1f48c8d016e36d4112811309da003c000837510bd044e0038db900e236ec1f48b74811b03dc6d88077001236f40038db900ba36cc0b4808d02260db464680b706d636d4112800e8227001c1f040f7801236f401480071b7236cc6d7821119c21e54029816900de067c0dc8f03207a13b435a871b046a37d46db8327011a30a47fa836d1b76370405a85350b4619140e9858705fe0b6455e8db4811b33846d9837501ed002604680071b7233846d98795032e13b424d8db7007a002453f87048013044c0038db907c6065c276836d063200246dd8dc102d2017408c816d191a36c429a80290751065e0048dbb1b82001c6dc83e302d2017408c816d191a36c429a8daf00520e2c3519065074904660048dbb00e204646d98daf04221e540048dbb00e233840298029000e36e4276849b1b6e00f47fc4119805236cc6d7821119c21e54029811905c905b66da83e302d2059c0b08da71b56117c255849e8227001c1ca8db88013001c6dc8197000e36e42768395022636d40038db910be00a46d987951b5e084421f80090245044e0038db907c601746708db31b5e05a46468db1072a30a427683b9071636dc7f6803d0cba350c1c384831b7d00a60038db9022636f4014816d1b820f746dd8197872a30a2089cdb31b5e08443ca8ce1022603cc6da80071b7201741ec83d51b8236ec03c8b4482db05a40038db900ba00a46e083dd1b7640541e98db31b5e08443ca8ce1022603cc6da8c8d0a320e5442f40299b6636bc108879519c2044c0798db5000e36e402e8029168904562838cc28227001c6dc800d02d2044c22f81268227001c6dc800d02d2047422f812a800f08746d781131b7a08646d9821119c21e540068169088a0e046df800704de04547b28da6822b0454003816d1b6a33846d98daf0422044c6de82190f2a11141c08dbf02d2057c6d58e4f027a065a003cdaf022636f410c8ce11b6608440e28fed0cba1aac37d81150f2a11141c08dbf0a36001c71a83651b5610fc1f28672843313dc10c421d87b636ec0898dbd19c208741bd8afe843b044c6de8db31b5e084467087950b0a086208ac1131b7a045410cc08d1b8104566708db31b5e044c6de82110f2a05a42c283df022a0e0421f8dbf0946341a089c34d1b6636bc1088ce10f2a05a410f811306fe0f5c6e0844509da08646d88077044a02dc02d8da704560874038877f1b7614b4224422b82ce0a046da42199b5e33846d9821107ae1e541bf844509da087c6e0834d022608646da822704560a046d38b7100f236ec18f859f01ee14cc38283a88503089c0b48b7916ee058c6d48075169202dc2d685ab088e188a115cdaf00de0f5c670837f1b6608443ca821d80a63eba10ccdaf033e01bc1eb8ce106fe36cc108879500a63ebc1eb8ce106fe36cc6d782110f2a39140b6c1671b4e36cc6d782110f2a09bc0b641c7841e38ea0c1c37f1c7d05ce1c28ab5063a38fc2b4865d0dde0ea20acc1b7028f1a7c332412388be369a089cdb91b5e)) (q (ReplayFast.packedGroup 6 0xefc5b640f1824616d2063cceb14f5019e31d8699036d00fe01f80f112c100fe01f843700cd02f67fe8d2080cf02f40638067048a040407882cd0286283c13186c71e7e19b45884143817a031c03382cd028617ac30187571e7e3e8447f41438bd609147ce40bd818e0b3405e82c701e200fc0808a1b149627bc21b854312290406080829d10a5040616380c7087e050c16e866d0be21e6c809876f01921b640c082451862352c69181010909060614e883c828702f40788908823f0c143ad89f081c333dc64040c7859603c4497403f807e02f6145854a80cf03c4163891c807f152c239861b007e12dc0be8491058e03c42498fbd087e0b34165861f0c2a0bd40338139026602f406389290f362402063c43f01c2047c48b82d31d263c7473b8d8b090a031c01c8f6d0cc619f40308df51e320dd478a845916ea0c9c289875d0696007412d411f85b233cc7498f1d1cee362c37386e500da036c2a880c70db23cfc315862907b216e4413821b054903860d18e40817b3ef45328aa914560b847498f1d1c82362c01c80c705c2091453a8d4a80cf186c23984b702fa019c48c8a1b0f3624a2033c17d00ce02f41698ca51a7e2c4205ec06714960c3c48a406792062aa434e893a80ab068c033403f8a960a2c2a58473058e03c42498fbd007e3a4416582f51d26015432d8cfa80ab10fc0f5821300aa3a3c09c81331c06396c69a80e11f8a33fa02ac1610c9100fe01f84ab0922124c036854b08e60b3402a8053017a047c6ea8e11077a07fc71683c31d923aa474f8eb101ae3afc0ce803b18f2346208fc54b08e6124c24884ab007e015405e843f023e050c6e384851eda198c6f08d191bad050e255854b00aa11cc01f8493092202f408f813f00a610fc16682c7059607ac03983bd03fe38b41e180d10042035c05b820d0302050c50a805300da39dc78d8ef51da63c54242831d033a00ec587418180da3bcc7678f0b1e0a39cc0ce8e2f0909050e061815d060206146c386931cca2b14242411f858e0b2c08f812f05ea000472081ff045502f616382cb01f6036c01c813f00b6047c22f87b905ea060406180bd0d261a4411a8feb00c2050c0d18de51e320f0c1bd8f1483470db42c2893c830301b47638eb702ca375402983bd03fe0f0c06880b7041a3b247548e9f1d623afc18e83db033a03145c240bd82ba068a02ac0bd0a9611cc01f805501b610fc16382cb0d261a445628feb090a349c08f82f519f2362c0ff8b5d1ae902f62a58473095635240ae82750301015621f8589090a3db402a8cf903fe35d40ce8d5880ab162406e805500da33e41de83c31b4235643238d94807f152c239843f03d6161c0ae80bd0d2e1a4c01f8037158a12142c4cd13025e349a2c3c4ab08e606646a4458585c2240a2a8c16502c639da115ce1b1c6208ac71c454b908a03c624580f08a8f27dc61889e881e325dc07882cb12620b3447985471f420904187876f0d9210dc1314547858e247a078c0f112e912561698d7c8643059c190436d85b20b4c48b40f1858e1824078425b8036096a078c51f0a5e125428685f9084e0db42318869180617e4231861f0c2a0a34293829d0de203c47c245459e7e19b22a1cd411f41150610789d88a6f287450f453585b234e228cc5eb0bca292205ec15d0179045e0af81168a1b0ebc712450b87b6412a280c55d1ba1106623c841886a717fc1a944f38abe1de2278c5531b9d128605f8c6886a717941a943e987d22272179c85f05e60f3205ec0bd030112160b18dc2890712dc30c83c888eb01540b383a28227044c534838106fa0de46c94113822611d41c383831b3111d679083891b1d044e0898f2288c31584206834507911176170879285fb0d5c17e445b8ace32a222bc39f081a0f22228ccad0c05112e2b882f6888f15c42f683ea8227044c7964445869601341e6441188222cac2bb8b30882315ac2b88b2888172cbc59b856916691016035805301762ef21fec3b31bd610bc082804f009634b21f8c56b0f223f7a1f6c54f0a9208942ce42c98c6e0b221f5cc070b490fa6236846911310f8603789ca874b013c1a5437383be06aa1b3c7810e3d0d8e2b88ad686c309145c6434d87ae0ff2199c1af0e421b2470584e0866312e42db8fb70a950c4e00583118bae300a187c2d90c090c2e2868b3e81c7158407142fd8be61c5438884f280bb0174673400787ba001a17cc33106d50b8e00e802d02090ae60508332856b013419542a38c6e3fa2140c56b17f109ce16982e1154108ae064830105461aba10fc37b178a351210ec05304223fe210cc0ed0fa907d629d8f830549079e0e7859f057104360868f5c83a718cc0b641c58bc6336c67e85dc8373155c82f4197806207840f3822502fd064626b800a82e71574609416d8c1630b20b4c7ef1f1e1f420a2c5910b1d04ae2f585e514960a2c45541258822169a079c56501e5048e2b2820104160b1c3cc83cc823b10341e84119913e22b2089ca69070a366a07cc4cf099614c207bc141054612241cf87ec81eb07d437a826081e7178c68a40d38ad2169204bc56309d502466ef8c3103a202363428144805307346ef4011897a2042007c55903ba153a005c3b316d900264358cb305ba0b8443f4007863a3242001c3ad1b9900066d78ce5000e000405c8ce1001200a40018c9907b2) (ReplayFast.packedGroup 6 0x1e1617689328f0328c43bfc22d10051de6116830318da2a523b4c5eb0c021d7c32a87590e66303425e877d0ad6319c6ed82e10d251d964998937050224f2343c6030ec61bb43ab86d1103e24dc3b2868712451d9634f827315951a1e2f586f319da0b4c6998687060503764858931123e17ac16982450c061d643ab86d90da23cd424a80dd1a651d86139898e8de71bcc41c42ed8ad60bb230cc6190c36080a3adc57705d91c5e38b88f88ea324344bd88db12aa24cc49084690de506ae0ec81aa8e9b18dc3ed474b88d225523a0c46911491cee23489068e370b1c5ac438b916e21cc16e888e81bb0e2c13c816301ba371435146638422359a31dc1490bb626ea0a4c14d091102de163802f0036198c31d81d5029202da38cc9bb16b1115622a8a668e23179c38846f584962b8a378c6f514a50b8e2ed824f0de1093612682e28e2317a42f58a428dd3130c221c6e908851c1616e8c348dfb0b743bd46f595662c7c4ea8a870de7073467645f98c1e17e44a146e988662042372c69d15091b0e07581048d6b0944571427f8ac6082a090c27f0242049a356c417081202da04fc09f00f906a60d4854c813f027c5f642ef85de0bc405b46a9893e05d424442b587920ad41e646a788d22b2234fc46911511a5e0bd80b686830d041e446919f9a1ba440142839a0a0a0a342c8310fa110a630785f8861310a418445458a8a1a44342894511da2a9c46942818eae3cfc3ac873305022fac61a469581d20412342c94b0d221a143af8945031e117416180ad0aca357c4a4469396aa1692348c18f15be28fc2f58545141208fc6f489c31f3a02b4576843b103d1516148845d920a253c49583c593e215143ab41a382f62d620c7c94d018f068c063845d08ca250c1e2818f1fe1031e0d1845d129e250c06384651256047c0be8ff088bb24144a7869d12350cc60e48330834725040d18af315ba2bbc51e8a790be20b8434886dd08b91a463ba86270ece30d42b38ae503022baa22ec2e10be230c46ef814103922b642458313159e2bac2108c35097a0d843b741a3928211740d1848b1285117648d845d129d1a26267800a88bb24144a582e11f4e159c7cb87571e7e179422e8c35128e06044a44687845a1cea342c60313e217ac51f4273845a31b2063c0c7144e031c1398a62818f031c1698ceb147d0b8e171826c83472534234893e802b00540d14075802a01d2216c0150859096e00a825a861700541854219802a0862184c0150611071600a81c4828b00540a2467d802a388233cc015194d19ce00a8b428cc700545a84657802a3402175c01505d5192600a8cda882b005420a4647802a335a322c015160d18ee00a8b188c5700546464609802a2f3a302c015168902de00a80b68067005401945f9858a178c0b945cb9bd223b22dfc43106c116ae2b38e1e8b33104c2ae84b71172033c7f9807d003e3d8a2c7c5650fbd162e03d8bfa8b130054601814f0766154c15b830b0a9a2d1420b8587810a0f320eec1dd13c6003a2c2c4451f0115462a882b7180515462ab83b3001615342678b488a971d145dc4543846a1c1211cc56107a1025605d8b7d047202547a941279502049a28cc4c30f090d7618d8d3a802b1e3414c80148593155c164410b8ad22ee202dcfed0cba350a010c3d706b900563c6828b0029005e2f3856908a1005600a87b5052a1eac2a18519002e0084085805b027e05f43d88bef05ba1f322a1c29d0f8d146623c87ba8a2710842f9833f1c110ede25d835709be30f425442899af20edc6c0417189762eaa077c86901de31940b8828889cf15242a782251b2d01d603a876089af17a428c442d885e10b4019411d8aca0472255c06f00e23bea0b7c16f096d123630187590e6611440f6853a890b179c2b4880508b22054228875f0d5e195406685a488b3179c5b2441b883616d2208caf51629102e16582cd024624e44c989250f3a23ea0e8c19f042e07421b6c6571a52057c68b41a380ee139a02ac055034624a2196cfa317c22c9a187c87b08d221ba12dc2f5160e2d62115c34119e1030e01c80c30a35076e208840a830b0cb43b3407d879a01f41e44123830a048c115898703b625fc0c2825b097a263427883b312d1096e0ed897f067e00fc4ae8421059a23f4163892704820db4704422b83b625fc0c2803f12ba108416688fd058e249c12085f30976193c38f852d184625320edc525030b00fc4ae836d12ea25a44c8830f129a00fc4ae8421059a23f4163892704820b2c49d818512fe0cfc12d8e090c4212e425e898d0766002c0dc81ff0ace0f344ca83f507d506163e387cb030a12e40ed822b1319076e1a482c70a1a188408083b300160f340ed81d700661054217814b1805061601f895d13220c3c4a68421059a23f416389270482188432785bf0e861cbc0c2898d099604041d981b9079a159c3cf418593221e140c2430f807e257421082cd11fa0b1c493824112ea25a41b6845912fe0d1428a830f08c2038c4c385bf073e1c644c644598c360b2c166803f12ba0b1c493836d084223f412087c70f9624ec4288a7d031a062424680b7132a0b646aa84b9097a26340eb800a86db17bc4ca430f868a12e404b427583b6135c0d5425b85b22652115c4bd098625fc0c2c517130d06061d98dcc8287159c0dc41238a5a2532080c1ff18d6))) (q (q (ReplayFast.packedGroup 6 0x18043af8655002e083c0d182ed1312042c472427195ce24f200bc1f90af2037400b8563041e068c176898905720cb2107c0111262122c49742098e2e1f4450b41f98a4a005e42485eb041218043b186ed0ebe19543ac87330d6e1c843ab80171fbe0ce4107829f08d6091410280dd03460bb447281f91251083e1878209909217ac1078de30a5a0822107c5eb0c021d643908fe5053e201a00bc849002e3cec3af8011007e17ac6f1835b01ba09c42968565041d0d6e14f8f3b0bd6378c3af803f11da159429688fb1a6215a429088f6853f3cec3ab85eb0431005e4998011007e17ac14f80dd061e157c29686010eb21d7c3908d311fca005a187c9390ed224f214fc5eb0c021d5c4758219847e11aa107c1a305da411469841a393261d6c4c24017953a2a82008c84d002e00440d1857901ba1c44300875f0caa0a7c187852504321c44300875f0caa083c43a84210c021d5c38a8f98861f0a7c2bc80dd0e2218043af872f0eb21ccc0d180110ac6149429b8a3914762c9c15cc1c909c50a7e2bc80dd0e2218043ab87150eb21c840d18011120a3f9452090331499086651c89a1021628ea0d1c011002e3cec3af81a30af2037410c8841053e256c28c8956853f3cec3ab87150ebe1cbc0d288bb05da26220d2c4210bd6069210cc579053e03740d1801110823cec16685630ebe1cbc10181c90432256c22c89568433213c10c884a853f15e406e81a30bfe004429842718eae3cfc3ac8733018e253c37a89468347149400b81a30af203742f580110de608241388751085225b2138c5ff08fe275c19c82710c66104c214830f0a023fc40b7891d07560ae430442718aba178c48f89610c1e0b14585811319e20dba104c5f9018d068e2bc80171e761d6436c85ff002211fc166855f041234bc105882f0112178c1668173123e258412581a30019004600b80110af2037438886010ebe19542968271121e2334085891284e314b42bc80dd0e2218043af8011059a1594294890f12260704486420f948a290c08589a28023004442141c18ad234c2008c017002203742968f3b0ebe1954427884b0216116441c81c90dbd004621085210a52070443380111161070626188111075005e58186010eb21c8400b81c1144e3f945168517144e28a458186010ebe1cbc51782190a4a28ca0e0c5ff0382037414f41c191122c0c30080170eae1c543af872f1122221c21081a5898600941ab84ff04e20f1a00bc521090a28a42108375160618043af86550e5e28bc261835b004a14b451984590ad2005c069820f034a13f406681c11b221aaa242c52106ea2c0c300875f0caa1cbc3ac87330a5a12145518aa5098615a47ec801701a613ec1ea8d45019a3d42242c52d160614a449a86010eb2130c449888f084212122bcc5ff053d12161b0848486b7130c2bc835b09f515ee261857b1a7916ae5208de91345162e4be88e1066623ea2a2c5ab0b6914de48989070432243a28cc6550e5e15a410c8bb911a902de17a809a804f009c05b450f8bfe1512063c5ff018d12b63068a88883718cc20d436b819a296a164c60b05910c3e2098c3883bb0b1c0ee421d818a087210fc03d043d017e01d805e85f7032472642bd99de19ca117c2bd0cf908662f98518840b23ac47d82ed11fd07a63198a5881bb0a5428e80dc838b15946fc40dd81ba07140068291050a145c2ff81e90aca092c30782cd01e618e42458205003e022402782fa840b0414074849316b107a626b86030eae3cfc187800d0496307c166884f0eca07a40d18909109a0bb442941e98aca022410541a3820a00bc07481a30cf9071614885210a3a037414282cd0a2e178c2ff856519d21b7c105824d03d2372c04480b1016a088c1b585fb045e09b41028105043200bc1a58cfd038a1d7464084810d1e122c70b422f8bf61764117864886d717fc142856519d2151416686df041609340e481e9016a02242ff83e909ae18043ac86d908fe159416684ad04da041401780ed06960dac08983bd1bd624744848d2f1bbe09145598789158112b611e86490a1a0024152891c861f135c2ff87410d3e0c3c64e8705162d037628b851d050a0372235c4bd103e0a06218864e81bb037452f85ff12fa14842a28de31315037614280dc845f0da428740dd852a037429085ff0a8a13b4117846b10a60a4426b86010ef221dc3af86550ad60a045168bb9134907e679b822d07ea0c0c16884ad03922f642c581f888d7135c23588a91142228c14089f0845f17fc2a285370522135c34e86010ec61bb411787270d3a1b9419f84d70d0d14de29b869d88d622a4440886f10b22284451824505c207342b584bd03e914de14886f081bb0a5406e422f9f2e1d6439985e50efa15ac6338537133e2fe41178c0d045a073435740dd81ba14842ff85450d3a0a4423688531f2e1d64390878d0ef33e5c3b186ed0bca1de414088df04e624da3bccf970ec61bb43c289d104e62ab234ec46d05221a72393ca210f02269a372c5370efa1b92378c6f110fa17ac30087590ec61c9c37689e10ef22b0234ec48b0d391e364888fe512191c9e3908fe48d3b242448e869d0bd61bc46f1898e81bb0a5429085ff090217ec2f184ed12c2183421380dd058a092c39385dd1a06140c23140dd852203723c4c6010eb212f44eb84311719046623284b70231) (ReplayFast.packedGroup 6 0x114402589de88a300440c68d2d108909c61e881130792012c138885e86a30a5c1a88530889b178c135832c86a30a5c14882950c72178c276844d058a0d42226c89b09020bd402a8ee31dfe3b4c6c5843d8422066c0e18fed0cba3462187c2f500aa096a0ddc43d03760c3a21ecf111b060e0478a44358b5210ae1f983ec884300444b442b987d20ae21fcc48b10bd06ee1c383791b0902ce05a80b2836b06d400281ba87ef1354172c19705c90f2e05080a30b39054e249848b02a50f1e00881db165e2ae43e88a5483c3155c5b681e10a910e76206855707a10dbe31c832c86a30d444ba435b802225d21a8c32d00210416082834f81d21c621a2c66f079503ce31780f2867b0f2c7bc81a2865b182c54442b99e3a362c1bf8f1884b70ae46c5417b82f6096a0a9c15316b10c3e6c5837b1e310c26592856b16390bb66398a110a710b961d88b6c85bf2d34301412d825a11ba15ccf1d070a3c5214fc5030899068e14f81a306f60e1478b429f9e26360c1bf8f1084e310ac184803284873fec0e182111e1d068e6c283771b1105be0d1816e8437358c1bc8d60828f051c33a41e1844a0782102c2051ad10866062823b05be146a104c8a715f6119c575402f805e007c08242059dd20dec77641f9807200dc00041a386a2068a0f4c56b07d506960cd8dd31bf9068e3c58af0831b013c1d2802f020905be1a78aec81fb05bc41640dd8e421ccc7ef8bcb18e5019e2f280278ad61232008c0271222009c07e81a300220a54013890300ce03f400880dd065a069448987ad0e76241c3d488cd120a17a4116847708a21f4c32983f707f215bc0c640dd804e019c06e873b0c0e1d7c29485170e5e14dc48240dd804e019c2f080fd03d2144426b86030eae241c4738901121e108406e41a58a4a019e008829500ce009c4864067804e03f40d180fd004e00440d280670eb21d8c39086ed1fbe0ce419f890508f210341ce852d0a420cbc241817d12062334183858a834b009c0d285e9120d069601380fd0aca07ac25e8603103e3d1c3ac875706720124364873308760cfc19e846b11ce1ea40e589050486115c0d2418d82c22c0207ec027121503762618d3680cf180c2f485ab13d9009e07e80270bd6180c3b186ed01ba019c46f87611315019e292835b00cd047e170876681fb0d6c0f5802711f2019c26d80dd01fa063408f8922831b17ac30187630dda1d6436c8e0d047e3e7402282d31e6a1504181411f8f8217ac30187630dda1d5c3688f3f0eb21b242f0823f03d2262c4c7847105ba1f446368c0b1efa0c142ba85730462057c0d082e481fb009c4b840dd804e24da033c027126e25ec2f586030eb223e411f8f9d01fa38340d687c10eae1b4413d8f3f0e42011421d84df00c612fc31f86a3131e1f447fd8f7c804f0044033821b004e063414a85eb0c061d5c79f87590d6e047c5df88e501ba305c0fc411f887e047c47d418d80220a54033821b004e063410285eb0c061d5c79f8209177e083e245896a8413019c10d8027031a17ac30187571e7e10fc08f85170411047e2f586030ec61bb43ab86d11e7e1d643648f8b01fa1f0c4c982dd18da047c3e88c0b0afe15f438042058aca00fc10785e10bfe18e43f1418d80220a54013821b0bd6180c3ab8f3f031a25f45df8980831b17ac301875708d610d411f8204804f14940338011004e09c410c40278aba17ac10d86030ec61bb43ab8f3f00ce0044013818d08e63fc43198413091605f4342830505a62a0a0c6c02700ce086c01f855d041d009e00880670aba0a7c23981e91fe218cc209848b0b8e124c248818d0b6a198438d802702a50a7e0088219852a23cc10c896c84e311cc319848b0b31086e10d85eb0c061d5c79f82711271086e2ae89310c66104c2da8567195224f2033c011052a019a107c5eb0c061d6436c8d2f123d06965f28c7317b2086c3584067841e019c14f81a508da11a450341a58a2a069214fc0670bd6180c3ac86c9086e3e2a033c20f00ce145c0d2c5eb0c061d5c38a875f0e5e14a447788ed034a23da033c20f05da0ae4008829f065a145c2f586030eb21b247c58e0d00ce0374187432d88f214541a28461081a0cb2033c0fd008a17ac30187570da208fc13d84db0866204401284c709921efc033430f8bd6180c3ab87150ebe1cbc4ad894b034a261206ec5eb0c061d5c368823f04f61d8c376875f0caa1d6435b8c17060e2ee41168f37019615bc2b680dd0ca50bb6479820f0bd6180c3ac86c91f161d5c28b896f098610cc409429f8a4a083e14f820f05da11a450542ed8bd610d2107c20f0e950b6e23686a6853f0ae416d829f11ea17ac301875913ae0ce410287330c66104c2ae85450a010a7e14f830f12fa0bb44c0430f8bd6180c3ab8f3f0c66104c2ae868513010b6e479829f12d907e62f586030ec61bb43af865511961e8c1838bb9045a07e479b410f85b6043c13c42b9861e14a428b85eb0c061d5c38a875f0e5e0ae2187c30f06b70a54008432d865e0e72187c5eb0c061d64499881f08760c3a10cc5eb0c0608643ab430f887a23aa15cc92b125a069449a4011802211a4423884309162112107c5eb0c061d643648f8b0872207a0fcc303019615bc2b680dd85b62c0200bc80d1b2219ea008c01701ba00440d1c48b121103764858017909a17ac2bc80dd03f2)) (q (ReplayFast.packedGroup 6 0x18e14b829501da2324148829700c603b402e85290a2e038c14a8895144a0bd42658555016a051c086822d0dd635dc77e837f129904364ed857104b503b605980ed0522017428b8b4d0c061d8c3768063099615540718295021a051e166827f077e10d2086c055031d03b61488295112e02ce14881a300c70a5c031899100c60a544638291052a017407184cb04960dcc006804f04960b1407680b305ed03b6006804f04960b1435d85670b52195c19480e901a705ec15d406380ba038c006804f0522132c1258373015a1aec28b8297052a018c08680d301da03a46018b10821b0a4414b829500ba145c07180ad001a132c125837300c604340a3818d17721d0c79f87d104b629520c6c291052e017428b80e3015a0034265824b06e60a5403188e2828f15c44c3410d85220a5c14a805d0a2e038c056800d0996092c1b98063127502ce16886950575018e02786bb169a180c3b186ed00c624f4059824b058a03a415d82d1031d034e017803280c7013c12582c50d76034c5a680630c061d8c376804f04960b142b385710b52195c07482bb05a20c0c11688dc80c7013c12582c50d76018c069c2f705a20aec07480b3868600ca031c571126901761488297031a018c00881db01a6289402e8b3116562c845618a5d166e2a5c26185ed198e1dec3b786d906c2125420f80f716190176148829700c600440698a2505ea06340ed80af00ba0dd412e80b303d63b540868147158d04360c6829100c6004414b81db01a60bd451280af00ba02cc76a81eb06ea097408681479e023b946c682310076051c030410d852e0a4412e8abf15722ac42f6877b1e0208cc6c640b3802228940ed80b302a606a40dd81bd13b62ca40e6826a81a70634148806300220a5c0ed8295049e1b7c0e480d316622cac5908ac314ba2cdc2f686fc81a70a4414b829500ba0634031824f0dbe07240f5801103b60dd412e810d166a2cbc41b8b25106a2b1c53084c317f21f742fa87350e661c8c369872d0e8a310c2bd84fb09fa034c2d3804906360f5c0cd823103661a647f08dd90e3a0084123810e821b0a4414b8295031a018c12786df039200440ed826704d209ac086826d85ba2452086c5ed021909ae52a8b290be21bf2134cb1d163629442618bbf1f92376a133c2a100222afc55c8ab10f1e1dbc3b987210e6619546218b2701a62d542d3424f8022231400888c9049e092212dc87b08e21dcc32a8bb910c5093e0088987131a24544718bbf1efe042a124c011127506f654689b30ae21d9c7bf8bb883532ae45588a35137a29bc2b887671aa209143b787730db2195455b82a4831f0c0c116886480c7063c0c68291052e0a5403181a9130e26545128559059a26442f687670ede1b640de89271a5e21ea0dec721156212ec0de903a8353018c2ac82cd031e06341488295169a092430187590eae1c8436c824f03522214697891683532acc0d484bb050240ea127cabb151e34bc52b4249831e0a44124824f0ae2015417b424f852206340c784550ded092614882490dee0b6416e8a22849328cc6ab8a6c80c70a5c0c7818d00ba0a4414a8062837717b43b385710ede1dcc32a87210b4e06ec25d903b037a08b44d985bf135106f651a85bf14dd06ee4e98bb9156106a65388245146d018e031896912ea155c1d9840d00fa02841e581a880c721140d188b71312018c45783391811068e02a86f682ef340c5ac81770575063e02e8295052e0a44006824b058a178c1b78105009e012c1ce418d8a4201720bfc011157e28d44de802914dd054e00889e515322cdc5638a6119c60922059c01102fe02cc59089d314a22c945588bff0fa103ae3a088c480bb0a5c02e8530816b30a4548854881672ac452882dd1649026e05a80b3103901761488297052a0d4402e80eb0136054a0bfc3091641054e1a2847e813711fc00680550bc6004404d8267094a0cb204dc011099e003417a809b0bf6178c14940eb80ba0d441488297052a03aa086c8c102261dec45a40eb84d609a42f1818d08fe03ac17a818f00aa026c14f81a3095e1a3c2268011077604344b440eb88fe09ac134834f02a501761a88291052e0a54075800d09da06f42ed824f04ce0174008818f00aa0bd417281bb08420fe40a8405d8bb2173c2ed818f00aa0bd427685e30aae3ec412d820b0112192402e817f0a0e06ea02ec5cf0786017417182b884b7155c17a80550136096c27341bd801a0bd40c7805509da178c13682cd037a004413882e592d214341a5804d09160fa47718eff1da606946f24271813606ec281850907de0be419e85dc837b0bd40c78055013613b426782e504b637340f08505037a007419581ba84b7063c02a82f50766096c236896884b73b8c77f8ed30422066c0e18dd31bca0ef41df825a81d70d4414a8297052203aa089c8c1118a15ac46440eb84d2178c075811305ea063c02a809b031a06ec28185090d86012c2ee802f04e20c3c596833d884e25a2187c18f00aa0bd40c6830f067a122c1f4427187fa25a2089c01107fa2112075c26b049a09a42f18c1f08a225340c680eb07ea09c40894345891625a2089c8c1118a22d4464811307e109c60c6894d01d6183c2ab8f4c82270cfc45a40eb8c1e044c281850904e21b0c07585570aca012c1a28a0288a3004405684cf08ba183c0c6855704e2) (ReplayFast.packedGroup 6 0xfdc04d417f90be0bcc1e74177a09e40ea0bac4890931052e2ab817a828f0ecc7c08d2d03c200744ef411d8bca1362087c60b037902d60448347023900ae2b580b480330064015814681670ec41a0409b8766155c2c2408d8ad630d40f480b30edd01d60d18cc4804f00340138011029601d4046809b004e00440568de90bd6180c3ab8f3f02fe234204dc5eb0c061d8c37687571e7e23ac47f88fb18da1f44238822d0ace23dc5f388ca811b009c03a88e71bd2004405688cc80eb052c03a810f02ee009c2f586030eae1b4479f87590db21c1c11f81eb0022155c299805502ea063c04d8d2f007e02320c7c66d125105d62f586030eae3cfc49e891902ea388a0bbc02700aa1bdc48b410f80ea07ac013814b002214cc35086030eb21d5c3b186d91e7e1b44376810f02ee23a479a849505a634cc1228d23060a0c0c02b819f042e03241f088ff11f615cc3e84177802228144fb854713fe08e40a08310821f009c35086030eae3cfc4f489f51f42279a03ac0270296004403a86030eae3cfc0878de9133e23340bb817f8cda23920bbc9bf135a26e40bac4cf0471043e0a5802700ea180c3b186ed0eb20044087817513fe009c02a88fb170e232a0bac6d911d6026c4fc899904e627ea087c9e913ea27cc4f3877f132d023648e89511e6a1254699810f03a2036c046414b82962584013814b00220ecc2788b4d0c061d5c79f87590db205dc0ba817f00222aac485809b125105fe0bf866d121505fe01389308297009c008817f169a052a0bfc4130c66155c2c685b48297009c0088633082605dc06386030eae3cfc01380110aae24bc484868512d5031e7c384130c66155c1d980c71f020f34026808703fe16d4189830b029605120bbc17712ee05dc12788d880eb17942f580750d4105de296817f0a3a05da0bfc413004e004426d89410aae0ecc7c0844509aa09344a74177804e00440da84130aae136c24583b31f020f3403e8339088a01347f9841b09aa3fc42b3824d08ca181c3ac87570e421c540bf9037036503762b380dc804f009c14c885282eb029400740c78aca0ecc25685c50b8612240dc81750b2205143568bfc80eb37a44d5402793e205dc01382cb0ebe15946af80c700ea063c4b940758c1e0b2c2b28fa90dc213cc69881d5010e159c419840916160bac2e3863500ea0aea063c18f004e0b2c4f8875f0aca05dc6af87590e4225cc165856509b634c42b38833081e3f94063418f82ee009c16589f10ebe15946af818f0532213a0c7c2cb0aca104c0c7417782ee06a614c884c804f0bfc0bb81a903ba0a8400689f10ebe19543ac87330e42009c46f88e1097a3dd42b58bd10d26376a013c9f10eb21c842f28aa711f223ec25e80271ee9077600689f10eae3cfc2f2824904960b840ee88df186a23820d4c1a904b507764f887590db22a9c47c802911cd06a62ae8232801f0ecc00781dd0bae06a20bbc17704b70bfc535424f954e23ca0bbc60b0aae05dc7f385c3049a091e14c884482ef091c0bb84cf059206d4126c45b0371092e4678aa711d108e64f887590db23e946ef8567039232220bbc2390592155c15185c302ee06d60da88f084730b2412484db049638346f4897904721c4c467424b91ee23a438988fa8493233455388e6848f155c11942398aae2384119c41308b60aba0f3c1c903cd08c601f82ce83cf159c6f641bd899e19e20ddc79d05b20cc20dacde911ad06ce5069033142506ae26981aa82430b1c205411b82360482080c4cb020106ae12b81aa835316242a841a386f632d20c7c8330ace34c20c6c46914e5061e1288283057503be0778dee82ff27144ee82fd138505ee1d9842b037105de1d981b907da0f2c1f3807c82db18cc6f3415382a6291c2f98a5482a717d42fb8af6828f0d2c688410d9a1a2bca082c52d0695027e04f8d4c81db00cc1da830a81c711a42368acc81c30ecc0a840d38ae22ee205ac5a501670fd406e409f8bae33d204dc495005e3cd2006c2850522026c006805481370a5414b8851052a1bdc4294063839217c46ef86dd00bb1dd4314402f83920504189400d80c60034162805d0abe082c025824b183e0a54148802f0d2a034a031c063052a0a4404f80b304960b140f3824d013502ce04f82c500ba178c2d6816c813f0174214829705220a5402e80630a5a0d6c16285e303a6154c16285e3016625842a983b3095a16cc04f40b3801a0b141258177005e120407085491376061c5ac40638a3a017614b829100c6004402e829511890176148829700c600444ca825d00ba136c14880b505ea0a5c0318011144a02cc05781db1daa0a5407181eb036a1a647f68563049203b43b3876f0db21ccc78084e31dca08a40e48b2709f23cd454940e3802228940a9810501c61d9c3ba86ed060608b4086410580222afc51a817f0ad617c439e40e3802229541e389db05ba2ffa05ac295052e0a4403180111192003412582c50522018c14a8297016602d402780e281db004445e40e380221a5415d8f7105a2072407187670ede1ccc59388c0816b018c1488011052e02d4136805d001a0a54162824d00c60a4414b80b3049603b413f804b020903b600881db14061a5402580e30bda0fac1fa823881c700444c340b58522018c0088297127502ce28b805c80c70a5c14a8063118a018c14a80b3118d)))) (q (q (q (ReplayFast.packedGroup 6 0x7c2458028803f00442958153130e14b42ae8029082616d42b3898d09860bb439a87310e5a1dcc27d862502190016002851d07560ecc2ae81cf04d500162ae800504b20f32002c1d50aba0014306862305660ab4158801f011601f400e8413081216bc24485d70c1a06e472a80b10d19007e2ae80050c1a188c15984890b9a0ac420b852d0569001603b855d0b8a052400283cd079e104c20b86ad002a0834683843f0b42147424d801f184e324c6438c471906066c0498022803f007c62b8b8318a6308428586690c81007e00f803509422e4201ac19b006a1a8c35f802320862e7201ad0650cd6142c3208b94803f310461b8c3307be4132002c5c509120adc0a481d5010a104c204841713be0f0c00a801f006a341c00281950532064a002c43f0b2e001460e8c0f1802304437c8c04800b16842cb810518fe324c5ab8c4719060dec0024105820a326c5b18cc9197a314c0b0807107ba0872082c0c9030604145a5821f186d060e5af8cb9195e325c62783df00e2058410e41058192041466a821f16e5041602c86f907be315c6258071025102162e285e30912053c71681d5056e01dc2ae85a100fa0f2405080b9019e02142da807f020a14cc0ef80330632060c0ec820700a6030c5d48bb5175a2edc5d9837f042601c41ea81610d05081e5b58b5716b62d9c5b1807107aa016409441d98cba199437786c5074e321c3388c9e83072e8c5a38c151832304401c81830a860e9a082c1e3006204120eac55d058e076431d81f5040e082c101808703aa005435685b484d716d412cc413005107d6319802883b30b1c2ae860d090e0eac0fa81d90c4507d616385c713763ffc7b8862b010e07d20ecc259075e01e42ae82c70416186404481d9006509661d783ab090e0b1c2ae802d0036096415e89bb1ee237e431541f5858e157410541038ab6178439f40e9903e23e2025c04b01d2040a0f4c42f1c8507964ae8357129906c61ac84c509f506b616c82f682830fcc2cf41298ce20bec35e411b8d52125a080c44f08f903de28e8c28814b10340144097894600a204ac1f30331018e1438128805f0ecc2ab82e1005e159c031854c812731bc285405184820b642f685770986331c0fa876f0db22e3429a841f01ed00a6014809512e500a6014856712ee25842b8856b12de06044b8402984e600a44b6802712ea014414d893080a300a44b6809312e212f44bb827312161f443b7877100a21b6446c80a5059a0b1c01f88f3123e254c11f87371a12050404b40a592ee09cc48587d100a223642f8802912da024c4b882dd0ef6072436a409384e600a44b6802712ea25dc4b080a5121618342ab802f123e003c46c876b12621f44028c76f0d9200a44b6827312161fd4049402f8be20b84313876f0db2377c0178c30805309cc48589770be2258430685e10ac2040408d89750b1e18c446c8fe9123e0b8402886270ede1b646ef8c31005207240a0831312e101464b089770ace06f44b8856b00a1046e08085610bc225dc139890b12c206b4170891f0e7e25cc08d85670ad606f44b8411b92ee046c83141ad84e6242c4bb8f9302371ddc4bb410192ee09cc485896112620b742938975002206f42b382f681af08b4410409784e6242c2fb8961083e16ec2118425180612244b8839f0a721cd439c86cb0da61bb436e8273121608fc16582c71262247c16987ef092a3e2c274827b060a06c40d68b9303c9025604a8273004e14ac4ba40958a4a25b2049c00d11e5014629289728087149c02880430bc2048c385405180a2132c02185630bc2024c7b7801119520a2c42940938a2e014426585250086158c2f08623059607a400840518a4e14a429285170086158c2f08349012e0d0c7e18623007e0b2c1638c7700a204040ff83bf078602540088647099a00cc06b8093023607a614581e8823702bc1a986030eae3cfc08d8ad115361e1c0c6411b89563ccc7878ee11e5e3cc4066831f1b4a3bc41bf8b9e8127188c1658011007e024a04ac5e10ac6010c3118527024501462f085630086188c16585270a4a014404a824904d5025602885270bc2158c021862305960b1c09180550dee25aa028c5290bc2158c0218623007e149c0288093851611fa028c5e10ac6010c311803f0a4e14a4292805105160fa2028c26f0402072404b85171f860d0c1a4852703d6178426d828b0502024c0d9803301ae046c0288de11bae33e46ee82111909014613a827f00a239cc04a8d8085030a046eb819b1bb90a0613a819b04ff06646ac4275833235a2139c28b108d09ae00881228127213c428884b08b22132021c5630ba6182c2e485d10baa185428b8525015e09ac0218093077e082a076c14f01d909c631b82c317e509b62b5862484d7178427586130bb905c6424802710a101961f286968027179c0b88804800b0f7c27b80650046004c0028df706bd09a62ab807c84cf17c413b8cbf1f25096e0e6872903950956199854a84a71914160424f83f2146a126c21109f105de0bb878e81bb104c319855d01ba16d2125c63717e5092628b817b899615840bd424586ee0d3211cc8af10e20b7444642339d7e3b1c1bd8d48842f006c12a832a83d3213c429857110950776197837118ee0f220dec4cb037106d604380d48367094c13a40a38aae028c1d6840700f9068e1b3903a831f) (ReplayFast.packedGroup 6 0x298a0c8c61301da18840c8862d129506462b288d304aa15ac2ab8948830f0a6c076414d8ac22512093c51f01d9047629580ed801a23b44a6811d005203b44a2894f004e37a40fb875f0caa1d6446989490aca00ac06e894a823b253408e81270a1e0a1c0c3894d024e00344a5814d129e23b4495891b0f2e1e740d681e7128d05364a6811d128a00340a64187823a2514093894d001a155c03b8941001e05362e588d2824f04744a2894d004e04744a681270052234c0638940824f07dc3ac800d128a0ccc476411d8a4a132c28b814b1281040e39a8771189103be46b88f11bd2258a041c083020503a67138018811703640c8402d83ee0b7a011c5ed0ae212ec392872f1886093427e40038a42145c30685fd0046155c0018689076600b40a682f1055a171424f8f4d056900b61458def03f607a4601402381de17fc28b800503ee1d642fe8733004603a41458def03f611fc0c388290c3e20e40e4860d0052123c7218127005a006c10b842f0972078c24480a1073e022c29f8c5912920cfc4bd40e98a2e07dc3ac87630dda0b44145883900460814574811d040e0ccc074833f13f9081e559877d1559081647d8de912f907ee1458d051bdd03be2fe87e905d203ba0fbc60713e207dc56886030bd2179c2908af883ef27c410789f1051622ba095c16107b2032c173867f025504a62e185e11c2901a6034812883bf01a458041d980d2230a0eac06908e906c60348fd6832b01a45c2419380d241520c8c0690e01063e03483c0831b01a4328415580d240f2095c0690745040e034864a81e701a432140c380d23eca054c0690ea901c60d7881680df0c54061406d8be21d22035c991131a15ac4ca4047808e01a605480690eb2180c2f387bf0c0e27c42368521101d01a603587b700e201a4007800d03a901ae079806d0d6e01c4081806b00de1e8401481fb17d200343f288fb000a104c296818e81e71e8403581030d6e01bc5f485250f8501b636c86b7020601b4035806f0fae2fa440c8823000a209415487f680e301c405487c117ca1cd436b86030c0e008c014848b025501c63e080a900e21cd436b89f10c06181c41285e70f7e02a428a846d101d01c60c687bf00e203cc0aa40718f8602a403885b70b7a180c3ac86d90a4a040c0378825199e1fdc002881880e301c4037853e831b01c403784c30a7d040e0ca80a9004e040c05482df015227c40aac5171049040e3d9875902aa040c0c68191001a1b640c981b083ab1e9436c84e90f5d06c600285950fcd064605480931031063605480931045040e0c681030f8506360c6800d0eb21b64274852511f5063629287fc82ab1ecc0ca80a9004e1d64399807100de055429e88250e6601bc593818c82ab1f040368155032200340d841918152009c3ac86d909d2064405480270f7a168412441cf8a2e052a0c8c8190fe60b0c0c841b18152009c3f384cb0b42145c0a587e4832b0a1c3d94193812602a20c8c24b0051063628b87be81e702a4038806f0e9e27c2071c28f107502a605487ad051a1f22054c00d0f4a02a43d980e30f4201ac03780f3031a1c0c3f7418d845a1f0c0d785250f7903ce07187a1001a1e9411f87c900d601bc07a81af0a4e1ef2071c7b70f9e02a43d980e300d2003c3d780f300da01bc15486dd0eea32ec3df851f0f91060e063802881e71f0c29587c881c7060c07187c90f821f0c07986db0e622f9429187bc81c7060c07187c081e702a4036806f0f5e0aa43d940e380e201bc29e87390dba06343e480e301521fc440084e901e61f820c6c07100de14f439887730e721b743e4806d05522efc3f5828f1079060e07182c70f9215940b740e398a212ca054c29b0f91029e5db8ba90b462eea03cc55d110501de03b8079014e02a40f840b7840a086c1c383811dcd019e19f83b68047008c2348950804717fc05b8209016e00a40c184bd15a227c43a987590ebe195401180e30056019c2b289c0804717fc1f48465082600143a680230ded060e05b8ad105b6149462280e2816f11a4294895512be32544ac40b197820a22004c183001218bc2ef87e31082147c05b884b01621e3a05bc841117e221445484bb0482144a01fc0b10ecd00262ef862f0fc6159401f87d9051a0a6c00480b683072104295886105360a3428f885710aa21740c1871f1e7e11c44324183867e40ec28f885c82df1f6401441658a56252a0a9c5f3036105360028550803f179c00f41498c1e1daa0a2c1631b3d000e2c98002802f203c00b41318336090a086c1051289016e01d805b0499041629380ed929e253428b852513e21d5c79f89410d0205bc65440178196005a058c4bb0ae21dbc3b887730e421cb432a903b09520ddc2d2409f8bea15c416e8ae0808f06bc25e8241039a3f3415586cf0d9a1b1c02386b90e6213d40fd81f70a7614fc59d80bf04420f740b2904681270a1c0134085858e1ad203ec2eb05de0042011ca9b15a20b640c6401f8bda17cc57e400583ea14940028023003d00d60988d4e804715741d9809f062606442a680ed029a16440a286ad0b0d007e28e801f03aa157412c8d0f00f9007e002855d00f20ebc2438035003e007412b89af0046094a01ac55d0b9e0b0428e8023828209aa00fc005090e008c28e801e8047187c2e38f70803f0cdc306855d066a0e7c39f85dd04a2)) (q (ReplayFast.packedGroup 6 0x1940758119168208b40b58063162d012e1df8b6716de178c21b8d45167a40d4084804b02260554073836c80cb187c30b85df0c3a10fc22081191aa62d04067816b009f0054101404196de2d2c5a780730002170430f86170bbe18742e2820b167207cc6e9885b1aa6093425b826f025a38a2010c08f002e0e4c003806d169e2d8c27b800116d60f5c1cc852116960ce403980cd00420e7c1df844903de2ce45a98041009e1c341fd404f8336408434d804f03a10086145800116d60f5c5b78073169e084402b80cd011e2d9c18f8091086e008459e9035027204bc032815481232dbc30b85c5087e11045a0813318ca05e41f984b702e9001e047801707262d8c5a78b4b033601cc6fe81a50d562ce437d8006811f01cc00085e10b82177c1ba808f16d62d3c066821101222d7c5a58531033613b46fe81a50d461aac7e58b3920ca1bec6f883bf16c604a45b383d706fa0c7c1d4836516de14cc21f847f0b3604dc5ad81d516810246000808f16d60ddc5b185e10bbe0dd4298850716e60f64276838316de01cc0668b4f169605240c98b4102be2d1c2538f60811f02441ba85e10bbe000429884ed18b6383c039808f187502461ba8073070a0dfc0488c4f18a637c403f8b831842318c10a80c0812301cc1c4838506ea00042f085df0a62024401a8c2f072230fa048c4ed1c1e023e0478dfe80e700042f085df19162d5c6238e0f00e619747f6809106ea0e141bf8c7f190601fc2988c271c0235c2048c0910002178c0838617027604e4052c4b7005102465d480170122005c014843708f2323a04bc027130102462ef8851109e214c1b18521109502062f1810680e7400c6fa8c7f0bc20dd41bf8c83064e37c41d2824e80cb2d040af8b46809f30940db40359c3230ea003c3bf1afe2d9a000c029081a00d42f085df002e025c29884ed00022d5c5b78b4b009e2d7c1bc8b630a0e2dcc5a78dff034a1a8c59c906500e603441de8b67000e2d4c1118064809f2d2c5ab83c3024d00062f085df012e14c427680170102000461f8387185e04340278090800317842ef80970a6213b40408507006a029405c810d1be2013c21b8001175102e600b8035012e17842ef853109da020428380a5070e049421e8c4e814b0f8c0298c8f19ba317c062821502620694351863d1736419406883bd1be2334465a800707ba31d40aa815b0c55020600b811f028a02fa01ac0810736222c040803507362d2c5ad8b57014a13b45a38161169e06940ec8b3907a603442d8403581020e6c01a406f8bbe12c47af4035806a020405284ed00de128c2ef848108fa10fc08e8f55007602e4068851b0cba197c7fe8fed0cd6053463d8cff179905366ff8641170504d66418c9b18221db45c8406f8102177c03784a3090101be09b8080806b02042f18c2718560e6c1098017029a30cc1bd8c2f07720f0c61b8b7f07b6058c5e18035174a01bc09a840502c23002037c5df090212c40378c0082c7309c1098167080905361cd8c27018a30840a4833b178505262ef81370d49020605285210101044e09c81068103044c05284ed002e047c0408b6f017f323c662837b196a0f0c5cd81a518bd020600b814516ae2d6c5b1821300b20de45af83b907862d9c59c83db008202fc0f9808102c2222c5a34145802e0e1c1c08cab19060f0c04a8b90823f2d2c6198381187d044e2f08395002e044c5a58c3f070e30bc19383a50121044e05283950a0e044c08f412596ae0e1c63f4113802e0294276811316ae324c62383871ff631fc7f683c30cba2da45c44113814a005c27685e10c3a044c0bf8369086e00041d28125070e049e5a781a5167100065d381a50001049662781a5171d044e00b83bd1be2044c6278387169d044e30e85c30a9213b40cd8dfd1fda197468c8b5f16b62dcc23685df0872119c59e8113064204bc5a0411f814a0e5428384ed191e337462f8ffb034a1a8c5cd9065077a37c46688cb5063a0f741d040e396be2d8c5a5835d169d02ee06280bb171102962f085df014a14c2024c0e316be01245a5411d827604dc59e8ba9174e2eb41aa8ba0821b17841c784ee820b08447258d4281e7113c251847c81db057c0ca40e3807a00ec61740db86762eb2048c437174901b65a78b6309ee2dca00bc127128e253c00b806d01da003414689ea802f005c0828945023a12ec2f6894b023e1dbc1b0843102ed01b6076852b021a005c170823f01c617b44a58571023e01b43b787710d921b6439986d30fde072c59d827b04ee09e402280db033a06fc0b1814501221a2c2618fd901e60c941b0401781c6234c48d801701da0b1c307816e821b05944824023897615c46638185024a111c3b887730192008c39686ab09521b8c6fd41038ee61e3a071c11d129615c4081814d002e03b4086814901c6289c0b2c28d01d9043608180e301da04347038241051a28620a6c2550219040e00688ec81c7038c0828945001a03b440d829b13f9038e076809f02c9005e07680171296184c310862c802f0034081801701c603b2081c0170206005c4f58187002e27f45048809045a15944cd41038aae23e200bc14d01da05942b281031386061c550822d066609543738745060e0c0c79b822107b2005a081c565030e18840c889b7035e155c2ae8a9f129615ac5f88f75047a16e412087230206) (ReplayFast.packedGroup 6 0x2d2c00984a0804314740004019803200840168c8f196a37c45cd8095187d00b600086170c3a113c01684a3022a16d2010c019002e177c1c28021006203cc64740318032000407b8019002e0e140108001082600b42d78cdd042a00f42d0803105fe0862018c019002e0e140108001082600b42d78cdd19a20f74018845f17c6085461f80a90cb6306a018c0010a3a3172016c5df0201008600086170c3a16d45c58cd88033005c00085a10bbe00640168021070a0dec6608c83094616bc23e8cc908a608545eb8c3309422e441de8cbd07ba01bc0548c108043005c01680010bbe008465584a30b5e11f465c845307be2f4c63f80010b5e32e410a85a1009230bc10c80a905fe196c607401980623314641801907862e440cc81f31865006664180c50bc2187400c80010c2e177c2da8cc1006e11f421f845317ae00d41e68cbd07aa314c19d818f1936057c30280cf182100d600086170c3a16d400b83bf1ec200d201bc0010c2e18742da85e10032005c2538037197a0efc01ac0d5006a181409a40379982000430e8c83018a17842d0839f07aa3d6c222870d06321072018c5e108f6187400c80170002185c1bf80370072104c253807900821114666803106320f6c61d8c191916383c02980010b423464034865d0cca328c37786c50c0a089c1d481c7036a14cc0f18c708083306464583bf01aa30ec302805f194500e62f0847b002e0dfc01b85df08fa1204229803919162f7c0208ccd077e2e5c04a8c3a8083005c1bf80010c2e18742da85e100320f6c6458e0f087e316c145833b031e328c0af86610c0a062c60c40398bc211ec00b837f006e0f9400085c70c3e00e400289bb093900e600085af078602ec1dc83e50bbe120423e8453087e178423d861f0c2e178c01c849d07fe055c7a5815b062e38ac0fc80410096380414580551895012e1ed81b08083321c66a8bdb17ee08541ef8d1c80730ee42f0847b0b8a054201bc0010b82171466c83e508260ee408d84631ade00140a8402d9be601d2010ccab19620dfc5af401384222d3a003ce0f019a2d5a000c029006e004c0168133027205f414c828b0042001c00085e1008200e401389810f362432020ce0f174e029c5d0866101b500e603980210002023c009802d027204f401b80170bbe00e42d18189083208b447184370c3e18740278cdc80732edc21b8cd8806f004c14582990bc2177c49d8027126500b6000808f002e004c014861701c9004e03980010026316c003808f0bc2177c61d805b04de05c2009c08f002e148403980210b46001c047802d0bc2177c42488510026212a016c5e10bbe00b44248851102a212a016c05b04de17842ef8170804300b42f18001000e383c0478073006e084401082ff053208ec360823500c200e48078107174500860398001011e001c016803700422a2c137805b1802224c2f188fb04de016c2f0830100821bdc2688b228083177c428402180e600040478007005a00dc020828b1c1e084480186650d8a08dc02585e311f6383c10890030cca1b1411b823b0bc21e6c0108de9164500867078211200619943628021046d010600080071c1e01cc047802d006e084480186650d8a08dc14586710082012e2ef85e311f6178452e8de9149d010600080071c1e01cc047802d006e084480186650d8a08dc01085e311f600040038e0f00e6023c01680370422400c33286c5046e178402081af0dee2c8a020c5e31c1a23ea01bce0f18b63014020804b007a00dc6278b83077e400c62b866707aa1002025c0610cba19943338ffd0d8a1b8c3388c4b00960a2c330836b18c5012e2ef85e311f62a2c137827d178e057c326811710a2044423485e901be3e7a020c0170c3e185c17f8299062e010403086650d8a19dc6318521169100b600080071c1e023c039802d05fe0a64186804b1896084c11d86c1046a0184020c0390081012e108823b0d8208d43848061007202045d240418bc6041c5d3402d82fa00040038e0f011e005c0398521005a010403086631ace199c62d8099080101062f180390076044c5d2402d9c1e010401082110bc623ec2f0802d1bd21d643b18aaf16461b2437681a11faa3912020ce0f18b6308438486670dc6100a010c5df0bc623ec2f08b21004201046a181050cba01c47f684c11bf9010601c803d04c900862f085df1642178c47d84bb00e229741458e1c800f001c59e8021027200840038b3d0002185c09d80a48043001c0408b3c800f00840208e1d118e012c2328007011e005c055839701c50106025813d0081012e0038b5f08722dba020c0fb011e00840008b47002e185c2ef852100822d8c1cb8b6f027e12dc22f84108083023c010800116d62d3c02b8073000e2d7c06683d7048a01a43878b5b1c662d245b94021800e000430e83c900022dac010861d011e005c03985210b462dcc2248b53169607b430f8203107100860038049169e023c00b807300022dac29085a316e611245a9819f16be084402b80cd00420e5c09d813d026e2d8c59e8b4716820f5c18d80d901d90086145808f002e01cc0008b6b0a42168c5b9844916a62d2c0f6861f0c3a080c2f086170bbe2dbc21b8b3d027212dc4e780271399001e0008073169e084402b8b6b019a023c00b86170bbe0e641c98b6f16c60f5c003806d00420104025843f0882))) (q (q (ReplayFast.packedGroup 6 0xf2015c567037a00aa000c00112fd010e000806a80830004471403f8002079201ec001130d00e60008968806f000442840318002048a015c00103b5009e00087c4804b00044c8401d800224ea00dc001124d005600089948027000447e401180022572005c0011229000e4c680018016004c29480530eae3cfc3ac87330086184429280270a2e158c000802b0006211412488531096213400a8051010a20f2000c0110001005649e893715ce24e2008c28b004d002e01480150016006c009400b8026009c14380130a2e002c4f887571e7e149400e801111ba356c46f401d93e21d5c79f89851ab6262a008c0110f2e24d2008c9f10ebe1954069822d17a2260a005c0130a4a002c00e801103ee0a1c3af86550a2e263c47289891326042c49e40118c1e09c4008401d8026005400dc4cb0a4a073a005c013004e004c2928993050e24f400587ff006226d2005c1f70ec61bb43af86550dfe1d6436c86c9002600ac12081cb003a002c07f85290a2e005c236801b087610cc012830717723cdc06583d90362077c02c838c804b277401289e08037004c00d828b10c900c613781f70ebe1d8c32a86ed17723cdc1838ae9044204aa009c03100030a2c000890d0532004a018c001109100ae006800111ea003428b85250056132c0a588f08057003447c805b0a4a311447d40278a5200c200dc4cb03ee1d7c00a865502862ee2001c03f00510006001802703ee1d6439080011fca005a001c02700060a2c4264003804e0a2c001800109b6006c05680150a1a026a00dc0030056159403b8029000217fc01b81d7082a124c00d83b30029006e2ff8003004e00040158029006e07242b283f503ee1d7c32a84db07d211fc00d820b0a6237342b385a50241006e1fa802b0c16000c2b281ff078600e400080170036009c0fb875f0caa1d64364800303d6136c2ff853109da37342838567016e02c411985a5034208443fd81c2806f08041de80f916d900ae013828b0126006c12e8003015a182c00085ff0052104c319804b018e00ac118847f009d00ae2b2820b0c3603c2000c0010516009a000c0010a5a00a42068003016a009c0fb87590d92006c13185bd0396000c2b284db005203a439084df06720f443598087005625ac1d98037125100ae00180290aca009c0fb87590e421b2400d82630b7a137c19c83d1010e1acc0e584db01d200ac0568015006f1594678822f075601f2015c02703ee1d7c32a87590006159448e83b3124600ac49240018006159426d852d005203a405a801b004e07dc3ab8f3f0ebe19543ac884f10a61e5c01585e51096213430580370002015420f883f09a2097c0d980ad0c9e10b40dd891c806f1034059401b801a009c0fb8759003623e4001875f0caa159401b88fb005623fa01bc00d003623e401381f70eb20374014401b8006006c0c18014803700343d3800d11f6024c0138003036607dc3ab8f3f006e00f4020801b11e210b400088e911fe1e5c7d08a00808307dc01e875f0caa1594019808911e20ecc07083cd0bae0fd468d81b8807b143447840378006003c47840038126000a00ec2d7060a0574153400b84520b52001c02900060034167802703ee1d6439084db002a1834025801d076600f419c84df0972002a00ec003001a0b3c00e805f035e0054306804b11a2239446788df11c215ac0d6401d80060034167802703ee1d6439084db006e3f7c26f88f90972182c023806101de0ecc005c00b029607842fe801d034e1484020403780be000c00682cf004e07dc3ac873309b60ce426e806111f223c4306804b006d018616780ef007b155c305803d1f01017e001800d004e07dc3ac86c90e423dd427084e5097216f419c826111f2051c00a405b801a23fa001c00d0052009c128805b1bd2005424580050006239446e879711c1016e0068029004e094400a848b000a23ec00188ff0f2e23da02ac565007d014e0fb8030809f03f425b40018002043a026c00102d9012e00081728093000415140478002074a020c001065500fe0008fe6807b00047a64039800212d201ac04704b500c601880350072092400a4039802206a400680350062145c00b846d00721e0c48b89890986110c47f403991f6262c48986e9130900de47d88ff119623a40e68dda806b1494018c0270062004c48640318532009c424402d845a1a4200ac01512d20a744224023867e005a00ac8450516091c49780150a4a25ac484896705ba112c28b8964804303240614019807e008a00ac02712c5004e137802712660f141378096800f01e40144001800e14b40004007802a00a4003801700260e041c480010826330200ac007002e004c01480010826185c30e85b500fe3812009c00104b2001c00b80010c2e18742da8b6b06fa0e0c5b1807f16bd001e00c8b6f0bbe00b45b18017000e2d7c1bb8b6b094611f42298b41000216bc5b983df16ae0854240843f00de04ec5a3808b1679001e00c8b6f0bc211ec0038b331681001e2f0801916de00b45b1805916ae000430b861d004200c41e1804d077e16d45b5834b000e004c5a58b6707aa2d5c00085a10b86187400a803516a6153c0e381410d8a07545ad403587e600042d085c70c3e065c11289bb0c122d1c0af818c802b00042d0861f0c3a07ac0e282030186056c00a403180322ce45ab80010b42) (ReplayFast.packedGroup 4 0x1594014801f01d2003c00d860d00aa0074009824103021a242b381c90ff1004600f80270036001401581ab0aca005400580250ad600a401c80e90002005c3b780110059005e2b287210e663f945fc80170392103411580b50c8a00cc0a782be805b0054005826d004900ae002801f004e006c1638001002a002c0128565007a07040814027800a00540058025000200a401c860d00aa007416c8565011a00462f7848b0021002e0148039000a1594018804c800b00340148039000a002c012855d009a0b3c14c803680170014009801f000201040d780150072009c001801b005e002c143802d0039009e00a856b003e000425e80050082004c013803500350016009801f0002010401c8005004a00ac143801d0076010c12a403b8026007c000802b008200e4002802500520a1c00e822d035e005424585570766028c008803b002e10347c08269079a0ce4050807b03e207f40e485bd01e900ee19180670ace2f2401e402b807200140128013003e000402081af002a00a401585570016012406b801c8057000c00f800100262fd40054013801a004a00fc525004a145c01480390ac2136c2d0803d0a5200ac0bd8003015e130c01f848b03ba007c27d872b0e5a1ccc3a38b270b4e3b746ce803b1a3207b40ce8158807f00e4014848b007e)) (q (ReplayFast.packedGroup 3 0x3e2c605804501b206dc041869902a602f2003c013000e15c400a800310f1001e003800d0013005441d40078b0215c42c185ed000e006416e800900ae007a00cc571002a000c00c40079036003c2b38571002a22cc0fa8006803f007c605879b2026057c010401f8cb20172004c23f05ba099a000c0090001002e0058238803b002c1c5401b8016223a00cc00b1125005e005886c802b0a740004013851a0002008c52f0001003e293800080170a6c00040058a3e0002001c52b000300a401c80150c1a00142b280550016009400f800101d200740088003001e006c01782d90026006401e4013807200440018015000a) (ReplayFast.packedGroup 2 0x340028015109600040018015109d0006008800f00260054004801f000e002c00b887304aa0004014400b803e001c008800f00260054004800b003600740b4809f00320612005c013002a008c40d81a30002002a00fc01510a5006616e8007013a1d9c02b819b0ede1dc436486d30e5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29232 : (runProg 6 (evenMask 217) (s29232,get4 s29232 0) p29232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s29232 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4443 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5347,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2055 u48 48),(R Z6294 u82 82),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7063,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4817 u12 12),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1386,(R Z5563 u45 45),Z1386,Z1386⟩,⟨(R Z2294 u106 106),(R Z6504 u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3424,Z7274,Z3424,Z3424⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4952 u14 14) u78 78),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1614,(R Z5828 u45 45),Z1614,Z1614⟩,⟨(R u116 Z2640 116),(R Z6733 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3661,(R Z7704 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z5046 u14 14) u78 78) u127 127),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1827,(R Z6048 u82 82),Z1827,Z1827⟩,⟨Z2842,(R (R Z6835 u68 68) u88 88),Z2842,Z2842⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4666 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),Z5427,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6350 u82 82) u83 83),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3208 126),(R Z7099 u83 83),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4870 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,(R Z5597 u127 127),Z1447,Z1447⟩,⟨(R (R u111 Z2453 111) u127 127),Z6580,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3498,(R (R Z7412 u83 83) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z531,(R (R Z4973 u14 14) u78 78),Z531,Z531⟩,⟨(R u1 Z1674 1),Z5860,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6756 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3776,Z7798,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z825 1),Z5210,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6102,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2878,(R Z6870 u68 68),Z2878,Z2878⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4739 u12 12) u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),Z5475,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6398 u82 82),Z2198,Z2198⟩,⟨Z3320,Z7141,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),(R Z4899 u12 12),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1499,(R Z5649 u127 127),Z1499,Z1499⟩,⟨(R u57 Z2516 57),Z6634,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7467,Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R (R Z4994 u14 14) u45 45) u78 78),Z599,Z599⟩,⟨(R u102 Z1739 102),(R Z5962 u68 68),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2746,(R Z6785 u68 68),Z2746,Z2746⟩,Z3824⟩,⟨⟨(R Z938 u20 20),Z5249,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1962 102),Z6176,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4107 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4781 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2234 111),(R Z6436 u83 83),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3353,(R Z7208 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4934 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1566,Z5698,Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6713 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7563 u82 82),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R Z6000 u68 68),Z1789,Z1789⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6810 u68 68) u83 83),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3863⟩,⟨⟨Z1070,(R Z5309 u127 127),Z1070,Z1070⟩,⟨(R u71 Z2007 71),Z6216,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6988 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4462,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1127 u82 82),(R Z5362 u127 127),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u102 Z2059 102),Z6304,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z7071 u88 88),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4829 u12 12),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 Z1426 92),Z5577,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2346 u110 110),(R Z6512 u88 88),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R Z7294 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4958 u14 14) u45 45) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 Z1633 92),(R Z5833 u45 45),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u116 Z2647 116),(R Z6739 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3670,(R Z7714 u88 88),Z3670,Z3670⟩⟩,⟨⟨Z791,(R (R (R Z5050 u14 14) u78 78) u127 127),Z791,Z791⟩,⟨Z1836,(R Z6058 u88 88),Z1836,Z1836⟩,⟨Z2850,(R Z6851 u68 68),Z2850,Z2850⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z5434,Z1191,Z1191⟩,⟨(R u121 Z2123 121),(R (R Z6360 u82 82) u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7106 u83 83),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4875 u12 12) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5631 u45 45) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2488 111),Z6600,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3505,Z7430,Z3505,Z3505⟩⟩,⟨⟨Z544,(R (R (R Z4978 u14 14) u78 78) u127 127),Z544,Z544⟩,⟨(R u65 Z1692 65),Z5864,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6764 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3784,Z7808,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u45 45),(R Z6126 u88 88),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6885,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4745 u12 12) u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1253 57),(R Z5480 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R (R Z6408 u83 83) u88 88),Z2213,Z2213⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4903 u12 12) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1539 126),Z5674,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2525 57),Z6650,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3564,Z7475,Z3564,Z3564⟩⟩,⟨⟨Z637,(R (R Z4998 u14 14) u78 78),Z637,Z637⟩,⟨(R u102 Z1757 102),(R Z5972 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2766,(R Z6789 u68 68),Z2766,Z2766⟩,Z3829⟩,⟨⟨Z1023,(R Z5288 u45 45),Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6184 u83 83),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2954 121),(R Z6932 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4795 u12 12),Z194,Z194⟩,⟨(R u92 Z1317 92),Z5516,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u42 Z2245 42),Z6460,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3372,(R Z7222 u83 83),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4938 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1580,Z5702,Z1580,Z1580⟩,⟨(R u116 Z2598 116),(R (R Z6717 u68 68) u82 82),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3616,(R Z7608 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,(R Z6008 u68 68),Z1805,Z1805⟩,⟨Z2826,(R (R Z6814 u68 68) u83 83),Z2826,Z2826⟩,Z3875⟩,⟨⟨Z1075,Z5314,Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R Z6240 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z7012,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4594 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2069 102),Z6322,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3195 126),Z7078,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4833 u12 12),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5581,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u111 Z2432 111),(R Z6520 u88 88),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3470,(R Z7349 u88 88),Z3470,Z3470⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4962 u14 14) u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1642,(R (R Z5837 u45 45) u127 127),Z1642,Z1642⟩,⟨(R u116 Z2693 116),(R Z6743 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3696,Z7769,Z3696,Z3696⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z5054 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1846,Z6074,Z1846,Z1846⟩,⟨Z2855,(R Z6857 u68 68),Z2855,Z2855⟩,(R Z3998 u12 12)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1202,Z5439,Z1202,Z1202⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6372 u82 82),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3303 126),Z7114,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4889 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1478,Z5641,Z1478,Z1478⟩,⟨Z2498,Z6610,Z2498,Z2498⟩,⟨Z3521,(R Z7440 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z576,(R (R (R Z4984 u14 14) u48 48) u78 78),Z576,Z576⟩,⟨(R u65 Z1700 65),Z5869,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2713 116),(R Z6773 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3801,Z7839,Z3801,Z3801⟩⟩,⟨⟨Z884,Z5231,Z884,Z884⟩,⟨(R u102 Z1903 102),Z6138,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u116 Z2916 116),Z6889,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R (R Z4070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4749 u12 12) u14 14) u78 78),Z88,Z88⟩,⟨(R u121 Z1274 121),Z5497,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2221 111),(R Z6420 u83 83),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4924 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R Z5679 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6658,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z7534 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5021 u14 14) u45 45) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1768,(R (R Z5980 u68 68) u83 83),Z1768,Z1768⟩,⟨Z2771,(R (R Z6797 u68 68) u82 82),Z2771,Z2771⟩,Z3837⟩,⟨⟨Z1046,Z5299,Z1046,Z1046⟩,⟨(R (R u102 Z1976 102) u110 110),Z6200,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2958 121),Z6939,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4806 u12 12) u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,(R Z5520 u127 127),Z1355,Z1355⟩,⟨Z2274,Z6474,Z2274,Z2274⟩,⟨Z3382,(R Z7243 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4944 u14 14) u45 45) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1591,(R Z5706 u127 127),Z1591,Z1591⟩,⟨Z2626,(R Z6723 u68 68),Z2626,Z2626⟩,⟨Z3642,(R Z7629 u83 83),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5038 u14 14) u48 48) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1816,(R Z6016 u68 68),Z1816,Z1816⟩,⟨Z2830,(R Z6822 u68 68),Z2830,Z2830⟩,Z3883⟩,⟨⟨Z1082,Z5323,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6260,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z7041,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4627 u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),Z5419,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,Z6330,Z2074,Z2074⟩,⟨(R u126 Z3201 126),(R Z7090 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4840 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5586 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u111 Z2449 111),Z6572,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3488,(R Z7403 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z519,(R (R Z4966 u14 14) u78 78),Z519,Z519⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,⟨(R u116 Z2697 116),(R Z6749 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3722,Z7778,Z3722,Z3722⟩⟩,⟨⟨Z811,Z5194,Z811,Z811⟩,⟨(R u116 Z1858 116),Z6084,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2874,(R Z6864 u68 68),Z2874,Z2874⟩,(R (R Z4022 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4734 u12 12) u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1206,Z5449,Z1206,Z1206⟩,⟨(R u42 Z2151 42),(R Z6380 u82 82),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3315 u127 127),(R Z7124 u88 88),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z334,(R Z4894 u12 12),Z334,Z334⟩,⟨Z1495,Z5645,Z1495,Z1495⟩,⟨Z2507,Z6626,Z2507,Z2507⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩,⟨⟨(R u92 Z584 92),(R (R Z4988 u14 14) u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1712,(R Z5954 u68 68),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6780 u68 68) u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3809⟩,⟨⟨(R Z888 u20 20),Z5242,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1951 102),Z6152,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4092 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4775 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),Z5504,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2226 111),(R Z6428 u83 83),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R Z5691 u48 48),Z1557,Z1557⟩,⟨Z2556,Z6674,Z2556,Z2556⟩,⟨Z3591,(R Z7547 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z651,(R (R Z5025 u14 14) u78 78),Z651,Z651⟩,⟨Z1779,(R (R Z5988 u68 68) u88 88),Z1779,Z1779⟩,⟨(R u126 Z2807 126),(R (R Z6802 u68 68) u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩,⟨⟨Z1054,Z5304,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6208,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6959 u83 83),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4810 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),Z5530,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2286,Z6492,Z2286,Z2286⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨Z436,(R (R Z4948 u14 14) u78 78),Z436,Z436⟩,⟨(R Z1603 u127 127),(R Z5810 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2633,(R Z6727 u68 68),Z2633,Z2633⟩,⟨Z3649,Z7663,Z3649,Z3649⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5042 u14 14) u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1820,Z6032,Z1820,Z1820⟩,⟨Z2837,(R (R Z6831 u68 68) u88 88),Z2837,Z2837⟩,Z3907⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5337,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2049,Z6272,Z2049,Z2049⟩,⟨(R u121 Z3047 121),Z7052,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5348,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6296 u82 82),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7064,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4822 u12 12),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1393 u83 83),(R (R Z5565 u45 45) u127 127),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u111 Z2332 111),(R Z6506 u88 88),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3425,Z7278,Z3425,Z3425⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4953 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5829 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R (R Z6734 u68 68) u82 82),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3663,(R Z7705 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5047 u14 14) u78 78),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1829,(R Z6050 u83 83),Z1829,Z1829⟩,⟨Z2843,(R Z6848 u68 68),Z2843,Z2843⟩,(R Z3947 u48 48)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1169 71),Z5428,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R (R Z6352 u82 82) u83 83),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7100 u83 83),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4872 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,Z5620,Z1461,Z1461⟩,⟨(R u111 Z2485 111),Z6582,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3500,(R Z7415 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z535,(R (R Z4975 u14 14) u78 78),Z535,Z535⟩,⟨(R u1 Z1675 1),(R Z5861 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2703 116),(R Z6757 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3778,Z7799,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z827 1),Z5213,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u38 38),Z6110,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2888,(R Z6874 u68 68),Z2888,Z2888⟩,(R (R Z4057 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4742 u12 12) u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1245 57),Z5476,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2204,(R Z6400 u82 82),Z2204,Z2204⟩,⟨Z3321,Z7145,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4900 u12 12) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1530 126),Z5650,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),Z6636,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z7468,Z3548,Z3548⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4995 u14 14) u48 48) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u102 Z1744 102),(R Z5964 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2757,(R Z6786 u68 68),Z2757,Z2757⟩,Z3826⟩,⟨⟨(R Z940 u20 20),(R Z5257 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1963 102),(R Z6178 u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2951 121),Z6910,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4111 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4782 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5509,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2239,(R Z6446 u83 83),Z2239,Z2239⟩,⟨Z3355,(R Z7210 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4935 u14 14) u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1569,Z5699,Z1569,Z1569⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6714 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R Z7601 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5030 u14 14) u45 45) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z6002 u68 68),Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R (R Z6811 u68 68) u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩,⟨⟨Z1072,(R Z5311 u127 127),Z1072,Z1072⟩,⟨(R u71 Z2010 71),Z6218,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7002,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4466 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5384,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2061,(R Z6308 u88 88),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7075,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4830 u12 12) u45 45),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5578,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u111 Z2428 111),(R Z6514 u88 88),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3445,Z7299,Z3445,Z3445⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4959 u14 14) u48 48) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1635,(R (R Z5834 u45 45) u127 127),Z1635,Z1635⟩,⟨Z2651,(R Z6740 u68 68),Z2651,Z2651⟩,⟨Z3689,(R Z7719 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z801,(R (R Z5051 u14 14) u78 78),Z801,Z801⟩,⟨(R Z1839 u52 52),(R Z6060 u88 88),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2851,(R Z6852 u68 68),Z2851,Z2851⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4718 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1196,(R Z5435 u45 45),Z1196,Z1196⟩,⟨(R u121 Z2125 121),(R Z6366 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7107 u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4882 u12 12) u45 45) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5637 u48 48) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2489 111),Z6602,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3506,(R Z7436 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z545,(R (R Z4979 u14 14) u78 78),Z545,Z545⟩,⟨(R u65 Z1694 65),Z5866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6768 u68 68) u88 88),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3786,Z7814,Z3786,Z3786⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5221 u127 127),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u102 Z1899 102),(R Z6128 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 Z2905 116),Z6886,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4746 u12 12) u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1268 121),(R (R Z5487 u45 45) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2216 111),(R Z6414 u83 83),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3325,Z7153,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4921 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z5676,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2538 121),Z6652,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3566,Z7479,Z3566,Z3566⟩⟩,⟨⟨Z638,(R (R Z4999 u14 14) u78 78),Z638,Z638⟩,⟨(R Z1762 u106 106),(R (R Z5974 u68 68) u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2767,(R Z6792 u68 68),Z2767,Z2767⟩,Z3830⟩,⟨⟨Z1025,(R (R Z5291 u45 45) u127 127),Z1025,Z1025⟩,⟨(R (R u102 Z1972 102) u110 110),Z6188,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2955 121),(R Z6933 u83 83),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4799 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1326 92),Z5517,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2250,Z6464,Z2250,Z2250⟩,⟨Z3373,(R Z7223 u83 83),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4939 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1581,Z5703,Z1581,Z1581⟩,⟨(R Z2611 u82 82),(R (R Z6718 u68 68) u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3617,(R Z7613 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1813,(R Z6010 u68 68),Z1813,Z1813⟩,⟨Z2827,(R (R Z6817 u68 68) u83 83),Z2827,Z2827⟩,Z3880⟩,⟨⟨Z1076,Z5315,Z1076,Z1076⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6244 u83 83),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z3022 57),Z7017,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),(R Z5411 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2070 102),Z6324,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3197 126),Z7081,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4835 u12 12),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u92 Z1432 92),Z5582,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u111 Z2434 111),(R Z6530 u88 88),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3471,Z7366,Z3471,Z3471⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4963 u14 14) u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 Z1644 92),(R Z5848 u48 48),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2694 116),(R Z6744 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3713,Z7771,Z3713,Z3713⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5055 u14 14) u78 78) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1847 116),Z6076,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2863,(R Z6858 u68 68),Z2863,Z2863⟩,(R Z4002 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4726 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1203 u20 20),Z5440,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6374 u82 82),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3304 126),(R Z7120 u88 88),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4891 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1481,(R Z5642 u127 127),Z1481,Z1481⟩,⟨Z2499,Z6612,Z2499,Z2499⟩,⟨Z3522,Z7454,Z3522,Z3522⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4985 u14 14) u78 78),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u65 Z1701 65),(R Z5870 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R Z6774 u68 68),Z2719,Z2719⟩,⟨Z3803,Z7845,Z3803,Z3803⟩⟩,⟨⟨(R Z885 u20 20),Z5233,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1905 102),Z6142,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2921 116),(R Z6890 u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4750 u12 12) u14 14) u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2222 111),(R Z6422 u83 83),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3333,Z7163,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4925 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1554,(R Z5685 u45 45),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6660,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z7535 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5022 u14 14) u48 48) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1770,(R Z5982 u68 68),Z1770,Z1770⟩,⟨(R u126 Z2800 126),(R (R Z6798 u68 68) u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3839⟩,⟨⟨Z1049,Z5301,Z1049,Z1049⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6940,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4194⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4807 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z5523,Z1358,Z1358⟩,⟨Z2275,Z6476,Z2275,Z2275⟩,⟨Z3384,(R Z7244 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4945 u14 14) u48 48) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1600,(R Z5707 u127 127),Z1600,Z1600⟩,⟨Z2629,(R Z6724 u68 68),Z2629,Z2629⟩,⟨Z3644,(R Z7639 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5039 u14 14) u48 48) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1817,(R Z6026 u68 68),Z1817,Z1817⟩,⟨Z2833,(R Z6824 u68 68),Z2833,Z2833⟩,Z3884⟩,⟨⟨Z1088,Z5324,Z1088,Z1088⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6264,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z3032 57),Z7046,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4391 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4650 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),(R Z5423 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z6334,Z2076,Z2076⟩,⟨(R u126 Z3203 126),(R Z7091 u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4842 u12 12) u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5589,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R u111 Z2450 111) u127 127),Z6574,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3489,(R Z7404 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z522,(R (R Z4967 u14 14) u78 78),Z522,Z522⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2698 116),(R (R Z6750 u68 68) u82 82),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3756,Z7783,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),Z5196,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1861 116),Z6086,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2875 u127 127),(R Z6865 u68 68),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4735 u12 12) u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1207 u20 20),Z5451,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6382 u82 82),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3317,(R Z7127 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z335 7),(R Z4895 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1496,(R Z5646 u127 127),Z1496,Z1496⟩,⟨(R u57 Z2509 57),Z6628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7462,Z3534,Z3534⟩⟩,⟨⟨(R u92 Z588 92),(R (R Z4989 u14 14) u78 78),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u42 Z1714 42),(R Z5956 u68 68),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6781 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3818⟩,⟨⟨(R Z890 u20 20),Z5244,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1953 102),Z6166,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4777 u12 12) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1282,(R Z5505 u127 127),Z1282,Z1282⟩,⟨(R u111 Z2228 111),(R Z6430 u83 83),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3341,Z7184,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4931 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1559,(R (R Z5692 u48 48) u127 127),Z1559,Z1559⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,⟨Z3594,(R Z7548 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z705,(R (R Z5026 u14 14) u78 78),Z705,Z705⟩,⟨Z1782,(R Z5994 u68 68),Z1782,Z1782⟩,⟨(R u126 Z2809 126),(R (R Z6806 u68 68) u83 83),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩,⟨⟨Z1056,Z5305,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6210,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6964 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4240⟩⟩,⟨⟨⟨Z247,(R Z4811 u12 12),Z247,Z247⟩,⟨(R Z1365 u28 28),(R Z5531 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2287,(R Z6498 u88 88),Z2287,Z2287⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨Z440,(R (R Z4949 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1604 u127 127),Z5812,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2634 u52 52),(R Z6730 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5043 u14 14) u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨Z2838,(R (R Z6832 u68 68) u88 88),Z2838,Z2838⟩,Z3915⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6276,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3058 121),(R Z7055 u83 83),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5351 u127 127),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u102 Z2057 102),(R Z6298 u83 83),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7069 u83 83),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4825 u12 12) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5573,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u111 Z2334 111),(R Z6508 u88 88),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3427,Z7283,Z3427,Z3427⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4954 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5831 u45 45) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R (R Z6735 u68 68) u83 83),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3665,(R Z7708 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5048 u14 14) u78 78),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1831,(R Z6052 u83 83),Z1831,Z1831⟩,⟨Z2848,(R Z6849 u68 68),Z2848,Z2848⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4691 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1171 71),Z5429,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z6356 u82 82),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7101 u83 83),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4873 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5622,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2486 111),Z6584,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3501,(R Z7416 u83 83),Z3501,Z3501⟩⟩,⟨⟨Z540,(R (R Z4976 u14 14) u78 78),Z540,Z540⟩,⟨(R u1 Z1677 1),(R Z5862 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6759 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3780,Z7802,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z828 1),Z5216,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6114 u82 82),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6880 u68 68),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4743 u12 12) u14 14) u45 45) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z5478,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z6404 u83 83),Z2209,Z2209⟩,⟨Z3322,Z7146,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z340 7),(R Z4901 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1533 126),(R Z5651 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2521 57),Z6638,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7469,Z3550,Z3550⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4996 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u102 Z1750 102),(R Z5968 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2758,(R Z6787 u68 68),Z2758,Z2758⟩,Z3827⟩,⟨⟨(R Z942 u20 20),(R Z5284 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1966 102),(R Z6180 u82 82),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2952 121),Z6912,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4113 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4783 u12 12) u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5513 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2242,(R Z6448 u83 83),Z2242,Z2242⟩,⟨Z3357,(R Z7211 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1574,Z5700,Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6715 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3614,(R Z7604 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z6004 u68 68),Z1791,Z1791⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6812 u68 68) u83 83),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3866⟩,⟨⟨Z1073,(R Z5312 u127 127),Z1073,Z1073⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6232,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z3019 57),Z7005,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4283 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4509 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,(R Z5389 u127 127),Z1129,Z1129⟩,⟨(R u102 Z2067 102),Z6316,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7076,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4831 u12 12) u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5579,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u111 Z2429 111),(R Z6516 u88 88),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3446,Z7300,Z3446,Z3446⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4960 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u92 Z1638 92),(R Z5835 u45 45),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2656,(R Z6741 u68 68),Z2656,Z2656⟩,⟨Z3690,(R Z7723 u88 88),Z3690,Z3690⟩⟩,⟨⟨Z802,(R (R Z5052 u14 14) u78 78),Z802,Z802⟩,⟨(R Z1842 u52 52),Z6068,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2852,(R Z6855 u68 68),Z2852,Z2852⟩,(R (R (R Z3974 u12 12) u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4719 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,Z5437,Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z6368 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3301 126),Z7110,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4887 u12 12) u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1475,Z5639,Z1475,Z1475⟩,⟨(R u111 Z2490 111),Z6604,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3517,(R Z7437 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z573,(R (R Z4982 u14 14) u78 78),Z573,Z573⟩,⟨(R u65 Z1695 65),(R Z5867 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6771 u68 68),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3787,Z7823,Z3787,Z3787⟩⟩,⟨⟨Z873,Z5222,Z873,Z873⟩,⟨(R u102 Z1900 102),Z6134,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2909 116),(R Z6887 u82 82),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R Z4063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4747 u12 12) u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6416 u83 83),Z2217,Z2217⟩,⟨Z3326,Z7154,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4922 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1544 126),Z5677,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z6654,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R (R Z7494 u82 82) u83 83),Z3568,Z3568⟩⟩,⟨⟨Z641,(R (R Z5000 u14 14) u78 78),Z641,Z641⟩,⟨Z1765,(R (R Z5976 u68 68) u82 82),Z1765,Z1765⟩,⟨Z2769,(R (R Z6794 u68 68) u82 82),Z2769,Z2769⟩,Z3833⟩,⟨⟨Z1032,(R Z5292 u48 48),Z1032,Z1032⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6190 u88 88),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6935 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4118 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4800 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1339 u82 82),Z5518,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u42 Z2256 42),Z6468,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3375,Z7233,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1582,(R Z5704 u127 127),Z1582,Z1582⟩,⟨Z2613,(R Z6719 u68 68),Z2613,Z2613⟩,⟨Z3619,(R Z7614 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,(R Z6012 u68 68),Z1814,Z1814⟩,⟨Z2828,(R (R Z6818 u68 68) u88 88),Z2828,Z2828⟩,Z3881⟩,⟨⟨Z1077,Z5318,Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6248,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7018,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4342 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),(R Z5414 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2071 102),Z6326,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3199 126),(R Z7087 u82 82),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4836 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5583 u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u111 Z2438 111),(R Z6532 u88 88),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3472,(R (R Z7398 u82 82) u83 83),Z3472,Z3472⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4964 u14 14) u78 78),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u92 Z1651 92),(R Z5850 u48 48),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u116 Z2695 116),(R Z6747 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3716,Z7772,Z3716,Z3716⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5056 u14 14) u78 78) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 Z1850 116),Z6078,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2872 u127 127),(R Z6859 u68 68),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4014 u12 12)⟩⟩,⟨⟨⟨Z35,(R Z4729 u127 127),Z35,Z35⟩,⟨(R Z1204 u20 20),Z5441,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6376 u82 82),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3305 126),(R Z7122 u88 88),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4892 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,Z5643,Z1485,Z1485⟩,⟨Z2500,Z6614,Z2500,Z2500⟩,⟨Z3524,Z7456,Z3524,Z3524⟩⟩,⟨⟨Z579,(R (R Z4986 u14 14) u78 78),Z579,Z579⟩,⟨(R u65 Z1703 65),(R Z5871 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z6775 u68 68),Z2735,Z2735⟩,Z3805⟩,⟨⟨(R Z886 u20 20),(R Z5234 u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1914,Z6146,Z1914,Z1914⟩,⟨(R Z2928 u88 88),Z6892,(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R (R Z4074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4769 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),Z5501,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R Z6424 u83 83),Z2223,Z2223⟩,⟨Z3335,Z7166,Z3335,Z3335⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4928 u14 14) u78 78),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1555,(R (R Z5686 u45 45) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z6670,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R Z7538 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5023 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1771,(R Z5984 u68 68),Z1771,Z1771⟩,⟨(R u126 Z2803 126),(R (R Z6799 u68 68) u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3854⟩,⟨⟨Z1051,(R Z5302 u127 127),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z6204,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6942,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4202⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4808 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1361,(R Z5524 u45 45),Z1361,Z1361⟩,⟨Z2277,Z6478,Z2277,Z2277⟩,⟨Z3385,Z7258,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4946 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1601 u127 127),(R Z5799 u48 48),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2631,(R Z6725 u68 68),Z2631,Z2631⟩,⟨Z3645,Z7656,Z3645,Z3645⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5040 u14 14) u48 48) u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1818,(R Z6028 u68 68),Z1818,Z1818⟩,⟨Z2834,(R Z6825 u68 68),Z2834,Z2834⟩,Z3886⟩,⟨⟨(R Z1097 u30 30),(R Z5326 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7047,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4392 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4654 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),Z5425,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2081,Z6346,Z2081,Z2081⟩,⟨(R u126 Z3204 126),(R Z7095 u83 83),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4847 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5593,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R u111 Z2451 111) u127 127),Z6576,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3491,(R Z7406 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z525,(R (R (R Z4971 u14 14) u45 45) u78 78),Z525,Z525⟩,⟨(R u1 Z1666 1),Z5858,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6751 u68 68) u83 83),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3763,Z7787,Z3763,Z3763⟩⟩,⟨⟨(R u1 Z817 1),Z5208,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1866 u68 68),Z6098,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2876 u127 127),(R Z6868 u68 68),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4042 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4737 u12 12) u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z5452,Z1235,Z1235⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6384 u82 82),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3318,Z7138,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z336 7),(R Z4896 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1497,Z5647,Z1497,Z1497⟩,⟨(R u57 Z2512 57),Z6630,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7463,Z3545,Z3545⟩⟩,⟨⟨(R u92 Z591 92),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u42 Z1720 42),(R Z5958 u68 68),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6782 u68 68) u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3821⟩,⟨⟨Z928,Z5245,Z928,Z928⟩,⟨(R u102 Z1954 102),Z6168,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2946 57),Z6896,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4779 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1288,Z5506,Z1288,Z1288⟩,⟨(R u111 Z2232 111),(R Z6432 u83 83),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3351,Z7195,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4932 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,Z5696,Z1560,Z1560⟩,⟨Z2570,Z6698,Z2570,Z2570⟩,⟨Z3596,(R Z7551 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5027 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5996 u68 68),Z1787,Z1787⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z6807 u68 68) u83 83) u88 88),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3861⟩,⟨⟨Z1058,(R Z5306 u127 127),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z6967 u83 83),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4246⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4812 u12 12) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 Z1373 92),(R Z5561 u45 45),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2289 u106 106),(R Z6500 u88 88),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3413,Z7268,Z3413,Z3413⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4950 u14 14) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1605 u127 127),(R Z5816 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2635 u52 52),(R Z6731 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,(R Z7698 u88 88),Z3653,Z3653⟩⟩,⟨⟨Z758,(R (R Z5044 u14 14) u78 78),Z758,Z758⟩,⟨Z1823,Z6044,Z1823,Z1823⟩,⟨Z2839,(R (R Z6833 u68 68) u88 88),Z2839,Z2839⟩,Z3923⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5340,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),Z6280,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3059 121),(R Z7057 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4411⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4458,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u88 88),Z5354,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u102 Z2058 102),(R Z6300 u83 83),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7070,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4826 u12 12),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5576 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u111 Z2336 111),(R Z6510 u88 88),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3428,Z7289,Z3428,Z3428⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4957 u14 14) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5832 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R (R Z6737 u68 68) u88 88),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3668,(R Z7713 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R (R Z5049 u14 14) u78 78),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨Z2849,(R Z6850 u68 68),Z2849,Z2849⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4695,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),Z5431,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),(R (R Z6358 u82 82) u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7102 u83 83),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4874 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2487 111),Z6588,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3503,(R Z7418 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z541,(R (R Z4977 u14 14) u78 78),Z541,Z541⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6760 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3783,Z7804,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z854 65),Z5218,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1896 u38 38) u45 45),(R Z6118 u83 83),(R (R Z1896 u38 38) u45 45),(R (R Z1896 u38 38) u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6884,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4744 u12 12) u14 14) u48 48) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1251 57),Z5479,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2210 u47 47),(R (R Z6406 u83 83) u88 88),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3323,Z7148,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4902 u12 12) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1535 126),(R Z5652 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),Z6640,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3563,Z7470,Z3563,Z3563⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4997 u14 14) u78 78),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u102 Z1751 102),(R Z5970 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2761,(R Z6788 u68 68),Z2761,Z2761⟩,Z3828⟩,⟨⟨Z943,(R Z5287 u45 45),Z943,Z943⟩,⟨(R u102 Z1969 102),(R Z6182 u83 83),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2953 121),Z6913,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4794 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u92 Z1315 92),Z5515,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u42 Z2244 42),(R Z6452 u88 88),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3359,(R Z7220 u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4937 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1579,(R Z5701 u127 127),Z1579,Z1579⟩,⟨(R u116 Z2589 116),(R Z6716 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3615,(R Z7605 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,(R Z6006 u68 68),Z1799,Z1799⟩,⟨Z2825,(R (R Z6813 u68 68) u83 83),Z2825,Z2825⟩,Z3868⟩,⟨⟨Z1074,Z5313,Z1074,Z1074⟩,⟨(R u71 Z2013 71),Z6236,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z7009,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4511 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R Z5395 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2068 102),Z6318,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7077,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4832 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 Z1430 92),(R Z5580 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u111 Z2431 111),(R Z6518 u88 88),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩,⟨⟨Z512,(R (R Z4961 u14 14) u78 78),Z512,Z512⟩,⟨(R u92 Z1639 92),(R (R Z5836 u45 45) u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2665 u83 83),(R Z6742 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3691,(R Z7729 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z803,(R (R (R Z5053 u14 14) u78 78) u127 127),Z803,Z803⟩,⟨Z1845,Z6070,Z1845,Z1845⟩,⟨Z2854,(R Z6856 u68 68),Z2854,Z2854⟩,(R Z3982 u12 12)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4720 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1198,Z5438,Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z6370 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3302 126),Z7111,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4888 u12 12) u48 48) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1476,Z5640,Z1476,Z1476⟩,⟨Z2497,Z6606,Z2497,Z2497⟩,⟨Z3519,(R Z7439 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z4983 u14 14) u45 45) u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u65 Z1698 65),(R Z5868 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6772 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3789,Z7829,Z3789,Z3789⟩⟩,⟨⟨Z882,Z5223,Z882,Z882⟩,⟨(R u102 Z1902 102),Z6136,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u116 Z2910 116),(R Z6888 u83 83),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4748 u12 12) u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1271 121),Z5496,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2220 111),(R Z6418 u83 83),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3327,Z7159,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4923 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1547 u78 78),Z5678,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2544 121),Z6656,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R (R Z7518 u82 82) u88 88),Z3570,Z3570⟩⟩,⟨⟨Z644,(R (R (R Z5001 u14 14) u78 78) u127 127),Z644,Z644⟩,⟨Z1767,(R (R Z5978 u68 68) u83 83),Z1767,Z1767⟩,⟨Z2770,(R (R (R Z6795 u68 68) u82 82) u88 88),Z2770,Z2770⟩,Z3835⟩,⟨⟨Z1044,(R Z5296 u48 48),Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6192 u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2957 121),Z6938,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4804 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z5519,Z1341,Z1341⟩,⟨Z2273,Z6472,Z2273,Z2273⟩,⟨Z3378,(R Z7241 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4943 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1590,Z5705,Z1590,Z1590⟩,⟨Z2625,(R (R Z6720 u68 68) u88 88),Z2625,Z2625⟩,⟨Z3620,(R Z7623 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z5037 u14 14) u48 48) u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1815,(R Z6014 u68 68),Z1815,Z1815⟩,⟨Z2829,(R Z6821 u68 68),Z2829,Z2829⟩,Z3882⟩,⟨⟨Z1079,(R Z5319 u45 45),Z1079,Z1079⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6252 u88 88),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z3030 57),(R Z7040 u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4618 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),(R Z5416 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2072 102),Z6328,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3200 126),(R Z7088 u82 82),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4837 u12 12) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5584,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R u111 Z2448 111) u127 127),Z6570,(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3475,(R (R Z7400 u82 82) u88 88),Z3475,Z3475⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4965 u14 14) u78 78) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1656 u88 88),(R (R Z5852 u48 48) u127 127),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6748 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3718,Z7777,Z3718,Z3718⟩⟩,⟨⟨Z809,Z5193,Z809,Z809⟩,⟨(R u116 Z1852 116),Z6082,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2873 u127 127),(R Z6863 u68 68),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4018 u12 12) u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4731 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1205 u20 20),(R Z5442 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6378 u82 82),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3306 126),(R Z7123 u88 88),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4893 u12 12) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,Z5644,Z1487,Z1487⟩,⟨(R Z2506 u110 110),Z6616,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3528,Z7457,Z3528,Z3528⟩⟩,⟨⟨(R u92 Z582 92),(R (R Z4987 u14 14) u78 78),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u65 Z1704 65),(R Z5872 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R (R Z6779 u68 68) u82 82),Z2738,Z2738⟩,Z3806⟩,⟨⟨(R Z887 u20 20),Z5235,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,Z6150,Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4091 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4771 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5502 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6426 u83 83),Z2224,Z2224⟩,⟨Z3337,Z7169,Z3337,Z3337⟩⟩,⟨⟨Z387,(R (R (R Z4929 u14 14) u45 45) u78 78),Z387,Z387⟩,⟨Z1556,(R Z5689 u48 48),Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z6672,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,(R Z7542 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5024 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1773,(R (R Z5986 u68 68) u88 88),Z1773,Z1773⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6800 u68 68) u82 82),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3858⟩,⟨⟨Z1053,Z5303,Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z6206,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z6955 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4809 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),Z5529,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2278,Z6480,Z2278,Z2278⟩,⟨Z3386,Z7261,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4947 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1602 u127 127),Z5809,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2632,(R Z6726 u68 68),Z2632,Z2632⟩,⟨Z3647,Z7660,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨Z2836,(R (R Z6830 u68 68) u88 88),Z2836,Z2836⟩,(R Z3895 u12 12)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5327,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2036,Z6270,Z2036,Z2036⟩,⟨(R u57 Z3034 57),Z7048,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4662 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z5426,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6348,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z7096 u83 83) u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4869 u12 12) u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1443 92),Z5594,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R u111 Z2452 111) u127 127),Z6578,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3495,(R Z7407 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z529,(R (R (R Z4972 u14 14) u48 48) u78 78),Z529,Z529⟩,⟨(R u1 Z1672 1),(R Z5859 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6753 u68 68) u88 88),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3775,Z7797,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R Z2877 u127 127),(R Z6869 u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4738 u12 12) u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),(R Z5453 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6386 u82 82),Z2189,Z2189⟩,⟨Z3319,Z7140,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4897 u12 12) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1498,Z5648,Z1498,Z1498⟩,⟨(R u57 Z2515 57),Z6632,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7464,Z3546,Z3546⟩⟩,⟨⟨(R Z594 u68 68),(R (R Z4993 u14 14) u78 78),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u42 Z1726 42),(R Z5960 u68 68),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6784 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩,⟨⟨Z935,(R Z5246 u127 127),Z935,Z935⟩,⟨(R u102 Z1957 102),Z6172,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6897,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4780 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1296,(R Z5507 u127 127),Z1296,Z1296⟩,⟨(R u111 Z2233 111),(R Z6434 u83 83),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4933 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1564,(R Z5697 u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6700,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3609,(R Z7557 u82 82),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5028 u14 14) u78 78) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5998 u68 68),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R (R Z6809 u68 68) u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3862⟩,⟨⟨Z1067,Z5307,Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z6214,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6985 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4813 u12 12),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u92 Z1377 92),(R Z5562 u45 45),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2292 u106 106),(R Z6502 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3422,Z7273,Z3422,Z3422⟩⟩,⟨⟨(R u42 Z460 42),(R (R (R Z4951 u14 14) u78 78) u127 127),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1606,(R Z5824 u45 45),Z1606,Z1606⟩,⟨(R Z2637 u52 52),(R Z6732 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,(R Z7701 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5045 u14 14) u78 78),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1825,(R Z6046 u82 82),Z1825,Z1825⟩,⟨Z2840,(R (R Z6834 u68 68) u88 88),Z2840,Z2840⟩,Z3927⟩,⟨⟨Z1110,(R Z5344 u45 45),Z1110,Z1110⟩,⟨(R (R Z2054 u38 38) u48 48),Z6292,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩,(R Z4417 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29232 ok29232)
