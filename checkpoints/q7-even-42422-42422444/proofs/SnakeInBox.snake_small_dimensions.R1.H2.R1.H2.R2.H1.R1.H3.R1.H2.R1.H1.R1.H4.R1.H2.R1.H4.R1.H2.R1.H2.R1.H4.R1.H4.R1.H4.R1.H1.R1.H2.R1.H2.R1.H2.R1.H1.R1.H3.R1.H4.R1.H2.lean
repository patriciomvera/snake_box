import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s36780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 17046683692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 909811795379175450) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 7305793441184017317910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 835595) (lf 1269899) (lf 1269899)) (node (lf 59926403964941) (lf 136351656640566) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933395) (lf 6493992579054663139336) (lf 5704933395) (lf 5704933395)) (node (lf 136905775456473) (lf 7305658340891777351716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 131950455947366) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 8265096208204882935862) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139653010899150) (lf 6272568601973985820684) (lf 139653010899150) (lf 139653010899150)) (node (lf 3490077) (lf 7453376411968333201450) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 1053934678895329320) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9371954912317672259668) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 6493947549655459119124) (lf 66527500754985) (lf 66527500754985)) (lf 3490133))) (node (node (node (lf 1335435) (lf 92368305225768) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 136347495383084) (lf 3288670247) (lf 3288670247)) (node (lf 114362968211596) (lf 936857581996605510) (lf 114362968211596) (lf 114362968211596)) (node (lf 13577312604388730732592) (lf 7010483408616565243930) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 385041) (lf 981884783653765174) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 128656551526476) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 7305676339897124077576) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783983) (lf 7453367401470543560740) (lf 17114783983) (lf 17114783983))) (node (node (lf 14295408773) (lf 112155286667292) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 9150666024534118629430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709555343520) (lf 7010483400919983849484) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162411) (lf 7453376415266868084784) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 7822239234749645635624) (lf 1318945) (lf 1318945)) (node (lf 6912860231) (lf 1026940568653824090) (lf 6912860231) (lf 6912860231)) (node (lf 136355549880548) (lf 7969714097152671875092) (lf 136355549880548) (lf 136355549880548)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 1080956278874701864) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 119853613269036) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695943) (lf 6493884492663606050824) (lf 1695943) (lf 1695943)) (node (lf 1007699) (lf 7453367395972985421850) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 981896878281670732) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795094032) (lf 131956025983066) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 729173) (lf 7674728314962298044424) (lf 729173) (lf 729173)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 14563844233) (lf 128649974464540) (lf 14563844233) (lf 14563844233)) (node (lf 1144019320927797406) (lf 1053967664244621370) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930162274341) (lf 7231889365801174908940) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277113) (lf 7674755366246876266558) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 954855486825070632) (lf 2617548835) (lf 2617548835)) (node (lf 5973352517) (lf 1144039658134224996) (lf 5973352517) (lf 5973352517)) (node (lf 131407411765419) (lf 8560262109091584475156) (lf 131407411765419) (lf 131407411765419)) (lf 3457387))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 139646433280044) (lf 32438613270563) (lf 32438613270563)) (node (lf 132505178595533) (lf 7305586267904576503816) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 7453250305681208459296) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 1026940571136852058) (lf 9731940489) (lf 9731940489)) (node (lf 3691405335) (lf 16643981414) (lf 3691405335) (lf 3691405335)) (node (lf 1558312547387064394) (lf 5682263784414951669772) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326223) (lf 7674755353052736733222) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 1144039658134208540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 9150566957436944203852) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7674737324360576057356) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 7969903275824812474438) (lf 3408201) (lf 3408201))) (node (node (lf 55528357437477) (lf 1116985074618515496) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 909801899774525448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 100616656707747) (lf 1008906378532012076) (lf 100616656707747) (lf 100616656707747)) (node (lf 12249124497688531386436) (lf 936836691275677728) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762365821102) (lf 7453376400973216923670) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 42333143965709) (lf 16107233392) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532857727317475340) (lf 14630469690) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 7674584199774221926408) (lf 14698586323) (lf 14698586323)) (node (lf 16712007896) (lf 8560036937906308562980) (lf 16712007896) (lf 16712007896))) (node (node (lf 10403111059) (lf 1144046255204073483) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 981884781170737206) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139653010800798) (lf 6125012663782550487052) (lf 139653010800798) (lf 139653010800798)) (node (lf 3244321) (lf 7674755355251759988778) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 11274764328) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227497) (lf 7453178241490100633620) (lf 62129454227497) (lf 62129454227497)) (lf 3473751))) (node (node (node (lf 1597603) (lf 819747500218302504) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1053954470104891436) (lf 7046766631) (lf 7046766631)) (node (lf 7449747535) (lf 972891876573773904) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 7674566195271317061658) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 647199) (lf 1026920777309929483) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708356) (lf 7305703361494888349704) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204243271870) (lf 8560181053094384680996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671546515) (lf 12214255644) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 981896874993221690) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806339) (lf 7674566187574735667212) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 8560199074089963962416) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652048) (lf 1008898681950650408) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13826056326) (lf 1117012562409209946) (lf 13826056326) (lf 13826056326)) (node (lf 136355549880488) (lf 8560036929110215540756) (lf 136355549880488) (lf 136355549880488)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 1138732) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 1144034160575987756) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465229) (lf 7674476113383164837896) (lf 5436465229) (lf 5436465229)) (node (lf 2023651) (lf 7674737332057157451802) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 1117004867103031372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879653521) (lf 15033221216) (lf 11879653521) (lf 11879653521)) (node (lf 991321) (lf 7674737322161552801800) (lf 991321) (lf 991321)) (node (lf 3260681) (lf 7674701309857208188966) (lf 3260681) (lf 3260681))) (node (node (lf 118757994446996) (lf 1080976068271767580) (lf 118757994446996) (lf 118757994446996)) (node (lf 1450145) (lf 1117021358502264890) (lf 1450145) (lf 1450145)) (node (lf 107598678076771388835266596) (lf 7969759128750899150860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 8560226103384309628990) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 981877084589342760) (lf 11208532131) (lf 11208532131)) (node (lf 5973254153) (lf 9150666049822886068324) (lf 5973254153) (lf 5973254153)) (node (lf 129207784521898) (lf 6493947550754970746902) (lf 129207784521898) (lf 129207784521898)) (lf 3408241))) (node (node (node (lf 1122313) (lf 1138746) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 1117024657037197356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178579089) (lf 5903651732698609958920) (lf 132505178579089) (lf 132505178579089)) (node (lf 1040503) (lf 7453367399271520305184) (lf 1040503) (lf 1040503))) (node (node (lf 10805715081) (lf 1144034161448697946) (lf 10805715081) (lf 10805715081)) (node (lf 7986405415) (lf 139653681234026) (lf 7986405415) (lf 7986405415)) (node (lf 14698569931) (lf 6272559594774731063308) (lf 14698569931) (lf 14698569931)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 1117024657037197340) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8338874188302428700867) (lf 8634103159368411021388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 7969903243938975268876) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8560262136579375169606) (lf 3244363) (lf 3244363))) (node (node (lf 125905424130211) (lf 9372062974519473537064) (lf 125905424130211) (lf 125905424130211)) (node (lf 129206509478091) (lf 891789699885613068) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 8560036930209727168534) (lf 62129856897103) (lf 62129856897103)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 2953019403) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 1116992771199516716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082885) (lf 909818392448942118) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 7969903249436533407766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 15704342586) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 7010510420318724866056) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8560054952304818077732) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 1008898681950502940) (lf 14161240211) (lf 14161240211)) (node (lf 20938948662) (lf 9371954895824997842998) (lf 20938948662) (lf 20938948662)) (node (lf 193520556769360) (lf 7305604284502109274124) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227941) (lf 8560226092389193351210) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 123156577386536) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276495052932) (lf 1117009263874326612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 6125039689778361270292) (lf 8121098345) (lf 8121098345)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 1008898684836642856) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 1008922871206674476) (lf 2751766537) (lf 2751766537)) (node (lf 12322920481182758551622) (lf 1071971068376105040) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132506722107568) (lf 8560027925209495666714) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (node (lf 118761551593620) (lf 8560081958509419560968) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227907) (lf 7010528451209908797478) (lf 3227907) (lf 3227907))) (node (node (lf 10805764245) (lf 835612) (lf 10805764245) (lf 10805764245)) (node (lf 96114251522628260181950494) (lf 981901273039798330) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8781695110963702595632) (lf 3178801) (lf 3178801))) (node (node (lf 1319071) (lf 7822338313941447966760) (lf 1319071) (lf 1319071)) (node (lf 7047012421) (lf 8855464099248444571744) (lf 7047012421) (lf 7047012421)) (node (lf 61030211084331) (lf 7305793440084505690132) (lf 61030211084331) (lf 61030211084331)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 116557561364524) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289417) (lf 1144037459110920236) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 7231790284410349322248) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 8560199061995336056858) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1026937272333533268) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 139653010145376) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120967257) (lf 7674755336560062316552) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1026937269984591900) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8412670172889455689804) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 8560081960708442816524) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162431) (lf 8560181070686570725444) (lf 3162431) (lf 3162431))) (node (node (lf 11476983971) (lf 1008898682353614888) (lf 11476983971) (lf 11476983971)) (node (lf 7047094281) (lf 1117024657037197414) (lf 7047094281) (lf 7047094281)) (node (lf 7315742797) (lf 7010483406417541988374) (lf 7315742797) (lf 7315742797)) (lf 3506545))) (node (node (node (lf 11342585993) (lf 14227767307) (lf 11342585993) (lf 11342585993)) (node (lf 1053937981793255562) (lf 112162400469046) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080978823360118928) (lf 8559982879317617229832) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974903) (lf 7674737335355692335136) (lf 974903) (lf 974903))) (node (node (lf 14027071633) (lf 1080987064931844192) (lf 14027071633) (lf 14027071633)) (node (lf 65425170161703) (lf 981884780365168694) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410617757850) (lf 7305577262904345001996) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293463) (lf 8781695105466144456742) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 819747494782402600) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1117004865827815500) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 8560262104693537964044) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 8781587038866296668234) (lf 3457357) (lf 3457357))) (node (node (lf 1026913085091496068) (lf 14227767340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 936825696562053132) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438291535) (lf 7969759134248457289750) (lf 69826438291535) (lf 69826438291535)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 116557561364508) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 123151745237036) (lf 1384489) (lf 1384489)) (node (lf 114362968260804) (lf 909831586185822270) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112159850864778) (lf 17046683659) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228243499) (lf 116561923440716) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 7674593206973476683784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884832141422) (lf 8560081973902582349860) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1243008891726479364) (lf 1116985074618007580) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 9371972910223507357750) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272273) (lf 6051252709085342334988) (lf 15101272273) (lf 15101272273)) (node (lf 3260711) (lf 8560145030894435418160) (lf 3260711) (lf 3260711))) (node (node (lf 1302683) (lf 131952670539816) (lf 1302683) (lf 1302683)) (node (lf 6912794691) (lf 9150666041026793046100) (lf 6912794691) (lf 6912794691)) (node (lf 136905372803301) (lf 7231844334202947633172) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 92368305700904) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 1080980466318344236) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 5682227753418909384712) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 123154631229498) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (node (lf 1540295949653000214) (lf 7674701293364533772296) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 3318163) (lf 8560054953404329705510) (lf 3318163) (lf 3318163))) (node (node (lf 14563942551) (lf 17046683676) (lf 14563942551) (lf 14563942551)) (node (lf 17114325167) (lf 1117012562409111610) (lf 17114325167) (lf 17114325167)) (node (lf 1053967672365564066) (lf 7305658327697637818380) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3309873) (lf 8560172060188781084734) (lf 3309873) (lf 3309873))) (node (node (lf 15100813457) (lf 8855355982071061905448) (lf 15100813457) (lf 15100813457)) (node (lf 5436399625) (lf 9150666047623862812768) (lf 5436399625) (lf 5436399625)) (node (lf 109412288176133265261412394) (lf 7674737328758622568468) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457383))) (node (node (node (lf 73735) (lf 9328967724) (lf 73735) (lf 73735)) (node (lf 1044931881915957384) (lf 1144039658134208556) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7584096337) (lf 8559955857719852957704) (lf 7584096337) (lf 7584096337)) (node (lf 958565) (lf 7453223284083444187168) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 1080980467862077524) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 8560226073697495678984) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 7674737338654227218470) (lf 3211535) (lf 3211535))) (node (node (lf 32437673615379) (lf 1144030862041055260) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 7674728317161321299980) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309887) (lf 7969930296323065118788) (lf 3309887) (lf 3309887))) (node (node (lf 15235113123) (lf 8855464068462118993960) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098593280008) (lf 9372026982006338224234) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7584194605) (lf 6493992586751244533782) (lf 7584194605) (lf 7584194605)) (lf 3473779))) (node (node (node (lf 221195) (lf 15033491552) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7674566185375712411656) (lf 1728595) (lf 1728595)) (node (lf 139654621749430) (lf 8560226086891635212320) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1543675923) (lf 1053967666459263076) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 918834386387435574) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603727) (lf 8559955859918876213260) (lf 17114603727) (lf 17114603727)) (node (lf 3277083) (lf 8560081977201117233194) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 981877083783659560) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6778560517) (lf 9372062994310682837068) (lf 6778560517) (lf 6778560517)) (node (lf 66528037642343) (lf 7453160227091591118868) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375445) (lf 8781695132953935151192) (lf 3375445) (lf 3375445))) (node (node (lf 1368103) (lf 835628) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 936831193717538838) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090799) (lf 7453340372176197894166) (lf 132507192090799) (lf 132507192090799)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 918834384642424876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 936833392740794394) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374734) (lf 7453367393773962166294) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1400971) (lf 1138790) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 7231862342004387381256) (lf 745555) (lf 745555)) (node (lf 136905708339416) (lf 7453232293481722200100) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10403094675) (lf 1080992562758418538) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 954863183406465078) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159933730974) (lf 6493929530858903093260) (lf 123159933730974) (lf 123159933730974)) (node (lf 3522845) (lf 7674737340853250474026) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 1080956277062205480) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1026937270118940756) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274537) (lf 7010456383720266088468) (lf 7047274537) (lf 7047274537)) (lf 3359063))) (node (node (node (lf 1597579) (lf 11275395112) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 954875276826345516) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 936857582399258694) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 7231844337501482516506) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647185) (lf 1008906381149601846) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 131955086458956) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 7453250292487068925960) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388927) (lf 7674728330355460833316) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558232961156) (lf 116553870049308) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7231844329804901122060) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7674737344151785357360) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793629) (lf 819747498003709992) (lf 53328528793629) (lf 53328528793629)) (node (lf 113263053914246) (lf 8855464095949909688410) (lf 113263053914246) (lf 113263053914246)) (node (lf 1117024664621449384) (lf 7453223277486374420500) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 1144006673658003496) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 1053962166686400556) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714439) (lf 7231754255613330292744) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7674728324857902694426) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1026932874555457612) (lf 1433759) (lf 1433759)) (node (lf 11879702697) (lf 136354072559706) (lf 11879702697) (lf 11879702697)) (node (lf 8120901717) (lf 7969876220142187741192) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 8560081975002093977638) (lf 3178761) (lf 3178761))) (node (node (lf 14563942537) (lf 136347495383068) (lf 14563942537) (lf 14563942537)) (node (lf 1564849) (lf 1080989262411497530) (lf 1564849) (lf 1564849)) (node (lf 107598678076773038304280644) (lf 7305676342096147333132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309881) (lf 7969903271426765963326) (lf 3309881) (lf 3309881))) (node (node (lf 2885984291) (lf 9150539916047970631720) (lf 2885984291) (lf 2885984291)) (node (lf 7047094341) (lf 8855491123045232099428) (lf 7047094341) (lf 7047094341)) (node (lf 130857656139978) (lf 5903651740395191353366) (lf 130857656139978) (lf 130857656139978)) (lf 3285391))) (node (node (node (lf 1237127) (lf 12214255627) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 1080992560946429996) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353743) (lf 7453160220494521352200) (lf 132506252353743) (lf 132506252353743)) (node (lf 991351) (lf 7453277327278972731424) (lf 991351) (lf 991351))) (node (node (lf 10805715085) (lf 1053962168901124186) (lf 10805715085) (lf 10805715085)) (node (lf 4228309031) (lf 17046683750) (lf 4228309031) (lf 4228309031)) (node (lf 1558312547387064346) (lf 5903624713299868942348) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3178773) (lf 7969903258232626429990) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 131948912361500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 9150593979034708475980) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 8560181039900245147660) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7969930297422576746566) (lf 3457353) (lf 3457353))) (node (node (lf 55528357404677) (lf 1144006672785391656) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 972852294557827080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 7453232285785140805654) (lf 62129856929895) (lf 62129856929895)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 100064886702087) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 1026920777309929516) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124497688531386380) (lf 1044925281758674980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1144046262788145326) (lf 7674737329858134196246) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 42334217805837) (lf 16107044875) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 15033172026) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 7969732104954111623176) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7305676355290286866468) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 11274616860) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652608147614) (lf 6272586616372495335436) (lf 139652608147614) (lf 139652608147614)) (node (lf 3277089) (lf 7969903260431649685546) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 112161460944936) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 9371972926716181774420) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032805) (lf 7674539170375017906196) (lf 8121032805) (lf 8121032805)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 92368305340456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1080976068271767596) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 972891876976427088) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957392) (lf 7969714100451206758426) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 647215) (lf 1026920779927552054) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708308) (lf 7453277314084833198088) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162371) (lf 8781541981979301953572) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 475164) (lf 12282159251) (lf 12282159251)) (node (lf 11732412989545260630046) (lf 1053954470104891450) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 7969714092754625363980) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 8781560002974881234992) (lf 3391789) (lf 3391789))) (node (node (lf 1297089471455674396) (lf 1026913080728567848) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 113263053914246) (lf 9372026973210245202010) (lf 113263053914246) (lf 113263053914246)) (node (lf 1117024664621449384) (lf 7453250299084138692628) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 100064886702124) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 1026943867054456876) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412365) (lf 8559919828922833928200) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 8560181047596826542106) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 981901276328181844) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 128657893703776) (lf 16174686377) (lf 16174686377)) (node (lf 6510288981) (lf 7969885227341442498568) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 7969849215037097885734) (lf 3293449) (lf 3293449))) (node (node (lf 118757323341960) (lf 1117004865827602460) (lf 118757323341960) (lf 118757323341960)) (node (lf 12752126112) (lf 1144046255204073530) (lf 12752126112) (lf 12752126112)) (node (lf 107598678076773038304034852) (lf 8560054939110678544396) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 8560262132181328658494) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 8634058103580927934504) (lf 11476967587) (lf 11476967587)) (node (lf 7046995977) (lf 9372026978707803340900) (lf 7046995977) (lf 7046995977)) (node (lf 1071985919098699946) (lf 7010456384819777716246) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 13690830859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 1144046255204073516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353681) (lf 7305604282303086018568) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 7674728328156437577760) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 1026943869403299936) (lf 11879456905) (lf 11879456905)) (node (lf 7986405399) (lf 136355548954736) (lf 7986405399) (lf 7986405399)) (node (lf 14698569883) (lf 6493920523659648335884) (lf 14698569883) (lf 14698569883)) (node (lf 3211543) (lf 8560226090190170095654) (lf 3211543) (lf 3211543))) (node (node (lf 119857371897994) (lf 1144046255204073500) (lf 119857371897994) (lf 119857371897994)) (node (lf 1613893) (lf 8855464088253328293964) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 8560199054298754662412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342667) (lf 8781623065464292442182) (lf 3342667) (lf 3342667))) (node (node (lf 125905424130181) (lf 12214255660) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410282221763) (lf 909804098395127820) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574799) (lf 6494019608349008805910) (lf 69826572574799) (lf 69826572574799)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 229387) (lf 1204357) (lf 1204357)) (node (lf 819747502366670982) (lf 1144014369366392876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 936839990213214246) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 8560199059796312801302) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112709673787525) (lf 16643981323) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259887) (lf 16107044922) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 7231871349203642138632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 7305703376888051138596) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 92365822165020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171531867439144) (lf 1026920777444524086) (lf 171531867439144) (lf 171531867439144)) (node (lf 193520556769312) (lf 7453178237092054122508) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162407) (lf 8781587021274110623786) (lf 3162407) (lf 3162407))) (node (node (lf 1319071) (lf 125355600674856) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 1144030862041202772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 6272613642368306118676) (lf 66528037642281) (lf 66528037642281)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 1026913083077722152) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 1026937269984591916) (lf 7046766629) (lf 7046766629)) (node (lf 14027448523) (lf 1071971068778758224) (lf 14027448523) (lf 14027448523)) (node (lf 974965) (lf 6272640667264605274138) (lf 974965) (lf 974965))) (node (node (lf 1302673) (lf 1080963973643681803) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (node (lf 5973368855) (lf 7231979435594699227144) (lf 5973368855) (lf 5973368855)) (node (lf 3252619) (lf 7305676356389798494246) (lf 3252619) (lf 3252619))) (node (node (lf 10134659209) (lf 15704342556) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 116555078336570) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 8560027917512914272268) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7305793463174249873470) (lf 3211569) (lf 3211569))) (node (node (lf 15100813471) (lf 8265060171711282511912) (lf 15100813471) (lf 15100813471)) (node (lf 4765294601) (lf 9371972933313251541088) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 7453367392674450538516) (lf 61030076604459) (lf 61030076604459)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 123154631229484) (lf 13221666949) (lf 13221666949)) (node (lf 792726454291169416) (lf 1053967664244621356) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510223437) (lf 7305577260705321746440) (lf 6510223437) (lf 6510223437)) (node (lf 1728691) (lf 8781559990880253329434) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026937272601968724) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 15301656676) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 7969903241739952013320) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 7453367402570055188518) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 116555078336540) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 954875278034370636) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 7453340366678639755276) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211583) (lf 8781541999571487998020) (lf 3211583) (lf 3211583))) (node (node (lf 12013854883) (lf 8855446054063609479208) (lf 12013854883) (lf 12013854883)) (node (lf 7047159817) (lf 1144046255204073574) (lf 7047159817) (lf 7047159817)) (node (lf 7315742765) (lf 7453205264187376533526) (lf 7315742765) (lf 7315742765)) (lf 3359091))) (node (node (node (lf 756683911430455428) (lf 14228217940) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128654538793098) (lf 116560447045686) (lf 128654538793098) (lf 128654538793098)) (node (lf 8855446076609906966672) (lf 7231844327605877866504) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114800375) (lf 7674755349754201849888) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101288655) (lf 7453151215494289850380) (lf 15101288655) (lf 15101288655)) (node (lf 3162395) (lf 7305703380186586021930) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 92362869407784) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884293) (lf 8855491109851092566092) (lf 5704884293) (lf 5704884293)) (node (lf 66527500755045) (lf 8781695091172493295628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490125) (lf 8560262142076933308496) (lf 3490125) (lf 3490125))) (node (node (lf 1026913085091496068) (lf 14630469676) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314768067) (lf 972854493581082636) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 7453277321781414592534) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 123154631229468) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 125351036928044) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 909831586588475454) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695761) (lf 6125039693076896153626) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112159649513604) (lf 17046790270) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449468971) (lf 123158993305676) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 7969741112153366380552) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 7453340379872779288612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981046450943836164) (lf 360476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 1053942375477198902) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272225) (lf 6125039685380314759180) (lf 15101272225) (lf 15101272225)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (node (lf 6912860231) (lf 9372026969911710318676) (lf 6912860231) (lf 6912860231)) (node (lf 132506789388457) (lf 7305631310497920057364) (lf 132506789388457) (lf 132506789388457)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1053934681110429736) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 1117009263874179116) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 5903588682303826657288) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 7453277323980437848090) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 128652189450298) (lf 1433739) (lf 1433739)) (node (lf 62125695672361) (lf 125358956118106) (lf 62125695672361) (lf 62125695672361)) (node (lf 1540295949652901910) (lf 8560145008904202862600) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 3326211) (lf 7231916401692590342182) (lf 3326211) (lf 3326211))) (node (node (lf 14563860617) (lf 1116992771199516700) (lf 14563860617) (lf 14563860617)) (node (lf 17114325151) (lf 1144034160575987770) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069)) (node (lf 3178809) (lf 7453376422963449479230) (lf 3178809) (lf 3178809))) (node (node (lf 1843361) (lf 9150503887250951602216) (lf 1843361) (lf 1843361)) (node (lf 7047159879) (lf 1053967664244637796) (lf 7047159879) (lf 7047159879)) (node (lf 109412288167125515646877738) (lf 8560181044298291658772) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3359083))) (node (node (node (lf 188423) (lf 128652189450284) (lf 188423) (lf 188423)) (node (lf 1044931881915941000) (lf 128649974825004) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223377) (lf 6124994647185017716744) (lf 6510223377) (lf 6510223377)) (node (lf 958549) (lf 7010510433512864399392) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 1117009265149542484) (lf 3288604689) (lf 3288604689)) (node (lf 100067571941522) (lf 139653278580836) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007636) (lf 8560262102494514708488) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 7969885243834116915238) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1026943867054456860) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 9371900864724097204300) (lf 14161584323) (lf 14161584323)) (node (lf 125909249589412) (lf 7969876222341210996748) (lf 125909249589412) (lf 125909249589412)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 9150611973642008690728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9372063010803357253738) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 7010501420816051503126) (lf 7315693645) (lf 7315693645)) (lf 3506547))) (node (node (node (lf 352267) (lf 15033524320) (lf 352267) (lf 352267)) (node (lf 59926672416811) (lf 12214648886) (lf 59926672416811) (lf 59926672416811)) (node (lf 696403) (lf 8560009900915381501960) (lf 696403) (lf 696403)) (node (lf 2039929) (lf 6272640672762163413028) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1080989264223535204) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 8855355989767643299894) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114603679) (lf 8781316788803793485836) (lf 17114603679) (lf 17114603679)) (node (lf 3293467) (lf 7305766430581369323562) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 1008898681950535720) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 981901273845153876) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161895) (lf 6051225691885624573972) (lf 7584161895) (lf 7584161895)) (lf 3391829)) (node (node (lf 56628540153895) (lf 15704342572) (lf 56628540153895) (lf 56628540153895)) (node (lf 8634058123378647646346) (lf 765696606900404250) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203907735759) (lf 7674701301061115166742) (lf 140203907735759) (lf 140203907735759)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 954863182198259756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 909815093511405600) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374702) (lf 7674728322658879438870) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1663115) (lf 15704580202) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292772) (lf 13690830906) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 679955) (lf 7305649318299359805448) (lf 679955) (lf 679955)) (node (lf 16712122600) (lf 7674593222366639472676) (lf 16712122600) (lf 16712122600))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 9150539923744552026166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139653010899102) (lf 7453160222693544607756) (lf 139653010899102) (lf 139653010899102)) (node (lf 3178785) (lf 8560181056392919564330) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 1116985074618040360) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 7231817312605183361044) (lf 66528037642341) (lf 66528037642341)) (lf 3408215))) (node (node (node (lf 1335443) (lf 11274616843) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 981896874993221676) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465227) (lf 972886379418288198) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074417) (lf 7305631313796454940698) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 253963) (lf 1008906381418037302) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 136353133035596) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 8560054936911655288840) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783935) (lf 7453376408669798318116) (lf 17114783935) (lf 17114783935))) (node (node (lf 1237015) (lf 123151745122332) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 9372062982216054931510) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 7305631306099873546252) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7674755358550294872112) (lf 3244331) (lf 3244331))) (node (node (lf 53328528777233) (lf 8633895973994342301736) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 9371972930014716657754) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957033566376) (lf 7305658332095684329492) (lf 131957033566376) (lf 131957033566376)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1105964) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 1080983764853276716) (lf 97318121824393) (lf 97318121824393)) (node (lf 1958095) (lf 7305541231908302716936) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 8560172040397571784730) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 112159246565452) (lf 1695903) (lf 1695903)) (node (lf 132503030849705) (lf 139652607492186) (lf 132503030849705) (lf 132503030849705)) (node (lf 794713) (lf 8560172030501967134728) (lf 794713) (lf 794713)) (node (lf 3211529) (lf 7305766428382346068006) (lf 3211529) (lf 3211529))) (node (node (lf 87970997764232) (lf 1008918473160097820) (lf 87970997764232) (lf 87970997764232)) (node (lf 1564833) (lf 1144039658134208570) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280612) (lf 7453250294686092181516) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8560199081786545356862) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 9371900844932887904296) (lf 2886000675) (lf 2886000675)) (node (lf 5436383241) (lf 9150639028225121796196) (lf 5436383241) (lf 5436383241)) (node (lf 130857656139946) (lf 6051225692985136201750) (lf 130857656139946) (lf 130857656139946)) (lf 3342703))) (node (node (node (lf 1368199) (lf 12214951990) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1117021358502264876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353741) (lf 7674521149379438624776) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147447) (lf 7453340377673756033056) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 1080983766665396314) (lf 11879456909) (lf 11879456909)) (node (lf 4228309015) (lf 131957099724906) (lf 4228309015) (lf 4228309015)) (node (lf 1558312547386998810) (lf 6051198665889813790732) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195157) (lf 8560199068592405823526) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 136347495743516) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161633475) (lf 9371954907919625748556) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8781541968785162420236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490121) (lf 8560226107782356140102) (lf 3490121) (lf 3490121))) (node (node (lf 10773096719422698307588) (lf 8855491090059883266088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813212455107) (lf 666609718516678668) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574827) (lf 7674593214670058078230) (lf 69826572574827) (lf 69826572574827)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368305192988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1053942375476805676) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249124496039062568972) (lf 891803993536774182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696787118) (lf 8560181045397803286550) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 80999653353768227677749252) (lf 16107266160) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 15301640250) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8560027915313891016712) (lf 14295916691) (lf 14295916691)) (node (lf 1007723) (lf 7453250307880231714852) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 819747494782369820) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 1008906378935009334) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 8560199070791429079082) (lf 3293473) (lf 3293473))) (node (node (lf 10805829787) (lf 116559507521576) (lf 10805829787) (lf 10805829787)) (node (lf 954875284410613892) (lf 1053958868151615572) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 7969687075554907602964) (lf 66527500738601) (lf 66527500738601)) (lf 3359067))) (node (node (node (lf 1089541) (lf 954855489039663144) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 1117004865827602476) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 1044949470611832912) (lf 7449731147) (lf 7449731147)) (node (lf 132507124957360) (lf 6125057707475405668378) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 81605370723245044590002182) (lf 100064618659894) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 7674638242969750470664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 8560226089090658467876) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 15033171996) (lf 12282224791) (lf 12282224791)) (node (lf 11732696719070832476190) (lf 1080976068271767610) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6913024067) (lf 6272631652368769122316) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 8560226095687728234544) (lf 3457325) (lf 3457325))) (node (node (lf 1297089471455674384) (lf 1053934678895444008) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5436399685) (lf 9372063002007264231514) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 7453277320681902964756) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 112159514787884) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 1080987063388209196) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434573) (lf 5682263782215928414216) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 7674755346455666966554) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 132503030800529) (lf 131956428636256) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769429) (lf 8560181037701221892104) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 8560145025396877279270) (lf 3178765) (lf 3178765))) (node (node (lf 118757994446984) (lf 981901273039798300) (lf 118757994446984) (lf 118757994446984)) (node (lf 1597507) (lf 1144050653250650170) (lf 1597507) (lf 1597507)) (node (lf 128108474425541) (lf 7453277316283856453644) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 9150566937645734903848) (lf 12013838499) (lf 12013838499)) (node (lf 7047159889) (lf 1080992560946430054) (lf 7047159889) (lf 7047159889)) (node (lf 7584194667) (lf 7453178242589612261398) (lf 7584194667) (lf 7584194667)) (lf 3457393))) (node (node (node (lf 9731907717) (lf 13691347020) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715875) (lf 1144050653250650156) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080987069898670284) (lf 7453178234893030866952) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 974951) (lf 8560172043696106668064) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 1026943869671735392) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 139654083887216) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698504347) (lf 7010429357724455305228) (lf 14698504347) (lf 14698504347)) (node (lf 3227927) (lf 8781587019075087368230) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1144050653250650140) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6778560579) (lf 9150611993433217990732) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118569510) (lf 8781559983183671934988) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375437) (lf 8781695123058330501190) (lf 3375437) (lf 3375437))) (node (node (lf 92370051022980) (lf 475180) (lf 92370051022980) (lf 92370051022980)) (node (lf 129206375243971) (lf 909804098797781004) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574767) (lf 7010528442413815775254) (lf 69826572574767) (lf 69826572574767)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 1138716) (lf 1335429) (lf 1335429)) (node (lf 819750800968704134) (lf 112155286781996) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 112713566560397) (lf 909820591069544490) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 8560226081394077073430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79174300680324) (lf 16644137080) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449485359) (lf 16643981370) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 208915397509228) (lf 7453277329477995986980) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1220629) (lf 1053934678895296540) (lf 1220629) (lf 1220629)) (node (lf 20938948648) (lf 8634103147273783115830) (lf 20938948648) (lf 20938948648)) (node (lf 193520556703776) (lf 7674539165976971395084) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211559) (lf 8560262121186212380714) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 11275124776) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839556) (lf 8855491114249139077204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584161833) (lf 6493974571253223391252) (lf 7584161833) (lf 7584161833)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 1026913083346157608) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 116555078336556) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 1044953869060997208) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 7010510430214329516058) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (node (lf 5973270551) (lf 7305766411889671651336) (lf 5973270551) (lf 5973270551)) (node (lf 3260675) (lf 7453250308979743342630) (lf 3260675) (lf 3260675))) (node (node (lf 14563860629) (lf 16107044892) (lf 14563860629) (lf 14563860629)) (node (lf 12819292319) (lf 1026940568519524410) (lf 12819292319) (lf 12819292319)) (node (lf 15772442819) (lf 6272640659568023879692) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 7453367415764194721854) (lf 3244337) (lf 3244337))) (node (node (lf 15100813471) (lf 8412634124301227360296) (lf 15100813471) (lf 15100813471)) (node (lf 5973352519) (lf 1080987063388258400) (lf 5973352519) (lf 5973352519)) (node (lf 109412288176133265261609034) (lf 7674728321559367811092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 125353654517804) (lf 13221798021) (lf 13221798021)) (node (lf 1044931881915957412) (lf 1080989262411497516) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583965261) (lf 7453151213295266594824) (lf 7583965261) (lf 7583965261)) (node (lf 135255098540210) (lf 8560226083593100328986) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731785) (lf 116557293076564) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 8781559980984648679432) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397651) (lf 1080980466318344220) (lf 32437539397651) (lf 32437539397651)) (node (lf 97322144410151951708749891) (lf 8634031101774372962380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127558718603460) (lf 7305793435686459179020) (lf 127558718603460) (lf 127558718603460)) (node (lf 3244351) (lf 7674755369545411149892) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 9150593959243499175976) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098593296452) (lf 1144050653250650214) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584194661) (lf 6125057705276382412822) (lf 7584194661) (lf 7584194661)) (lf 3391859))) (node (node (node (lf 1138699) (lf 14630469643) (lf 1138699) (lf 1138699)) (node (lf 128654337392778) (lf 119858981978166) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080987069898670224) (lf 7305631303900850290696) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 7969903254934091546656) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 125353386098788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603739) (lf 7674512144379207122956) (lf 17114603739) (lf 17114603739)) (node (lf 3195163) (lf 7453277332776530870314) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 918826688060948520) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778626117) (lf 9150639015030982262860) (lf 6778626117) (lf 6778626117)) (node (lf 7047274597) (lf 5682272796012252938260) (lf 7047274597) (lf 7047274597)) (node (lf 3408207) (lf 8781623070961850581072) (lf 3408207) (lf 3408207))) (node (node (lf 125355399856260) (lf 15033172012) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1044912087619141644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735787) (lf 8560081966206000955414) (lf 140203907735787) (lf 140203907735787)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 128652189450268) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 128649974464556) (lf 2751782949) (lf 2751782949)) (node (lf 114362968260748) (lf 936853183950094398) (lf 114362968260748) (lf 114362968260748)) (node (lf 13577312605488510992464) (lf 6272613645666841002010) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 139275) (lf 954863185621057590) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 125358016593996) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 8560036922513145774088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1720444884832141374) (lf 8560145024297365651492) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1243039678052057092) (lf 100059182366748) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104751532957909018) (lf 1116992771199909942) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101206689) (lf 6272613637970259607564) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 7453367408067613327408) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 139649252048936) (lf 1302679) (lf 1302679)) (node (lf 843847) (lf 9372062998708729348180) (lf 843847) (lf 843847)) (node (lf 136904835899561) (lf 7453205263087864905748) (lf 136904835899561) (lf 136904835899561)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 1080956278606266408) (lf 2483200005) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 1144030862041055276) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1695947) (lf 6051162634893771505672) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 7453340374375221149722) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 131948912001035) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 14630568026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 10805747849) (lf 1144014369366392860) (lf 10805747849) (lf 10805747849)) (node (lf 140200551833775) (lf 1026943867054456890) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930162520133) (lf 8560036924712169029644) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211577) (lf 7674737351848366751806) (lf 3211577) (lf 3211577))) (node (node (lf 15100813457) (lf 9371864816135868874792) (lf 15100813457) (lf 15100813457)) (node (lf 5973270537) (lf 1080989262411513956) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962059) (lf 7674755343157132083220) (lf 131407411962059) (lf 131407411962059)) (lf 3391851))) (node (node (node (lf 319495) (lf 131950724382764) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 131948912361516) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 6493929528659879837704) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 7453232291282698944544) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 1144030862913814612) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 15704342630) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8781695088973470040072) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8560181054193896308774) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1080987063388209180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 8634058123372137234508) (lf 15235326147) (lf 15235326147)) (node (lf 127558718357668) (lf 8560172032700990390284) (lf 127558718357668) (lf 127558718357668)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9371972902526925963304) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 9372063014101892137072) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 7453223278585886048278) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 6125057697579801018376) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 6494001601647080685604) (lf 8121032793) (lf 8121032793))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 9150503894947532996662) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114554575) (lf 5682272791614206427148) (lf 17114554575) (lf 17114554575)) (node (lf 3391773) (lf 7453340383171314171946) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305586188) (lf 1026913080728453160) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289283) (lf 8412724220483030745172) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243881) (lf 6125012668180596998164) (lf 62129454243881) (lf 62129454243881)) (lf 3424597)) (node (node (lf 88858040197222780681601030) (lf 16107044908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 792718204664676378) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735727) (lf 8560145016600784257046) (lf 140203907735727) (lf 140203907735727)) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 96218610196643) (lf 981884780365135916) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535388872717) (lf 909815093914058784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317913600174) (lf 8560172038198548529174) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1155085) (lf 15704612970) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 14227767354) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 7453223270889304653832) (lf 6107586627) (lf 6107586627)) (node (lf 16712122584) (lf 7969741127546529169444) (lf 16712122584) (lf 16712122584))) (node (node (lf 14161191059) (lf 1144042957541720170) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 9371900852629469298742) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1144037465285836958) (lf 6051225687487578062860) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3211553) (lf 8781541985277836836906) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 100066832859176) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8855464092651374805076) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161893) (lf 7305604288900155785236) (lf 7584161893) (lf 7584161893)) (lf 3424599))) (node (node (node (lf 1597587) (lf 11275427880) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 1026932871938015276) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 936859781019861066) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 7453205266386399789082) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 385055) (lf 1026920779659116598) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 139651667968076) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7231916385199915925512) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718399) (lf 7674737337554715590692) (lf 17114718399) (lf 17114718399))) (node (node (lf 10256632915856606773254) (lf 136347495268380) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705583) (lf 954875276826345530) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 7453205258689818394636) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 7969903263730184568880) (lf 3260715) (lf 3260715))) (node (node (lf 1297054836638056464) (lf 9150404808059149271080) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13356253318) (lf 1053962166686498906) (lf 13356253318) (lf 13356253318)) (node (lf 136355080077480) (lf 7453232284685629177876) (lf 136355080077480) (lf 136355080077480)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 360459) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289447) (lf 1117012562409111596) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 7453115184498247565320) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 7453376403172240179226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695919) (lf 1053954472319729740) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 125359358771296) (lf 16174686383) (lf 16174686383)) (node (lf 8120967257) (lf 7453376393276635529224) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 7453340380972290916390) (lf 3227913) (lf 3227913))) (node (node (lf 972865490509791368) (lf 1026932871938015260) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819243169) (lf 1080992560946430010) (lf 12819243169) (lf 12819243169)) (node (lf 107598678058756990325784612) (lf 7674611223571009454092) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391803) (lf 8781560010671462629438) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 8412697174696010661928) (lf 6644129827) (lf 6644129827)) (node (lf 7047159877) (lf 9371999957110039068772) (lf 7047159877) (lf 7047159877)) (node (lf 130857655943338) (lf 6125012669280108625942) (lf 130857655943338) (lf 130857655943338)) (lf 3375473))) (node (node (node (lf 1630343) (lf 475147) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1144042956669141036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 8559964864919107715080) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800679) (lf 7305793446681575456800) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 1117012563684425818) (lf 14026940557) (lf 14026940557)) (node (lf 3691307031) (lf 136355146301546) (lf 3691307031) (lf 3691307031)) (node (lf 12765696388194831515674) (lf 6124985642184786214924) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227925) (lf 8781559997477323096102) (lf 3227925) (lf 3227925))) (node (node (lf 86871821664394) (lf 1117021358502264860) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235375299) (lf 1026932872072429644) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 7674755338759085572108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 8781587036667273412678) (lf 3195211) (lf 3195211))) (node (node (lf 10773348921001831055364) (lf 9150638995239772962856) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410416455883) (lf 666609718919331852) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574823) (lf 7969741119849947774998) (lf 69826572574823) (lf 69826572574823)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 2953019399) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1080963973643681836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124497688531337228) (lf 909818392046288934) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974385) (lf 7674755344256643710998) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 16643981319) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 835642) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 7969759141945038684196) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 92362869375004) (lf 12013756563) (lf 12013756563)) (node (lf 20938407976) (lf 9150593966940080570422) (lf 20938407976) (lf 20938407976)) (node (lf 53332287299617) (lf 7231817308207136849932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 8781559999676346351658) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878448541828) (lf 1080980466318491732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258153) (lf 6051252713483388846100) (lf 7047258153) (lf 7047258153)) (lf 3391835))) (node (node (node (lf 872488965) (lf 1008898684568207400) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1144026463994478636) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 1044949471014486096) (lf 7449731143) (lf 7449731143)) (node (lf 132507124760752) (lf 7453223280784909303834) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187979) (lf 1053942377691824182) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 14227914836) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 7969786148149640167432) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195139) (lf 8560262117887677497380) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 15301640220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 1117004865827602490) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 7453223273088327909388) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 8560262124484747264048) (lf 3522861) (lf 3522861))) (node (node (lf 1297089471455658000) (lf 1116985074618155048) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5973270597) (lf 1026943867188707424) (lf 5973270597) (lf 5973270597)) (node (lf 61030211084363) (lf 7453340371076686266388) (lf 61030211084363) (lf 61030211084363)) (lf 3506533))) (node (node (node (lf 13221601413) (lf 116557292929068) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 1117015860944044076) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 5903624711100845686792) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 7969903251635556663322) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 136354475212896) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 8781541966586139164680) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 8781505954281794551846) (lf 3195149) (lf 3195149))) (node (node (lf 118757994430600) (lf 1008922871206674460) (lf 118757994430600) (lf 118757994430600)) (node (lf 4765294659) (lf 8265096220299510841420) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425509) (lf 7969786150348663422988) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522875) (lf 7969885260326791331908) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 8412724196293774934056) (lf 15235063971) (lf 15235063971)) (node (lf 5973352457) (lf 1117021358502264934) (lf 5973352457) (lf 5973352457)) (node (lf 7315742821) (lf 6272613643467817746454) (lf 7315742821) (lf 7315742821)) (lf 3482023))) (node (node (node (lf 11342520453) (lf 14228185172) (lf 11342520453) (lf 11342520453)) (node (lf 95668988559498) (lf 12214288438) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229322190992) (lf 7674539163777948139528) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 7453376406470775062560) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 123154362843232) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 8560262118987189125158) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 11274649640) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412128323) (lf 9371972922318135263308) (lf 46734412128323) (lf 46734412128323)) (node (lf 1908841) (lf 8560226075896518934540) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 7969930299621600002122) (lf 3391821) (lf 3391821))) (node (node (lf 125355601207458) (lf 13690830892) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314784459) (lf 936825696159399948) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 7453250300183650320406) (lf 69826438324327) (lf 69826438324327)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 100064886702108) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 119852807700524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 909820591472197674) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 8781587010278994346006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918813498284261508) (lf 17046683655) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154468903) (lf 17046683706) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 7453232278088559411208) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 46731190509587) (lf 1080956277062172700) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576050203) (lf 9150611981338590085174) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401054597152) (lf 7969687071156861091852) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 7453340386469849055280) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 128654135607336) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9371999948313946046548) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 7010483405318030360596) (lf 8121032745) (lf 8121032745)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 92368037265448) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 1053958868151468076) (lf 7046832169) (lf 7046832169)) (node (lf 1712335) (lf 5460866824533992112136) (lf 1712335) (lf 1712335)) (node (lf 958547) (lf 7453232287984164061210) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 119856096297018) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1540295949653000262) (lf 7453340364479616499720) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 3293443) (lf 7969759143044550311974) (lf 3293443) (lf 3293443))) (node (node (lf 10805764233) (lf 16643981340) (lf 10805764233) (lf 10805764233)) (node (lf 17114325175) (lf 1080983764853276730) (lf 17114325175) (lf 17114325175)) (node (lf 15772442787) (lf 7231871351402665394188) (lf 15772442787) (lf 15772442787)) (node (lf 3260721) (lf 7674728344649111994430) (lf 3260721) (lf 3260721))) (node (node (lf 1319057) (lf 918826689806041128) (lf 1319057) (lf 1319057)) (node (lf 7047094343) (lf 1117015860944093280) (lf 7047094343) (lf 7047094343)) (node (lf 109412288176133265261609002) (lf 7453376399873705295892) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 9060532268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560081976655523119240) (lf 1117018059967332396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192781) (lf 7674512142180183867400) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 8560262112390119358490) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 1053958870366240852) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 131956697071716) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 7969930263337716285448) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 7453376409769309945894) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 1117009263874179100) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8855392030659290234956) (lf 13356277955) (lf 13356277955)) (node (lf 127558718603428) (lf 7453367388276404027404) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277119) (lf 7969903274725300846660) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 1026913080863129640) (lf 12013887651) (lf 12013887651)) (node (lf 12101532535097922191368) (lf 9150666053121420951658) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7584194637) (lf 6272631657866327261206) (lf 7584194637) (lf 7584194637)) (lf 3424627))) (node (node (node (lf 106507) (lf 14630871130) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898653840) (lf 7453205256490795139080) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783927) (lf 8781559994178788212768) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 125353654534244) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8412634131997808754742) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288607) (lf 7969660049559096819724) (lf 15101288607) (lf 15101288607)) (node (lf 3244315) (lf 7969786166841337839658) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 954855485616783400) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6778691653) (lf 9150666036628746534988) (lf 6778691653) (lf 6778691653)) (node (lf 57731273498665) (lf 6272568606372032331796) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342673) (lf 8781695128555888640080) (lf 3342673) (lf 3342673))) (node (node (lf 125355601207428) (lf 15301640236) (lf 125355601207428) (lf 125355601207428)) (node (lf 8634004080183119200394) (lf 936830094205911060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090831) (lf 7305766419586253045782) (lf 132507192090831) (lf 132507192090831)) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 139647305891868) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 131948912001068) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 936856482887630916) (lf 112713499443340) (lf 112713499443340)) (node (lf 13577312605488510992432) (lf 6493974574551758274586) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 253969) (lf 954863185889493046) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 13691043916) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 6494019600652427411464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 7305793448880598712356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14295408787) (lf 3892674588) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 9150639002936354357302) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622460577) (lf 6493974566855176880140) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408169) (lf 7674728336952530599984) (lf 3408169) (lf 3408169))) (node (node (lf 1564831) (lf 819747495050919976) (lf 1564831) (lf 1564831)) (node (lf 56630151012419) (lf 9371954915616207143002) (lf 56630151012419) (lf 56630151012419)) (node (lf 136905372803241) (lf 7674566191972782178324) (lf 136905372803241) (lf 136905372803241)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 1080956277062172683) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 1008926169741606956) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 7305793443383040573466) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 954875280517398604) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 128657491050586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510288981) (lf 7453367386077380771848) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 7453277330577507614758) (lf 3482023) (lf 3482023))) (node (node (lf 14563942549) (lf 119852807700508) (lf 14563942549) (lf 14563942549)) (node (lf 140200551833759) (lf 1144037459110920250) (lf 140200551833759) (lf 140200551833759)) (node (lf 55531981545509) (lf 8781397853597086302220) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227961) (lf 8560181067388035842110) (lf 3227961) (lf 3227961))) (node (node (lf 1335331) (lf 8412670153098246389800) (lf 1335331) (lf 1335331)) (node (lf 7047012361) (lf 1117018059967348836) (lf 7047012361) (lf 7047012361)) (node (lf 131407411962027) (lf 8560226080294565445652) (lf 131407411962027) (lf 131407411962027)) (lf 3441003))) (node (node (node (lf 581639) (lf 139647305891884) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 136347495743532) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573325) (lf 7231799291609604079624) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 8560036935707285307424) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 5436219409) (lf 5436219409)) (node (lf 3691405351) (lf 16107044966) (lf 3691405351) (lf 3691405351)) (node (lf 50033349713947) (lf 5534689831825006821388) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 8781541983078813581350) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 8855419052257054507084) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7453376395475658784780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457347) (lf 7674755370644922777670) (lf 3457347) (lf 3457347))) (node (node (lf 55528357404707) (lf 1080956277062680616) (lf 55528357404707) (lf 55528357404707)) (node (lf 99739700883462732043010058) (lf 909801899371872264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 6494001593950499291158) (lf 7315497005) (lf 7315497005)) (lf 3375481))) (node (node (node (lf 1155211) (lf 15301959780) (lf 1155211) (lf 1155211)) (node (lf 59926403964965) (lf 131953610063926) (lf 59926403964965) (lf 59926403964965)) (node (lf 5704933443) (lf 6272631650169745866760) (lf 5704933443) (lf 5704933443)) (node (lf 13872496543863466164312) (lf 7010510435711887654948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570256915) (lf 128651921014886) (lf 5570256915) (lf 5570256915)) (node (lf 135801968320663) (lf 9371864823832450269238) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114554527) (lf 6051207673089068548108) (lf 17114554527) (lf 17114554527)) (node (lf 3473693) (lf 7453367404769078444074) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 92365822197800) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 9150593983432754987092) (lf 125907840311491) (lf 125907840311491)) (node (lf 8121032807) (lf 6272586620770541846548) (lf 8121032807) (lf 8121032807)) (lf 3473749)) (node (node (lf 88859811084653856798556166) (lf 16643981356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 909811794976522266) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 8781505945485701529622) (lf 140203773485263) (lf 140203773485263)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p36780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44563f586f2a22710e420e511181f2049a887c02700260e42886c0eb00e701840394fb1808e3ec2885c44521dd44260e481f0a0a7414c1354f9981063e62883c4df0fa51b7636e80aca1a70174869510581e610d4064510381e6440621b80c88ddb094403946db80b202b402c86d70db61fac3ee86c30dda01ac093821905ba083a871c05921c543fe03283a8a1fb42f40d650e186a6438287dc059044e01ac00281fca0cb419405650f9852e40da87bc0f321e91d9e3f68766a1eb020c15180c887f302141fc50f385f20d02878c0e521dd0ff604283fca1df019415280c8a1db0b8c81b50eb886e142a874c2ef0e35439e135800b02b943968478724a1c7088c1608fd9206d42c602c8033038642c413546e18dc202b2870c5b307c5437e13b82bca1bb1b5c0565039a07207fa3eac7f30faa191a86dc059043e00cc03550d9862e0caa86bd08f0e69411e06a822305221c6e02c906d0f321c6c0fe800b000a411a836c0590d961bc48365065a0ca080a3abc7c30ead435631482d0a09702b482581aca1a703f40c3807b062e0bbc0ae90c320ce1bda868c7990e51433e154860ca19b072c0f646d98db202b2865c2a90c55424684881a6a1930144863c1c903d9431684786d0a18703f40934265862e0992860c48309c540ae032902aa17f01ec13247478fe61d1a85ed0670e1142ee3e18726a173099c85bc08d216b1ca43cc86d4a16701fc072907c8eef06ec29046bd8d7a1dda858c729001a1e6435b50af8d2a1f843f987f08d831b043c0502b854a40aa856c4770a2542ae400878f8fe61e3a854d0670e491f8e3f287e28dbf1b7c05650a78f161e94403477b8fe61dea7ebc7211fae0af2852c4650c5d1a76334869ca147065c1a050a185aa0c9418e509f81c640ba3fec7ff0ffa404a84ec4390191426e0709074a133017436e8719015a17c41025053815a414c39150978fd61c8284ac1c50aca0812849c7dd0e2d4246384908f8fba1b1a844c05d044642223a2c7ff0e8942360628340a1171c8c39982bea11300c403550878fda1b3a7cdd033057d1f4e32386951f361f4a842d0810d39420e32b901321031a547cd87fca0ff151481fc647207e1e9a83ec04d012941ee03d805d038a41bc133871520f31fb43915065a0ca1c5a83bc05d20dd41d603f804301291af605686bd0dc141ce36d80aca0e310f4285506f838a07fa359c0fd20c51ab602d80d7046a02b436b86db0d5a1acc36186ed20db01ac00181269f5f011c7d7506b811a0af436787338fda1cca834c08508660322831d0630159419e3ee86eca0cb1f7436d50638dba1ce67e981268d731ae439c50618bde27e2817c07f205d417e3f586e8a0bb016c01980d5206301ac05690310d85416e3e186f8a087410c3895059830e049a82bc7eb0e2541563f686f4a0a71fb436c505180f60a3c06d904ca09f017411081fd034e1c4c3f58704a09b069c056904ba0621c120b5c08102d5412637787c30e31411e093806b208b1ba4821c7eb0d8541060d381190e0e1b963f686e4a07f1ffc3e941f7810607da7e3c0851f8d40f635c871aa07720043dec7f30f7940e638d80ad0d721b7a0fbc2ad04e507be0f7801503ed05b6040816ca06f07140fe416d821205b281ac2bd206702b439890318fd61b5a817c04b012940b605980b5068140ae0e4820ea053019415881c904211f3630f86bf8d7e1f3234dc65f0d363e367c6867ea04f005c01481eca04b01247d35023844215a2810c0eb05a1407e2238418a03b02040b6501b89a211642c88fe4a033074c0ea86548d831b043f4501780e2053280ac6610afe19fa0bbc15702ed404e32f8ffe9ff33fe43a250118cda403e1ce84b6a01b031c28450018d2a145480087f0a01719d434350099f9200aa803c66b0d39401628890038ef640063f9879c9fff1a2c34e4f6b898a0e747b547d78fae191a7fec4690c5d1df63f2877c9ff719cc354478d8ffe1e327fcc7ff0fbd3fde25b8ff58ef21e0e3ff87829fe33fc432a4ff3859e0b1c0644ff1804a009c29c4fef855a09ba7f6c2ab04e13fae1c184189fd30fbc20c4fe78d161a6430e87fd0ffe1f1a7f2c67f1fc7144423bc7e30fca1e7a236c46d016e11da7f0c65b098211ec24c4fdf8026009c1c64fdd839609ba7edcfdb19ae0edc6654fdb9faa33641dd8cc89fb31c4c7ebc7eb0e611d463f587509fab0f341da8ccc9fa71f0c3774fd1833a140433b812e9f9f02f4060802a9f9b19642a58fcb8d2a1eac3f287f49f9307340e786548747019c21d83a29f8f10f41fe4fc58ce614027e1c06707553f0631586311f7f0aa47dec44501913eee08384929f73064c2814fb78ce61a1a7dac51d1f6710dc23a4fb180c203ac12580729f5f018412780729f5b0aa43054fa1810a0d647d04fab886a141603383570749140628280c50a013ea621a84749f4f018407680729f4b064c28e84370a0d3e8e0308f9e9f43104421983f49f3f10d41d14f9d89c21a543c68f9b8ffe1fba7ccc2af04e53e5e0e8826e8b731a3c2e883dd0b713e563f087a98fe61ea27c9c68f0bbe3e461428f8f8d2a1cb43e787f69f1b1f7c7c5c7ff0ff93e2626c868682d304440b44f87891612340154f8593fa174c5724f8383a20aac10b4f818d1e120c2704f7f898a114c7bd467f8cae19fa7bec45508b22d8a7bdc39d07a9) (ReplayFast.packedGroup 6 0x9ae03d826a87c701f41f146998d161a6218dc6910635139e34784e689c71a3c27143218d220c8218fc691063d0c76348831c8933196c24c469f8d161a7a2a5c6590a95150e32c85428a8b19642a247c18fca1f5a3dbc7e50f6d1e1e3f287868f571f943d547a58fe61f6a3b7c7f30edd1cae3f9872a8dfb1fcc37e46b18fba1ac239fc7dd0e7d1c463ee87108dcf1f74373475d8fd64372355c7eb0d551d3e3ae874e8e5f1d7439747038eba1c0a3d1c7a50f451e563d287948f171e943c547818f4a1e023b9c7a50ee51d963d287648e031e9438043558f9e0d523ddc7cf0f811ee63e787b88ee31f3c3b847638f9e1d8a3d6c7cf0f591ece3ff87ba8f331ffc3d9475b8eb61f123a1c7990e851d063e187408e171f0c38546af8fda1aba387c7ed0e1d1a563fd86948fdf1fe434a47db8fe21a523ecc7ef0d291dd63fb86948ebf1fd434a46478fb6191a35dc7d90c8d10c63ba843086ab1d7c1aa400d8d76003235bc6b700191ad635a800c8d631ac400646af8d5e0032355c6ab00191b1e06a80590d8d3fbe18b818905320caa7f6c0590302035c111803102de1b1a7eec05d21f13ed607e805b20b13ea60c0913e9f3f10d487f4f978d1e430234ec68b0d393e0e0418fec9e2f020c7f7473981063f72390c0671f3d1c5e0768fa88e2703c47da43f5810a0fd204dc07f0135083e032820e87ef02141fb43fb810a0fea10bc065042d084e032821284230194108421580ca0852137c08304dd09c6041827084e7020c13946f381063e5a13ac08304e904be031812e812f01fc04b409980fe02620b4c08102d1059e0408166874f019c1d343a980ce0ea21d1c35f07451ba60768fae8daf01947c146cf856a4272056c6e9015a1b3c76342698446036c0c081c500f20a4402e80fb02de00c484486c30fd61aac37987130e420034134913e8d9f0d2c77e81c51c7a01e478b8291026236bc3678d5301a209e401b817321711b3e71e81311b5e3bf40e280791e2e0a4403f80e3026e32dc06b90890d861fac390826704ee41f474d444d823611fc3e9426982be41bc81b82670a5a121c18c866f04f61f4a056c6e9225a44cc38b8293015a09a471b8c6d1a2638e4713822300ee09e40e282670e66445a134c18904d201742268ca31a8a398406b8223005e05c4363d09100d5113603c8293062e0714135844d044643b2226c29318ee4494623426980f20a4c75a8c971cba34ec18b80d702e200bc13c8738815b09a471c8d45026236ac0b98eb51946088c06b805d031201e4018829321121b0c36286c70fd61fb43ee86d70d9e1cd4056808f05820ffc211860f089a449c7844269852601ec1348e3718da344c0e280d7044609e47eb426980f604c41498189062e09a40e2826b0e4a1f7489d514398aa05cc623426980f634ec6d3827901f605cc13486f902b944ce89691330e2f38ec75f8ef500f20c5c14e81c50e2d44fe03c80fb02de0572899d12d0dd244cc651913f0695450629a802aa27f3ad411180d700ba0a4c03f80e3026236ac17190890d861fac38981fd038241f4746472d8f9e1cb2899d133069544f626883128e2f09ac39287dd0e2d44e637a81a6a26701ec149912d0dd244cc0e2813122761f74392826b062e31b46c49137208644e289dc2930e2f1c5c89cc05d05c6446c81b513781ae4222899c0e3052644b43748c971c6e016406b83170262369c11a803100d61b0c3f5872122614366071809580fe02523a9c29d0e4701e40e2831704d61c8c3f6875303120b8c86c512d8dd204dc1a5512581a209e40b88728a247448c0b8816f19e5448e69381731b391ca603d831704d61ca43cc86d5216e000c04651178526439a876c7250fba1c5c02e829321d9439e06d82bc9faf3f5c13350bb85c6447285bc07b03120c5c85d815ca0eb03a483a46f580f61c2c38387c30fda1c9c37a90e68e671ccc3914739a16e09a2374d1170dd23b1c78b8e3d1dfa37e407e8187052201741738221206e1ce438c46e98dd238ec75f8ef51be601e40c48317053a0714177912c8dd3426c89b91231c7237bc6a280d10dd239840b890bd8312430c377d0bd034d1ba607482ef21861ba437787eb0f861cec38c9132a2470a4c03d81c5224644946e65123838a01ec02e829305de44e417781c500f601741498317224609aa89ccd1304f2099c891d1230e4944de1498eb51c6e378c69d807b03120c5c07e827904d21ca43cc86fb02ba05c40b98e5d226b04f46d3513380ba0a4c110831303fa070474681431f5e3c2c33e8f0ca2471f7438b9122a24b0c5c13587250fba1c5c02e82932232448e1109036a187062402e82ef2185445e88b91231c790e9600c80270749445e88b8ebf1d6a325c71b8de322324492898c07b00fe09ac0e1907d1d0544960c49124a25f427c6d35117a232445a894c51f08e9445e14e912918da38ec6e680d70446445a894c29d00f206248948317038a44b613587230fda1d4c86c5129a2523bd2895c1930a1544a614e81891bde328c38dc2230e3542ee13586f9a1761be2893c0f108e14496149823501ae436483687598f321d6238dc0d70e35447614e805d0312436488e9036a237088488d51239d8e3c5c65b8df90522035c1119121830e447e173871aa23b1c5c3ee8754a237089c655511985c60b946f1511783161c6a3b5c75b0ed5)) (q (ReplayFast.packedGroup 6 0x31b436a90591c5d00ee04880ad00761b4411081c501b643fc5f68beb030244943ed8c4704d233cc028844d026a35a41e78d67086200d46ab83bd1f56357a218c0db03020f3c0e2807b1fae09ec148805d00d61b0c36286cb20ae425c3ae86b920ee09ac16081550bd21abc3d2839f08611f6e1109125038a036c87f81810342011c22681332245113611081c501b643fc148805d20a2069c21187090e1a424c35c90770582183c2f48d6d056a113430346d180760244056909b0da2088c0c080db0daa1f6c0258cd5205e02d405980b701ce36f41e883cf19a601ac01a83b91c0604d47ab85051ec1380e6ee8e031c12384c6088e109b7b383c6de81351edd36f611180db1b7a01ac01a83bd1eaa14147af4dbd81b601ec148805d0d861b2c82b875d0d723f7483b82c105ba17a41a086a71ee1335611182ea99a7036c03d829100ba43823edc2230daa060406d807b052201747f68da3009a02540738dbd21c21f6a368c0db0442071c643804d03020bac631914502de025462a80b701ce334409a8cd30a1e06b4368860f0c3233528a3d1271fb9451611080db0522017482881a708461c2438690930d7241dc16085e90c1e335666a913f8d4e301289dc2e71f690afe13e82bea26703ec08c512d9abe158c6b540919c6e024475a511181ce00b401a8ed71e3939d673a842700ce3c026dbc7450fb11f6e05b87db077214146db50fb80520e3a87cc0c9056a3caa73ac19f084610a406482b51e1d301615a860a8da30a3c38686b9058111362e4852f0a6e07d201dc091044202440e2828f0076035c2268c051a4e09e401786d0981f0d34211839f1f86357a602c34501591136607803b012211341758dd3180a039c7398135079e39d2603c2dd025d301636a8e59009a025237cc15d0df209aa226cc0f00761b5472c804d180e301406b8091038a0174147807b015a367407d913700621b0c3629057212e1aac37281fd20ee099c135852d05ba19bc13d8319089a054c04a875d016a02cc0738341213339cc21486a71ced303e01d8091181e02b2835cfc903e936ce2218504981f416436a8191038a0a3c1758ddd0262368c89b86c320ae07f416e90d9002604ba3edc0d7226e01ac01a8db28dab035c1478277181d0e8683587248077024401d80d12132349c6238137224900ee04881c5051e426401d8d2718ee09e413390d10daa43e4693912321f6367201dc1c500ba0a3c03d9111188e09e43ed826721a21b54896813118c6061c07e86df0742108c6638fc3069a0d5c35b803b197d44b6623914321f63152888c13d2221449e38c8741061d444609b912504f24442892c2eb1a0944460e2828f04ce434436a82eb1af2341401b81730119441615a8443019143fe03d81c71fae09e469750fb806e023284cc0912132427c63b90f9826642e284cd099213631da845c28f2116099a872c5d50f4942e61758dd2a133426c62a909920b2321a175c2e71fba41247da40918122397417590e5217143b63c58646a1cb08641168e83008e036c0c0828f218234ec0b881a70e0e421c83c827921c702340028266a183038403944b38f1a1382175c0911cba036c2598c9705d6036c0c081c71d0601348508da7218200d4769809501ce378c77050e18d861b24365875d0e161ae40d684510581430602c80db051e01ec03586c30d921b2c3ae870b0d7202540d682c101ce114477050a1830205bc01886c6a073154c0f74ee381ce3b5e20b80969bc70f3c1e883b91dc63b9476b8c11894e154c1ab8390981f070c01986d184ce439403544b38122397406d909b05d734ec0b88279051e01ec81c80051fad0afe01c81c3011a42d413341c780f609dc8604091a14234ec13c80d1012242e409e8da702e603ec01b808d0da21b9c08c40919a76034413c828f0122369c0b980372071024669d80d104f23044607828f027a325c0178131027e01ac6f18ee30d861b1436590b1212e421c35c82e105d6099c04882bf0966071c2eb87d2a1bb411403550c183863f5a85cc235192d42de1ae835b0ca942c603590451f69428684d8c97046a428482c8e82a14344bc84cc28f04ee079601e81c304ce07943888724a12b420434c509182e6413a844c7ef210b1e8c2885083a07a1b2c035507d81e211ba83dc173026236aa837c7730fdd41ae8498fdca0cb039c04a505d9d1a416602690d886570cac135504f81f61fda180c3010c9a0c22195c7270eae0caa36dc0650db5411e06d904e9faf0a3c7eb472985321ca281cc07720d540de02e9038a00f01748324fdb8d1642127eac29f21313f4606a90fa8fff01ec85847fb8522438a3fcc18320b91fde14c90b684cb01ec13247f580fa43823f9c05f21291fc634590828fdb15bc7ed47eb83064442376c0670dd91f9603391048fbb060c82347db852e41ea3ebc69121411a6e345869a8f9f1a2c80347c5879e3f523e1c0631fa101ae02c806a8b771a342dd45b78d1a16da2dac68d0b69139634784e489c31a3c27045478cb2151a2a4c6590a91057603c815c83fb01740fe409180ee0242133c07b04cd057e03c815e82c701e40b1408d80ee02321f0c07d07c1058603c816084030174100420580ba08120ffc05d03fd080e02e8202824f016c09343df80fa0f7a047c077011d127632d849c8943196c250449f8cb6127a24dc65b0935) (q (ReplayFast.packedGroup 6 0x9aa383c297057e1d4c74d8047026e1c1a655c2a90c4a0b423a9c1c52122434c09b8caa83cf021c14b81c502e61d4c65b9143062e09ac0f387268ea71d4c09e8dae995704f46bc47078e0e37e264bce0f1b391ffe7078dd28e231c9c62a81e78eae079a383c2eb0d8f0864039444985c63f72056c0ad00710cae0c481811cc902b601d8297038a02b46a9825f862e0624171832a815b42cc84d8c87196e087485d4039807638dc75a8039192e02b469d87111be639740c08cab054e0334017805900f21b1c0d382190e0e1c2c11d8231210e41547728e83011a023c22486dd0536097c7738fa90c4a369c16887ff01e63b82224c3ff0846112477080f30c5211c26f9c03b068e1c42655c171068e3972388c039192e02b469d80cd1d6a38dc7638299062e1c443968cab1cb9378e063846e8fff01441e28de31da51cb61a4803a8e2302b471b8d3b007605c41a48e5c83cf3fbc0989118815b00e464b80ad007642cc1188e82815b00ec01c8c971c6e079c72e87110e5a00cc056472d83021b1a134c3170532445484b8269001609aa388c0e502de40bc6d34269862e06240ae41e7807600e475a8e371c12325c8598e8301ca0a6418b912f22621c943888033038603ec3ff81e706da02540278ed2807300ec75a82690e5a34ec71b8df300723972707c299062e32aa6f9cd3b04323ad409e8da71be638261a38ec69be742440df81c31d06011c0f6472d84d2086401d80eb008601ca134ce371d6a09a472e909b1a7600ec01cc72d019e05c40c0803904fa02346d6c6d30e16069a6a6c2a7033e440a5f6c19f17d9335688c8fee9957060489c426980760d1c134499f8bee0322396cfb11d0509a675a8e3700763b1c18b909b1a7609a4741824b026e0c0488c899e84d3070c8489134815b42cc741403b807638ec77a8ebf015a09a4655911b05d637cc1a28e6303021cb42f48d4c8e5b1cb40738f2521420f3c6d681351e4d1cb603f80d50302066c0318079052e01745f58f210e5a1d74361806b22220ee47924c11820204ba367c05507190b7e0cd80630d9d09a601d8ebf1dea0a5c71d80ad05be398c1348219045208747948e95008e1ba47928073016a02dc0708d4d02e233542138c111e41335606e818100f201743ae90730e0a419c0d4913b0a1e37cc09d8f26982310a479586a70c1a3f0c1b185c884d300ec16f8e631d7e3bd40e28e3b00f2017405682eb1be609a406580cf01ba35347928043026604ec6d68f2701f605bc6088f2119aa3a5437483bb1e51335601e81190dc6025c3558417069e3c72608ce3b1cc636b40b780fb1e4e010c77a8079086a304474a86e91e52025c20b83c71e3930460e2805d007a046437186ab069a3f0a134cebf1c760bac6f98e63030201e414b81331b5a05bc6088d4d057e3a54704826919a9382609d8f27016e03b479283c1076a3c742828f2099ab04ec7938073049e3ca45f583bb1e41305e0118fc29823066c030807f01c230445f58f2098230a5c02e904d0e5b108c21790f885bf00ec75f80e905be086410e8e95089b011c03942df80763bd475f8e3b05d604dc6f94269808a011c6d68e9502e60afa08cc03d0231024685b83908077024401d82211c7202b41348e6103020b7c651844d1a8a17a601781710d8d1136148822101b644846f78fed1b56113478486d520c911361e781351e150b7e7308e3905be38e473080db0bd244ec6f7818102e2069c38486e702e204cc6d5803722650ba66db831a85bf0a4411085e9227637bc0cd818101b601e402e8d4500fe038416f81331b5605bc0d390470e121c140e090930eba3a34226820285bf3514070807f052208842f4913b1bde066c030818101b601e460a8c1700ba0c8c16f81331b5603ec0b781a70e121c1c38687052126415435c875d1f520af4160842306361764064874b056a1cb47878289007a0ba22f4c18101b6417c38281a702e210c684d8d4484d3024401d82211c720a4405681910bd2032c06f80d101ae3c246a28ca300fe10c413480611f6a1b44378903d03fa070474686e91e1a15842b18f0f220a3c022f4c0910076088471c82910bd2328c8908def18223514017806b0d8a1b9466a4e03888a44fa6dec4410a0933560988dab01f605cc08c4c118076024471c82210bd23042387c2fd05ea1952174c2df05d21c3c372805d0382079c0ff86af023a14941b8856508fe334e1aa86ba9823328c36a90d897db0ad47de4beb88820ea23edc52f0b911b5603c805d005a012c026804f00d636ac7468eff0d8a03ec0e086e50e1e1abc08e837103cd17a601d90751a8a024471c8137027a37bc2f48daa8da30b9c7da9049040517a601b817301f60b9c7da86eb0dca0462226c061084639d40648f09056a1ba478785611e1910c61738269826e37ba01dc091038a00ec13c80d100f608847eb403b812200ec1108d13015a09a406d81c71c5e013421881831b9a426c636844d012a039c7268135079e393a226c221038a036c03d8fd704f60a441918d89226e1b0c82b90971fba09ac16f831d0e8a30045ff87d88863036c11081c71c5e013403d909b18da10c46c4902f01ce39341e88cd3079e39440358e4f006a0ee47208c111c8d10c606d829100ba44dc36186c90d961d7438586b9012a06b416080e708a23932134c03b1a26389c048822120ea) (ReplayFast.packedGroup 6 0x3d041758229043a3d143748e9a83cf32dc8278c548353071486981a882c3354c8698d0482a7054c0f3912321660a040b78160850308746d141e782a6079c1408319026e311a18cd0b3026e08746434281838a0c6484d8d530502341218cc1c5196e318c140c317218642a41354153850207140aa815285030a040f3909b2176354a140c1c5196e055618b82e3074209aa0a9cdaf02de3992056c0ad007600e40a981551c72089c1408d45068e39840c085e88503089c71c80e50daa02520aac153015a38e460a803900760ae477e829d0312089c1719121034e37bc0aa8d45005e01ac36186c5222a415c84381fd00160a04046815f1f26023a140c17120f639820aac29d044e0b8c0aa81a78382436c82181fc82a700ec1a1815282b3110c7e14153807602b4651803902a608741404153815a00ec651803902b200ec05680391c723bf40d381531d1a092c6a282e301d60c647308171217a37bc366812d1219069e0568d45007200ec71c82a91e1e3bf41718189053a01e402e82c3063239840b881a70e121c3438290930eb21d7410185f1065d0c6609b813d060236ac0b9890c85033ec474641599dfa054c0aad0b31d19054e171829d038203fe89381fc815b00e401d80ad02a603fc0aa8d13044e00bc6008bff06460a5c0e2806b0d86415c84b8fdd04d6099c16a831d050236da0aac22701fe0d54072807f054e0a5c82b8fdd20ee0b9c6e6836f088a110472985651c8d03fe1138155030205fc1538297038a01ec02e80ff068e349c017806b0d86415c84b8fdd20ee09ac16e815906821aac353834d1cee15941d38e6e81ff05541a380e500fe060415380ff00c60dbc6a684411ce60ee47374155844e0c641538347090e02cc079839f02aa00bc0188d6719e60f3c09a8d6882ab071414b83ab04d601ec02e806b0d861b2482b875d0e163f7483b82dd068242642f481a702aa303c3554487854e0a5c24386c320ae3f7416e839f0336017403d875d08460dbc259c01f025d0e7e14b91250bd20e7a243c06b090e00d40178d57096635ac126903889670efc1e88d5f1f56359a243d0db00d600bc6974319868e089c153807f01ca0a5c02e807b06321b0c3ae842306de417c1cf844b214212ca225c0e5205d0e7e8908dd286df018c0cd80c88633089c07283188657039404a4153815a054c01d8039065638f41138d13005e01ac361905708910d5636190db216638ba195ce3d044e03941718fdd207a1b2c18cc06b005a02520a9c0ad007200ec0a980e501de03cc18c8e651e82089c17590a1079e37e46d781351e850c661958297038a0c5c13582270755054e0568039044e054a0d4cd05212235e20a9c0ad00720a5c0e2807b00ba00ec37c81a903120cac60c8c1b073e354c017806b0d861b1482b9097210e1b947ee907704d6099c337831902a6056413e8131011e1aac74d8daf07fe0d34296811b092a11fc1b786bb1e6a0d5402a83930ac6154c7a2439f83120cac14b81c5213e36bc07d803100d61b0c36290970dca09ac0a9811920b23a6a0d4c03b007202b437c8297038a01ec02e839f075609ac3488317063230646a9802f00d61b0c36286c920ae1d7484386e50e163f7483b84230cde121c6d781311cca05c404781a907fe14342258f4108e6189c3148f470ac23d12243d115090d0eae14b807b00ba1c9483c908f21261b640359077084600d4017839b1aae14146af439f807600e405686f90e0e0e7c73290a1205e36ba1cfc063052e071403d805d213e36bc07d803100d61b0c82b875d0d5641dc211834d073e0eac79d4707852e071403d805d062e09ac39290792166423c84986d921b601ac83b8423006a0e6c75085051d49121e07d81730d56057c047811b0a5a0e7c243836f19a51be614b81c50e0e37e418b826b0e4a423c86d806b1bba00bc37c4707852e448237cd0b31a0902b601d834301591bd61a38e268d9b0184125880d0192245416885f70b8d1ad600880728a1f14bc2aa44b3a27635e215fc5f50b8d058610e8e5881ff06040c38dd2815b00e414b81c500f6017401d80ad01d6039407780f318da32dc63b8c470656334418b81710dea1be413582690352000c83c86cd0db2112c04740ad80720a5c0e2807b00ba00ec0568e3d18da03fc71381852136344c0b08dcd057e0b8c0d387090e1a1c1438590930eb21d747ee832f084608a434b8fd51ca2394c3128fac857f05d40998d8882c3426c68980ff1c4e06146008bff052e071403d805d05de05846c4803702ea1fac07c86eb0de23f4c35a90870dca41e481e86dd21c6023c08d820505020dbc23f852d073e0d543ba416185de426c68980ff1c4e061414b807b00ba01140b08e2f0282393c15f82291ca21ba43768e4d1c8e143c213904a857f3f7438c870b0e8244f40d64161852e071413e82670e4a424c3638fdc81ff426c68980ff026e373207fc2ef031603fc09e8d8881ff0a5c0e2807b00ba00dc07c81270dd61bc47e986af207a1b741a6820508460e7c7e18e46815b00e414b81c5007602b4383832b0e220afc5ef8be1196e0c5c3fb872904d603fc140872720b61f642598160857f0a5c15f87531f623a6a3a9c1c52122434c3ff8133192d1c460438297038a05c48918c771cca0c5c135872520ce430c0998dd28e0f0a5c0e281e70e0e32dc18b90910e22)))) (q (q (ReplayFast.packedGroup 6 0x195c3488f0b0d2a1d3c43280830cae01fc7878d7785aa098c174831f05ca34046f8817102e6373c09f8d769e1f021404187db110d3c2e04280830fb63afa784c391083d35d604280830bb6174442a87db10b5348668e8d21062e35d2780cd8f02e233926bac07f010235d46904d93810a01fc232841c9aff149c2a24d1d810635fc68e817102e6364a68ecd7f00fe020c674816f1a393b1e763881c9dff15bc2ab4ed3810a020c2e985dd1da53bf623e849a9b870214040848909e135d677e82ef1aea370c0ba8cfc9dfb01fc0408e1b1afa05d46844ef58eea1afc30e4bfb8d22020c040831f17f636da773c5d304c60c7c2db874b8f761d2a3e6c7cd0ee938763ba87ad0a8535fe03f80830102342c70e81751afd3b963dd85b6915f22bc19289069dc323a419288a08dab1b542db4eb983f63ae276bd0810d3d3b4e46387db11853b1e0ab88e29d7f21242e988869cd3021404182be9c43388448185d910b538862e685d310b90ba634882e89b2f365c2ea85cf1205365e47c85cd11f5348603f80811a1b34347348d9702e63482686cd0d1c413ad62eb87ee9d4b1d3c18e48ab810a020c2e985dd115622ba750c47508393a6e19287f091571f6c4554e958d82126a68ac17502de3452746c7c110053a0e042807f083939de35f87749ceb1fac24c4e738d1e1e92737c5f50c5d360e32b867f0fc21ea43d2863f0a8912ce05c84b29a1b360c0ba8d0c9cd305bc0b88cec9a5705cc6954e65855607441084e63a08a049a730c2a5039208fc10849b1937e0dd44d84e5d8c76190c25b4e598d16174c2f787a510023932174c5d304c60ba2729c1d703b21952728c1c904860842239c509016611ca727c51b0a113936333869e9c8f06440644e4181de38f60c980c89c77110c1d44e398c5210d42384e3785461ce2658ce371962089c7614e37846e088411a8c9c9c5f17546b647fd8ffa1f7a713c3771f99384e201840119dd384630f8e0f8d7e1f9a704d0ab09c500363b5800c9bf303c40718cf49be709e404690b5217d37be3d187ee9bcf020c15680c89bbb03e407e8ce09ba701540154733851e0af439990be84cf0a3c0e1827704cd373606380b71b5f084400a80729b5718641604da7832a04240974da3854a091416845938f2a201c3c987bb0bca16d431d86988b1b16342c9899b0b122b622c9c5930b0a264a2c6caeb1332163456b4d9d89b21a226c4c1a10a2535e61728de69adb14942a24d6b88f612fc24d4d698f321e9a6a9c47b1aa5359e292907e9abf144c6abc7a3100d354e25f869d09361df440146c78cea1b1a081c10302cd34be2f2869e9a4f12242544d05855e1ce266ac4d3190d0e56325868687170e2c00b839499a71dd435f8620996f0d641c64ca38b321ac264bc5990d11321e24484aa98ef1dec3d485430c861262636c489095d318e2f0869898ab122460dc383095d30663b7879c982b095429782b30c19303e165862c98031df424c4bff9f1e0a222ddc7750f7616ea5f0c64f0aae155402a835b07192f7e1658630922b0fbc278490d8706156a406c4650a411ffe24d87eb8f021fba3a9c52f0b851cb638087ee8e531e7428847278a6600aa391c4570e23175c205470d8a6614c40154707832e059a37cc5fd01911bd61b584188dab1eec3ba46cd821e059a363c5990d091b1615687388d77166c358c52f0aad17c63ec8745063d17a6857867e8a7301f403b8457081514b621b846b0191121e23e84e688630ab48514417802607b21d5c56907431ee435d439f809e025a198c31706610e661fc83fd06b210821b1c19301e244021b0cd6d0aca357a1aac043012d0d3e15486270872181a1a6c1950212059a0b4c4eb02d10c6612690d485d70b94093411981d6012408c42818caa3f24015853103e9097e0c582ef024d079e2a9838e835306340b3415584ee070c84540ff85a2031c23840d38a6e4502066c5390ca902b61778fee813b0d8c1b08654807701ec14c831720a500e601d8039015a028404e80d3194603540668e611a8a41741a3821f03823bf417180fe82a70bbc861904903f9034e04e80ad0e5a39840678430813b02b401d80d301aa02741a48e26813b02b406980cd01aa028401c803b013a349c0a983471aa5054e1138154813b02b4065902f015a034c01c803b02a6089c153807f01b203540e2809d0142032c02e83471b3a39cc07d80312172066c16f87e51cee39bc2b290770e2a1abc1a78e69009e3b5a0b0d0b70719054e05680d301b2035401c81c5013a028402e803b0e5a39946ce8e73062e03ec018826b0e4a424c35890b3069a396410f907707321c8473740d3815a00e401d80d318da054c71e909b1a26033c37a41539f6238bc171821d228d034e01d834301a50466128807281a702b401c80d302a604640d48161188e033c63b411981a600e40e280ad0142046402580cb02c21b1c17581331bf105860e280a1062e09ac3938757026633520a9c0d30072071405680a1027a046612f8cb681a700e40e280ad013a0284065803b02a6079c06981610e4636bc73280fb01ba3d047d88e9b0086071402e803d02321b8c04b86ab082e0d3479a8fa3069e3cea0b0c16101f61fdc0d4cd53019e39920b0cd9d019e33ca069c039038a00ec05680a102a6079c84d813701a505560e2815481a705840d480d31bf2) (q (ReplayFast.packedGroup 6 0x167c3148599072220a441b8dc91bca20b4419839d06ee3b426f2c0651bca08d41188e7c9bcb01940308c8f045a31f26e4c00f003607ca41bc01d001e0e44032806111aa23d441b8377192608d475d4829803a003c1c880611052235447a883706ee08841138ca690530e74414882d106611ec1bb901107aa22b63b187889053019c0308221044e32a2184c6730d0a0c247fd88ad066e20a243bc8770e51371e33690ed2021371623d90110a2235de3c1879a915b19cc342806700ca018400e800f1aee3b6464c83b31daa0e442a98e8504620e744564d7780ce018c030801d001e0b9c6328e0b1c2e089c2b288ad07220ecc70248ad8b3a20da414cdc71b8a22740338061003a003c66482271052167445383911bc90c26339868500ce0194031801d001e1a9c1848d77113a371c6e4859d115a229c1c8839d1bcb0ddc7a64dc99aee02c403088290442089c6558cac9b8f019c0328ed91b8b0e744564d7780ca35dc17282e71d9135de03280631bca0b8c6fd4d4780ca018c19b83009a430a4481b4d1d8c9e194c0ed4d13838233f614f81fe996f3f3c7e14c01856243ca5fdc0b7016a1a9c3064907882a240e1ac83f491f3061482646d38cee1aa20aec31704f21b4c0ae8003001623e2369c6fb20b643443698265000a023247cc28f1be523a60c580f905d523961b3865491c702c4057835900a600aa102c29704092386029838e91bb0e24028855a91af10fc2de836707ed1eee3ba87bb0b691d363a6879509c51e4e3dd879291a70e6420e48cb80ca084401080c8918f1f843d485429183198433f48a58bb6229245fc3771157149c2a148a586ea162c2a148a18322379a2c9c5cd0b26190c31e85b520761a622c9c5cd0b26138244fc65f0cfd21de2ea84cb0b0e21a61bb8c76892f190c24b854890cb14bc3ed8d050b85217e1f7841e90b715d429285db0a8610243b987ae90b3155c2aa8055196d214e2ef808b103b1dd43b8840e902f13546434815809e026a35bc53b0b4912ce26b868684c30b9473f403f8f0612e201cc869007e098401c86b7102a1364343886d10b616b425980bd017602e433988590c1a0d0442f85ef064a37fc1738ece902b1adc25980bb0172020c40a889f103a098c26c86870ce60d0440f832510a5205605e80b9102a137426c8876902b12cc40b886504c6205444fcf8910db02140418f26902b0214040881511c5205e4368817010a020440a486d9b86134c7db8ee0902f0c8c35b8023003e3b842498673102e146c34348658d6e12cc05d80b90106214c439834090a73ac41738dec807300e444a42618072098444a48518cb6213616a832505d1212e0f0854a9093115430e4261817a02e41308502902f007c008834b1a42048c26b8689029a0464254480b86d6300235bc0bb0042085a130c03f0d2202140408dc30d6e1a1434384bd09e211e440b826110a62144426880b0cb635d440cc457211109863428687102e02f4057808500fe008c008808308de0e341308819119e22fc04584531a8e356413183751e55098640b84bd0cb63ca434887ef0f02098424c4817810a01fc01180111e1202f4057808500fe1664750480b817a02ec011801100422144426885d0b32167c42a8393041e208442c8fc306f607ec1ce8ed08d6f02f405c83518ce61422130c37310d900fe01c884b1092229443288a11b86227c34888ab0cb61fbc3c0880b010a01fc03a8081097e11ec45a81a10932126c01f8115102e045c0ba816f1a3a344c188826106a21d0c35b48b59bde144a432c4dd1e41212601c88b510ca212243bc6870ce6142a432c86510e719cc7c4486589ba02f405c850a9093021404088a1102b13c43258f888073219425988490072370c40a887310ed22be0dd814890e70b5432b8691017601fc010808102ae22bc34a8bfb0e9e230418e827904fa0b8c1728dc71b8a21cc6e448af892a021403f85df0bba3b4c785841f07063c72439c23f041d00e642488730966205432b8039115e233c13185d305aa0ba45fd832502ae237427a88ca915f195c03f8083098635da01cc87310f6212425988150cae1a44042807f0106020401c88d70fb6137c46988bf0bba022c34a874f1182055c46584f51d36237201cc8490966205432b869100fe020401c88e1118e177c04586950e9e230476384f5120e22bc3f848e18cca195c6c989031c421e943f084cf0cfe161478788f880732124259881509be00e2460c2d519fa0b9418e403985aa199432b86910176021403f8083004202042e385c90bc2193c29184f11182085c01c85df01163cec2fa87d902ae3b844748f8b0d3d137e04280830fb601fc01180111e1100e616a86570d2201fc0408039118e3b1c710808b19fa1a541728ea48073199432b80bb010a01fc041802101021f6c2e48523042e00e446085df01161d7c3e98f3b0f56137c46588e511c216141bd854291833b4c45f87d308fa230279dccfd05ce3422323c6471e6b1e0424c487390e62052795c8d70fb6234a794c5df1da5373e0ab8f9690e7373c4398dc30a1a3c82793c6490b913c966e18f21817a02e42814f1d91a623e46e185d304c623840ab8bfa9e17021404187db10fd37c62f0869e9b9f21242598dcf099a37c26bbc6910ba636dc6bb4df18cae1a44432887f0cca17743d287e10cfe15cc4414dcf899a) (ReplayFast.packedGroup 6 0x1fb43e250d3861a29da863c37718ee1f82862c461218310fc3174f619ec2053285fc989061a29ba5c9c5e3172542f61ce8566a17316642ab50b58396156a857c3771fc142ae2238420a153179434d50a38cae196c55a50a18bce393284cc2af0c5d425e34587a521231f8444f508b8b9a2f22843c7e10cfd420e0d0834a8b7719642dd507f855e18b283dc3251aa516ee34685cf0a4e16ea83bcbd70baa2f1283ac65f0cca2a0a82ec6910d1a2a42829cae720a3265c1868a7ca09f1a2c3468ae8a09b413456a85cd15ad41362ea85cf15c90576149815c83cf01540f3504b833a04ba01dc1890075411e11391209a8f199c6a34dab844e447a42dc37510b531a606f8daa88e710dc239433185320cc20a9c29d02a51c6e148871a8ff7035c3fd48eb888e23aa46cc3bf11b1313e6278c688b2717942c94e3981e638e2727c1931c9d0c66079831885d7062c17545398bae14e2132c29904c91fd621587f48fe70a6c3f94f7184823dc20f8c05503e13c761528f1c9e1f06647874ea183323a82047c037011d30060cd8c009b4703ac6d14e2f8ae238ba821c2b3042d1bb607586ec9aeb177c6ba5039808643020b4c19902d11bce15586f2a06f01340fa502b87f20fdc2448359095d407622282af01913fd622b85109fdb1a2c3ba4f8f9f1e0a1a7ebc6630cfd3f5619b86d29f9f1f2430f4fbd8aee07842ee8d6c9f530a9410a4fa38392084a7c9c5d50a853e36173822701f200c47c68127014e027c84182029f1b00c411386f11fa640f43648203014201aa7c1c653060d3dc602390c69edf08fc8154f619822053a7aac0e701313d1e13b91169e8b070410e81fc8a0f11140cf86a70a0d08160e282049e8701440914e2b9c563d0c2eb85d516d13d0e7158bc30bb62dca715c5cd0ba2173c5b54e25946e17645ca4d2b9c4a34ac7154f418cda198c3348bd4989b161c2bd8591177d23ae1dc8e168fdb23ac3f647c591d633643e28cda91d7313447546ef81fa05c406786ee86ab070414e81fc81c303841aa41f1849a154c0e581f09e7706640814f2b8cbe3e3434c4f2783a23e0a6ffc29d05c6401a37bcdff04461bda790c0d500d53c7612382148ddf060c37782ea9e1f10f427685069e1714d41f685c29e13242c48d81e1125d18160e482168c07180c06386049dc31924327824720323b4e15282109d9f013c04a4ec98bb6150a67ec56519f93b1e23e84989d3711f474d48ff838223fa758c7e10ef63f826f7cdef0a2d3a9628c84dd0a053a86276901c9d371dec24c4e9389261952712c17502de345a70bce17078a0f2c7b24e179e9a0f447a846f7843e3a4a047c175019e023a373c11b0dce1bda6f9c55518f3193c2574c7398e631e41d68c749b630eb463248d9876e23626d2c019001e135409146bd85de1f7222ec6bd08b9351e2f385668d831b0433f4d25873a3b6a688c3bb078e32f2668d0c521b531a66348f4f07a63d42634c3c907963da2627c3b3077e0ef47ae4c4d877a0ee41df8f729877071481b4c39852e41da0d3c21f034d240666683af198923fe10d8d208d0719cc34148f599a2101462448f19cba159a477ce67077239aa475c8eb079e0f447b448eb9ec60f4c7b248d98762330246ac5270b9e1512468c7670e2923362928542918b0a7487448bf917e38940b98d24917f05d40b78d10913b197c34c485787de170a427c35307bd212e2b285f2906f048c0a248339066313c61b8171189920ce4198c3b02e631a2419c17502de30e2417c377105b11ec41b9010893b19cc34243098342051200ecdf309ae0d4400e8599105e0454184882d093a233422c88d8893b37cc25e830911e2116424e482d86120f1441940bf8bba212a00ecdf3105e045447584bd003a23d444e88d0803b20bc08a830911de23ac00e800f072215bc0338061003602fc46a88d9073a167c41681f1109e078474f83c5190902fe18484531be612f41bb84a10efe1de43d68783017e20f623d9010817f231442b85dd1be612f423d90110612111c06080bf117e20f447f48eb9be612f447548ef861237cc4178115097a1164475c8cd11d60ddc24ec47b093a1de43c1901111dd20f67f48502905f20f46f984bd061200740078db1072216742cc882f08b223c446c482f80ce0194030882f11de0e746d2822718a523c64788901113b11ec8088ff51ad520f6184806300c220f40a2889d0612019c032801d001e0ee41e28ed1072216742a983491c2e208a44ec03101b219ec113806b0d921d0418a483d80c601840a28833061201940318061003a003c4518d47113a316c41e8c5e913b351c44e483d907a0e4244ec06500c2218417382e5068a3242419c309018202fc033806500c601841d68c61192a0b9c2848d47113a20f44194db180ce3a6c1dc83c51b613a6e033806118a3314c1d68c509cff351c451c0c1017e142241ec59d114620f4417435186a21a1241ec59908b220f2458c47b0931228e2cc88a308b222c40fd89009c2f019c0328061192a37fe740822f1d7937ee10d821f195d228e45181fb11dd0d4606080bf06a10c261848df3818202fc1a886868613030405f83090a1137b61a0834a9bcb3ffc6e4d085100d229e33a8684906f3fd424c483386ee229a184c4bd09ae0c22414c39d1db90c2633986850ade0304058806700ca0074007830908ea))) (q (ReplayFast.packedGroup 6 0x49c652784cb147549be0ce814ca4db02d405b860ca4d748bc8085269887211ba933c2d90055499621b846ea4c70acc10852618906404292fc57f132949763298302a3cb4794582525b85b6195292cc6790ca9141e2839252996332c411d82370452323a082c105020e195292bc1930a114956541830d1339494e0ce8300a4a3071401d524f8bae4642926c5e51fcd492e15486a887cb32ac7fd4399883a0e641f28fc6a3370ddc8cd524988fa482a62fce0518be0ee47004395872a12aa22ec42508b916d62c38aea8a4f149c2da52478cc64642708c5e51c22227a922c5e32179490e1ba8a98a417482c3ec47b18cd248cc34c428b8f620a2a920c7b90f11382633484831c121a6291fc0b70a1548f61bb9238a4770dd491cc58f017d187e2b885e30c3d48de233845f019142b608a84aa8f27068485644e58b6a1e4c272523586fa12ba919d0a70971191632284e2a46300fc3ef4d7f8b9e35fa899c5dd0b9e29923d9c1151ad5187e2ee86590f4a1f6489987c90f66187c13b92269f2b037c30c82951f3535fe33f8f951afd48be3c187dea33f120c8cf84e2a45b19a42418e091ffd457e23d915e90ef132c43b522b8eca1eba6afcd5f1ffd48a67cb8baaa44f149c2db519b8d1a466a3d8c72f0f6121de22c88769dcb1dd42938ee4a44b14ac33785e3244707ec2b45221888a3fea8cfd19f0971487e3c985b4a30300a4249513f89964602529d13f14a5487604e8fc2a43719648994f57a22e152a6adc3731eb23d5c2018d5aa433155402a81eca42f02dc2845215818a11ba909c39d1ed148460638502a41f4814288501f87b6407a8a8c79d100245421fcc43d07f1483615d861e8deb0f6c37a459395322aa455883dd0b25482e3c684e2a413132c8028fe0a40f1e443be8ec6a2a319a48a852058f461f42901c3731ce91f1e3cc87c6a2c3458427852018d161a345ed51ff887a0fda8fec6630d823f828fdc3731fc147e6186898ea3ef111c28851c589960dcc229849908122d563b8877e946f2d542ef85d1146d2d565aa85d314452da65b491c513f547d600a8029071947ce31e8e74a3e311f427151ef8b3607ac2ae4e259c4a17342e98a38a3db17648c851eb8a6607a42ad51e98cd61a7a8f3c4590576334a8f2c4cb161d2c062678b00a3c71e0c80851e1887a14228efc47b1ce9477626284c109922dfa8edc6570f49476688d8f96a3af14ac2f185b6a3ab1a3c3468abea3a719948b551d18cca46428e7c5910af62b828e6c3230695472e15c834aa393164457251c78b222b328e2c5df1541470e2228fb8a38302dc28151bf853a069a890d121083d46f61518270a3770e0c8dcc35907ed46de26b8688a34b46942e985cd14d528a651485d10ba6173451546b380b61aca8dac7510e09469e8d385d30b9a29a28d9d1b30ba2174c51651b394ca177c5ba51b1898e372444e51af898e3caa8d6cfc903d946ae2688591212d45ee347917aa3530d9c2aa51a797ae176453251a597b217645334b7397e2214a531c59d093928a65148b730bbe298a8d1c35907f528a62eb85d91451468625b919f8f0e1e428cec4bd0959466e7e588aaa19f433c315519981ca18ba846c0c72119465e2cd8554a32b114c28851939f2a19fa8c8c6570bd1463e1e683c707763d32470c48911c146362cd855ca31714cc0f4855691c312a4643835911c1462625e84aaa30f122402a914180a212ba81dc5ef228240ec72650b5a16a09c27f1cfe3113d46168a0903b22f9460e2ee87a4a3030ddc4558f359e6a1eba892d1250cfd42d629990b4a2a31a648a88510a2ff132c1bb8498a2fb17bc3338698a2f711f473a517993260c3453c48f981ba23e289ad0cb226945de33a8302a2eb166424e517383f60e7475e517183f63a228b7c5cf0ba627da8b6cad90aea2b828b5c66114f545a62668ac8a2cf14ac2f790bca2cb433c8a247278aba155c1c38726a197432c31851638b3618c2867d0cf0c611fb63d1878b0f0219a423d87eca2c3192c342515f85ca12e273ac65b1ce94576165862ea2b719d48a1515988ca18aa8abc2cd058a0322830d061140145562cf849ca2a715bc3165151888e453e2f0862aa29b111c2f0862ea297013404d51498bc2303a8a3c47b093523961b288e4a28b166431551438b3e1a1289fc5cf227d44e601480172271450629585ef0b692da62e985d113dd1036045840c94a7294c2ee85db1451294e52985df16d144fe2e985d1144d44f604587ef0ee6103289cc36706b2156c2aa859b03d944de1c6855aa12331dc84850c1886643023f5c43307ed12863f584a088770dec458435f86be10ec1fb5135887e1832899c68d0a4e173c898cfcb0a891eee34685270b9e1eea2ddc5bb10f944be20884330952122c24483fca24f132433f51258fc21e3c7c05123816e0ff24ebc5970afe275a890c3fd0866108223bc51308ee19fa88fc6570cb22b6288dc78f0e51446622c85950c39445e3c087ae89cf1e4c27351158cee0c0a888c36706b215522c9caa90b262ac2882c5910cfd43fe1b5855482db06540b650f981e211d22c2c5850c3d164e2c98ab6a1e714942b885d51c3937be22c8deea1db199c2f386988b27164c5594e2f9c5e187c10d8568972b2e542f38b8ca1d317942f78b8ea1c717942f78adea1c311f427047ed893212dc1d685108f8b) (q (ReplayFast.packedGroup 6 0x40fc2a153838d8601aa9c0c5251c394dfe23585b8a6fb009410b537b8bfa18b29bcc2c504160962819d2c90c5516e60dc852089cf037c81944e589ca0f742dc864309cd13962e883dd09c94dde131831ea6eb19ac34583251dad4dce9648fd4a44719bc911536f8bea4dbc31553718b3245149b7d35b0c594db69838fa90c590d961b284e907f94dae24484ab26d33cec27850fb802a43ea9b3c04b01354d9622a8620a6c70e0c25452c9888a4b22848c3730bb6162c84852458af649129afc05926bd4d864fc8a8f04c62b729afc05b00be3182995d327045e4caa9aed2e9066e1b4c1a581b70df14d6e6a68ffaa6b3198c7f252338cd248cc7ff535788f619a434e84bf246502360ba8037019e02342ef808ea6ab014c2544ff7916211ec7fb5353864a0b5418d53518ae23f9e2f386671fcd4d3e2328418a6970b8c9a5534d82ea05bc684534b853a080a92ec64b24b94d262228606a68f0abc1384ec3886a0ea211bcec3046e08cc1148e7c9d874d1c10e822d1d854d1e74c82211d114d161ba8ec8a58b167c3444e238cb61e92691ce2302e605bc6914e239a1e05d47114d879b0e33c26becd7d19cd36060b88d809b4303b43908023002e032403983332589363667b8d8d02e236826c8cd8502e236626c3cd9b02e2361a6becd7d02e236429a1ccef075e33c29a0c1e115b14cfe53c81e113d54cf602391aca6771764669532780664c9a1cdc05f07361d7299cc0251e2d4cde253814ca66b14bc94f9102a667394c1375331887a240a997c35d071d4cb67298f16a657435c15e5329a0ce0baa993c22f00d54c9638581aca1070c8c841532381660314238532189aa053a8dcc43323714c5e0099316a63f0b5418e531d8332059a98dc2f906954c662a89302a0670a548198c688e67070c13b8732838f33ac67281c719d14c5e013838ea62b00a401382db216d43f60c190fd024d40d603d828f04ee40d26eac2e31ba94c4e7ea8038a62313c428552f185ce4bc2987c1d10556083a986cee11cc2156a2acd30109e21564985c35923fd4c262148510a60f0acc10a530585661812981c05503e9360e32c8d830c7618e489853018c9e13c41b391fe9d1b3a347ff52ff887a0fd297ec55524ee10446a743a18742159a97dc5e10d354be686085f70b854ba60d89101866a0d2a772c7b9100939fe165859b0c593056165859b0c6218b42ab84391829228e02a8d488c2b1e7440085110c2a1a62448c6591dc91b9680c8212823b23a407c86eb0dca0472444c0ed00c2067c880487981060aac06441d984e609bc0ec85c290df039c2198413012e005c1fa48618a5e1712422c5f50c59208e1a381448d8317d42e2400f91461b04437800f0f67135c7db400f90f2131473f88610ce20304058806500c222441868823001e09641658845111211d42ec859108b230bc8c8400f80ca0184007801b20362224165859b03ea094a360c4951146018c0308019001e1b0424e84db25d11b0673f88610ce215bc00e86c08adb07ec2b646c190f212fc24a88910d821eca97bc77b0ec11ece43c806300c2136c43787b302954bd61ed85c29ff33fe418e52f388f612da978c2e51d894bbe1d98f5aa5db1d1c18d52eb9f963b22974c12302954b9e3288649060d4b966b4856a9d2b3a5433f52e38bea1d4a970c77b116138be29285d51002200c40287a90f6e1afc71752df98f2156a96ec19f06814b6e729827098d30a54634433183120cc238dc2e70e35149e2e78526a44f173c91348ab8b9e22aa59dc68b16754b6633a8f88a20f1a3c883506380b6418a96bc2e306a94b560239008a30719648c152d38ef647ea968cff30c5d4b3e029838ca13b03c484e52cd8b36155a965c4d509551be62fd86f8a49f15e492752c985523902963c33b06720322962c2c306951ff63fe889e8c13030c0628608a58701fc042841ea583020404284f0a50b313c661928519b54afe1d1872108314af60958306a5770acc31652b98706155295bc38723dd4ad629883810aa905766a484f081a303440ae52b38aba155c298838ca5630e248f752af860208fc2ab92ad8ca219241824d4f8a5e21646a752ab80e203d28f2c07104b12c0658091e4a55314cc94752a795563b1c55c52979b4e052a903d20721c14a462fc929f0c5d471602881eca30b27848c289e6a0df26341b9898a9def1a4454b4b3b8d1e1a4459d4e8f8702122c2574d4f9e3e4a42204c453238a1024320906e9a93021494b4d319a623bdc6a7827d1d2d34c6698827705063522698cd3104f23a3a952c4370a114a8e2cb857f13c54a8689c83fca53f0a8c15485c4a53b0a8c137529b84c60c6a90ac0b3242949d6297855724ea4a6602a8554a433072c13a41cd8ca2073490c4417804a105a94bc35900554a561ac90c107e94a4e1fd853106b2156a948c7530a5e49dc947c015005244da946d27b13fd4a2e1b283f4a51304340974b0189a22c0291fc0b3247d4a1e1588210a3c347842785279856a1832791d27914d93c7e29787530b92072c93b4cad995a3c7c1d98f22a50b0ec46655283a3fe13c2934c63124d218b275cc5831d714a068258144a4ff09d493b8752a4fb0c1c08686548943196c250527b952a098c573527997b6098c5a652778b9217e413752758a5e17248668556a4cf0b5c9335273a4da18ba771c04f1dc5) (ReplayFast.packedGroup 6 0x18407682b50d4e2fb44418cf90c46182a663c42b084e33cc67a8085111132960c484ed19c1327e1d18cf098eb0e8c679471b8e36337a637c6f319d130e61209108873701e40a8819b00c631bc61b813b026e33dc67183b5075e0eec0c08cf519de33e407686e9204a10dc08c8de719ca08641248ceb19d209dc673829101b6439c61c839b0e6131be0cd83bd07660ee41df8cf719de33d467c84370a32412c28485030026009c085810d0d4a19542a6838f082213c2635d0b70055319606486f918c710dc3174c53859a18c4076825a945f28bc66183b91eb128be1d683b319ad241e2ee85db145d21b616a82e88fef1fdc13e82771a051fde67f82791bb10e4e01481d5251e0e4a377c5a70c551b9e0148fc28dc703e483146d18096048a24ac05302450e7e0cb811286bb0124039435186a23a2411d8c7c86a308c41198c9c84d307340f7403180621a12047cc630c5900c6018801d0d06023a08ed29f01fb17e4316408f8c9610dc7e28509242a066448a40418bb619643d240318c620d4400e86890082047401880eb1f820664134811a80631a2426b8beb00620d7407e83b7077e023c0cc8c6f033e32e486586310082429c64c8563053a08a4368408fa19618ac2fb8689008204741a880c9003a023a1aec39f17d600c41ae83bf076e31921aec39f17d600c41ae83b918cd0e7e3158689008204742fb90cb06a200740ce808f019103f61a8862b0c622fac0188689008204741ae83b901fa32ec1678bec81fb0b941a8862b0bee432c3188beb00621a24020811d1c820d741dc8c7b0306037421386850cea3fcc0cc8c7100f203f48318299053a329436b8c9c86bb33643158689008204742fb8351003a1a14325835d0166023e91f808f0a110d7631585f7219618c47208e7901aa3f045f6819d03323d2470a8e5506ba0b9407e90fd0a1a0e7c48a850080832fac018804111b2010c7ad83b319b1010e1dc83ad19890106318862b17d600c434485f706a200740758685008621b47278fc117da046c09d81991fd2025c02040438c6203ac865862b0022010c7208fc117da06740cc804180820d741d68e071e72357473686ef1c890d7672a8f491c2a39e43778d6e80830ec41db8f371c0a39ac72186ef1ab100c631585f7219618c400e80311eca01043e28ccd1c2e036426c84d7214e142476e819d033e06647068f3f1c960a74823415f87de48fa08ec01100464e6464f8390808300c47b2862b0bee18c400e8fb10d6201047a8868902361364284819904d1010675483c100823da409d84d90282383428486851b76067c33a8f3f023a0b941bb8a78806318ac2fb90cb0c620d4400e88831c8200c407580c917da06740cc835d04d23fa4070815e84d33ec435886850d12192c26b89150715057e134815f07863ccc6aa8e010dde399a0afce7102be3cf222ec3c31ec50d7608d868884d339241e18e3e82bf382c3778d6082371364280403186a218ac2fb90cb0c62220c720801d0c1e1f140188cc918ea0f0c06e8cbd0236140428684d3247e142c8538bed02fe06740cc8c95196a4d7c6308c6b053a01e40af86ef1889057e483804f012e331c1ff845c82370074318862b219617dc1a88e4118ea1374047811b192a39848538c85092a129c2848c5302fe06740cc803d18c231ac07e816f0dce057a047c62b0c620d4426984f71f82039413483ef11ae023a134c41d07162194358411b803a18c431590cb0bee0d447208c7502360664284411b8b5a31ac8b083ef11ae170465081c5011e129c2848c53033e03ec0b787f71969023e42c838a80630d4431585f7219618c44418e4107a239c470b801d0b5a13640478495094e128c28485011b7206740cf81990062382c79e84f11c9203e42e0816f1e06046c13486e2811f0d4431585f7219618c44418e411ce2429c76c822b243e0e2c1ff936f1d4e023c1c8802906b9023e06a8053009e36e46b08cd1011d0d761c8835d06b249da9b7c055072200a4981521f8c62432c31590a71db20d442fb8e411ce2035400e86b100aa487c9b782cd019206747058bed02fe231479e536f83da1ac290fc6b103d247d493a83ef0a01429e73086b1114e085c00a802907213106333847b0d32429c808435180c2019c1a88c4109b21f12620c3510d071464344401d8d0639a42fa936f0c56146400e4883910615fc6204f29842e095a780c1bb0695387e9cc80bd0176183270cc657116922ee348868d1175233e26184c7119d363622b85169a5734ac6c64d9590764e6441a48b787064b0a399c68f0d2222da06fc0df0e6535d67948d7513dd363e1ee85d1243e13823ddc6590f75361e045840e9af715bc1df8e169a3f365468f81731c3d346e7808d7a9a33346470c81731b1d327e05e80b91b86134c2814c41807215bc4538894987f05cc68d48bf917e361a61ecc3f193e30f413b8c40993f09e413e8c808d6b02bc35a4c7f810a020c2e4482b90762084131882a987f30fc63f8283193d4e86014802705b531e61c18c7912194e7e013848f273b4c74278539ba32622aa9ccc083010a1f6a9cbc6570af21f32770ce651dc217129cad039028916162ea8584a7270b9c87e4c05887e30129c8c37715694e3e1f485c2a71b162c569857915ad4e2e539830d13194e262768fb8a70f264456381e113e94e160ba8f08a07f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f945f381bf039207446728ce9062e243c0be87030d2a09fc13293290e49006e61b8daf01aa398c67d93d5039207446728ce9006601ac36586b9003633b49e48f472795398e61b80d502fe39e49e78e630002000c019906319ca0a5414d8ceb1c6e33a2731cdaf279e03540bf936f00d6001c731536f80b236bc0bf80d5279e42c48188ce10542065c6764dafa6de086405980c31b5d4dbe0618c3727ae33e4728936ea7af08ec61b53d5818608429e9c19d033e064c66f93c919c54f2e67c93cb19d539e6217842d1cf14f46123834aa79f0b740618214a79702cc65553c9986e08ec67682e5186e03549e48ce5006642c49e553cd9f6a33827b7cf6f19ca4cac13b86d719d14f2e0cc8ce0a7930684730834aa78f185c1604f6f83423dbc1a553c580e630da00dc1d119d2072467280290042006c0ac8cf1096a33dc2228bed0d4e067c14c8e4f1fb203d29e0c19b025d4efe44193bf19d20a343f28cf127824f0e1df8c36a78307449de53bf851e0a6c6758cfb01e610e487753bd848a3b4a9ddccf50e4233c29b7c23119c9442e1dc8cf09d4314148b0484b84924ee20a9c1fd02a633b43568ce3030601840768ea119ce080438c871d1fa61d6c0938ddd0332334428c84371f66142467d90470c1e1a5c4254201838203b40308cfd1e8a3f741008cfb051a0a44674843919d6379c19d936e9d430ac4750824919f2220c4444ea1856203b46d741fd82a633b410c821d045a339c67582b101d636ba0a9c6ad19c6060c02f815319ea109c06e81fd19ce3a8410c822d19d603ac1528dae9d43017c3568ce30306109c06e81fd19ce0b94750910b0de21d0c187510b8d5a338c0c1805f024e001c6ee86dd0102066414982a119d633ec075910a9d431ab467181831fa6049c07b8ddd1d4233cc61c93b9876e33e20fec2e50382087414e81fd276f1c648498fd320e6368e003812682a70b943568ce30306368c67381c1043a0a740fe81530e3233843ab832f0d2e066428c92a49b471ab41918da319de4ed48124da38d5a0c8c9db834b0c52368a9dbc3b119f14ed6122834a914336cc67846ad8d5a33e4450814319ee0f341dd8dd999ea31d67d58cf0914333bc3568cf9078e3762356cc7501d21ab467382492706005c03946ad81d23ebc67293b50432228467692d70e321d041288ceb05c604dc66f86ad19ee132418953b581d2050c1ae807319ee33bc00b83c10e4233d29d9cf4519c941b6700836319e9228622088a08d5b062c1498143186e035c6d5823519ce41b43ac86b9065e0b0434b860f0de633a403d86ad084617ac67d82b30c15385e0ac8cfa9c1b1ce467248a1914231d67068cf09143018407488a119d23ebc67293b504a233ac14b81c1043207e40c88e1703fa1c5483c8267276633ec2d98c74a76b03a40a1835d00e633dc00b8fc326854ece15a81590886008c0644e1799ce0b9c70b53b1862e058a9d7c60f0c3211d467a53a7830606143fcccdf05f233b2373c1c3052e087c0ff429981e633d478180cb01d630dc0778ce3274e339c03d80b7016a4eac67886e70422085c10c87f9053233b49d6c2f305f648729d5c0eb186e03cc9d4c3b919e94e9e0c182971b554e961df8cf8a623067c35385c126214e8e6d58ce6a70737347e1536f8ac6182c3128cf8a6bf018407580c8a51f0b7417c8fb519bd487e1dc83bd19ea146467b40098eba00240fe510980aa154c88451b981e633d48b0c3c519dd44767618cf09a4333ac11a81a100d203d40a780cb1e424c9c016800519ca13ac2a98d2119ce072412181f2a1fb059c67050f78b8209c27e8c62301e93f1603d829920e536866d08c371f8a33dc7e890cb877a33c27e8c42307513f1679f8da1186e108c09680631d8633c4215842f19e633ec28c8fc5010a14242818ce70cee13a417b82b30caa032446b85bd08d24d226d0c13b1b413f1603480a90156108c09682dd1f8a33b48538ce3029e14642848697065e1d5484790931fa1429e09c83bd19ed411e148829719d643dc6744fd988721a9c28c85089f8b04b40318423085610bc6798cfb010a1a9c5f685090a323f126d0c1371e0633d46d08ced05ea0bf47ec8cf1085e331c15a8cfa9fb302743904fc59e72053c0768f3f9e0633d279ccdf91e07109c2128e7998ea33c26d0cda101da053a6d0c14f025604b403182dd08463684678842b085e33cc67d808501920acc15782a919ce33a46758221223a39ae7508ce09ba742dc6e94c3980be109403e80dd075a0ed46778cf7009204646758e491cce1d743828731035a11641608221045a339c67285531871399e0c1813b19bd392e1d68cee9c930a34147829119d2339c0e882490421390e09d8cf69c83111467d4e3f825e337a373c0b70dcd002e00581fc9c1b383470bc13719bd383625a8dd89c0f0d1c6764e0187720ed461b8dd9828633da6ddc3b9186d36e6157843f0b820fdc014827098d704b41824c3b80f630ea275c05502fe06140c1818119da337c67084370a32018c04081090a12140c6d386a509d60bd47e48c6a9adf080c803905700024e0a6accd55053e159421786e919f222041dd8cf7028604ec6718cdf01b6060c17390069aab089410d822319f2339461b8d030dd233d2681c221077230dc14f8565076a33dc09d8cdf05ce31a47ec820299ff10448dc4cd1886e) (ReplayFast.packedGroup 6 0x43417f865505ba01e4050836519f60f8467a84270dbe1d640128fef19d216fc9a343e1821233849be82dd05f233b40a98cf106ca33ec00c801f0036427421c80c901e64c6a1b2c05f031201e40508025085e1b7c3ac8fef0e1109064258dba82a7009c1d340a1804a0a3439280a1042d029e67a80ed2785028616c82dd118a33ec0538cf10e7e16b439280ab01420a3401380130032007c012821104320d94675828f052633a467685bf0b820be417d865519e6337c7c3811106a6338463a8c370492090467286b1251e12d43758cf70ece054c1c883e11c2633d263ad0b10066339472893a486cb006c1228247186e33e41b293bf19e923160538cf10e4a0a34012829519d608441228247274a30da053c725014e028414680f7004a231416e8c7519da0be466f8cd119f60a6c14a8ce919d638dc6728211277a086461b803321ba049a668c02702b131d601382a11c2d2316392828d26f91cfe392873f19f60a6c7938ce88e7f1114392828d0032007c012801b019209c4674828f19d6181c16682108e631a9c98884910a151c96673829d19da0a5c99c8ce88de30a7c67d801b0872411a376c029074d0eee00d812e83a3338c0658ceb00d203d40c182dd0566006c1dd81271fa61b2499381d119ca394467c43bb81ee059c6ee4365848e0d561e88cf88403017406a822705c63f748498fc5030a062c6718cdf02720f3c67b41978886006c154935f0022220c3768cf8831b339c67881c119fa1c647e99093085e0a7c02e86ad19c6036467a80d5031a33dc09d8e6719be41cc1738da2831b0ed4678417f82fe339c152824705a105fe0bf8c37084e035402f801b0aca33ec22282a90c0e380c2d68ced031a43d40648ce90102071401d8ce0831b0a740318cdf031636aa0bfc01b0d5a094467186b5187233cc21e90ef26be339c154817e80131ab46718c3919e610f4042801b001233ac07590ef0c4a339c0bfc56519f5002600480db81b608b467240db9f5e02d4728822119cd0026724860f0d5a338c733842701aa017c06d8ce51f5e02d409d8e5119be339c16082e70e6a1cc4849800881b7392430786ad19c630e4679842701aa017c03080db032e33a40bf8cfb0aca339c1248e6482ff02d421e85c124da0d9435092da81b710f4042842701aa017c00d80c901b6339c2b28cfb055e40d467440db803621e41598ce919f601ec13b8f9481b32fac67886ad19c610dc07680d919ee399c28c847502fe1ba43148ce519d608b43568ce30c5233ac06d862319f60a5421786e919ca183c076805f00c2006c0c68ce710f233a40cbc07b04ee3e6a0c6c62919d6188c67d82950dd23394076818c82ff10dc07680d919ee146423a8061003633e444180c902fe0b1c675417f99f205fc21b80ed01b233dc28c8475057218b20bfc061086e03b400d888301b233dc28c84750df2142206ccbeb19e203641dd8cf881b32fac678817f19d6046406c417f8dd23394076843717d633c43568ce301b639240bf902504320924673818d19f633443118ced08ea061496b850d1b5d06363568ce30382036c030801b19fa1c64849870b0e6a398c1608ce9275e379c2868ced030a06b20bfcbeb268503661d78cee81ab036406e8c748037006c67880c50751006e0c680d519ea109c00d8ce702fe064c67180dd033e06646768ce11bba0a74177807920c5035600d8ce706aa33e411486f1032e33ac06a8c370036339c0628fb119ca4b5c676819b19be0b9c10081be8de31c647e986f08e1309bc674419781aa30dc3568ce301b60d5467c801b19ce08940bf80c50166231423a850d0e4a410c0cb8ced035a1c2439f82e3269615e418941978a1a1ab467180db0036339c0cd819719be37749c950438d5a338c06d817f1b5f4c9438c48c58c1e1c9600d8ce701aa30dc1aa8cf9044a1ab467180db0036339c14882c10e6a419c378c19f1b5e33b21aac0d5186e006c67386f119d60a441aa46f18166030c12890d486ab06340cc8ce1033e33b400d8ce705de430c824801b19ce035461b86e92765035682180d5031b067466f40d58036339c177829d02fe0d540c68ce301aa36aa1aac01b19ce1bc481e82270036339c177872519f205fc06188c506aa035c672831919d5437e3138474a087067c676490fa1ee33ca0e8c3cb077e243a00dc01b03a233ac123824527a633e27a3c0c5016611d20e8c1d11bb3036c06b8c7599c61ab461b41d183a21cd48478c75186e1ab415c819f069536be0ce819919be377417541d183a2006c6d78dd919ca1b5c674828f21bd37660e48243208633e46ec8cfa9cc70a3c13b90e69bb30a549e34c7580361c9467c8247048633ac6728c6f81ae4c9a392c0c5079633bc1df86cb8a0a33c20e8c01b03a230dc365824319f21c0e1e58cef07a20efc6ec46cb83a230dc00d82dd1b5e3394019872519d6091c67c8c6f0d86417c38186ca98df01ac06c83cb077e33d4487cc7519dd1b2e0e8801b19ca1c94675824719f20b7482f818d19c64f240968cde831b063c0c686ca8e4b074461b803305ba36bc06b806b0d86417c381827f19d91c0e0cd81970d974f3466f427f81ae0a4c995827718dd074600d86ad048a44020dfc3a919e1006e0ce801a82fb0724108401ba7aa02cc00a807319be05f400d8cde82fb4f54671819119da06346ee8ce11b5e)) (q (ReplayFast.packedGroup 6 0x4e220f3c1532215029e1cd800919c2054c678803b19be016c05080f7004e006400f8025003633d41b1843719c603240c180ed186e12d467b85190a0613742768cf300fa0d4c36c86db0ece00d401983df014e33bc67283ff03ce33e2120ce0719c5058e012807b00fa243c674405d8b824d1a004c00904d633ec1208ce70076337c0c380a1003e006c154873f00ba4d7c6d58c3680bb09ac72040098076337c1208ce705ce33ac02e824119ce054c678803b19be006400f801b02c633b40048423084e331c0648df9186e1f74671400999d6058c6768dd904d633ec1208ce70076337c0c3807902a2054c678805b0142006400f801b0dbe40f425a8cf7088a2fb470186a717f63f64727873119ea03d46748631001208120b1c05d1bb209ac67d824119ce00ec66f818700f2054c678805b0142006400f80250036058c36c86df06ca1d9c3ac8ce9088a09c406485ad0b8233cc1a983e309ba48fc34b832e82c7054c678803b19be006400f801b0846109c0648cf501da37e461b86bd19c501766ec826b19f60904673803b19be061c0a98cf101ee009c00d80c7056a0abc6768ce905de0c5c02e836502c610ac26e8cf307fa1804285426b8482339c01d8cdf030e01e40a98cf101421594217844909ce33ac6ec82ed07c230dc177826b19d9139e22480c702a633c41208ce70076337c0c380f700360a8c1538ce919da0c5c17784b50fe60f8467b871501aa415467a8ea502c511261cd803b19be090467382e707c3054c678842f0076337c0c380a100f20e9607b90628737006400f801b07c1090600c801f0036090406a8dd919ea33ac152910284830e6c01d8cdf04820aac1588ce919da0b941b242418076337c0a8815319e2009400d821704220b64120811319ea12d42488cf7086e1464281439b82a633c401d8cdf0032007c012801b084610bc2138cfb19ea0acc84e9103042e032407681d1186d0d9601d8cdf00f2061c050805b0dd50cb621a8cf484d70a9c1568ceb19d237641118c3a84cb089c673415b8076337c00c801f003635340798ced21de0bbc67340ad85ce339a02ec6fb0eb202b201dc02704ca33ec462803b04ca33ec1548ceb0566339c11082b519da0abc67484490076099467d82b319ce01740848ce1056a33b41578ce9062e07141548ceb1bb2056c0638079014203dc0138715212641e482a907304d6058c21585ad065909961b287150076099467582a519ce0a9c67682a319d20e6c67882e30fe50e6e01d80c707490d960848ce10076099467582a719da0a8c6748317054a339c0e2815b018e028407b802720f2415413581630b5a16cc196c4dd07fa33ca132c03b018e009c39b80f70212338401d826519ce0ac467682ab19d20c5c0ad8dd900f202841b28c3700b210bc36e905b02c613743ab823505720cb4273869719ea3e941a543658076099467382b10d5a472a132c03b016a004c132821904464f12176cdd90aca23fc6728d031ab233d2132c0270e1201746ec815b0076042467080790142009c36f903d04ca33b40ad810919c201e401d80c7004e3f0c67885651bfd099606382ad19d2071467e873682b700ec063810919c2009c0c08ce30d5a30dc7e190a719e100ee01382ed0e6e056c67d8265003e006400d82ed0192032c01d8ced06ca339c0848ce101421594217872519c606041cd47259c0237e20adc265003e006400d82ed0192032c01d8ced06ca339c02e810919c201e4086810b0142009c6d18daf0b5a384c679872519a219542df834119d20b740e28fdd0e2a424c83c876720e609ac0ad8ddc8e4b006c01d872519d9384e2de87250ca936be6d182ed007649e4676439b80ba01e480386df05ba40f41cd4da380761a9c676426585da009c13287379f8633c2132c01f00360bb41b28ce704ca33ec6aa8ceb26be0cc2132c2ed003e0d94673826519f200ec67686a70c1618941108cea8e4b1a8c17e83408663089c61b42ed85da0bc62208cf085db10dc67a83b9076a390c61b403b8e4a111401d4265803608941158ceb26be30da01dc01f0032006c064873720b61c9439f810919c206241b28ce7021a042c07b8027004a334401d8cf31b5e09c47e38ce909ba4ec201dc0270e4a0564678873f0212338403c80a103120d94673805d0216043400f80190036032466886e10ed61b7c86887370eae416c07b802517ca0d4c6d182710c1a33a434b86a1038a0c5c19882650caa00ec0b182f105da148c2e991069b47017400d85ad07c6137470986550b7e368a709c6a10a1537762d683e306a623126d7c05d0b5a17046d1d25119d1334600d815919e2109c67a8cd1085633ca668ccd108d211ac8ff85f50a111cde392873f021233840c4836519ce017403c80a10dba3c0c013810b021a1c940848ce1031201e4050836519ce017439f86dd003e006400d842301921cdc67a910301da33ac61b82230582183c0ac8cf1085633cc668c6070c1616f463ac6a10ca923160ac8cf08e7f006400f801b01960354064843919e91c9600c801f00360f8467d836519ce01740848ce100f202840c48e790dbe40f401383a719e215941718dff1e8a35541138ce519d63ec461b4709885210bc9dd46eb8dbe1d647f743658032007c00d836507c3032c06a80c9086e33d21b2c15319e2017c0848ce126fa0be467681890216) (q (ReplayFast.packedGroup 6 0x33ac22080c081b7036467a8ceb01b633e402d8c3703e2458206ac0d919ea33ac060806702fe016c61b801b01a9070606c8cf519d60304033817f01b633e402d8c3700360864126824719ca339c06ac0d50d86415c3738d1319d233ec22190f481ab016c61b80d521b50366675801b01b633e40608435057a339c06d8cf90c52030421a80ab19f6006c03390f519d20a6c0bf81c101b20b420e0c1c500b630dc00d8219049a0b0c0ff8ce50fca415c01980810d86338479090bb048103060bf80db19f2016c61b8cf1018209ac055862919f60c5c673829f01b20c641688ce5043200cc0e081ff04f6415c67186c31e4103661518ce9054e33b402d8c370012006c0b3822701b10c5e06d80c119f2006c15ec247054a232a14cc41108e109ee02d8c37077a11d428f8cf684d707f467a41e780b60cc2060ccf1018e030405e805b186e006c1dc910319e905fe0f3817f19e1079e06d8cf903ce33d471c8fab0746107a0f3c05b186e0f140f3419780b63a8461b417f81b6065c673827b058609ac67a82cb02fe33e213dc19719ce036c67c82990c4a0b1c67d856519e2006c220827a8533065c67380db19f232ac1688cfb018e1594678850519de0e8c14c8cf5083e38e214cc05b078a30da13dc067182e0322135c01b015633ec2b28cf1086a305c3f2419781b633e412382a5032e435467a419781b633e4123801b054a232c0cb81fd99e206b602d8dba832f0a9402d8c3701420cb20c6d0190421036e02d8703186d036685d8ce080b7016c06c8cf480b72fac67893b90d5a338c15e8cdf00b6060c06c8cf501aa036c10c82510492093c6758ce719ca39241738f450e32424c81e8fd30e161cd4093839b0582001c22886de81b70c5c06c8cf50d5a338c61c8cf300120a6406c8cf501aa109c15e8cdf00b61ab46718183031a33ac724875d0e0a1b7c35c80db19f630e4679843f0d6a0184004801b075a33bc1ac81ad0a1a11642818509058213a4350822d25aa339206dc18d19d60af466f8beb19e2036c25a8cf681b733c406c8cf501b6339c6aa826b04f506363568ce30d6a036467a80d5057a337c0c1805b01d6065c67d84291f6201cc672801702920634678938319ce0b9c14f93b71e89063606c8cf5057a337c1cb80db03fa06320cbc0d919ea1ab4671801b032e0d946788c3919e50e6e6ec81ac86cb10fc154935e857b036467a82bd062f2fac67842bd876a390a06dc84b072e0af46758dcd01b609ea15ec1191c950a6603c8e6a84f733c413d8d0319cd09ee1db8cf90d5a338c61c8cf3010a186414a85e100c2109c02f80d5088e006c4258c690d7204ec66f81830dbe4b4441f426b99e2339c6818e40814302841aa41e79b7a33ba0e8ce6119ca00240e886d719d20a648258cde83a33984672803301de338c0798cf500b2032c9d381d1046233e40358247211e39947818ce91f8a0a643fc41d181e60f4467a41638012006c25a8cdf05f204ba0a9c52f0ab504460788623087244a2055c11119d633e43118439088e02ac05a8df901da30dc0a98ce703a233a40b182911bb20b740d38e0c82c733ac6718c3719ce058c66f8009077507460888ceb088e33e40558df919c603b461b84390c46054c673816319be002400d8c07022233ac14882351bb217842238be517ce3f743fd90930e6a0af413d8ef482c70b9c3ee415399d608d405a8dd91ca2181c67285ad038e1b5c0e8827f0ff102ae67586230872006c0a98cf702c6079c064860b0c0e3edc05541e799ee018403390cb186d058e6ec828d056a0abc1598ced19d2339c17182211fba424c39a82bd04ee33943748c3707920ef44508cee82a7188c21c815282b71c6c61b411199f210e407986230222054e28c8474822333e4088806100c6052a088c4390c463eb47db834f0036029c055d3990b41028e1df8cf08143091c376821080771c1c6704019986e028c05480ab0076028400d8019014f0aa488140a1801200840088023010a33cc2158cb719e100ee03293a28033338c61b8ceb0032108c00d80c90076339c05081d1186e028c0558f6e8143338c61b8423003600643538509003614b4701403b814602a40558daa80330acc15a8ce70d7a33b2004c01b003e0064013803b19be054c678800919c2043c08880a1084610bc215842719f633cc67a84ed07fa0fd42de86550d423e947878ce3246e0acc15482b519ce33ac67680d90d7a30da050c0a719ce054c678803b19be006c25a8cf7014203546ec839b19ea33ac063851902b60aa4151850319f633a42b2820511a209aa050c15319e200ec66f84b519ee006400f80a10306062c6718ced20da031c19c8e4e814300ec66f80a719ce0b9c1b280a119f6058c0f340a18076337c05080f720c6054c67880a7062e339a1b2c0a719ce054c67881e700f633a41578cfb062f159444041e78076337c05083a4814f029c1558ce9056633ec03d80a1054a33ac6ec803b19be016c1588ced03161b843b5826b0eba1c14063801b03ce338c0c585030a1a06b2135c00919c2054c67884dd09da1fd467941e7814e0aac674807b01420a946758dd90076337c02d82b119da062c370876b056633ec063800919c2054c67884b519ee146c1358fb919e613743fa40a7814e079c61b815319e20094425821083cf079c05342ed888a1a9c727426b887a) (ReplayFast.packedGroup 6 0x405a13dc5b70e960c6a13bc5550a1e14c489041778e5a05da04bc04b012d027604e83a684d711642298b5e84cf08a41a84265989a09042c5857f1779090662685b51791083e1a88227043a323202dc05b0b16464a101c02904de09d41578f0a840319cc2d341ff87de0afa0fec4cd232107c629b803a83cf0a2c2a241d188ae18720e3c5991946015428741c58b9e22420e0c5f50d5106fe162937a835b17e44cf41a786f63b220cbc385095d062e31e86390ffd05fe02880470295058e32b87cc82b7175c901415588aa3bd2093c085087a38f2002c0051aa234cc13b8d4a81df192c329830481b7022c6b040d9945e0f1466540d58a5e1682060c753265e170a058c4f926fe0322032c065018102b62ef913c8157177c0458bfe815317348eb40a58bc22182051c6b10ab10286131935280cf130c21d405b8b16152a02cc19f0a1100ee1f785c8806b025405a80e71fd209c2019c41920ca107a00dc68f0cb6492200cc6510c920c0a004c2b51c8d001e171832e800b001477c827d1d31001614182791d21000e301860b087e1722000c05b186e001c0008067000a33ac07a8295000633ec67883bf0155001600280a319cd00160008009053a33b401d80a119be0b9c000829719d2019c05886f119ea0a44675800500b630dc06590b1006a00cc6778ce503e20d52002c05b186e099402d8005186d001e000806701de33ac1498ced052a33ec1488ce7000633c40b182ed19ed000e000829319da0a3c674829119ce019c05b93ad0dad000603380011e72000402d801900ce03d40018cf3000e327a001c0a119be016c21680028033000403380f31e7d001e0508cdf00ce016c213842f19ea37e4001c01919f5000602d8c370002339c0018005843208d41188ceb19ca072476940038006028466f818719c2001c00487068007001c0008ce7000a028466f80670196016c61b80592062000c019906319ca0b7406a4005801201e401d4001800e000405286c28003079c03380cb00b630dc035801b00020012052d05f0142337c004913b0075006e03380a119be060c6718df900b630dc1e28cef1c0236f4678400583ce019c06580b700b630dc02c90732062424c00281ff073a06fa003c067016e016c61b800719d603cc0528cf4800f006c02d8c37000e08bc11180d919ca0724673400780ce032c02d8c3700b2028466f8ced0316001c8399067015a339c17780a8815b006c02d8c37015a00cc67280d58392019c05a8216815b028466f8ced0316016c61b805900ce032c8188007803633b40508cdf00f600040038ce9015a33940e580d901aa1b0c82f82ea81b3019c05a805b186e0864111820f19cd035603380cb00b601ac61b40ad99da016c61b80070142337c0c5806701960b94056401b803633b2056c127208a4c9a00dc0ad00f23384004801b02cd02a605080a919bd03060e48dd2815b019c065805b186e01640508cdf031641cc83382dd0153002400d8fb521f902961e28cef07721b2a050c067016202bc02d8c370012006c09780a119e202a467580a519ce0be417f82f719da02b467281c91ba60352056c05b04fe30da052c0a119e2016c61b80a501824ea2052c0a919d60a4402d8c37044602846788009003604bc6d082dd00ce032c1d982031ade0efc67783b920ae029467c8df90d86348467140a9814233c49d580668147019c02d81d1186d028603380b700b630dc05081390a0a3b0c8dc80f48143019c02d80a11bf2053a050c06700b6028c0508cea8147016c2238067057206dc07a40a181de053a033c0a119ea016c61b916100ce33c41ab806719e23f0c03382f081434474033c0090036019c05480a31b4204ba033c0090036019c16e8e3f00ce028405640678142339c0d68cf50182016c61b806704460a44101871d0eb603646ec83bf015633ec1d98cef077a33dc0d38ce509d6338c21b87131c9e183c34b85f281b3028467381ad19ea0304033829100b630dc1118dd90012006c051812f05ba35ba060c5650ac602ac67d40a380ce0284673805b02b5028602d8c37014633d488580a319ea02840638196814702841558ce9056633ec0338dd900b630dc0608cf90472185c0518ce502aa16b42d98cf319fe0f2c67740a3818233e40e4805b186e028405d806500120f2c677805500560d5c05140c181823e7c67840c181420aac674807b056233b41598cfb051a019c6ec805b186e016421780d9018233cc67f835908223e842d68861071e329402a86df19ca434413340c181420aac67482b319f6019c6ec82b90b66030410c8243038d030605082ab19d20acc67d85b301b2019c6ec82b9018244240e340d980b630dc06ac3b319dd030602d8235186d0286032806700b630dc00d80a119ea41a467980d519e208d406040d5814233d4032801b086a032401187208183028467a806500ce006c1ed843710f203246748883015633ec2d980c1086e016c61b921f08e9030644180ab19f233a46ec860f02aa171c6728243107502865f581fc80cf016c61b8ceb0182036467a806719ce0a94050406780b630dc11380d919ea33ac060806700b630dc00d80d519ca036c67481c502fe33cc04280c905520a9c67d8ced085208020bfc0d519ca036c6748ceb02fe07140e080d919ea0304033805b186e006c212820119da0a9c41c80c8838b)))) (q (q (ReplayFast.packedGroup 6 0x16d453e866b050217841668acb0dd61a6440387ed236e2ac2047c2cd159613443818ae90b6a29f43358a91064a023a2dac70315d2147c56a86c715ce197c14085e1059a2b2c34c91b1088e134414085e10e062ba479586e70b690a061668acb0e062ba428f8ad515ba199c140856f0b322b9c268867f0fc21dec385844708a618bc55087050e124c32385c2810ade1c0c574851f15aa166457382cd159613447f14705850215bc3818ae90a3e2b5456e86670b322b9c1668acb09a219fc3f0877b0cae425c5b487050e130dac1c18fe115611c16140856f059a2b2c3818ae90a3e2b542cc8ae70cae134484b8b690c521c142108343216600642ad42818e062ba428f8ad50e0a2b743338e7f132e0b34565904f110a221c316862b114e0b1c57385810e0e1c2420b870b0aaa0a04327870d03fa4644028919d15611c2e28f8ad50c5627ec38288a715ce195c3818447059a2b2c827893306d6214c550838324122ac2384c9970a3e2b542ae9025041d1c1e1088e610a66155a382ca7d0a3e2b5473f899715ba07ec3828ae70b3245149b685831d8620a2382c51f15aa39fc82847038a3e2b5444288870e064dc47ea8e7f20a51c0e56e86eb0bc238ec1ce870315ce15fc80a83170fbd1c0e28f8ad515ba16643399143114e265c9b6854514f9147e375905d13f61c0c57386630a3e2b72381cadd0cda2b743818a7d20ba456c4cb865913f617747e58fbc8e072a4456e85250cb227ec2ee86bd15d219cc8a1899703f615dc7de87a70f320e742b546fb8f2619fa28fc5730bba4642047c2cd15962ba43fe856f0a3e023a275c4eb11611bc68c8867f0c7e231a30bc2cd159612f426386168ddb175c40c46eb859a131456546e78ade27ec574904f1002200c8c187e315aa227c2cc8ae68dbb0b3456584590dba201c8768adc8dbb0b3456584c52109023e04781a106960c8c31884471bc9023e289879b1f16023a0e8c5d703a118f61ce8ff6859b0b3431e8f8915cd15b6338839d0ad90b36373863d15ce0b34572865d0cea19cc53e8ae915ba43b42f388030f6e1b741ce856d132d1b9e1668ae50af62b7236ec63d15ce0b34572867315d2180c56e8beb0bce15ec1ce84251eda167456a46db8bce38bc87646d98cb61ffa269c4d309551b2e9448c1109551af61928fda8c7b18f457482cd15ca2b748e485e709923caa35cd2310cfd1ad610586068c7b13d455f848323aa195c31e893315221ab60ab920a8c8b17643af463d859a186657285d913f5002621c80088c2f3edc57345f38cb215d429285db1f964d122dcc04f21b116c61a4862e89d7445c2a142cd859a119455085b115620dcc2dc84eb15ce198c7fb839d15b916c62dc82cd08ca2a8428c844709d62b9c32b89330b6227ec7aa808b17e617cc693836b10a517ce55f8933152205ac0ab8d168b630b342328b69059a119427b84eb15ce2afc24191d5154224cc33185b9088e195c8c887ef0f1612dc1d8885313f50b362dc84eb15ce0b34315856f1fae1f843c786170b6213dc2f9461789d62b9c166862b0ade3f5c3f0878f09e617ce55f84831266185c27145b1859a18bc44288871fe50b362758ae70bc216c425e82cd15d23cac2b785b58a3e18c2166c5b1097a13ac5738885110e13d427d86f9157e2b7424185b50ade160431882cd132d16c62908887110a100c2b784450bc213ac57385b91e5616c457445b989d6132457345b18b6215bc442888709ea13ec37c8abf15ba120c2f985b88c2f055c54845f389d62b9c25e85b5a4d63f5a2d8c4eb15ce2214443862b0c62100c2f08521097a16c457484fb1fe516c6795851f8b2e0b2c4cb44eb89d6134c558847b0a3212f456e866d073a40443c287890ef61ee48fd8aa10a3e45148578ad48a3f2b7428c8885110e17842ac8ad50b32147c31884f509f61be42b4c0e50731156629285750acd13ae2758c9715a915162c181fb1db9147e2cc9145088a433a275c4eb15421416232877689d72b741ce85750a4a19b49a287a70f3215ac344859f132e07ec96c8a7c89cf133c84840d981b23d8a140c9fb0bb22b942ee8ad516d219ec44288870aba15540e69027082e193c32492d50502013402884af1562133c21092bf08ca136c94244b58b9a38420aec65305ae059c0ae44518722013c20e44499756055c4b5444388862f442f78bd6888717942f38bce88772f545ee85e317b510d621c90de885f14ac2f78568885b13f427f80c8884f177c3d244258a4a43b47728d46884717242e182af0c15100e8198630810f021c3fb8d0087c3105c7a143df8afa48921dfc33706090eee1828307056206321d2c2b1042d0e6e29281a6872f1a4416a87d486cb148c31d8df10b890d5e01d83558c9e2452198c5b125d9099e25f843a841f099c107432f86ee0dd45ab432d898a422218ec48907de4da425743198b9e466a01ac52f0076054c42f81cb009a00d218bc66d0f061e6447842f18cda39742b542eb90021d1c3c7864506390b166608403197d0a0e16282eb1369021e04387f71bae0a0c6f542ed804a00a48fa872707210bae1b989b0858b0ddc4d84279850609e473d42bd81c60262155c04f01210a8e34887a4853f1794913429b8bea3f5214bc13706010a566848e3304fa38b2149c43307e902a613180a8851b1d7c31f854285174ed4180427f836e) (q (ReplayFast.packedGroup 6 0x375612e83649ba70c943fe4dcb83820ce419d85f51b5e36ee1a18c649b6f196470e4daf859e3ff26d5c4fd09fe33cc6a14da59b460d2a623c2c90586032247ac3371faa029c1a548d1a6921aa20cbc19719f9101e73285c888030d1c46842c5858a23d42008407188d368e19b80391a3536868e186a89b3f33f41834d8fa74248726b7c4f919e535660de80c895bb039404c400f801e2b724d8c00f13612b560078ad49597003c56544ad801e12b24cbc00f132d1b9e00786e691a3003c4684731801e1cc20aec00f02b900260078008885b003c2164403801e100a6aac00f22ad049e007812685db003c17640b1801e02c20d6c00f0359354600790689a9b003c6e948a3801e228a053c00f014d35260078fbe98cb003c632470d801e1c326a3c00f26e5350e007935c9a67003c9ad4d29801e4dc2690c00f2669346e00792c69a33003c84e4d17801e4b4237cc00f0df1344e0078d489a07003c91b4cfd801e499a393c00f0e4d33ee00790f499f3003c6f3452d801e14b21b1c00f06c52fb60078bec99ef003c6a64cf5801e440a679c00f1fe533c60078fc08193003c064402b801e00aa677c00f1f0d33b62fa83ef03fe215c0ec8649055a0702675cf5523320262275c37b09d5099e3c0826699d31e747fa4ce7a3ee18ba29ec4650a420e6407190d91142005c7e344e18fb21fbc8bd878d0f460dac2704397872e14f476346f58dea149a65fc5f5038232fc15681d919cb2b9c9964cbf857e32fc3604ce38906363a670c00f0bea18ac4228e690b86353432481c099bf003c6a686d299a300948c04ccd8b4a1272665c1a1200123761c488dd095d012e04d8815009612ba663c09b102a01340a940d3801e034a65fc53525fd029612e80a4994b17d473f4ca38d52192442b445188a23fa264fc76b07c532063478f9c98d30df42544c4da20a16447078848987703cc87742c5858a310a60bc3b31da909862959244835f09846ea8dda80c711ec36c406183421452007c00f0376018c0308c171b4a05120d5c47b072d027e0d7809f035530e61d98e70986f0ddc29290af222e3e4a60bc06300c206ec0a64c078aee23325ffc4dd07e92fee2f1808e97e7176c29292ea97cf14941ce8f931ad2351a5f2c22119012f5e17282e31bd124ce4998ecc8c8f11ec3234bd1a5e237dc1718de0979f17342f1861c845f08bc64d4bbf8cb243ca4edc9db0b06163c5df49db93b615d44f04043808633649778f64978b198433289a2975738d41738dca91d7170c2e482af2665010e475804319992d9e1c18df287af14942c783d696bf03a40a1835d096121262eb884896a714cc0e4855688bb117468d417396a605cc0b88d9e96a700040b78d28969b2ab41b98a9c88bb34640ba816f1a0d0ec61d8845c95d33d747b483ad1ee510166b08f5f080a3d32359c0790d652b9e274843d25152b960ab922c95bb3e1c25744ad8e6212b256ac65515971244247802a957f1aa42854107820e3d0a558c1930a412a862978422952312947dd45479e8612542ad43d78f5a1d8c3dc854707ae087c2b54a7d8cea12ca517c59d114d27ee235862e93af1a2c3488b4c9363020c80e499f96a60ddc5b349978a6a14dc398496ba3ee3fa2130c2e704c124ce1738dfc921f078450048ff8c5e03b493248f189862ada468d2c90d51110e07984748877110c21d48c780f601dc6a148c588ca18c420e80e5114122960b48f3b0955228620e8ecf083122464488b6d0bbe295a448c5dd0bb628b2443d13314ae174c5e248858c4a218243cc4c11fc24bdc1ea4317862e1e6c288484f8aea14949a24765898a120c6e345598aea0e7433687a70f5e1e643b28559229a3dea425c5a90d6120fe2ce868490771a3c3488a88905306640b547ff82ae006a3fdc4cd1df91fe6074844c8c33162c2ed86188fef173404747f5804e005c09147f39f460ada3f6c15708fa1d363a6931e81a305cc06847e59fbe12523ebcdb70fad1f76711879d0cb60dcc22984cb0942145c0ba881c8f9b1b347f881668f27196c4c647678baa2a8a3aec55b02a64c023adc4650c611d6636b8217056621823abc52f0aae2164432474b82164f0239fc3250f9d12de33184830cfe48bc25b47378cd219c459247358b9e1c0a398c11f024200aa004c0f1001110be333842e884b15c4212472d89821fb2394c19f1fb11c96334869880870edc02143eb87d64e7a390c5d526a11c760dd93208e37030c90840d183120342215c42b109d10d607984348e3301fc8784715839e4c62389c6971e811c2e33d8f408e13018496a44098cb61022323c65b0c8d1c1616c927c8e07195c84b461f8d1a187a375c58b13ad1b9e028900884bf06c41a5400ba0ce424c005825e853310cc14c46dd8c963e0a06cc0d9145e0ef41da83af1981036606c86dd07920f0466446dd9e9a0f3c65e40d981b23d3a31dc6490ca20272158c2b1042913ae2928573098613aa30cc6570ebe46443d5863b11491386288901f09c1185e330924e8adb48ac7bf451f8d7e07420d3c52504ce15c488b81a6859b160c2b642818b1e19c41ce852503f615aa047c28115d2023c36e8ae485034174140851f15ce0b34565808f15ca1ecc30b8ab10cb616d63d284590e51147e04782cd1596131c331905d050247248c842818c32023e28f8ad5011e2b9c2cc870315d2) (ReplayFast.packedGroup 6 0x19dc441856f05f63e4c3fc85550616082c028867702c20bcc46847279c9219ec26d8eff0a621c9c18580511c92220c2b7855d25664b3c024814f1a8e096a393ce4900a23bfc39382f782563e7a004c677110615bc2568cdf03d60bdc386812b16824ab47308f710c6200240a642f799be07ac25685fb0ade462c33b88830aaa3db417d8f0f1a9a0bdc2838ea085f70b6417d4f6d99be07ac25685fb0ade462c33b888315aa0b6478782f709fe3a862fd88830ade1be46aa91e485ef39847b882f70c6241f40a64cdf895a17ec19e8677110615bc2ab8c530ca20324635c33f18d52f3643087db0bfe0fd2367c56f0a1e19dc7ea88d105663db2185c30b13bd12b6441856f0c56337c316430b80a22f34724833d0cee15bc19b830b1d42409c367430b910615bc185805506fe33f4256430b8ade0c2c0ce8f9c9e07165c92f4bcd9c9201442b785570a66194433b83371e05296e52d8bcc9f4b19441dd4f9f866e4ab27cec8830ade39c431886d3a166108219ec33d0bfa1b4a028c0511f2b16447ca428b851605127cdd0810e493e562bf8ade94b717342ec8a5a97b31a2c3468bd891473e4c451835b11d53e4e0f581e900553e1e67785f69f07053c81285209eff0ccc1804f6f8ade15727afc0c301660b424f2c9830ba627925e6cbcd0ba629724efc5970b2215fc4ef491385ee052a2fbc7312595014602889131c6a17da489ce4900a23d7c02884651c92111c2b785f725461a2c489836b0aba105c6fcc56f256a220c2aa864f0c9237e22fbce4900a23d7c2fb4f6d803215527afce7f1c960ad419a8e069eab06cc0a245f79c9215bc2fb8f551ebd244e32b85970afe25fc4898853136d3d7e72480510bee220c2b786cf0ca219242998ef91da63d7c318862d08d60b7c1814f5f9c9217dc2b786cf0a663be41a18018904711ac231836e8bef3924028856f22b21d6c73388c505521ac42fb83ef0e0e3ec47af83e110453d7e096850a9047208c1804f558052005c0f692b29e8b0c0479fce6524c61712256c4ad1e053ce62fb89029d4314cc10880189be70cd49294d4f910615bc769812b0e1912b65a9830285f704ac1838f71020a052a028ce4900a212b42b782cb1cfe30543189269087241f40768de724da0964297850f10ca353c17982fb1c26240a367c5550d9e155a384c4a30ca912b62568df31c92014475087091e43321c28044ad9c9201446f98ea102561c2479384ad0aa204b425281311e7112b62b792b511061554327853309591c26095856f17c23cfc81383e1039a1c2436785548e13220c2b786490a661c247904f3f8aba155c95992a90fca194432480491e433c0c0a781b7068e49a2750c56f1da615542ab80551d420c041a283431c7218c2769c6511da537ce2b78e4900a219ec26d8f21025604b409c8f271be6128c2a88f398e1e220c2b7834b059e49946784df38cf615bc72484db1e4204d46f94f27910615bc2ae855707121c32790cf21039a06443248555094e01547508301068a0d0c0a290250c613c862ae85570946194432483ba9e1f220c2b78e429e070c0c77cc21124c60b1c3164ea196a607b2185c55d0aaa194432485331d420c2a769c6490321390e015870d0ff30dfc2aa4727910615bc201c55d06fe1c9a0bfc1cd0aad014633d8e491d22136c028856f0596390c73f405191063924028837f070e33f420188830ade155c393864f0c9205fa201c0510ade100c8128fb10c61100e33d8e4900a20e1c441837f1d22136c1f087f9069a15bc0f68b5319fa053c769864b0806104423084f122553b4e1a283028ff3052c3fc814883230c1c1828b53250d014633d8e491d22136c441856f0aba1554328864900a247bc3868b410256082c7b8814d060a052c84f81911d9339c421040519c9215bc2aa86490ca2193c44180510e1a05fe09583ba80a3392433d8e9109b615bc2ae804700a21554299888302fe053c0968ea100320ccc1a38ea59ce218c2750d2631cc218b2748c8830ade39ee95a838316ce155473cc5330e6139c62348461019139ae6aa846b0c61399e8ac8465226a2312731c4bd08f242b272ecd55019211a4318430988f648cc6a98d5f022a04941844e519c2e2282703c2cb110615bc3188c0f0872381a725c2cb1e0135ae5d78d6b170539262c5857f15a5186e348861a9c8f0d8c1a54e439c8618c419992e9110615bc21c80c904fe03b417c82589c870b2c974856f0696390c9bc82b3052d390e441856f0c6234641a54e41887a38b271fc131060138f6014826e83b307642e34e39829205340228fa688df11bc83e80f3069538d626a87769c6705141ae84ae9c5f33cc3184e2d89124da270eccf30c59385e05992169c27122432a4e11a5c220025bec4c716f933de67b862a9c1f0e1425584a906fa1cc21c2c48b19de1cc41c284b09c1b14240cc84f09c0f11ac06442ab88320aac20e4e01a2de023a2b4c5690eb537fe0d9814c9bfb4d542554df98dce12ba30ac4890c2937de0cf80c89be311147ea4deb86660b0c7804de785920d2a5a0c2d9257918568c3906a8c23195c30a86110f49186e3468b408c23186c30891b09bc30cd40644ddd99fa1952175c3250f9e055c175439788fa0e5a6edc3f30b8537661928f8b0f9d229624481bb09aa229429084f111c20fbc8974dd789921c0a3ebc1570fad))) (q (ReplayFast.packedGroup 6 0x3a121e9c833044e28321e6cc89043a32621d9c3b31d4d0f2621b8470878f031c05b82d081f703ec820439f9f76279a16fc6310c5a11a423082b505be0e7c06443c387920f0c1e983c7079a3302480d285189e344448040d19e5e395c78a8f4b1b8203446b84cb3996632d41d983c51e7932ce79b8cb307723cca662cbed0c5d0f3e45f88330766348c00083cf02e2361262bc3a302b21d4a628c9030845274e1e283b91e3526ce6288c56879f36641d98d9a87930f0c1e783c9078233621e7ccc5079e3d6a1e8c3d108a611644dc43d193a611544d943cb86ee48221e1c3d107960f0c1e28cda8797335c1e58f7299730f6c42d4cb5996a0eb465c4c9f993e1b8274bc3a31c761d4a6d8d30f260e2182630c2e718bf317c7e08db118c13a1e25488b719dd37ee05780bb05a1329e60b8221188a32a465683ad194d2bde0a98d130fb5000e00185c495e72bcc57b4cc3855e09ba645c5c50b8e021406943d19eba3d641e88cc2845f08bc6fd8c8b04463a5a117cec1045e3a1a148c0530721035e14880d6877b0ef464c83b519290ef61de83cf1db10b0664d8edb07723ba206bc0d704460b0486b806a98933aec1d98ebc86d338ec1b44c17982e312276ecedd19393b0e7ae8cdb250a0f147618f729dbb08ec1138edd07723baa768c2271de1324e11a8231044e39f2641cc8519120eb46414c499932324c1d68c94988b089c60bcc17078a0ee47684c17982e3b62621cc4318920eb462248a3994e0eb465440439146010a7e0c3c50766382a480cc4f120103fe07980fe9f7f11b406c4fbb93760f744e64faf8f321de2304c609088a14227d5c45316ed3e7e22c920f0c410c6632c83189f3b0aa43034f958ee211541b98d869eaf0ddc7ab90ae8c87196c3ba87ad06ee150c3218e749f07115463c4e8f8af611541b9887898f30dcc1ce887881cf31e41c18e8f2242013404a80b701ce0ff47f548ab88ca4d3c55890708deb1ea43de86f511553dbe2448e4106b213c27b6c3eb19f9062e0c591909e53198c26391909e4f0acc3544f0f916e31e4486811f02421c32781c32521410a363f087e30f520a321cbc77b072d127e3d4877b0a86190c24f4eff8a5617bc9114ee78ba617344fe4ee1873a2aba750c4c3098e2aaa748d1fb144d3a366aa862e9cd722dc1c2c38326c647ac1c24e5d89aa12c472e8b5f1f05397626a84ab029e052c24681b3025d15a62b48cf09c8f0c948544e4189124a0a70dc5a90ab937e62298aa2881f022c22a840e9bd711645e74d7d8ba617445014d7b8d1a174c3d24d4f873a12da4edc6eb13b51cde3318736896f131c25b45898cce1622176c02105d90e4e0e483929a9b131c9ac4a9188ca10821adc35b15211fe629887f88e970bd43a54d47891648d2356c6910d591b5634686d4851b196414641778d2205da196c68f065934862cd8f288e0f1a2c746415d85b205720f3c5dd03cd062e319818a88130dcc20446db8cae46aa2c4c5890db50a961528706838b1a340e242ed802a0bb21c9c0150725001e14e80069a33091c7704a31946249c266fc5cf227d14a69cc8d2084c319b4130436d86da14a42a14a31899e13445184bf59c5a39041fb44a58caa42dc25292ce95e70ddc5794b2b86ee0dd459349418d221a343678bf51282022c5954cc9861a29fa65ec323239530fe24186ac83373d840cd814c96fb06dc0a24b4b8376053a5a3c14f0202053258ac6650cc22c4a506cd7d269a30fc70d49ad85aa3b9a4d1c6910d1a26b2429c853061a2652429c00910a6268a505c4c316f9277e8b48aae92370b2c12d825925761812429c0090b0229ea33ed0250ab917de2fb8a0b0b9e28322fbc5d30bba2c52179d2151a3101460288f031f2a15fc49882f30afe2a7c2c58ad32562220c2b7918b19de4ad42fb857f13f2023c346858b15a6195c564845326c2214c055836b03ba3dba179c57f0b163a4456940518cfa15fc2c582f31e06195c2b78ad3011e3e544fc8aaf20ba2a3c2e982cb1cfe1d6c2f08a9f06e60142179c57f1e06002432b856f14f6023c7ca89f912622abc82e8a8f1592174c42882d50fba303c57182e9153e0b2c2fd81bf0646097c17948d9837e085a224c4491695228e6bd88d9197a0f0c664472787ba12b6131808b1a890efe5f6834a86170b2c3189269242a39fc21c80b5068211ba17bc4d50a090736348868d168d06467638ac08227190424c40b193e627b4175891a80a3098c73a86430da9002672480b100120144441856f03224ad40f581e919de19dc7c98cfd02250646724800900a215bc2ab82f71e4d044e398812b0caa0c140898551067e31b40b540b193be220c028800903220cf427d84d50161064672480510cee002418584170ade07341df84ad0bf60642384c5510e11064633b8191025a140a1dfce130aa237e2185c0091c9215bc7b783891a9e155a004c0510cee3924441856f0616002429786b10a1e462c39382d90caa04341df47278a5e228a367c6910d1a287217dce470c610bce441856f1cb900260288009066e014418582f30cee37ac46842f389f6220c2b7833d09f239ac06440098616014433b8e490cf6220c2b784db00121c9c0f582f316821c347c987f9066e37cc367867702c237c40ae850285e7392418581eb00a2220c17982f70e190bce1858e4903d6014433d84db0012) (q (ReplayFast.packedGroup 6 0x288a490c6170d62054c244892107e230ac43086d718ea287c66c8be31d8d31d61a48c7504a604f42554c2b92420fc4244852f185624fe0d8893e9d8f00949404c758692050c1294c2b943e2f8c0a29281021631d25f1c4a71e2a053250fc25100e2369249fc1b7214d185e30b8c4c91e72f8c61283b91855185e0a98f270dae1aec58c90d90c2d1d8e348893e8c2f3c9c12e866306d64cc43a985e111e61d8c331867f23221f8450f87470f1e185c763815715811d8e479867f0fc21f9c3c787632322287c30b895d21ae114c4a450d982a60e04793852f273217fc19c8343068a094c44485210946410c99945ff9e4e4cc43a985ff21b20d2c16484fb19f543660da81bd214d435e7bd8962a1ab176430e4efd9fbe47d477e838c9243122429784ff124213c43668e12836706cc868c1b90359182e4c585df12dd063e0a7814b031e04ba21cc3ef10ae108c30584391141044e08987a4989b054c29791f51fbe2cb43008c4d04de2bda490c6a10ea5185e2ec85d70c2e373c4904ec7863e0b5453f4b29a3ea030251bc11924e60d72512c09924da33aa2e8d191165228dc7638a250ba2290a865c499146d430e3118fa10ea542ee2678ec692eb176c2ee8974963315bc3588050850f08b41434885a53a22124f1c9dd061a2c624dec9e3138a13ac4de4ec192fa177c4da4b2d90c21d4c13780c71205287e5968a150bae287a115c22b1d811c263848c6ca16f0dcc7fb46b98cc61ae2858c7c92419236e467924711b542a60ea870d0176084255fcabf04e90cfe33b80c3067e2342853d399212d427e2d3862c9ab702cc8e04821845e34c4410897512ee14b46ad4ca9923226ec045898484371bdc64a821b1951427649191fb124110ae26d85a91e5d00361a9800d0855425e30085ff0191425616a937694730c345024a2394462d5c2ef8a38944717642eb8a22965b177c2ec8b2c89cb055c27250938cde07ec2bb92e51f792bee18f848704ba0f6c3ed4a0f941e177c57d509188f6120c4a6508f8572058a840c1e11b81315679489ce875714941d54bf386f62fca58ec6710cda2c72073cc5501cd26e684089830bbe26e2845d03921b2053a4bcc0c304dd25ce4bc8dcf12e542161f7886496bb03140b34b29946e177c2e98ec716b929062b7850f00a128b65948a2d0bae29a230bc6931482291430b8a24a10317642eb89749fa71c6c39c4cad8b0e190a526ca4d1fa5274e22c832c914732b44e988a2a0f3340c20e5077a0ee173c84550738b9a178c36a4e8d8bea39a47388e8c98d719dc63548db91b6233c031506d9d26156a835c3870ab541a68ff9368a0c70f3c4b0505b873a2e4282acd9b018e3142829c2090416366a66cc6d719b1414622c8455128941262e485c30c021ce2793cbcd06b21f6a6c8c575176d348e6918d9100010e9610b83a51e4d3f2e6708cbf1f9619243604257a2962b7484d80990136095c05a8015042d2d26348868d1691411e7cc81f70d512afe1378f170186031c3008abe989b005c00a86010bfe09bc1fa85c89653177c2ec8b7691e71a3c34888f3189a2ca2822d3310b853a4e85b8e92a0871a8497f85c2a07b00441015035812a03947a85033a09e40c63859190a03f06b42e2501d82720c0280bc37306ee251a804c23f048618b27a7c9071e9d080e01183912585034e06982030055376e645808301a6376c0155007856a0ab42e24ffd8cba464261ccdc318713fce2918ed49fe311142114fdd888e3fa252ec5d50bba29727ecca270f492d0e2ee8a0e9437286c2ea85dd143d286e50d85d916853f4e5d885d914953f2e2fa88450c564a7401482929f8b19ac32c8fda9f83177c8c84f8d91c24daa7a8d26d13f53d3e5b785df14b12eb6345868f175931ce32c93809873034c70948ef98e623bc1e28c3883b714bc0ed8af69b670e8c6d985c29e97031c10b4f47888a142a5e4cbc914d2175452b4d9987463664585c02916153cde26b92c49d4f3ec47534a4d8bba17545264f33a4de3d8278dc6390de1107e210841f1e8e03b46a84f15833a304272dc12f028937466e882e71cb53aee07a80c899b34a741294b95842e0952519ca3321d22e525cbcee52141125e3ba84a11cea1eb424b4b938a6a080e1018cd88c1702d405b860a961714d46894ae981b2093c1d74a3397362e4c5cb43b58d1642521d8c891099e0eda1d7c3b1231e0ebc7ad83b51ea10f06345868f16150ec61d88ae8876f28cc2ed85dd14450ec61d88f59076e3d3a1d7c3c1075e3d92630cc61182d2db6320875e96a33aec5b68b88946728cc2ef8b509dfb0fcc565939c9dab172466185c296db0dcc1bb8b6c9d770dd41bb8b589d4f093c742c07124d1395e34591829c7f14946e04c7f98fe06b46454e0591c238b26e0c659226136667e181590746031c0ec4d13a4ee170a060cd1324ee030259cc0271b312cde347869116712cd63478691166923ce3478691166d233e46788db097e23ca6dacd1104b1366e13780029b330fcc9ce4d858cd23f6a688c24d048638fc1a54cd987da172266bcb871dfa2e8a52ac45719a528ae3488b44944f28ac2ec85d70baa289a515ca2b14aa177c5b54a2b8bb617745154cb5800641325e4c5d90bba2f2264ccdb30f8932266da8ed51c0a3e346604b4f86ea0ddc5a74c4f8aa6169a221c3c708850f361e68231044e) (ReplayFast.packedGroup 6 0x20cc8df8a0c83b7155c152801880af015c17f81db07763f542ff82a9269214cc31285568d77156c2ae930d003117fe19b8fd505524d24165862524c600642ab45d1a61613c21e8c30105ae08420aec52108c63bf202bc05705fe076c97483d10ba20cdc33b8fd51be22344780834b05663ee400c830324ba156c46e815c8ba30f4417f8a29163240ca215d30b1a4d0f460ed83bb066e350c78080210bfe1aea1ddc2ff1632195c827870b0cfe1f845b487a4845f142495284450c5d058626a8e3526d643aa02bc16105fe076c58c80570bfe28a481983371faa37c435a8131852e094a02bc67b02c2136c58c805708da16a42158eaf1ee608b41e840578cf6076c17f92a904ea058426d8b190d761c2c512867f1a621f843bd878f213a1744698855b0c9e194432483bb069a1d744b9805718020d1411781331a55015e324864f0ca20eec095834b003204dc098805721511aee974833d066e37c46a182110a06497496045d185fe19ec0ed92a904ea058426d88151a621b3c9748fdf02ce0dac58c870b0cfe1f843bd85d123c211e486591908bff166c298cc5324d10c1e769855682db409451b416183b60bfc0b0855d163205b42cd86bb03b605b40b0855d05fe156c32886490a62193c9809069069a0c1c12485fe82db076c0b0855b0ca2192432783bb0256212c0b0855b0c92193c0ed8651077605b417f92930aba19ec2d4853304ea14c458c81bb25d23c0498d83a706660cdc5128f5111e6207c09a882091e701cc09d801110461dda40fc057005635d438183cf103d212e0b081db05fe156c32886490c9e4c0430bc34d0775058658c81db05fe058430b86bba3aa28a478083372061185e0b082ff14522c6427a90328bff06ec1b7c253263605120b0c1db02c20cdc78041618fca0bfc0ed8c151ea20d741b78fdf03760d2c0a2833305ea0bf474981610a9a0044411863086df30541ae87e503b606ec1a5814506660bd417e8161002213cc1b742ff89920bfa14bc29706950bfe30b81db05fe054c1c09399071233f42ff8b1910961aec4798289167640c2479c3370cee3f545e683051ab606744d8484b8bfe076c358867b0b520a6c280861783b61ac49cc81530a5e17fc17f8389070233f430b86bb1c2619dc24488f3048e37cc42548f38cee414c974884ba3c20d340b38301004a0ccc4254617a732076c29786b10cf616a430b83430c4a170c68c83f10602067467946178a5e1ac433d815305fe0e049cc81db071233f42d492f91c2619dc2ff92e90a110bfe2ff867b23ba054c30b852f23ea1aec9cc88f305fe4a7c164842d0a5e4a7c6cd48f38d76054c8fa852f189a415217fc1531fbe47d417f804915ee330c6ed42ff8cf6185c2ff81db02a614bc35d84db0fca36cc236836b27322c6412988f30416053c0a58913036e0bfc21686550e1611e433f87e10ef612645119190980b1c3c0a64b298de64972425cad50cee366a106c20d0005185e0a987e50bfe3f7c8fa852f27321ac40ed867b0b523cfc594888500924be46f9861709b6053a30bd07d036e30122ffc52f02a64e640ed861707020e2467e884b0d7617fc2448e130cee414c63a8fd10d7614bc0ed815307124e641c08cfd1c2619dc829848904a644041a583331b3600949ce83f100e203222ffc6bb02a614bc62883370bfd314662884d5086e1dda7e8d29f059213cc6acc4f70191212e30b81530d62076c33d85a90a5e4e647e890c32522212c312904490974be442581b51ab13f467e886250c52170c27b843d1a2d3f4697c884b036a14740de8c05835a18ba425d10106960ccc064846b1c69185e29781532732076c42586bb0c2d212e0ed867b1096331c297815327321ac49548fdf1a26221459490c100923c0419983451e2e0cd44308fd10191185e30b91f520a6301482a4a0f93ea2b440508a8a9407280c5074af18d1e1a4457850f78e3609ca6bec2d5063d06460c88ab2851335f44fe85df15450a1e1438288999333244cc50f58d6219ec2d44a038bb2175c50150f385462a1a878c4f51075434e8698990a1cf17d443049a98d2226a20edc4c903b5182e3488f2883b7076c305896f061a27aa305c1db1632182c873830d21d329bc348916b2321439e4c3866523221a444c4460b8c16177c86fc30d14e1437632b90db85462a1286cc4d113e935f62eb85d913dd26966be89a4a1af06ec79944b181d60d7403984d50961434627d8d6e896304842584efd8696067c2854ec78c5e148455890d09ca738d4991843708e203b40dd84d51ec133668e99190972b111c3bb4b5596aa10320edc1db0b36305416581bf23162e52615c4d11571076e26481db163228a45ecc66316cb41748c8495997b228a48c8440f8ef61dbc32b87a50e06190424c8a3d12b2103c5ad4a1f88aa2d92490c6cd23c1076e0ed86bb02a614bc9cc892123ea1d6450f8c059b363bf4161804904a5287e0a9892123ea076c35d852f20a9248633d81db0cf21aec0a9852f1242122447583f1143e31d45f18861180a3eb41a54be39ca64cb494e834a943f40643ac4921870214bc628844525fe1d4a30bc4f51899076e26481530c2e24848fa8fdf03b621846ed804919b1076e35d867b02a6185c49091f50eb213d423684db1fbe198c2978db306d62c64300867f0fc21dec16d826f03b6012447991911162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e0ae806700ae058c12b8fd50bc235440f384d113de3f542f081c50536147c92341c5811e41740e291910cc24d820f3c9ef270e0a344c88ac913ea2a6c49687a70cc2149404587992046079a12bc16302ba015c6a888690992095a1bdc66306f50ab606182ad203d0dee3818ef723210a369c38d6d159105760338057051a0dec0ae84c91faa178400488170e39292e3488b3c902f0cdc165829b1a860d2c529861b11da068470c415d80ae0a34033815d0eab1344563415d80ae0a3458a815d271a289c40b415d80ae0a34033815d162a1d5440bd1910d222a323aac6570d2619fc64287e08e3b289c5638a9d0a3e1c7230cc56f19c20142146c4c90b160a3212bc5db04ad0a3614686390cc2186454f451f8cae1a4431c8a930a3e19fa38ec65723221bb4298c66115bd13ae3488a8a851b27bc33f87e1051a0dd486e437b86f6015c9c6837b00ce05721bdc06702c60dec02b8f4f00ae2ecc3058b4486f70dec02b816315390dee264806700ae058c381889f0bbe1fa452587a32329058e264858b02c5095e30c83751e35058e3aa8aa71dee18620aec2cb0ade14c2033c0570cf605740b1825700ce0cdc7ea8f0105520b4407980eb1c6a16ac1c58beb0085019e12b81630376015c0338e35086e0dec77e8f5f0a150dee26a8e05102d095e0b1815d00ae095c19b84fb1faa3c046b786250c4e0b3c0108011003e008c039838f196e010a12bc16302ba015c03381bb1c6a13542318e39025a0584470850a80cf0574004805700ce2b6c4fb8a9d155a1a2c32f84c31f81019e0ae8163001227bc2648703133a28045538ab700ce445c91d416382ba002402b8257144e0dec19b84fb09ea3f546f88f01172a178415c82c301921ccc0b1888c86f7015c0ae825706f606ec71a84d5086e11c40a6871d025a3814285437b80ae095c513815d00122cc426486571fae1c0c1bd8aec84af0574004805705964ba4780833704ae13aa5f9c37718a113ae27589f7153a177c59844eb899227bc2754b95837a379a275c70309d52cc65568c4d1539095e71a84d508c63e34285415d84ae057402b938c90d3437c4c5440f86460ae478043c985920b0c6ac425784ae0f240ae8057144e103c66445a389aa349c8128f32881f38d421b84d50376103c27a8f33107603b45988da4881f13540dd867b0b46103c598868b1ded103e331865706960c8c1588fdb046e26721e4c15d00ae095c1e484bd23a6015c5138cc9037619ec2d18657081e2e54598834b10d20ac411b8992972b1a2c34790f115892cc615c8657172a334a434c1bb06960ac441d8237132a26345f9898a881f12f40dd865709ea1ddc22388f10d163f6c65e8cd28793474c664867f0fc2289c32b87a50d222a341bdc7e10baa0a34879837b21b5095e12b815d00ae19ec2d08e3513c60f2212bc257097a057402b867b0b420e2c4f183c917d60eba12bc15d00ae19ec2d08257081e06ec33184f502ba015c51388691052314a434d10523221f843478691166a21a45984c5380ae0e2c6298d5d1cda39140b8893498a70cbc56b4ab186ee490a207ca270e0641d433f87e115da2ac42078c4d06ea2e2a558cb5b10d22dba4f1c0710592096a238c0ed08e1139e16482c3007203220aec15d00ae39220aec15d09ce17ec01c882309f633ca411c1bb0fe31a9c1a544e78fe2057402b867b0b4e208c25e84d509cd208e411862715621114629482383760d2c2908039056a208c71c47f18596057478082b525b9057602b867b02ba1fc401c8dda8fe3057402b867b03761fc426a8e3508c638e401c819d1ae91fc60ae80570fe1139e02b84e70e0613ac4f149bd843a0a0a273c4e712e91fc627384c91379139e1868a7114e62a0c2738a7882bb0b2c0ae83b79f4a0ec61a5851d0c5d0576165805703763c041918ceb13f60edc25e83b11c0605721d8c67b099e0ec43f88ab6876f0b2c7808323211a0edc26a819f0ffa33e46988a00876f015c1db8adb00ae3d3c275caa715c613ac55b43b7913e1f843bd8703076e27bc74885df15391d564f787028017002c3aa4fa593f618bc2318da29e7314948494b3989122ce2743c3831d0d002e177800a98d3122c6344ed38c464bf2184c6690611184633486109d83196481f46bd8cd21af23b2c68f0ec9372e19b9114986f39a46e546b38b0e30da0c3c1870d652a860638aa096bf04f45af429d8cd23792005c29d001527be2ed85dd13dd39e60db834a9c071224165862f0a3238142554d518cf615bc028858d19c3338442285f5058e0b3c3158d5109fe3f2a28fc7e10fce147c86d47678bb61d9a2dbc7bd0b6d376e27c84fb1aeb33cc84f4ce38a56338a424c5e7109132164fb8427153931de2689194980f301c05fc0bf13f128e67de8a3898eb03b493449bd92ea31d44de89dc98eb1c0c4bac9751d81314e318803919e528d69d088e48a971ea463b88cd0a9627040f08a3498a3133c8fe4c4d899e0dcc0894c01886e148257bc5e125e928de32a8e790955288e3988c6c92e714bc2e48f3910c1044e32b81130fc219fc31c91f282271dec08949139c061bda479c69102c51bde57385c284371bdc10d8c84909722c44f84449889248a2410c64f1f49207e51487a4848b09140a6442b88564daa367c381095117fe0da910080af132402b43bb820a151a17fc45d1a1a) (ReplayFast.packedGroup 6 0xb2c3688a3f1b9e2862368c65f0ff61ff230ac5dd0baa14ec50d8dcf14890dc62ee8a51149212dc1ce8a60861f062c29d8615064e0c3c48e4327818637cc19a812d25d21bcc95682cb19690c3e165822e85b3249448f8811101e0c9a0c5c18b0de23a820c5c0090e06062a11fc1b71bcd062e378871d0012062c7ea83371be217847dc8503069637cc0968c6b05720b2c11f828b05b2019c36884950842111c41a879d0f921f84288858511822ed20c5c0091099045e6c18ab71132225c500830f12722a5c08981e303be1cf434883710d5e045c0c5471d801226ac6d58fd5066e37c427f8c47069606dc84b86b50e3a04c2378c4c90de200244e389dd109b2b444268ac493bb3f5419b8df11f72140c1a58df3025a31ac1658209047e1ad414582d900ce048406949c78a7600244d586158cee0cdc6f8861509fe019c62383eb032e04c41048e0e81e703cc064846305a1016e55b899d06ee198c487805a91f30fa40ec4327913e1fa43d187df1f16197c34e8725064e11dc288930911f126ae568860b152d2396331901a915741c4450484d8d1e3ca2411d0e3011d065e1a5813f027203bc0cb83048faf1e048bf471d83ba360a0f9c021002207ca378c0090e05162e06180c50c190df60968f5486d30df478583ed06d115ce7f885c2899b3f2437382db11c90e5e7af834a853f067c803834084af0cec19c8c648163162c264829f0cca095c1cb80b1123a19fc3f087a9106a26ac5b240b1853e199429d80b120ba12d670091908163095c058857300720a7c1868c3719da17d4324883b1b5e170c1f4871b1a3603240c9834b099a0b2c2ee896e81630a7c33280b11dee1f5c8c84397853e0e5c04785cf20ba47421cbc29f0cca12d41cb867f0fd21e8c3f082570cb2247441a86f105460dac4b58a8a872f0a7c38e866504ae33b441d91910cca19642ee867f13e227b44f983970fc112d612b871d09be231414f84f51076199425a47d78bba280238ec0b1152e1a4455b8a010bba190a37ad097271d17de1f7936a853f132414f44cd9ffa30da14fc4cd053e2bc466c44cd899a43a429d85f70baa095c6768a7e8ae711946c984fb09f233cc4118d168a0b1b2c71c44cd81622a0a207c4d51c6a44bc9b540df89aa1482058c0b10ae6037c20787030d16196461584d1125a1f5c54540b1881e15cc2ee80b0881f375c14fc5dd13d5037e264829f0a0a13342b9865f0d2e095c047939b06d6037c2078cc909aa22aa207c505053e023c06f85cf113e1f842b986590dea271a06fce4701bd0a7e282830d113e1f7c7c587e70d7e1f8412b84cd0ae61a2c01c8a0f0cbe196414f891d081e271a282c257099a197c34581bb09aa20344269190899b277428284cd0e3928ae2ee9080899b4e2c26690d28e3b15cc4ee8505113e1f84345871d061a283e8c1896e8e3b1fa43d187e10f1e1dec34591830e39277628282570a764e2c4ee8cc90baa133c863889e93bb06ec33d8465101a12f439acf2b0a3f178437745058a3e3a8412b851f13ba12f4282451f8a3e1cd404746f584ae227c3f0846522ba178437a47bd82ae47c228fc5730f7a19ec28f91dd113d147e3f0877b0d16460c28f47bd8072095c14f89dc896b24748c8429f859611943178ec70bc206cc25e91cd0d35037e44f87e70d7e1f843de85d50cbe35fc2f284b5053e187411680de8b4706ec2d18e348ae715cc4eec91d1bad21362ea8b428ae727742b98659141e0c3485f896f109a023a507c53b0bee375a503c4650e5e1ddc2f084bd1e55277629d85730cb22774503808f1c02197c34b868b0d2a46443a784d1141d281e2b989dd0a7617dc32f868b2322134453b49dd8596095c34b84650e5e3d4445083e7134349e478046f58dea023a2b9c9dd0ae60c3485f896f064a17747e2457384ae277429d867b0ae6434c32f868b13d617740fe89a10f5a1f9c264889e9343095c4d58b03147226824eec2570d2e0b2c4ee8a071456177432f868b0cf619643ba91910f5a26ac8ee4a2b93da43646e94a0784ae1a5c16589dd0cbe1a2c33d865913d617743ba91910f5a26ac58049dd80721cbc27b81b30bf237b24eccd3d0aca358a4e3ce731581147e4f8851f13e5212e4f8837710951d8e3478762923b175448e49ab89120fbc18e939d06d600947f985428ddf4574377491d8bba27f2462c4650bea39bc27d84f91b5e0b1c06448358cb220ec3d2481788ca11461f784508ff7420c23b4799814229da397c46509ee364c6d7862f11420f9c679471d923a28245028a07099a1fec8f8816f0a2515ce1f785a71189147e1bb90ba881f38d42238621081e3ffa143c3231e01095e4f7825714e2199403381dd153e15cc6b687ad0fce449a12bc58b0bb6019c0ee84c91b05079e87d9302838b2d1c7a1416387b609742e4415d8d1628aa033c16300ae05740f3806704ae0a1c5468057153a2b5c51380090d220712143c05703ce058c12b8a9d125e27dc04585df0012195c54686910d2a1cbc1438263011e0a6c146cdd715b5095e0b1805702ba079c03389cf136a0a3451389d908ae095c34889aa84af002432b8ef504ae17847ea89dc851b057402b8163106a079c0338975051a1a2c34789dd1b56271a146c00918a9095e4e7800909a21c0a0f3c15d00ae058c8bc41c580ae19ec32b85ab08da1154669822d1d59)) (q (ReplayFast.packedGroup 6 0x21dc56442098a76016c122900b097a2174236838b04122abc5558a991566116460f85f28413196419782090b6a2d3a122c46d0716136c12249839c221c92492c84d15dd1d463a885428a7f14fc6f5491f8d16179c77a4717a3ba136c5bf8b91073a11647618f690e2e3dca426c4cb0c83199c31e45498d662b2224bc4970c7e190479a85488faf0e746de8f688ea319043eb87ae8e431a2c2f38f9a8a7f1f1c130433f88a6482214bc4cb107909165a891dd11723d62105ce9f1d460ee464142098d222caa0cbc53b06ea267a069c53b048a034a0c4c12d1bfd034e02d819703120b2c9748d4314fa14ec19f80d311d20ccc1058131052e36d2069c2cb25d2350c090811f14fa265c06992f9041214fc038829719f231fa29fc0d30412040c45289d7059609641298d110646247c2ee892714da28845728a46867f14ec16592e90206350c53e885d114a21320c4c1970242016c39081890a7e19dc7ea83371be21ad4181833f1eda140a390c197023e048402d81890a7e2e4c0698cfd124914fe53e87208313065c53e805b04320b74189873b0ea214ec29f8697066e3cec0c449258412372a0c4c46d117209942d08f491caa3fbc0c480071e221bcc775453f94fa016c29f491f84a6247c12c453f8a762f2413289d70a7d065e117819691d339c414d926d0ddd0a6e73880c9218a2282117c2cb1a861bc20cbc05b14fa14ec11790770536065c90082650a0231b41b5881a853708bc14d86771faa0cdc6f886b5060649748158df30d9a13c4281429b80b629f429d89248483059c452422f84820b2c974829b045d090612088e9032f0cdc6f881970a063ee4096828a832f37c419b86771a8e321c27f8c47032d23a653e805b0e41212e1f78e171f662282120ca7d00b6086416e83130e76417c29d846d1172212c7ea83371c7609042d08f651b7e3d243ba88e906ea38547ad812d03ce278c84b484b8a02016c29d885d1095122e2458368924b180c23682650b4210ec7bb88b99efa3eac5dc484d8cb221345d686590fb21e342f988b8923f07742b78732920f215c01d89151c2e06644d848df873a2f5245ccb2f1296373c5b04775873a2dc2399c6590eea1eb46b68ae08a7f206c39986590eea1eb440d853f1ad921364268bb6909719646438c6d097a0dac4eb87ef10361e8c6c88575109514fe29f93451549229624491e0912f2bbc9168ac290bb289c8ad8890909b2ea45b884530659212e8ca8b708e432bbc5758acf15c21164390481b8cb24e04570473386ea2dc202dc05b0022008429d81f51036019c6c987330baa177442e473380b6132429d8011004207d4033903d1b861ccc00492469037206c02d853b002200840fa903d00cd206e792805a902f1ccc26388b911be30fc40d46fb98da0f6c71645cf8cb2359a2c2cc47081f198c37d834a83173f7404741178e062b4202dc0090a76062c08b81ef00ce016c2ee891d05ee103c500854ba1a2350a207c4c9113e1f843bd884a80b7132408b840f0a76062c0f780670b9e06ec004867b05ba1c0c02d8fd5066e37c427d88290bc23c0467988f50572352415485ab01960394075839908422e4c1b5829105da08442a5820f05fe1f242c289168b9f06ec71a84d5086e38e409688f50a15103e264818b0a76045c0f78067038a13d4004870300b5071626a85f7081d045e08b818b102207144f787fb1239071608b818b102214ec1228009038a247450389ee838b17742ea85cf0a76241c5338a6b07d6205a08bc18b038a045c25e823f90221ddc21b823e822f062c4088116906b002478083230ff9204619b8df1101f13ec6238f008ff70b2c232923f1e021c765f6915c838b14ec0c5824503761c7425e877709e613dc6238f010666340c4448067038a2d2a38ec18b09ea045e0048703022d0b661f78fe910be3b5400a9064822f062c29d82450432002416e8116848b06ec71a84d5086e229411f84fb11e908fe0dd8efd0a1637cc0968244831719ec0c5823f05b2177448e860b140228c4004889f0fc21dec2ee884a8c2b05bc7cb460b9b560e5a16cc23f1d420b621cbc3371be23ee42818615072d0b6616c818b001214ec6c193870c1627b216cc18b001214ec6c1938703c2182c4c4423f847e177486c818b047e24742ee80090e3a1854500889f05b21f843c789f31b9e27b230acfd51be218546a185031ab60b5c6558ef91be51c760c5823f123a17742e7853b03de019c004867b091236ac500865f113e1f9c3ef87e91f161e8c38e8e0113ea25ac4fc836b073a0f5a38ec981122a1c942d38199254a453a11fc4c9047d18566f88c6b0a050eae16b86772032372a11fc18b047e0eac0c5823f0a7607bc033800906f63f5419b8df11a860a6c7dc85031ab6189c469812d089603bc71943ab80120dec1b8c3371be20c3e7dc83970a050b4e4c188e512f508fe004837b1b5614ec0c580090cb2360c11f93870b6a18e480d423f959a182c549418b8cf6062c2ee830f14620c3c0c585dd001208fc169861506e10b4e2ee85d50d26002432c8fd5066e37c42f08fb90a060d2c6f98c6b059607e41698a4514ba198c24183aa847f062c29d823f123a1bc616586d1a5d208ba11fcdab1faa0cdc8268601047e10b21b8cbf314790c3e0c585dd21b2062c004830f13ba0dc430ac89f0fc21e3c2ee82d90c2a) (q (ReplayFast.packedGroup 6 0x478423c837f234a164c73a87a5138a28cc5cd90b114790dfe1b5859306fe389452d84990cce1de47c58ffe8b27196c0478aab156614fc557437fa09e39d43348a331dad0d56453900b0b4a15341b5904f0cea12cc25e856f1d260dfc32841d18d6e07441aa84498ca624821aad00b0d6e19d4182830302724c6c135c3c70a11074616b904f114e402c2d286b70cea12cc25e856f0db20d2c15c86bb078e110c1b587191452164c1aa881f0fb21f243c6844903a2334c8bd826b143d1c661bf88d30e320c0a36cc6750966402c16b904f114e169425e856f02722084182855b06fe0dac328ca290b260d5440f87d90f921e3422491df03a328cc5ad81d11701164e32d859286ab1fbc3c088b10cd228cc1da42d7914e169433a84b302a614bc1aa83331b361c1416b91f5087241b21aac8a720161694297867506aa04e440d8f44883f27942ec85cd13010dfe1bf838719f90d56453867506960f1c7d68d19147e49745f1428b8712128c1c08ddc80df402c25e86750cf6016c517815d096607cc037885d1fb21fbc400878106aa1c7c1458115026a1fd46b5873b0646107c83484790db22e2c5198e4c851728bc33d885d00b619d425981f30e3e05743f7878105160c8c6c28b6f23f62e2a145d00b114e0a2c08d43558cea12cc517900b097a016c32888cd06460cd41a1835506de094c08a810320a6107c32791e086ab0ccc80588a70cea092409d86dd25ce4cb4001406f80b628bc33a84b303e6057480584bd114e15bc1aa904d0fde1e0438f873300de045409a81411ad61cec19183350686040c12991e103f211e436c8b8b170a28e45c3473b914e28641a5406f87d60a2c199834300de0dba145c34b0516091c096834d24ba4782399c11b20151c7e33a900b03620d1409c830501de248408d43558cea12cc517900b172619444668333066a0d0c037836f141e046c0818354883f05743ec87ef1f161e046b58cd7214225845a28ba50ffe2e2a037c06f21360e4420f465186920d1409c88e9026107ce32d8aac81a7180c21d8ef11da2088466e8fb101a5065e23288d281a7180c21d8f3080b7065c02d889501a507869b3814e81a707cc328819701a6016c29d899b0b1e24dc27d833709ea07bc4ff8f01152a2b0c0b581e121a2055c2d58e308ca3016c0cb80d3133627fc0f085dd0b1e2bbc34581f30a7619447138ab48d6f3d7c97446518376135471a8e39086e04b40b0850b038a238230bc1ad0c5507ce06981970d6e07ca2c4c8090d3907ce0f9819701a6016c4cd860b13fe2bbc0f0868b13fe1774399423d920e245432886490c2d07ce0cb805b15d614ec5e4819700b627fc069899b057607ca102c85707de193c3248be30b8d07ce32c82dd03e60c44577873b0d16162482b89ff03c20aec32c87a51f9a334c7c8871f078a081411e46b78a76276a0f9cfd50bc22a541518fce832f14ec069819703e64b6405e80bb017202bc0088021114e01cc41386b70422291c3128fd50a11065e96c819694a335dc25c44978cb2125a4a9c5d50e2d243e2ee8f568a83263c0f089f2832f034c29d88a7121e034c2a086750966229c2b7819712a617744fa49539eae2aaa0cbc675032e177450085dd12a60ddc4bfc84d13f1254e2ee84b313e1065e33a84b3114e15bc0cb868b12a5065e8058675096612f4453856f032d254e7ab8ab6832f196490d81971b823f343f785230a4a0dac3ca864312a62ccc5c68dcf05b22dea2a0d00b0a7619d425984bd114e15bc2a0890f8c1616922a0c53b270e243c4ce868b14a217742a0897f109a25da528c6431319243e29d9387121e07844fc87fb13e11c1633a802504221c121e8c67507a20c12524c5a5114d206e16b881a948f291c6498be518f9291e116821d0462323a522d05107991ade45380d30d6d28fe1a185c51a32006251ccb97085d28860ab8ac2832f3f346e08525032d286e48a834d03321b3418248cd914e0d2c466824705ae45da50cc2470601283e00190530e72094a4f7cfd5066e13fc6f390968a0f37c419b8fd51f72141c28149e38d161a4459f49c78e263b5a4d8c0c9035a43040ec499f9be2140a474d2ad20a5141e9e8850688bf02dc1f4845f114123361618343048e00646cd48aba47e22aa40dc13906091fee1bb884c8adb15d418c44518bce0ed2122c6590baa1c82104c3750ada213a069c0d300b6082496c88948413034c05e80af010a01fc01180110a7609148ad8675096611d41c8841b04110916069805b1129034e12292d901a6016c29d881110360b2c78092e90666381c55a88cd08ca1fec22888e8919b14ec5a8885d15c223343d787811fc1206e069824510224b6402d853b1792275c1328ab506ee206a492c8110a151f5e26085f288a32e4c228424580b6034c122915b0596350c55a91dd13ae2b843eb85dd149e0ddc49247d78aea190a2f9c5d51959152622c829c848b016c06982450be6402c25e87d70a922b323ebc877105e2b7a2f9c53b09b647742d08265186a14ec1328bc90c85091629d8245114e402c25e85f31faa1784555856f1566175422c8511240a187238bc6910b6917ce32c8aaf123a2acc3908ab6865f1a2c844424589b647742d0826517322e443eb87168413016c32c853b10ba0914453900b0ade12f41048377065e23343d787ab0f022db424c432f95be) (ReplayFast.packedGroup 6 0x39c8c3812d0206229219ad17d1dca459a096c0b3025a0cd40d8825f1be601cc7198e6103b64cdc98642dd839e018403782dd06232bac10c860a85bb01bc56184c515de24dc447889305ba2a540ab8e0923b2225c150845b089e0ca436f874306211b6629790271e3e06341fa8df3018e02dc270c739203d073e030806f00b6138456c899b15d60bec2cd893713fe2bbc34586d921462ad42df872d154a1fbc0e786dd8ba6023a36cc4c5231627fc95a86db14462a941b585df08a6465460c8d868d6b177c3ee45bf898a177c229832e8b5714bc769405d9f3216fc02e927e89c30184037899b15d6138402d82fb15b1138602d8ad9126e2b0c5778e7f152a17840ab8e0885f7166c19e82cb066e0bea048c47d0d1e1382030c0610b2a02442d589f5057627d42ec84c9022e3f542f088f3151516ae472809085a73c3c02b409180de2b3c04880610b2a0864307806f00b611642d582d30d6a28b48d383ef0b5249d235ac6b508b23f542f091dd241e446235ac05b0b2a11642d582190c1e1ad42ec8a2d234e28ec1f787db15421ce470d836b24111ad685185950d6a11645368a31065d1ad64eb91e685a7018410c839700de018404882d306e317644ff42d3975a1164851859523ce2eb48518a31211102460378091159d034e24482d2812301bc03083710912016c2ca84590b56086430780910cee3f5416985e1011a3c3c8d38b4908da16a436c409180c201bc02d859508b216ac22c85950432183c2d480d3145a11b46178c2d0b2a479c536809114bd034e10c85a907063c3c0698b668b57086430785ab03de447c5e48a5726820aec6058cd286e30184307837081a7143c86480d286e308641b8850085ff00243fe890700760c8c594406180c201bc17f89d512f617640048663099226a48c842ff80c21ad4004860f00de1b743318ac913ea132480a839d0bb21f9c3dc8261011e3a5c8c882ff09b630921b4c52f07063c3c8f581eb19de003c1b4873085ff183c38282ff0012278c385871589924642382c0090cae277438287a50d161a3c5cf47058fc21c2c89346dd8012016c52686630992292c8c846b580c218e60378ace85ff19dc7ea83371be213fc0468c470db610ac35a82fe8a0f0cdc6f8899f0a0e3ee40ce92af22010b4e8c391ac80c31b74268865700c2183c169901b0bb218e42da46dd80c201bc4cd453f8af614fa36dc38323d60fac51146d9985a3bd2030c6d900de23947ea85e108b2473c57089ff0bb2187403087cb0c6618d43db90bc80c33f542f0861d1dea1f445a48b370f4601844f746d988b201bc36c85d913fe27e450084d103911b6636e86db0db22b8a36ed1cf08b22b847f38aee8db3198480d409188b20242328c52f087118ee2ec87028b2714bc42b44498bb239dc90644078912349c6fe838119fa28da1bfc2631e0d0bd631d8dbd0aa9074632d8ab2839f1fe429786b1120e12447c941c98a22355c876418d83923cfa048c57b123d0236244852f1c262ce446e8cfc80df01bc046915b0d8e07ba046c06f201612f4453856f0cea19ec16e84b3012207bc81384170d6e154c1d3818d039e3f5419b8df1072e23d40b38f4306960ae46a48e611f623e7485980cb22ee42144328cfd07b600b40e883d306fe0bd46598c4511de310c4d981851b5a02321bfc94512ba253c622837308aa330217acf9f12aa10244a441d1862626e43a086c900d620cc48b8f9f1221073e03788a7012207bc2a9854f204e402c33a84b3039e40a41998739000609ac8148323204e1adc1a181d106fd09ae023813b1b3d07461d392a5194d073e0c680910d6e09ac1a5418d8122402c33a8139031a3f5419b881b24c60c020c6d00b0122105c0d481390d6e0d1407791e1023502468058675096612f4453856f0cf6016c5178243049a093c0f98df31682059c7a181d1069605143628323066e0ccc17a815d013a063465a80030f4a1f244008091039e2f2c5e08deb178d073e0f9815d0f4a200434e418d839e1c5481b9063031a19a4526885d215637920e8d00b0cea12f402d81a102724b9c18086dd06460cdc199932d02ba32d40e843d183ea4c0c8a043ab914608b411a8c8286ab117410e8a0c85f34a1c17c8015004a20da0e8c7d91f1622d4048418d83e6361456d409197662ec48508bae80df01bc8ad860b0cea01bc363915b2016016c259818d06920d0c16782c707a204b409a834d02761ccc2248303013a084400a809501223b241e78951128e405c19f895a826304c4108418d8da201ba098ccd1031901be805806f1faa0cdc6f8813103a2181c7ce82b305ff40741a541d1914e402c2d283970d6e0cdc7ea867505ba180449f90970a5e0f441a588f5019604d41a6813b01ca0b5c1d58a1b04220bfc0e88949122e257422983cc83a319d419b88a72016169429782d714363f5430083d102760d3416e8135127e0eac10882ff06960ae425e856f03a23e7c52289b885af4974274840683a30cdc7ea860107a20d3433a82dd0756286c10882ff1222251422a83cc826301bc6f883371faa229c28384ff188e0d2c09881b7212e1ad2037d00b114e19d403784b30b4a0b5c0e8832306860d542ad853310424a1c09d8a4706ff1e4c20f8d8513390d5603781d106660b5c191904f114e402c2d286b70cea12cc25e856f06d61534382816706aa)))) (q (q (ReplayFast.packedGroup 6 0xb1c0c481db02fa0f843f287f50ab60e9c9738133026a03620bec0ff00560e5c03680c1047e057c163818903b637cc2c2817c83b70a949868393042105f60dd8beb0eee12f406082c7031202646798cf1087a111427981db02d605f20edc44d02760d746e692e70ab505f6163817d068608ba0bec7530aa605f40ed83d312963114162422f8ea60b1c95486bb04220dac0ed83d312ae25947a0863c83b7261448c89e113ce182c7dd83611419062671a84d50962062407940c18bfe3c0419985be80db057c1cb80ff005606ec2c2823f016602dc167846b1ea227ec1d48f010c6238d466385e1064603d43bb814100da12f40609027082e3dc42a9826b02ce19740ed869f11be22fc4b641db9002200c3bd8787081e076c117883d12ad08be45f8a0d1a46088468f822f075a3452117cd810001076e41e89c2818314bc95491370ab6009c060415f872e03fc015823f08ca04ac84d81db1142057c817843d06fa33ca0edc02b047e0e5c07f812b213606ec40684bd05ee16141678daf1ea248fc78085e1210a0be452389e913c231044e1412b88ca107421e812b02be33cc6f984f7054a234c0e2c625045d057e2ff8f0106660a6a095c2cf02be3d4207fc02b047e0e5c0e28585025628b485186b70376275c2d482fb060e03fc17e83c705a243bc199830103b60d347d8899b07c20f4a17eca2d05f903fe2d48a2d016e0ea417e80ff01d60bfc3f2804285ff0bfc183d14b102a386a17fc0b70752428c0dd89d7145a0bec2d48aeb05fa03ac0a2834d117e416c46f837f0e26114217ed0a313ae3c043ab83230876271c577412b805608fc1cb81c50b0a16a417e840705fe0f84201812b060d101e04a8013009a100a17fc02b072e16140dd823f038a16a417e82f50d6e101c27986510192469c301843b15de0ccc78081db21de33ec20b8fb124ba0bfc0b3939d07a60f6c8c24407837607142d482fd0ff21adc13b838706ba051409584930e1a101c1e3850a880f1c3c78042fda14648fc328806e838b1adc0dd8e3509aa10dc28581c5080e03fc71c82fd1e01182e48c808b137516fe06484631989161696c802a8a3f1cbc279862524f20d2a283c24f0ab51396561893713fe2a9454a808f24f613921bfca5f081e2dc44b28f950efd0bee4b2896912da252c2bd85e702a908fe015823f059617fc1bf82fb1cfe458c231846b035a26821bfc23f22b60dfa17fc96712ca250c17f8926889f426c56e8311a296096a11fc02b072e4b6411f90a31022275c1888a2d15d6113c5ea8b9d16f2237c747444f8e261fbc3c08451081f2e448fd8b7086234b6440883c908762bbc8d390a306210f26408852f08be10e48298df3124908fe0dd84d51c6a0e1411f84f30912101c1e484710c923014780439780564b641bfc05b15b10dc62bd884886231c4c1da42ff873a0dfa16bc68f0dd90aae297815307de4122048c4bf0121078684d82bd03c108f61b88aea845f0b1c68c88f91be633ca0e7ce3710c1073678783830da5045e57685d9140102362f785d3076901be21d91a724021e9403088010e4901865ed8f2305ba2f52015c1cf005601bc2648061159a182c5648663001219fc04687df0f0620f4555408d80b62b1c33180090cfe1f7c3c189f524c22ae411e8a9b0bbe045a037c22f00560184566402b855600ac30580610556073c01582ff001201bc1cb808d1f0a0734794408d8cee0cdc29782d7011a16a44758a1b10b10bfe155802b00c2016c3058ad685570aac01581cf1be20cdc26880090a0e13fc2c242ab80560cdc0e784d10012018415582cb081d0aae02d8ad68483166c8c592b71c8508162978002825b0fbc9ce402b839e0024268870b0cfe1fa4096802b040a090450085df154d09063d1872d18ee2a62102c703135500ae280802b040a073c188812d00121344385867f0fbe3e2c3f086570556413c3d28241011e174c8308724855701bc26d86de84831b74500412d840a0c440e78501091208f402b8417230e04b4120423d891208f4227420580b60c440e7802b09a20024037870b0b4e0bfc26d8c350a0208141c58b4d1eb9081600486d123220d24700823d07de08143258653086a0aaa17fc1cf00121344385867f0fd21e8c3ef8f8b0fc21e3c188805b03de00ac32b806f00ce057417f8489047a38043d242ff85fe144444e84470a3d0c46378802a85ff25845a28dcf174900ae03081cf0056002403785a905fe14042df86b7062116fe2df852f24ea0fbc42c43119cf622941888056805701840e782ff00121344331867f0fd201bc280802b09b618e42df8e970ca2015c2368ae90aa6484a2dfc5bf15d918e65c7872d17a516fe26886630cfe1fa4381872d1c4900ae00486630db6015c0f581e912b214bc2b983f30056414c6cd812b1efd0bfe00484d10cc619fc3f487a30fbe1e0c7c587e70f72016c5e58bbd22ce404c930839d18ee0bc45e1832317462dac0fc801905fd073e0e786388623105c0b342dd8a561b520e7c1cf00de0b74030831085bb0b740e7806f00b62b6457789ff04322b842c18335011e14bc38290a3156a16fc4268aa506d60b62382c4890e090cd633483348e0b2b841ce89ff126e2bbc74b823d154a331c2df808b17d11b7e297823d006a00ec2c983ef09220e1c24a8e65055e422c6f9845b9ce21072227c4891e1e) (q (ReplayFast.packedGroup 6 0x1c921cbc4ed25fd0dfe21b8df686fb2b342b88ac683e719640f9437b97ae24ca160c3bd05810d9e00c803886b31374280432793364d044ff430797da067c235850886070dac01a42ff87b6178417ec753011d0bee26c877685f31764906428d864a09ea051c0e906b9017600c805d016e44e41fa405d814601742a7859b010a409c1fd83f5018e0a2e06284e080bb4a4c0a9823f0146166448180b70b360d744b9852f00ba075c954828b0cf21292145c903018a496425192890295028e042828b2222028c1fd83f5016e031430b40a38516028c3184269845208ec64840a389da2b9c051828b047e18ac46b85552616398417c819d059609a432a830105190be621e808519e50bde14580850c6218ac21f88d70aaa240c162c4f719e50a36018867885170a2c146429b9c6e18b2146c7eb19fe46a2145c52f010a0a2c146811d0a590a36219846e851710cc287890309ee485211fc23f0bea10f4145850f0c5618b448184ff0a510a2e11f90e7051610f471b8e6f0bea0ec4237428b847e14bc2fa827d0b3615bc873843d074602142ad8057120613fc27a8cf306d6070433986770dae19747378447148e27844d3828b073a3dec97888ad09750a2e26289d484fb166c135855b204a0464317426b8dd23ec4317423fa3fe0d641b3855b0aaa166c81391fe845f0064058405d80ba2cb207ec1cb04de38dc07e9218844b131c89242118fb62a8439c415b88f613040ad420d8b2a4d920e7cd8f1f850626732820d1e7d05f66688fc882e73fec27d90968247189c69941179ab64992077c225195d034605a8de280ff0ac49838ffa80b720cc08b83b9117d008e012801303e9006600c817300460044010805b0d8e07b403f8d9300ae225203fc019004602f405c80af0176232c042808100fe0cdc4cf925d09e101fe0b9801900fe1b1c9cc88cf1106225444d8ebf0e0501fe00c80bd0172370c4cf850a80b700640b99399117602f405d80b9010a181c7ea805b25b2058444a8e210cc6220c264867f0fc2428c3d2405b803205cc9cc80bb017a181c7ea8023015e004402d807302f901be3319126804700640378023273201fc05e80bb1faa0cdc725860680ff00640119399031202f405d860d1cfe225471084c911060dea011c06f00320624011801f0022008402d88f711fa07d442a80671b2632dc2d0839d110601fc0418f051ac609f4754406f803205cc9cc81890102220c05e80bb0172021403f801f0022020c0378fd5066e267c3038dc30b360b2c46781230696034409c80ef09e101be9cc88bb110602f405d860d1cfe38840e790a3119e491c03741cf817a4e6405d860d1cfe388445d88831b86225432b8663102e46420c4c019017a02bc042807f0046007c008802100b619d47c48a2f14fa456c47688f7196e0e4447d847508b20e7420d8405118505f605780bd08ea02ec30380b911960044041802102fa365441c8841108620c441585ef08b23c4a0bec2d103da291a0b9c05b10fe00620afc2b510c1057669188bf075a045e0b981171c5104ae22c8dc4822f05cc68a8d8a81e71a2c79491af098e184c7f140c18cee1534145409f8d1e4002036c4d51f0e33bc367402b89aa0e1200cc06d02be006408b809f099205740368057005604ac1f080090e0603047d8837d19e613cc36c8b688183002478080c106464bec4fd409f82ba057c036811700ae00ac00c854b02560f8481383a72296105c0dd8a01156e05f41ed8f1f03120b1c7d88e6106fa059c07982cf0a1a0d0c678855311de305c1e78cb3013e06148da80068313152c7a880c082fb2a9c0988938825738d423580c1058e062208bc02b02be01b400c854b02ba0024232812b0992426c08b8a07106a05f44554117805606ec0af80190a960574095811702ff399c81a8017070e4d3c28f8fc6822f01b40ae802b0032152c0af8ae30256426c17b84c908ca1c2c22f811719e605f6225837c822f06ec2ff8f0111560be48428035148e0dac31e89c48033057435b815f005606ec036867b022e19dc27a8fd5066e23d400c8f00822f01b400484c9022e0a241bd411782be0574036867b0b5205f408b806d02ba0024385867f0fbe3e2c0158835078e3eb40bf8f85039e1ac20bfc5d921da27e20bec06d0e1619ec0ae85a902be00240be8135167646420afc15d005601b40af854b03de019c02d84c908ca002433d873515b5057e02d806d13ee2b5c2ec802b001213240af84f51faa0cdc59a85e1211e3c020afc9f70bb2057a0aec02b02ba05fc165916308d603020bfc02b00da05fc26488110e16002433f87e10512195c3818ef70f4905fe03684c902fd076e223924c82ff00ac0ae83c9102201b438580090cfe1f7c7c5817d234a296c8768f8482fb413c32b870b001217a20aec02b102201b4004805b099205741658f01064603044fd85e10d362b6a0aec05b00da00ac408815d001213240be8a27248d05f6036805b00562b5c02d84c910220024146904d064e176422f8a59188e20d20afc70b0cfe1f840ae91da826b0fbc93a41318bbe47ec1b98b5480db16140158397047e01b433b84fb09ea3f5419b81bb1e0223d46b78019855238d409885a9003205fc18140ff81d60d72077c34501dd01b61cb80ff047e00ac0af806d01820b1c0c481db1be603cc07f802b072e01b4060823f02be) (ReplayFast.packedGroup 6 0xb2c02ec05d0b320a940d6804702fe139202ec301058a01740dd83990c56067428c8e3886030b140238386858b017486883b721a206ec023851f06950a960bf805700ba011c15282c50732162c180862c87e7189c1a543bf808e433a1ccd23f21d633c2162c04704e213e427d90d10c6211ac16242a582fe015c02e81bb008e486415284f909f6434416287f113f50b1637c8da301923f543f942a5808e0a9416283878b163d1a19ec65b0769017605e80b90a164c4c05e80b90a160cf401080af002207b402e433d817a02e48ba850a835b06b405e80b90a16178498941ad8bc206b42cc8683228906b602385e1035a0c0486881c715c10c06163817f00ae3ec40dd82a50c5633d428c926e854b05fc02b8629082e3ec40dd801901be0f8494041ad8bc205fc023862f13f6118c1528057243206b4162c62f08c606ec77e42a5808e06ec2f089fb0c5a16643178463054a2b820d6c4fb035a368c3f9852c854b0d2c68d81c7811e17bc57741ad89f60cf4296417f88ca05fc27d84f91b26345c0dd817f035a18943f841c5a2723f1a0d6c46502fe13d427d8d93008e15a20bfc047037605fc0dd8465008e0e6420e843d09ee364c679862f1ea20efa02ec0470bc21be46c9805715c224144648ce311cd013600c8b248093006458f4047a732011c2328049035a0d24024c049059601242978047009a42cc072855b070e0252026c049008e119429792912732013410a81c5054901360238405273214bc2329291009a03240ce819f09f62a441c1804901fe1294180867907763d52026c2cf0093011c232862f009210741f7852f1cde4be49cc923f0a162fb412f4049808e14bc024890d08ca156c20a85c90c5e330c01291632072151c00c92808093011c3ad84651cde154c7f48a91009a48fc04a40478a5e4e6402e92f9058a0124026804707e6071c28e929109ee3aea28ec1c700ba14bc162804900aa155431188610d8a0d2a0e3c51d038d0fce162804900ba07ac1f946d392ae31e44a541c780ba4e640d6c1b30c5d012602e93990da618bc0d9805d0a5e4be41d482c5038e4b3402b80151e7e2b842ad80490da6086c0278053002e4e6407a81ad05ed1b4e162852f0ab6013c0298049038e017402b8ae1002a4b3479f855700264be41d4862310c206ec10d82f712f2059a17bc69f117d0b1617b805d058a166c03980e91f4e39bc059852f25220d2c368c01906811aee2ef875e87e714bc97c86ba85ef017417b85190c5e146c9cc8cc701ea0efa10dc919073a086a17bc2f700ba4e6428e8ec685ef0b1402e85210c460fcc0cf82f687e70174162859b0a42188c430875308d614bc97c9399047e1b441f984f7019209b4369806d07191b4e29790cd0ab51b4631188610a5e430c285855b01861ce217bc52f25f221844fd8cf8858b1ac4432805d273218c4235852f023a0dfc17b405d8da24e641a1805d087a0b12368c7530a5e18943588e370b911b3e0098027082e44da35dcf1f204e0fd214dc29b10c11ade1c185a6811b199c046469f873a2b82138c1cb04e118f68be8ee5085d185e99f8986840700446e1820284e309c48de907e856b0b2c1a586310c5a0cec15a80ed18c9184e00c8a7688532bfc22b8b228543014423b40dd8cd211ec25f868b0cb622d4031832f0fde0ed47ed818501ba1e2c21482a10dc612e2271c5d90b690c4607083108987006454042d994fe07ec4cc41918f221d2457d40099526002455981fd158211f40c8879109c6055c49a4191899207f431e80090efa06441b58a410fc613244608ade84c71d2430987c083fb27f416c808f1526098c49a82d9011e1a340fe863d00ae07745518657015627f216cc63d03fa015c43283db13fa2a8c0048ab3026224d20fec63d03fa164c297803b055e002455982d90e720dac198cb1918a107f60048ab309862a4c00c8a7f05aa1994028808f03fa2bb444f8703064a1f84198869a83fb023c346805100122acc77381fd09ea2b32298c0191991002649a8617154627f4045806722960a24004869f159a1344229846d17e214c48c840098c2e24d434f8acd1546195c00480b115ae29041b5846d08a627f440a808b16e51a7e31e8617111a015c00c8cc903d207ac03646178c2e18f61178ad68c2f0e0c31e8acd0c2e00d41128ac08c7b0e0c33d888d0c2e143c01585a88c2f18f430b838309aa349a31ec61701ce0e0c26a812118d218e68908095224600ca30bc08f159a13441c18a410cae198c33f87e11af627f2112c663070629046a68225088e0f6c7f546138a562b7a306c62f1ff636bc2308d1a8c1713044174607a04a12ea2dfc3c70b7d17fe014801703e917a629585ef05190ace30282b3201116fe1688d1b249505666c78158851b174c13182d50519161600c8fa28ae3023c5778e5913fd152e7758f770aca3d921cbceed0ac63d9a0d6c199072e06b43a940ef993603bc66d451f888a1a9c93c44ed8a3a4992270ce0d0a0112ee3188fb10aad12c622280c8894b16648a28031093a11148b24451803202c48bc4207840e0e92225c5cd0da910ce260883c801b017c03e800c881f347456544078a5641ca202c3e922261d4a201d26901da246a1fdd0e115ee0ed21e9c6690bca1a621e4c4111f420a6423690fb07164c5c4718cd4878732641e143bd805e00dc62c43b19b92))) (q (ReplayFast.packedGroup 6 0x144a276c39d184105e625f8982811302240d2817889d30c948f444e58a9a0412252c4590391123e2cc84bd091e19a44ca839d09ae1a144c6864921fe3fda247d175133900ae45b802a867f0dcc19f42ad8032495205dc0bb055910362ef840c88c715ec6f5440581e213b21fac59b17bd01be2c8806e87bf22dc73d43d78cc62c721e7c00915d50f360ce928885bf220c46d401f803e0b7a1c7c4c70c210df6327891286631924821429b8d1e30fa134c68b1f3509862ef8d868463136496c85211e663e9c71c8013209506260dd8e351bfa3e9c7994163a30e0e3a08ec2691976089c76640c1923601c415a81b10df102ae14d86b0815302ac00c8a77023a2b2405480c10a5e0df4324864f13221b949c381ef03f6169474440c181822644055c0ab159e058c2ce8ac7023a2b3456480ab159e0e740c487b3084a2b420c4c6b31555058e08e8acd159202ac56780a90d1212f48db8aab0d662b1c287836b105903060548163043209849c381530d6204740558acf10f608c46d88e651e7e062433a900b0fb6406406084e919a108c6054821902c609849c381531b6627d408e8acd05762b241988231073a3af407f8c948663058c10e826082c704745668ac90afa086405481ef204e315c0c6833108863ec40b18385982e154c76e4331815208640f7902718ae27d408e8acd05762b2400c917314ed098608e8acd159215f44fa82bb043202a41988e9904c2169400c8db08663006410c811d08862b34564857d015229dc7d481fb06623a2407f81530b490cc610c811d159202a410785a50ab636cc00c83cd14ee07ec74083b918f909864fa811d159a0aec5648e7d02c707ec309411d81562b3c08e859f02c5047605480ab159e0984297811d0d62143c453860502c63c7c1658bdf04b21044753426195922b1c2ba852513ea17740558acf01520074568868b1b6e37041bb93871e6e2aaa054cac906622b3404789f5151602a43df87b704c10cc64fa808f01562b3c00c8a7702c6167c24e8ad1159217a45454163803229dc0558acf13ea2644564839d1e722b1c2cc936d05ea15120aac66d0b0642f2056c5771f7a35a477f40ab93ea08bc56383cf0cf608bc563801921a602b4564866113ea21ec05581551cfe164c5668ab90bb215e43479191097a0e148ee4155845e2b1c2f085f5127e2b342ec85791516055401a836b0706314455541558d22006453b892d0cae2ae40ab8695272e1d3c15c91cd263d02ae0568ac90cae27d454d85df015617842fa8acd0af22a2c3488154815708bc563805703ba2a6c496865713ea218412e84eb015502b656480ad159a2b442f389f50bb2198432b83b4815b0cc405681630a5e465c1df43cf80a219ec32b892d011e2a2c2e9868d0ebe1a543f1874f079e055c55c801914ee199433f90d3097a4774735842a879f42543094331845e2b1a0b1c9f506622a2a056c9f515a219ec0b1808f00a2174c056838323ba1c0a198c08f0ba62b4434586570d2a1d3c00c8798815b015c0ee8a9b13ea058c04785d306d62b4432f868b0cae24b405680ab0b660ed20b1c36b13ea2b4434586570a5e24b41988a9b00ae07740b1433186d627d4568867b07062aac8ee83cf06624a9c3c087e9202a2b22198c3ef1e3e0cc21e7cacd238e18ea1dfc01921a5058e055816301590a2e2978f1f22720fd406380b705150ede2ec87ee870f0ddc1eb421190b20842183c9d91ae50b168dd8c6c843f3e4c2d4421b8bca0ec2104cbfb15d502e605c899f007105fe486805682db116426281c882d3161c5f3409da2361ef202ed0af222e213a029c5f70a01013e27f86f8809b15d410440498f8e0f7a023c05d09ea0c1c2cd80470b32013c1624047870e0c1c2cc8ae1073a011c1c383070b3201240bf8b790b3627a42b78ae100a62fac5128a6d011634e40fd804c8093011c0bf8387060e15bc2cc8ae100a62fac2cd809d16ea279c5128a65011634e40fd8048813b0c1c1c3859915c219b4295856f0bde159c3dc880522f9014e4b3833512d9013e18383870b322b842cd856f00ba05fc023864b0c9e194c244809d0cda0edc1df855b02da013c1ce896712da2464369821b0bde111c312821f199d013e02e8307070e166457086530376192c04e864f091e12240bf866d077e44dc2ad804f00a605a417b43bf80ba12240bf8107229605fc02e8387060e16642a986530376192c04e848915c20efc0b484bd0a3205744a5839d216e255a1dfc3070aa6194c0dd805d0c96027424483870b322b842b7817f0a4205a422386e9079e1b4a1dbc05d02fe0c1c2cd8489076e4aa400c8212876f0c1c2cd8584860f017427a805d02fe0e6427984f7258206ec1db8d5522c618b4183834a876f06ec00c83b70a3211ac799844d0cf90ede02e84f3077d0e662448be0870f0e1c2cd804700ba06ec27a84f709e61324028801924aa00e43fe8cf323990e1e02383870596303c28f8f00870f011c02e817f00ae0e1c2aa9301082e4c721c3c17f00ae154c1c3804700ba3f7c5f0931d0ba10e1e02e8489070e1354254438782fe015c02e84f309ee154c6e1817f008e10ac28c8e2e86032a1c8fd8a84843f3b7c7b3821f078a3aac2a98f52858b006433c86e485673be445382b2854b00649e041ada532155a02ec05d0b3606b4316916308d60d9c5f68f00835b) (q (ReplayFast.packedGroup 6 0x2a40b481870a4a13140d181fb13d64cfc2ee8dc083472fac692418794f207ec1ce84c517d63b6a0a6c689008216640a58fb720162a0c56d839d1e722802020c04102961a242b78fb72016053454185e7030e29e42ce898721da201435f82f913d5061e0208fb7201605345418245029505a62b781f9260e1b5c2e2863d011d05360a6804102961a242b7816d0152076c19a8187011d0536020814b0d123edc805814d0b3a26740fd81b9073a131429f808f1d2e36c476d414d82963edc02086870c922b6c0a680a9009a14fc553808f087214020a6cfb715b601040a5814d0d6605a2020c041011e3edc576814b0d1215bc19a404182961a1c32e86491f6e402c1778a7f1526068c56b85250cb20b5457683250d161cfc38388010906010456084391545068e0a586891f6e402c2ce8e971b62054c4cc82d90146068c1608443148d0bbe17d832905de2b5c0dcc1b901510bbe05f8fb7201629fc1778aec86531a247db900b14fe2bb449a8a9315ae0bac2a98d2715810bee34386491f6e402c32c8a7f15da24d454982eb0d7a2b0421c876685df2a4c83d8ab28233179c307861d179e17642eb8a15142e194450e40a38232028c1ae8299a05a0d2a13fcf631eea159477441dba016435a0dcc6890b3a068a0ccc4c1228d06261d383a900523d2a0c3c18705f610dc238414d83321a1c32584a90d123edc8058189037638d40a6859d18020f2408c936b1df90696344859f0345061e80581bb1e661a1c32486891f6e10e422f823104a23bf20b7c3f72739052e0c3814b155e05bc0ccc6870c96134c8058f1482df0664569818702962abc0d28995258a2b7c2ea8fb715c61a1c32584a90d121974324856f03761ddc0b7827f18020a64211808e834b1a1c325900b043206220ccc18702962abc343864b20161a242ce8188830f1a247db8ae30152066454f818715a616642368adf098a114c2eb8c29065d061e8058a7b1f6e2b8c0cc8a9f0bb619640c341999f6e2b8c0a58aaf201629ec343864b26c62b4c32c89f90bba061e35e8a8e829702fc7db900b14f62b8c0a580a91aa60c94547414b9f6e2b8c3458689037608c4962859d15be1f5c56940bf8296061c5578fb715c602fc56f868b0d1213040cc859d0be62b4a0ccc14b022a061c55784c1126202fc56f8fb715c6402c0b080a900be2a3a0b0c1bb115e2d2c6d381a4817f052c0c38aaf0d1215bc2cf8599132a2b4c1bb8fe10efe1eb405f414b829604543448161258a1674343864b1f6e05a42698f2082d30e7455b8ab3084a2ab20b0c14b030e26347db81610296061c55b868903322aac0b48599155a0e7479c89f082d305b4559414b829605843448fb7037202a40b4899d03b60a5e23d859915b60a047d7917e83b7052c7db81b9015212fc0958aec82d33edc0b486888373052c7db8689033226740b4d2c50b3a2bb43598ada8297052c0d1814b022a1a2480592c50b3a05a40dd8b4b115e369c84d84c11a5505a649a892f06ee05a20d1c1bb046106660dd82190461052e0d180a9097e11ec0b08687022a19743248689201606642f085ef011e052c9ab84b906460c943c3879f0a2606840a4814f0696369c1288fa915262624495852d213607bc1aa414b824a05240a581a11abe0bbc6bc82491cca17120ccc1990e49068e23d81150bce02a425f90ed03331ec440381250f4636240a441878d0e192c85641618d0e045432584ab201604540cc81a314fe29cc0c381611b4e402c53d868902da1acc26080a914f206ec5a5859d034b40e469541a38d0e045432e86892016167c2cc8a7b130e29e41ce839514e611ec260837709320e1c3bf41999f6e402c5414187a01624a20b0c115201629cc53d8149115e068405484bf0a261e7c3c38296824338d48758161225e10aa06fc1b908ce037a073cc6901ce0e0c0908d270c7105be0ed877681e71be406486a9054e18ba04ec09d0442089c62e409d98b608d46ef40978d220eda044c22f15c1017e345809d00be1314376405f813a0ffc2eb8457012e17b42f5850d0cd203cc30786970a0211cc26e8089034a068c02f80590a1230740cc819d064a300c0c38bf880bf10f42208c27184201f402f8353193d022634b850d0a02137404e83ff0c1e11cc31b85d708ae025c2f685eb0cd203cc28a8c090f3a1e7c3cd92570dfa1dbc3c38f8b087a110429c8fff0e7e309c610832900be0d4c1f187690ed6419c3708089098a3ed425c40978c1e19a434b850d0e4a0ed440387a30a2a11cc70b8c31088a14240cc8c0302de05c45fb809717dd03ce30786970b5a17941da84730c1230c204ec33d02da03cc570809d076219a428e86590baa0ed435e85e514fa2c6a28ecbbb08b2131410d433d82da220404e83b10cd214745c1833d1775147630786690d2e19642ea83b50d7a0374519409d8ad215140b683b10a3a200439f85790afa2e845c18459098a02722bec8810cb2175414d80dd16f515e62bc86590baa0a6c53e8b088af329f4589451d82da0ec4345878f0a3a373c5d045458a8a183c34b850d109515a60b680f315c10cf62e685e506790ec62a28549064a006422c816d098a086c1d885110bc21e743c78dcf1612164c58d4549898a15221c7c4c5065d03ce345838f01e5151622c816d098a0a74192801915f114b62cc80aa8a3b196487244f38c2a) (ReplayFast.packedGroup 6 0x10dc2d840078296169c023801900720a6426d86490542016c34b834b1f5232ac31481cd19d609f45f588290552154c20b88ef182e32cc3e18185000e002c62f42a982fe156c48c84a705ed0a861678e7885331aa422286230c4a097c1a581b701e5052e00c849d1ff60a6431285fd00720d2c0db814a8533488402d8873061d08067af825e82b3175c22b8a550572332c1a541118b02214a02dc05b04020d9c0db81b102b22fac088415982863edc14c85a90b4e192437c827c8223016c0d88367036e08040ac84f500320a842d485a5008219cc7fd807f214e12f408884010552291c2a98ca6855326643c989a3083e16d405442a180b606c41b381b70402056427a80190df23fec35484db0b4e192c32484fd055233cc2ad862f24ca10449b4929709e1080600c803902b2016c24e81b709ea136c15491dd17d60a8432484fd04010aa600c844d082e0f840c742a18aae276c22883271d5d080624e805b036e056427a84db0d52013c87c83c306ba0eba0acc05b09ea00643d98dc316be06dc10082a10d52100402784fd260e43e40ac8cb101a60f0c02181390b720aa41ef82d3117232a434f8d6085431a843d98beb0c92016c10081b1036e2d7c6e184f509fa032470e90f906920a82154c01913b611440f7837b041e269a150c0190542276c228832703de323475683b91d510a860d685571f46433415b4201836206dc2448dc309ea0a6410085a90df20d2431792650d6e4d8c09f84ae85331aa402785a8834729e4539860b14f5016e02d84f500320a6415481a3093a0a82154c0191ff60a8626d8f3283470a6400c80390696016c27a82a91e3a10d465586251c7602cc0728f61020e136c34081a3028a369c09784f1004a004c0858ad50b7a4d220d1c0191e7630441f087f503461254272829083470064630842103461d7430b41078032193c2489289028a041c2a384950537068c630861685330d2c02d84f501d60a6426d83e509390a661a580eb00e601140098019029213fc097405b803212241a5805b095203fc799405b89ea13f46e184ff19e6110c15080b50b7e192494f805b028203fc636405b8f6616a45f5848900320a640218e331d9e369c278805b058a0a6a150c7b309fa370c27f8cf309ea110c00c821501924d7c072829918da05146de8da7025e016c20b85a9041e242a14dc451126d0a6624484a726d20e8c2d48042838b13d432784910912151c26d83cd029103f607e81b7077e11445e281a98342049c7dc84450ea6132415040fd877e11445e28215069600e46ad82d101fa02ac31584c900a2111c7f240fd9ab6114437c85f50c4e06742648051038a268c1bd91911142269203ec5db053501ee04b87730e4501e605d837e80ef2a9449b808b13fd01d60478aa5126e2b0c54a872713fd00c6197829900ea06a444581eb00f200c403e807700f6166c1fa80fd20ca352c6a28fa1148106a6018807500f219ec16983cf10ea0c1c438918d0f2211f4267880a80eb0a64018832903520064058887d05b207ac0f4803100ea441426784d110e201b405442d980622c64169867f099e21c20d4c0310cca0b6203cc031003206a433d865700f201ec1e7886310ce1a4416a88470bb217c20d4c019006201f403b807b01620a6416583331152166c1fa8e7f231606a46618d4b1e1a104c1884333853200c405883290cca21f402381a90152134433f429980620b641868824835339fc1fa80310b36014458c8a410a5e4c146d98ee311020a641f781a8865f006401880b110f90ca63f0801906510c1e03c807d060d0ca63a3807900f6218c6be8866864313d421c430790e2121c43a42fb9f02120c336839d098a4682177c4bf22a100c601888930263136402040318062224c43a804109ae04c43c8878710e210cc440413180fa3e02018c1311126219c01880a91132017c409403185de00c448488bd05f6006445942fb80f201ec16a832506421d3c2c441a9910201dc03d830705f634d469c8db90abe34fa018c1a900610c1e440829900ee01ec6a58db9060d0bee03b85610ac635942e088c6853301f403b912d1a7506a617d80410b3e1a044408d9903520fbc14c83190c46394218ccdaf10ae0254327801302590a6603e807700f6351420e86f30c460d8469d41a983de01e403b801905320c64379832909120e2c0d48d0f1a1226f468341a98922193c21884ef0352170c312834a86534ccc16380d121310c660f7807900fa01dc03d8d0b1a8a34b41a684ef0c2e340437282e71a690a6615e8add0532026217dc59900610bbe445886705de01f403d85bb011d0bbe17788990d8e01f40478863064a40ec44042ef8dba211a098c0a91126211c4098041097a19cc03e84b30d0a21c4433856f0cb604c4348886b09c6222c6768599011e0c6443e42d98032218a0d9c0391cde18bc0d9834b205a2fb2074c0ed01d239bc14c42c186663782122c53f15c5082e56b8aad1f062a720edcab300ba2a8a0dcc5d50b6906965108a948347082c64183c50765061e3fb83ce82d33b9c047414d8a4a15dc515414b832612c205fc48921d5018e37c8ffa80a70b6456f40418d1201042cc859f029602fc2b78fb7029a26744c9868b034a02a419a84c5009a25bc047898b0bba014c031898c829b05343458689008216642cf814b0ade1a1c324900b034a))))) (q (q (q (ReplayFast.packedGroup 6 0x86435a8aa5026a023c4288a9480df0494098812b0d16049410c8019150201bc2cb84510b46011c53981fd13d6133c2ec889f1c461f820b0c37315e504ae00c8a83024a13d4037412580320494095816114fe2a0c24e87b30b32068a0b0c6970256049410c8019008202a453f84d7003629cc08d8a7b0ff629e2095c2190986165c095865f00de08ac264867f0fc2006410c84c308a21a2c32b89eb1af6109c04788690b2617848d7412b8432130c2cb8657024a006403781fd09920ab4331867f14de1f843f186910ebe195c00c89eb0bbe35ec4348ced011d049610c80190b2a04ac11584590986195c5378691024a27aa099d2d30f9104ae095801901522a0c0b68a7a825700647db80a9097a135c22c8a731b8a29ea08dc5990d0a192c32490b90aaa06b4813841703da43341c681f1273a0f9c67f90ce807f135c020401b8446006c020806f061a00fa037c12b0266011c10c801b02360064020822300de24ec0b0811504ba2c140cc87790f06120c8088ae084bb06ec00c8e3504ba1412037c68f0432006432b853100de1f8c32289ea8267006c02082230432006411581330b2e12dc6a68089075a3144539413380360104261411b8082046c26484c5159d046e020801903761324260811b160904ae10c801b00821144261411b9c6a397479981331c71006e25e811b09ae04ac00d801914e629ec4178a78803704ac08d84d909ae006c2b784bd044602a4338848305020a5456981fb073a0bec80883db0f121ee4166856b0bc2148c29585c3011d0a56338917f06ee1dfc7fb87ad073a48f44fc4281955a2abc1409241202104ae08d84d909ae006c2b784bd0446166409580a9090619c414a8aaf15be1164288879f0f0e12e41728a8f0fda24c214ac671090607ec1ce82fb20220f6c3c487b9059a15ac2f0852b05f904ae00d811b0b32136426b84bd003229cc0548a7f025629ea12ec19f0401046e00d821902360974142845084bb086408d84d500362ad412e8285808e16a212ec56f15b20c9c48789fe844b19c40548aef1bca14441728a5082370864111801b0ade02a426d8089098600fe2418937023600fc577411b8432130c111825d000d022600c84511a9a089414a403f85d62a5200dc4bd0036046c10c845115b2130c19382230d1e120c338803f011109de88f89d2824b0aec99d40498092118a00dc4bd04461a3c10c80190236120c00d828523a6165c15484d50376011c53983cf1d2a314408a815b0d720dac4348125272a09da154c01909b60efc1ef8d4d052b114c43442858036046c261401b8446086408d848300360a140038500850b088c186825d86462a543a681a5126d006e08d830d09aa011c55a830d044624dc0d2823d003508e61588006845700641df8b0e8447088c1868ac3008208ac08dc49d023508ae111830d04562b0c55d8abd0082136405484d7155212f42cc812b158108ae111830d158601040d48ac509ae136455480a906ee213455e4223803229d20d4c6970352088c0c9833b1ff60d2c312849c84471a5c0d48873133e08ac031922106861a5c0d48873133e08ac0318437044508ae34b81a9059e19cc8a18873133e01fc11180ed0471088e115867310521a5c0d4914310e6267c03f82230a8214ec0f780411cde12cc12e87af04721e0481c8141215e11744a6425d91aa2e9c5218fbd1395018e6d1803900c508ae020851b0d2e19cc0d491430a7607bc020899f00fe050c01c8401045508e629d81ef0457291c4c742238b1e15d44e441cd86ee18fc3498750835306a45608ac50ce62aa443b8f89015106a63d98ac482ef0fd400340ab8bea02aa0b7c16f044608e4777416f84563cba088c4fd09fe33ca053d027082e05ba02dc0510e29001e0a580fd152a016c00383cf014e2b3c414811103420d244cd8ac3166e27fc49b81a5047a0aec00d8bfd156a1ab40bb8e631169044602d8007014e0d2c7af83c70a05029e0a5800701fa016c00c81bb069600e47af83c71586120c0b58a9500322a044ff8937034a19c416a8f970e9a1e5c17182e50e9e467c84a831f097a023c12e8777187614a405385c710de07bc14a40fd800e016c005c0190cae14c407e830d14ea24a44f5800b14dd03f632b898f121625bc4c4800b8906176435640078296016c00c803907ae07340038451077e131c005800708a204440a58019007207341df805b02aa0b1c15083d701fa0a64655864904fa06a4799400780b6006401c800702ab0734150825f0df2318c281400780323ea40a5899b0296016c59b8007003200e40e68acf15c20f5c561848302aa1314005415580320c9c0f78155150200640d7819d0d95055600c8a8123ba00fa003c01902962b841eb805b000e0444561832702a907360dd90d106950556241868f097a006401f8b1714223ef48f187a6807f27fc56c85dd1f7a15dc2e787a705c200fa088c007097a052c00c83d700b6002e023801900160efc186811114f6353c53a400b808e00645708acf0b060e74561848305f640441ed87850f124b8c39587b9011e14ac0aa856b0b5e16cc11081fb043a0a14508400782960064150805b000e002c02384db07be49a467082c701fa27345708acf073e0bea0c2c919130a2a941cf808f095a26ba005c4511335001e0a582a1003200e402d85a7008e001c0d886f90a06) (ReplayFast.packedGroup 6 0x6ec0138323006e15bc031830d0432006400d84f504622bbc39b83cf1a5e179440289ff0d7e0be204ec0490376009c01b80630432006400d84f50462035414f4049814a012410c809d015201bc01b80630032006c2d484c508b20864020868109fa073c2d29005098a02b45438aaf13e21a440fd839d181a138a056c4c50cb622c41b582ab05121c5c18040a58092009c054806f064600dc031821915662a4c00d84bf05aa169456f80ad0efe1de43dc8745059a029418d40ada3f622c41818aa28093009c037832300c6023c82e8049156607444fe8a9308f619c416a8263253501260548027011e0c8c0378049155e2a3c4fc865b10d9027605480270646018c04e904f011e02b41228aec815b05a4054869d0a9220040e887a4813b006c04e802700c600641f7902d211a11d4450409d8152009c1918063015a010425e809d01760a7457640bb815202b404e8063051202ec55b8a01154e0aec099820c8177010425e80a9004e0c8c14e40ad8152018c037830d079e033c05d409d80c6011622c8df8804f006404e8219000e1cdc01380450159033e22b8aa4808b0274037830d0432001c577868b00c6011400c81bb126e0d2c15c89ff047a080454a816705aa0c946e88bab034a05c42d18ab5214611ec71182e91f1e1f4c4008dd5011d009e04e806f061a08640038aef0d16225403183cf00321cdc01b856f004a004c01380cf03763e1c1a58ab5214627fc11e929d152a11ec22487a505aa0c943e985e510020d9404740cf813a02b6037830d0432001c5778063079e028e06780a8813b011410c800700c6010404e80a300360d2c009849109b208048f08103221a0512051c03700821a0403780450432001c0318019003600fc26c809d069608041e3844302ce47840e7864f020e05040518fb1213605740d7855b1e110276020806f09b202a4031803f097a011410c80070362050c0568aed15660c241728509078e0272056c1a10082136405484bd08b2145c3cf87a10f361e1c35f8f8b006e010403784d90152018c0228219000e15bc2d280ad048a2b8c047839d1d2e2f42056c06f008213640548459007e006c26e84bd0432001c33580ad155e457c2a440ad9e060462022c0450432018c00c8201025d01160098109020201140568129021a03a409b8349148d03a610c800701d2478400d40e9869601bc10c8007061a3e245778a95126e0c941958d0c815b01bc10c8007006e0c3405680e9015206ec49b834b06560d52074c06f00c60c3405683cf15de033e54a805f126d02b63408040808b086420b403780c601bc01b8229044208741718045015a04747d88f18815b018c01b8229043a01bc17180450432105c05680370452088403782e7054a37d2056c063006e08a403782e7044e086400c82a71ebe0f1c6fd834705a24d7c06580e518ce312c6088037044e08a463d8c59077a05d40568c71030203ea056c0370452089c03782e7069a319a022c219046e083c74e82a7204100de031803700d232c410c835100de08ec022837b00323d7c20b812e808b00dc0348343196100de0568c9d043240e469e8045008204ec0a181411bd2397c6d4818301f2033c0ba8037208101160568c9d003203a402280b5016606dc0758dec808b02b410c8c9d207234f4037830d089a01cc08d80451cbe36a40ba893681d3018c1e7806f061a225400d80ad193a086400384f5067202a422c88891dd502ee037830d156a477423d8224815b018c2c1859515bd018e00c80ad0432001c19d80bb03de03fc00d807f09fa0d0c0318a4701da03a428f862e81ff02ec10c85a701fd02b607f856f00de02ec10c801b0b4e010401f84bd09b207cc0548125015a04ac09a85dd12fe27c209acfed0f5a301a095cae3052e2ada056c0bb01fe15bc037801b0432169c01f8041097a1364054812506d62ac4095808f06ee2adc55780ad13e104ae42f8fe90c460c62092cadb15a62ab4426833f066a37141b5818b153903fe10c801926da03fa08dc20f046e01bc1a3813706f608cc0d740ff80de02ec1868219003607bc07f832715c245b48b840ff843207bc11b820f01fe0b3c039804518da40e4020849d1b3a050c054811b15a62b8c4fc8aaf1cae0bba08dc21903f6160c0f78e891a7a36a49c28e5e8177046c2cc812b214601bc186812515de2b8454a83250ae2049400c8135205a14bc05d92dc826b046c2cc806f061a04945778219152a0c94023812b23ba428c57081fb003215c46d884db1d9504ae08d859900de0c340928aef15c207ec10c801913fe2a542f48325011e36c46cc812b073a3b12095c01b0912086408d859900de0c3454a812515de2b844ff85e9011e14bc46e8d99003236c40fd856f008e40b41a180730176291c1c28341210a4852092c06f023616641868ae103f6086400d8019000e0ac4092834317d60e748b9822d046a3a0464a80d30d4609aa092c11b0432006400382b100de16641868ae103f6006c02381250a5e17d467686cf0a8e09f426d818e824b01bc18691dd0432001c94681f709b63ada08dc01b0432049401f849d02350496037830d043200640928aef000e0ce410a80ab15c24a340fb8eb8824b01bc18689ff0036011c49b80a9024a2ad41ef8aa500ee2a5422985df1bb21db4130840b06d61bea092c04701521a2c037830d13fe)) (q (ReplayFast.packedGroup 6 0x1aa40d080b1162a192c32485c504da0f4407dca0b271a491c23b84ea81eb01c40db80f5069623d435293c106fa1b9c0a240838076020402884c91c562f62008c08100ce00ec010801103e9020601d84f50cf603ec04080831b860d5c82e8d9705bd03ee11780ef099200ec00c938d01d72c54075867e81df13f427f8c4707de03bc0db8d1b212e328a077c34b06721a9c0ec40cd8d4a0f34097874b004a0332075c03b0c361f8432b904d0f49028e26492468077028c27a867b09b600ec07780eb099215bc82e80f981f2491a044c6630cae023c04485d30a5627ac4f681ab13e103e600d808f0ba625ba076d05d00b503ae01d80ef0ade166c26480d9a0ba03b4923403b8cf614bc06c80570076164c00c82af127e071407540d9815603bc27a867b0aa600d423685a9049e3a5c06c40ef89ea028c75080a301de03e402840ef814603bc07cc52f0d6241241f780f18d6214bc42c904881df006401c8c350182016e076805a818300bc0608c0e81db19ec0c3405b8cc6016a075c26f04e6009409640a39b86122433d82d30146154c6368d27027e047c9b480eb066e1a9426640eb80ca029e1a5824d0b51028e27a806507be11b4169848901d610ac05380a318da05049b4835f0085029e2449027082e029c5ae8e4081d70b4c2878b3901d60b4c6e181e901461cc464340eba30e12248d690cd10c21a8c00340a385a615442a980651b8607a427f80eb003241243ac80a307e2311c12c8143069503ae2538383102a154c25e805114523dbc4a086cd1ffa1c2200fc01f0082006c24740558d16015200fc2cb0b32011c316863101d6325c07780ed028249a424e86850286387c325864d0482007c1a540ef81d616648c582590566096a075c5990c5a229c98380410d0a19242aa86071962123a00bc017204e4ad43fc92b281cf0e5c2b0855f1db1035e3168cf70d5102e625e8e8723b902be54081fb1335027678784da8113023c4fc85d30d1a014402380190036474c4ca91910b360b2c1fa84bd13be039c20140558f4a4542017c0b9015e022403280ab008e0bd424e84db00aa1f1477180f10362006c26d87c523ba183c0758cdb1dde35c404e802f01ae189c79740eb9106014437c8ae113aa1a7c7b585611db5015617a80b9015e022400c80650156011c26d87c51dc6477402a834f00360274028899a813b3da47778f790aca265202ac4db23ba18b42fe8f9900aa05bc07740558072136c8ee896f1a62105c813805512160e347528f4309b647746958195013902e62ae9027074e02bc03280471202127426d40af8172155432480ae81734094318862b0bf603ac6d18006815f15742aa864f267902265a98ef880cb02ac07d83830702040403286490aae02bc0448e41263a105c3508e7e815f155c0238fb118ea12ea044c10100ca19242ab804701f60e0c05591a304e219cc1c4809b015e03e40288088815f19dc48d4065815603ec08083830702011c05c80651c8213f41a6931d02ca33cc07f842b004a043c31692690c6215442fe872901da015c18282171a4208dc259899a80cb041c19d8337008e1c6c05c810102120b3c31880ed123603ec1c4810100ca011c1c180af01721c6c083833b021204644148dbd013646b402b84b305ee24da08cc2cf0c6203b419b84a70335042606486f9086e18aa083c0fb008e0e0c08b81768173370c05c40af820602bc05e8dc31b463682081c4010c5a18c42fe82f280cb0e041c180470c9e194c1cc848d06b6128c2ab80b91f2601946e58607031d0406055810101f60e0c8d1859b0b320e2404d854d189e05fc02390f701f1040607d854d0b3602ac08080ff87060e047208e13021e4c7207dc0ab01f6370c693848918da4da489c8bf509fa03fc5118f0f027e3f240818421205e36bc35182a0820718a42348d1b069503fe05580fb18da12249b4913907be2fd207dc103066e03fc07d86230aba17ec6d185550c9e03b429984af1236471207dc10301fe17ec02380ab0e3642d405c833b19e618c42cc856f07ea4a84083810925be452c07d4109820603fc2fd804701561c6c85a80b9067633cc31885990ade0fd4950810726ce03ea083ce711fd5040e08180471b4203fc1f98176820703fc32486a3232e001a07fce7f008e3f5401c80ff02031a9400340ff8e361aa419d8d5b1b7503ee04480f980360612044c01b077e02244c740ab808e14bc87385f5015639fc07c855b219a1ce48c3871a81f302ac97190e707120e0c11f8f17004a075c1a192950d4a30e2055d2e30bea439c29780470156156c0e587391e2e1c6c2c9823e8157011c9cc85f51a524b8c65280ab21ce313c07c8e6f059e221495483e91a36001a07cc41101a247d413740e9a0d6015a06ec91d13ee176400440cfa04e105c24940bb89b63efa056c89d07a60bfc7c040a580e22df2051c1e91e2e1a9c430409d892a136c0a3403180620372039c0310d5d01be01886aa80c71114353805880931dec3d28499124617644aa4037850a169a013c59b07bd006e037830d006e009c5778063079e006c0514027807e009a00dc027043200642d1801a804f00dc10c8019004e018c7d482b1042a084c7d1834b016a031c00a8029037643e47e1807307560bb42d48e4f008100de10c80190472009e0318219006e009c01f85a8804f012404e808f00de) (q (ReplayFast.packedGroup 6 0x4e41c580a7040e0e940108025005240642168492814f00646308c8902c22c0a02dca9f008212f43d981f3153a182c5ab8953164d01260d0801115c206ec02480ab11723a5c23680a700b62d8c1ce82bd01b6293a02dc01115c206c40db8049214e02ac0dd804311723a5c23680190a5e171436b80af09da15bc060805b16420e7405c40c195c2006457e877501733b6426282e704fe04e470540af982630cc2b28c2280b7016c0ac40a788da22e41ce894b12d2257c6108c230bae13146f740498092010a052c26d191501c628d804080b70ce409381d8809306ec2d085f50dde10dc83e40438086005c00c918b0eb224fc0db87530092096416181268093010c49f886103761ac40a1813d01e2321c7e94043893a33840248265008501260db81b103760064670801115c2005c161803909ce100484b84370882192409385cb0dae22e40244043802e127422781bb19c216b4008805b0bfe079c23683a70085016e00c821904b6095409e86d708da22e478880051b7e3cb4756828f03c9005e008801700b62b840388ce10b1a001c19b82b103de0c9c0578e8880e3016c00b85a680b7005c02d85f51492064c02d8039036e425a02dcfd51ff60d1c01c833906c639bc6668017802e24fc1a28ffa802f005c055846d0a5e004457088b90b521ac42aa818d1b7a24fc024c0e70a95005e0da81bd214e4e6402384f5068a1aa40b983310b52005a01dc62300cd00be21f80708023006401780ed0072004401d859b01810046008802f00a213248ea80f8805f0064264803b005e054c1b5852f02fe2c6405580110cc620ec004867f23da1f844f88e9b13e500be024801100b605f401d80490a5e02ac01781e90cf6028e2d492b8809300bc5c9803b01564e64297867b0146012495c848d043d012601d852f00b600443318083014a00ec0f5801100b62afc430852f07764124353804909f6155485381bd011102960518011005e2e4c249810d0076016c2978abf10c20eec33d84db127e0522051c03b005e016c297865505b6041460d8417002641249cc80110cc62afc43086010d4e01242aa80891b42416405340498076004402d8abf10c21a9c01783e901564e641b58415101e20a433d86571b4202e426d8d2b21221d8c02480a30fc215fc8828962805f016c01d801100ae0064017852f20922b9c51a8fc9157e2f32017c03b005e011c066402f807602940178065019b00448ea84c91452014492340a5802200ec02b8fd300b614bc8248bcd003228d2017c0110cae47540178a2900321e943ce80a51556134463b85b516ad029602884cf189a46443328a70805f00bc02d8019007200ec2cd8103014900be01d805700b6004406780cd003200bc2a78082819b004401d80571fa6409c5e691d51452006432b80cc819f004401d80571fa6409c5e691d50cae01945148019019b13241df8869103214c2041c41702fa033c92d405b80b606ec04140a7837a06d40939078813b029c2ad4089849a0d2a041c05b0cee00e4352800706960b2416184f909f6032202dc65d0c9200ec008867b00b602ac041833906761a8c0b5875310c21ce41378b1900ae05fc0a9809d004a47742a3836b082a0d1469587630145020e01d805b0022020c04480571fa624fc4304089810606dc01d864900b6020c9cc801103621bd428140838106016c324803b01120334075855704960d2a075c25106950376283850e811300ec00880571fa63c9c044834a819b020c01d805b0c92192c33d834b011203341c184da819b4d8c0a78b470a8d028e32b90910092421a044c50f049a156a041c03b00b602ac00890f51fa6218435180fc80b7016c32e8051099219fc3f0803b00ca19dc008865723aa02243d2405b8022475402d40438086050c1d7403b810600640588b15007611440dd84c90072029456b91050fc2037405140a5856a246a041c01901622c5404182b90eaa0294066867f08a21f9c16586bf15ae116406e8620819b19ec13282cb0dd502960588ac6810700640588755003202c4563803b014a00640588b15010602c40088b35232218c406e4083803202c458a803b014a19fc3f487a30022111c28b81a101060d2a052c67b00a2211413240a38cae0a8c546403b8ade19ec2d085a70076006400882cb01622c5401c815501070c8c53c8abb125e02a454684d105aa055c7fc867e80e328d41fe403b85963c043538fa4802313d427f801100e2370c01d806301030a8437c403b899200440388dc30222454c01d8fd5016213d4563803b1faa02c458a867f0fd21e8c00880711b860444673407180e2004430c803b010217d482e8a530145020601d80710022186427a84ff09fa3f540588b150072282c563867f0fd21e8c28884471a2d01c6008803b19da0144264905d00e23f540588b15096901c6008803b09fe40f408884f50d4217f403182991d49019e35480239b5e346a008c03b08a20d9c00881150076020400c802307d6006427e84ff188e01c40db80ef069603340a240238076019c0118011022a13fc09780a4810313fc27e8d1b188e00ec1a581a1010203bc02884c9003202c407540818022045401d84f500ce289c2ff8083003202c4040408382c631b2040cb1501f5004627f84fd007613d404080670022311c8a585ff0046020c51380f51a36032484b834b1faa) (ReplayFast.packedGroup 6 0x1b5c04a82cb000a028208fc59b23162362072c01b0111038e27a8125023e14f42328d9309aa010c27c84fb032e03cc07180e50fe2429208fc873023e03a2092c11f10e603a473488c4823f13d40418873008e000c08f85e10bea046404783dd0a4e1efc3d5884e823f13d41ff8873008e000c08f808f197e192408c86ef0b86111c65c411f89ea020c1ee8873008e000c08c885b088e1bba03ec65901d2024403e80da8007000c56c40098006002205dc003017501d6001807480ef000c03b411d8006082208dc003038d04660018ae080c3000c030411380064a32088c0030479043e0019390821b000c45c410980062d22083c003145904160018bc88207000c4eb41018006224207fc003087503f600191b281f7000c83b40f98006225207ac003111d03c6001831481df000c18940ed80062d62075c00315f903a60018aa481cf000c5bb40df8006257a06ec00312d1036e0018a9481b3000c54040d780062ad2069c00314d1033e0018bb8819b000c5ee40c180062bba056c0031421028600189fe8123000c49b40898006266a036c00312750176001888680af122404140518bea39a406b40498cf228d2001c0190005002e27a8082801324dc6e78a94800702840058003008e002425e8ea11cd60122004c00b0142000c2cd800907be01260328011808e166c1854009801602840018051001203040474009808e166c60783f50bc2111c00880a920ea0b2c346867f0fd21e8c28b81a106960c8c8c8869b0ba62802001c0030992014406c40038142002c9cc852f00ba002402b8049002206ec036808900061b140af406d8a5e0842024c1e9009201b2004c05d001602840158051002200244788a830cf619941e78a9714021a448f640098142017402884c90012197c33f87df1f161f843c78091015a020a048c52f06410176004805d0cca406c054405d8012014400580a10cae017425e84d11d4239ac57a801108aa175c588891f16190176028805d002202445018703160e313457f409180ba0284008800900a202445838a130bb2044c1b58035078241d48f64091913e1fa438185d9140a1cb4504405d81424e640058369014201442368a030e06280c0088a1316222bfc2148cc7127a022c5f8903080a319ec2c883cf014201442b78b190016011c48d805d1d4d002e01c800b011e132400882ad0cbe014433f87e70f721f8400d8657132a17bc217869b05c635ec4b8400b8992006c92f8011055a197c00d80a10cfe1f9c3ef86bf0f06002c04880cd07060c7404192611329033633d80a105a6004406685310cf2034c14540cd90d20044156801b06e22652005c011055a197c33f87e900161cb41df400b80220ab432f867f0fc21dec050804723f621a4005803506d63ac2058c19d09aa22ba050c0a1016229e43328ad7099244143ef801115b6376454640a1899202c44fb84510596004456d868b14f2195c06680a115a640543f186bb153a11940d940a180222b6c028808f113e1f843a380a11519033605482cb00222b6c56990150fbe1fa47c587a30a26420c3e740038e72000a05dc5e715c1020e00c8083158629d405d859100222b1454484c91ba50176297859b2572017205dc08314ea2b0456180b101762aea060c59b00b902ee02380a9098e02ec3d18511088e0fd48fc40bb80222b143f488071fae0c3444e856f2292263a041c04109b200fc0548aa901762b0422c83cb15762af41ce853f02da15ec43c808f158a0dac297867314c6020c2ad40bb9552007c55d8abd03520ddc4268ac4814b13547078537004a005427d80df0dea425c05280c88173006c4cc40af8a364a02053c46d18620114054405d8a5e155c0f48c0f0b560fd202dc05d014e00445c4805b22aa2e1a053c01110e62e2202dc01100b62e2202ec01b137d016e02e8aab013a010425e805b15590276339883f0123006c4c6405d8d222a1a02dc659037101260f580e88087004401484f50ce62b0c3478049154a010c02d8ad9008e056c1e7405b8ce601245528ae100ba010a024c049008600a426f8011118a19cc570805b15b21acc1e7405b89ea19cc5618677150219240238937152a069416a81910efa06ec3528fe106d6027428740498ce60044570805b0086012456c4071808e0f3a02dc67313fe00a43398ae1008e19dc5408209011e14ac27a8937034a26b454a40438ce6004455a4029802219cc57090a301522ad402d83cf00522b642ea81a7154a27fc30f808f0086024456140438c921a8442b40298ce6016c11e83cf156a11ec054804315c200a4851864900e22a543488e7506d6037474b80bb08b20cb41558ac280e327fc1e7808f041214ac93d844a80b719cc55a86771502010c57080290cba192402d8ad90156465c047836b0d1a14ac32382d51529016e33989ff156a02a457080290bba15d40e68642809315b404740438ce6006c4cd40298ce6477200bc041097a19cc00b81a10a36010c8aa883f1c561ecc0f980a920ba37bc014404380860ce400340438086007c3398017068a2342021c40500822fac3d9814302720e2c00c81ef00fe0a6a014cadf03b62b5a00bc017008601242ce80710b3e15bc054805b00521ecc026820a8053005c02180490b3a167c03880a900b6114c00b8043009216743398beb00e2167c020846d003206dc3d98143027e)))) (q (q (ReplayFast.packedGroup 6 0x131416b84830c663fd43cf8787201e0462049c39d0af60f52005c00500160f3a041c46d021a0e746b0400b815201ac00580e90142036c048807702ae05ec37f87710105019e3f787a3022a019a041c45504c21c441b5837507b60f74001808f0fb6054c682875280cf020c08a805700ce12bc25e836b021a20740ba86ed01bd020e22b8d8d013e020a043c005020d020e02b918880eb00ec20c406d80ea01b2026c08f01b2028406080db02360a3200ec119003a023a021c46d17dd008601080f9014900960008020800f046401083cf000e428c012808f0226101a012c00b0906010c8518b930a5e020c1ed8ed511d6009402640838016005c6404007800e0082028c0d7002e4774901401d81fe0b72009cc01009d000607280010232000c2928659020a099402880f90026002c40880db01b20f5c241839d05aa3b041d08377023a029406b4013879e196406085e7003a036a000c119000615d400c807700d603940098001000603a42d083751ca61f946ae4081816a1b42009c1bb01c2078456e809b22964d9c009836f015d01d6056808b01d501c6085865480d704c403a806b010203e404880db1022036427d800b09f21fb4623828680d7030406d806b014201c485180190d7a0362040c06b01ad01fe05d937480e317742ec8071000501d609880e480d70454035806f9c6a4b2c05880be80d713ec08a801909aa1b2c457401180320042033c0570955019608c85750005018e34587d90f1a1c4c1fd405b8aea0e6a028c68b0d1e002c060404f89ba142a026c4dd0925011e278808280770fbc041403789ee020a01ad39906d100be29a848a8053001460a4023803603c200ec0170d161e94400801c802f04440118005018202842ee85df000603a402380a9005200bc2888447002e0fbc2c980351fd617841b5898301ad005e00280c1002e0242017c005018202842ee80030232199c2ef80e9004602443cd8f8b0d3217842c980168053131405440238046023a00bc083002e036a011c5d3014100860108111079e036c34880a900521fbc01787810f46020c01191dd01ae22c41b5896a805300a4851402f82220f3c4e980a8805b02a4010802982220f3c06d869101f2008c04182770a5e0da40514023863a04641b58383177e000a010c3cf011e00842f181188043044c0478111079e036c34880a908b2473c77a861d0c6a16dc3e4401785d6005a00ec4e9002f006406c401580ee2fba003c3df005600da002c019000a00fc0028673228601fc00380e30e3600e400f80150042005c00e80b7018a10f4910844118ca0d1c011841b2072025403180132781008e1ae93150522443c72d401d800a19cc01c80150042005c00380e30e36007c03385f5005e18940aa833b1a36116c20c8093262a0e4200bc4610075005600a8005002e001c07181170fe218ba00ac0050ce6450c167868519560d0c7fd4007800a19cc27e84ff007233cc3428005003e167c0f7807f0ade001c01c84ff0ce60054011802917d6007407180510716016c0658ceb11fe291c141804f148e11e4944840f009a00b461e808700d61b243a080ef05ce312413c8d3680b7038c0028673004600e427f84fd00b5018e0f7829a80a3001427f8673002a008c014801f00a1016e93280f280a31224027c7cd09e1001e00280e322aa018c00340298ce628d48ff4023800a007c1018005004611a40918028809b25dc4c0897b19be25f2014c04f0c19008e011862f000a18c42cf86a70295008e74180050ce613f4010862500cd008624e8004803b00540028673208d005600286730bea070400a86c110ae33942e14015800a19cc0e0864f0a464cb4002867303820d0c002801d0b3e007c0f782bf07b607fc2b780150bea038c47f8041148e12f44ba87b301c60a0c011854300421ebc4e089d104ce26da011c05b136a10244e7400581c6046407280050046023c05585f51cd2000c0268ced020200a432786490a6e01440e084fd0ade13fc78b8d55057e39bc47f83db088e094c42d81dd07a23d5c076402999da038c3608029253a09bc0688e6e805317d42e183f10d8233b473480ab01c6072c03281c10dee00a427f8d5521f60172032c6c104da17d42e18ced0d4a2b9c999404d8046023c2fa80e5009a32fc32486c10b86038c8ae871b1c7a0a4a026c023011e39a42fa80e501c60b2c8ae871b1b5e1184746825704bd008e08c80e30d1a14ac05480d901b60b5401190a301ae132c23d8dc68047019488f80030142174c06d80d905aa16b408980e3015200e407282cb023214ac0028765009a0e7404180e9091213f45f5802324323e6413a915d004a4e74208805c80470b5408c852b1d660b8c13d8efb0bc2008a02ec4a9095e05041294005802a042407280050486091c124856f0232047c0018525223e1b5c0fc805d01ea036406d80a1022619bc16a8189073a15ac7458ef319421ed40f181df18de1ea43ea86c306da121403740218ab2150a00ac6d70d82192429b83a4800b1b5c072811f000606fc10b81d50d82001400a809b00420e4c089810f00ee3502010c00501ca06fc10b801501361b5c0ea86c103a6008470983f900e9008607281bf042e00141658c0f0c621a8c071921500420202002c0e5037e085c010800505963a92002c0b301ca047c00181190aea06fc10b80150c0a) (q (ReplayFast.packedGroup 5 0x4400983ff001e000c88f80fb00ca03fc00381190cda023c295868d003a1fbc3d28c730f76486c3ca87b506f20f6c0e180090ace003402b80f700cd003e0038383116e3c3c8f581eb001e1cc400c80490065004e000801101fe180c07e80a704d20182000c01101ca001c00980010049004e26a800505963c040cf8120802300640038011002600140728027223e005c06080d90d7a036a009c01901ca001c0088035000200842d0806506b2001c02b8047007603646d384e10ae6004c22285370b8e085c218837a80030394003802b000100460038011002a009600c8e52802b0064008810d08da03940058119004a15bc2bd80cd019e041c2278015071d0096008810d08da00941d380e5023200a415c82c9020e026400a839d010600bc6118cd2805f034c073808b01b900a60058679002204342368025074e046401780c7018a00a42d080d5198e081436b839d01063b6403682e705c6382c79e93c1251201c2014c10d08da00a408c402f8016495c0058059069500a61ce8f6480230394165800b000e004401480191c6a01bc780803908d6265c03c402981ca00940148007059602148608bff00ae012c017915d0bf200dc064819f04bd00de0db92aa805f002c06892150da211ba014c0e5059600a405e80c7016e03144d840298052193c00584e08053001c00180e50596170c2e485f91a261ce437990fb00ba01f402b4025800e14d4012802f0016170c2228b0b084500961f6800b00320122011c019011e14ac026401381864032003c0130c1e008c00580070049008e06d80130182428c00b801900fe0362009c3cf0026428c0028017023200dc0148022806f04641e7800501821a2c00981dd002e000c0328e3e80530f3c06b80a1000a030485180171e3e14bc04883db00c63fb401d877101d20dcc2064023811e044c08d82dc8027006c06b8089002647740114013879e022401483cf05963c040dd806b00060ddc00b80f9002600dc6008521088e11ac1608bed0336303c034856f093e1d8426083d8806f0f3c0028519006e020438e4013800a004c0028519033e013c222915c8027067c0094023879e00a40018377000a040c00b807b0142125c73a803d03be11fc24080f500e61cf4011407b802e1282018c65b0061011e01d80470c9e15ca018c6bd006101de1ed92070075014680188b0808722c497b80928017010c005850d01b61a4407480d708f60142033d31d008d010e06d800b0a1a1a440438005079e03a4048809500ae010c75a8067014201dc380817b00f605441ed804680870014005850d021a010a04ac005001603a404a83ce808701dc0258042812b) (ReplayFast.packedGroup 4 0x2b7c029839d05e1005e0008041097a176404b8f9f0576262200ac001008212f428887a10d7e43540008041097a2b7c1ce8316801f000402088730152001425e8ad713ee2a342ec8716801b0004005800d06d6005c00f892f15a627dc56d8669073a003c000847b0cb6010425e92f3011a1e143c3808f0ef61e3c3cf80150935005e000800d06d6002c02084bd002e004c054801915ae2b4c2528ada8033000441f859d0c92155200bc65b003626644ce899512de176439040158a2213cc2238074801b000400780010016010425e800d003e2b4c3208ada802704c4000400d801a00460008041097a2bb4571845900850036005800d02f2000402084bd0bc2208c03b8752801b2b5c497805f1519002e000804100160034003859f0596050c5ef8c0f0e520d2a006c001026202a4005800d000a00041bb8041097a22c43bf87ad00220ddc2ee9239133a00c44c440118002010425e8a010c8227e2006c00100160034007c131015100360008003000a2adc3458659008212f455789f1029a17744c6859f00a9002e0008659026202a400585d510ee00040018459008212f454386912111002e000800315660ddc02084bd001320b456f40078002456c000859f1235000e01f80018002004408c8005004500060008007000600b4005400381ca))) (q (ReplayFast.packedGroup 3 0x3400f8a630b3a0114287808f001e0dcc5578ab303922ada007c0010152001402084bd1546086c553400b801e006c005401380063b82007c01b000200340018005008212f44c5898d132622c43bf87ad00b62652005c001026202a4002898b08a6002c001898d008212f400f899900862652006c00500062ac45a6400b800a000c83740058002002c02084bd000600145568aaf003e2acc0068ab7094a004c054400d8002000c04e40058002002c32d800d0ce6003c41f8005002a006c4b74005800221cc054800508b202e200ac65b00020104439849d0ade02a400284bd0a221e7c3d187870f6e00542f08fd5002e) (q (ReplayFast.packedGroup 2 0xb2c003859f1d090026000800d0006010425e800f00122aca007c0010262001423680a908a600340058003008212f4007801117d6298c1c58ce91e9a1dec45880128023000409880a90006004455b400f800204c4054800d0006010425e81c90a220144557400d8002002c09880a90006001402084bd06d6) (ReplayFast.packedGroup 1 0x8131015200140058007008a000c02084bd001a00245518a9900862a7a003c0010262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36780 : (runProg 6 (evenMask 217) (s36780,get4 s36780 0) p36780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h64 h76 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s36780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R (R Z5207 u26 26) u86 86) u90 90),Z941,Z941⟩,⟨Z1925,Z6271,Z1925,Z1925⟩,⟨Z2866,Z7265,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4295 u26 26) u90 90) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1086,(R (R Z5325 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u57 Z2093 57),Z6795,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3105,Z7494,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z415 65),(R Z4698 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u92 92),Z5466,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6905,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3456,Z7667,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z5069 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5773,Z1746,Z1746⟩,⟨Z2675,Z7057,Z2675,Z2675⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z975 28),(R (R Z5233 u86 86) u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6633,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2904 u64 64),Z7298,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4340,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5369 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),Z6822,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u111 Z3254 111),Z7540,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4926 u78 78) u86 86),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1473,Z5506,Z1473,Z1473⟩,⟨(R (R Z2506 u110 110) u128 128),Z6937,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩,⟨⟨Z758,Z5092,Z758,Z758⟩,⟨(R u43 Z1782 43),(R Z5823 u115 115),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R Z2713 u100 100) u115 115),Z7078,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R (R Z5287 u86 86) u115 115),Z999,Z999⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6720,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2943 57),Z7371,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4524,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u32 32),(R (R Z5394 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6858,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4975 u78 78) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1605 u93 93),(R Z5573 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2579,Z6974,Z2579,Z2579⟩,⟨Z3585,Z7782,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R Z5152 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1829 36),(R Z5856 u115 115),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2761,Z7168,Z2761,Z2761⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4254 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,(R (R Z5306 u86 86) u115 115),Z1028,Z1028⟩,⟨Z2059,Z6757,Z2059,Z2059⟩,⟨(R u57 Z3020 57),Z7428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4628,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1344 28),(R (R (R Z5410 u26 26) u90 90) u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6885,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3390,Z7618,Z3390,Z3390⟩⟩,⟨⟨Z623,(R Z5046 u78 78),Z623,Z623⟩,⟨(R u65 Z1700 65),Z5730,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7017,Z2620,Z2620⟩,⟨Z3653,Z7819,Z3653,Z3653⟩⟩,⟨⟨Z877,(R Z5185 u115 115),Z877,Z877⟩,⟨Z1894,Z6007,Z1894,Z1894⟩,⟨Z2825,Z7220,Z2825,Z2825⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z945,(R Z5215 u86 86),Z945,Z945⟩,⟨(R Z1945 u46 46),Z6329,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2875,Z7272,Z2875,Z2875⟩⟩,⟨⟨Z262,(R (R Z4302 u26 26) u90 90),Z262,Z262⟩,⟨(R Z1101 u30 30),(R (R (R Z5332 u26 26) u90 90) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z6801,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7499,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4727,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u92 92),(R Z5483 u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6919,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3471,Z7673,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2679,Z7062,Z2679,Z2679⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z979 28),(R Z5264 u86 86),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1987 7),Z6673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,Z7302,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z315 7),Z4347,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5374 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6832,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7550,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1569,(R Z5534 u93 93),Z1569,Z1569⟩,⟨(R u57 Z2515 57),Z6941,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z7721,Z3524,Z3524⟩⟩,⟨⟨(R Z780 u12 12),(R Z5108 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5830 u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R (R Z2717 u100 100) u115 115),Z7105,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R Z5291 u86 86),Z1006,Z1006⟩,⟨(R u36 Z2031 36),Z6726,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2955 121),Z7378,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4548,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1225 96),(R (R (R Z5398 u26 26) u90 90) u115 115),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6864,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3355,Z7600,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5009 u78 78),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5582 u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2585,Z6978,Z2585,Z2585⟩,⟨Z3593,Z7789,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5167 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1833 36),Z5860,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7177,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R (R (R Z4260 u26 26) u90 90) u93 93),Z141,Z141⟩,⟨Z1047,(R Z5310 u86 86),Z1047,Z1047⟩,⟨Z2072,Z6764,Z2072,Z2072⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7462,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4648,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1350 28),(R (R Z5414 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u111 Z2332 111),Z6889,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3422,Z7623,Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),(R Z5054 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1706,Z5739,Z1706,Z1706⟩,⟨Z2635,Z7023,Z2635,Z2635⟩,⟨Z3665,Z7828,Z3665,Z3665⟩⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨Z1900,Z6073,Z1900,Z1900⟩,⟨Z2831,Z7225,Z2831,Z2831⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4055 u78 78) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u115 115),(R Z5220 u86 86),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1951,Z6427,Z1951,Z1951⟩,⟨Z2879,Z7279,Z2879,Z2879⟩⟩,⟨⟨Z270,(R (R Z4306 u26 26) u90 90),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7510,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4914 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),Z5493,(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1417 u12 12) u26 26) 28) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6925,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3491,Z7680,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5081 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u100 100),(R Z5781 u115 115),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2683 36),Z7069,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4164,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z984 28),(R Z5270 u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1998 u47 47),Z6685,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7318,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5378 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6837,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3321,Z7569,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z4947 u26 26) u78 78) u90 90) u115 115),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1579,(R Z5543 u93 93),Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7732,Z3545,Z3545⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5138,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u36 Z1821 36),Z5840,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2723,Z7145,Z2723,Z2723⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4216 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1015,(R Z5297 u86 86),Z1015,Z1015⟩,⟨Z2038,Z6740,Z2038,Z2038⟩,⟨(R u121 Z2962 121),Z7386,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4566,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u86 86),(R (R Z5402 u26 26) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u36 Z2259 36),Z6869,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3375,Z7605,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z5015 u78 78),Z599,Z599⟩,⟨(R u1 Z1666 1),Z5711,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6990,Z2596,Z2596⟩,⟨Z3606,Z7801,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z849 65),(R Z5173 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1837 36),(R Z5866 u115 115),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 Z2780 62),Z7193,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4275 u26 26) u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1072 u86 86),(R (R Z5316 u26 26) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2079 u100 100),Z6777,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7469,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4662,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1359,(R Z5423 u93 93),Z1359,Z1359⟩,⟨(R (R Z2346 u110 110) u125 125),Z6894,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3428,Z7632,Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z5058 u86 86),Z654,Z654⟩,⟨Z1720,(R Z5745 u115 115),Z1720,Z1720⟩,⟨Z2667,Z7032,Z2667,Z2667⟩,⟨Z3675,Z7836,Z3675,Z3675⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5198 u26 26) u86 86) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1911,Z6083,Z1911,Z1911⟩,⟨Z2842,Z7234,Z2842,Z2842⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4084 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5228 u86 86) u93 93),Z970,Z970⟩,⟨(R (R Z1971 u110 110) u118 118),Z6577,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4311 u26 26) u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1143 7),(R (R Z5363 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),Z6813,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7520,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4919 u78 78),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1464,Z5498,Z1464,Z1464⟩,⟨(R u111 Z2485 111),Z6932,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3503,Z7703,Z3503,Z3503⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5085 u26 26) u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u36 Z1768 36),Z5786,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2703,Z7074,Z2703,Z2703⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R Z5274 u86 86),Z989,Z989⟩,⟨(R u71 Z2013 71),Z6715,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4396 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5390 u26 26) u90 90),Z1182,Z1182⟩,⟨(R (R u43 Z2212 43) u47 47),Z6851,(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u96 Z1588 96),(R Z5564 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2556 u115 115),Z6964,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3550,Z7774,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z802 76),Z5145,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1825 36),Z5850,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2743,Z7153,Z2743,Z2743⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4236 u86 86) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5302 u86 86),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2047 36),Z6746,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7405,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4578,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5406 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),Z6876,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩,⟨⟨Z611,(R Z5020 u78 78),Z611,Z611⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z7011,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3611,Z7808,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z856 65),Z5180,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1844 36),Z5870,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u62 Z2787 62),Z7204,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4286 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5321 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2083,Z6788,Z2083,Z2083⟩,⟨(R (R Z3069 u107 107) u115 115),Z7481,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z389 1),Z4680,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5459 u115 115),Z1384,Z1384⟩,⟨(R u111 Z2435 111),Z6899,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3446,Z7641,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5065 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u36 Z1728 36),Z5752,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2671,Z7047,Z2671,Z2671⟩,⟨Z3707,Z7851,Z3707,Z3707⟩⟩,⟨⟨Z917,(R (R (R (R Z5203 u26 26) u86 86) u90 90) u115 115),Z917,Z917⟩,⟨Z1921,Z6213,Z1921,Z1921⟩,⟨Z2855,Z7259,Z2855,Z2855⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5211 u86 86),Z942,Z942⟩,⟨Z1928,Z6273,Z1928,Z1928⟩,⟨(R Z2872 u115 115),Z7266,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4296 u26 26) u90 90) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5326 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6798,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7495,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4712,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u92 92),(R Z5468 u115 115),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6906,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3458,Z7668,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R Z5070 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z5774 u115 115),Z1755,Z1755⟩,⟨(R u36 Z2676 36),Z7059,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5258 u86 86),Z976,Z976⟩,⟨Z1977,Z6635,Z1977,Z1977⟩,⟨Z2910,Z7299,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z306 7),Z4342,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5370 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6823,Z2164,Z2164⟩,⟨Z3255,Z7541,Z3255,Z3255⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4927 u78 78) u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨Z2507,Z6938,Z2507,Z2507⟩,⟨Z3519,Z7713,Z3519,Z3519⟩⟩,⟨⟨Z762,(R Z5097 u115 115),Z762,Z762⟩,⟨(R (R Z1813 u100 100) u107 107),Z5825,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2714 u115 115),Z7089,(R Z2714 u115 115),(R Z2714 u115 115)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4188,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,(R Z5288 u86 86),Z1000,Z1000⟩,⟨(R u71 Z2022 71),Z6723,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z7372,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4532,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1213 96),(R (R Z5395 u26 26) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2245 43),Z6859,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,Z7586,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4977 u78 78) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5574 u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2581,Z6975,Z2581,Z2581⟩,⟨Z3586,Z7783,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z817 1),Z5155,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1830 36),Z5857,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7173,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4255 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5307 u86 86),Z1032,Z1032⟩,⟨Z2064,Z6758,Z2064,Z2064⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7438,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4636,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1346 28),(R (R (R Z5411 u26 26) u90 90) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6886,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3412,Z7619,Z3412,Z3412⟩⟩,⟨⟨Z625,(R (R Z5048 u78 78) u115 115),Z625,Z625⟩,⟨(R u65 Z1701 65),Z5736,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z7020,Z2623,Z2623⟩,⟨Z3656,Z7823,Z3656,Z3656⟩⟩,⟨⟨Z883,(R Z5186 u115 115),Z883,Z883⟩,⟨Z1897,Z6015,Z1897,Z1897⟩,⟨Z2826,Z7221,Z2826,Z2826⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,(R Z5216 u86 86),Z948,Z948⟩,⟨(R Z1948 u46 46),Z6395,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2876 u115 115),Z7273,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z267,(R (R Z4303 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1102 u30 30),(R (R (R Z5333 u26 26) u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7505,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6920,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3472,Z7674,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5077 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),Z5778,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u36 Z2680 36),Z7063,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R Z5265 u86 86),Z980,Z980⟩,⟨(R u7 Z1990 7),Z6675,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7303,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4348,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5375 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6833,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3317,Z7551,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1574 u32 32),(R Z5538 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2518 57),Z6942,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7722,Z3528,Z3528⟩⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5109 u93 93),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5836,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2718 u100 100),Z7112,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4196 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z5292 u86 86),Z1008,Z1008⟩,⟨Z2032,Z6729,Z2032,Z2032⟩,⟨(R u121 Z2956 121),Z7381,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4560,Z334,Z334⟩,⟨(R u96 Z1226 96),(R (R Z5399 u26 26) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z2253 36),Z6865,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5010 u78 78),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5585 u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2586,Z6980,Z2586,Z2586⟩,⟨Z3594,Z7792,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),Z5168,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1834 36),Z5861,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2771 u125 125),Z7179,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4271 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1049,(R Z5311 u86 86),Z1049,Z1049⟩,⟨Z2076,Z6772,Z2076,Z2076⟩,⟨(R u57 Z3031 57),Z7463,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4650,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1351 28),(R (R Z5415 u26 26) u90 90),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u111 Z2334 111),Z6890,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3424,Z7625,Z3424,Z3424⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5055 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1712,Z5740,Z1712,Z1712⟩,⟨Z2637,Z7025,Z2637,Z2637⟩,⟨Z3670,Z7829,Z3670,Z3670⟩⟩,⟨⟨Z906,(R (R (R Z5193 u26 26) u86 86) u90 90),Z906,Z906⟩,⟨Z1902,Z6077,Z1902,Z1902⟩,⟨Z2833,Z7227,Z2833,Z2833⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4059 u26 26) u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u115 115),(R Z5221 u86 86),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1954,Z6431,Z1954,Z1954⟩,⟨Z2881,Z7281,Z2881,Z2881⟩⟩,⟨⟨Z286,(R (R Z4307 u26 26) u90 90),Z286,Z286⟩,⟨(R u7 Z1137 7),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z6810,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z7515,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R (R Z4916 u78 78) u115 115),Z436,Z436⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R Z5494 u115 115),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6926,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3498,Z7681,Z3498,Z3498⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5082 u26 26) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1763,(R Z5782 u115 115),Z1763,Z1763⟩,⟨Z2684,Z7070,Z2684,Z2684⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4166,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z985 28),(R Z5271 u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2007 71),Z6687,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2933 57),Z7320,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4359,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5379 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2193 43),Z6848,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3322,Z7571,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 Z1584 96),(R (R Z5546 u93 93) u115 115),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),Z6957,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7769,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z791 76),Z5141,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u36 Z1822 36),Z5842,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,Z7146,Z2735,Z2735⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4228 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1017 u92 92),(R Z5299 u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2041 36),Z6741,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2963 121),Z7387,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4568,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R (R Z5403 u26 26) u90 90) u115 115),Z1235,Z1235⟩,⟨Z2280,Z6870,Z2280,Z2280⟩,⟨Z3376,Z7606,Z3376,Z3376⟩⟩,⟨⟨Z602,(R (R Z5016 u78 78) u115 115),Z602,Z602⟩,⟨(R u1 Z1672 1),(R Z5712 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z7003,Z2602,Z2602⟩,⟨Z3608,Z7802,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z851 65),Z5175,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1838 36),(R Z5867 u115 115),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u62 Z2781 62),Z7196,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3833⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4276 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5317 u26 26) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2080,Z6785,Z2080,Z2080⟩,⟨(R u121 Z3045 121),Z7474,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1378,Z5454,Z1378,Z1378⟩,⟨(R u111 Z2429 111),Z6895,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3441,Z7636,Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R Z5059 u86 86) u93 93),Z657,Z657⟩,⟨(R u36 Z1723 36),Z5747,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2668,Z7036,Z2668,Z2668⟩,⟨Z3677,Z7844,Z3677,Z3677⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z5200 u26 26) u86 86) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1914,Z6087,Z1914,Z1914⟩,⟨Z2850,Z7242,Z2850,Z2850⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5229 u86 86) u93 93),Z971,Z971⟩,⟨(R Z1973 u118 118),Z6579,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2890,Z7294,Z2890,Z2890⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4312 u26 26) u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),(R (R Z5366 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),Z6814,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3233 u64 64),Z7533,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5499 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2487 111),Z6933,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5086 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1771 36),Z5787,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2705,Z7075,Z2705,Z2705⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z990 28),(R Z5275 u86 86),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2016 71),Z6716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z7347,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4408 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1195,(R (R Z5391 u26 26) u90 90),Z1195,Z1195⟩,⟨(R (R u43 Z2214 43) u47 47),Z6854,(R (R u43 Z2214 43) u47 47),(R (R u43 Z2214 43) u47 47)⟩,⟨Z3327,Z7580,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z581 76),(R Z4964 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 Z1589 96),(R Z5565 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2560,Z6965,Z2560,Z2560⟩,⟨Z3581,Z7776,Z3581,Z3581⟩⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z5146,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u36 Z1826 36),(R Z5853 u115 115),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2744,Z7156,Z2744,Z2744⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4240 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1022 u92 92),(R (R Z5303 u86 86) u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2048 36),Z6751,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7414,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4584,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5407 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6879,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z5036 u78 78),Z615,Z615⟩,⟨(R u65 Z1694 65),Z5716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7012,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩,⟨⟨Z859,Z5181,Z859,Z859⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u62 Z2789 62),Z7206,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4288 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1080,(R (R (R Z5322 u26 26) u90 90) u115 115),Z1080,Z1080⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6791,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3071,Z7489,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,Z5461,Z1385,Z1385⟩,⟨(R u111 Z2437 111),Z6900,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3447,Z7653,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5066 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R Z5763 u115 115),Z1729,Z1729⟩,⟨(R u36 Z2672 36),Z7054,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3708⟩,⟨⟨Z926,(R (R (R Z5204 u26 26) u86 86) u90 90),Z926,Z926⟩,⟨Z1922,Z6245,Z1922,Z1922⟩,⟨Z2859,Z7260,Z2859,Z2859⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5212 u86 86),Z943,Z943⟩,⟨Z1931,Z6325,Z1931,Z1931⟩,⟨(R Z2873 u115 115),Z7267,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4298 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6799,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7496,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u92 92),Z5471,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6911,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3469,Z7671,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z5071 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨Z2677,Z7060,Z2677,Z2677⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4127 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R Z5260 u86 86),Z977,Z977⟩,⟨(R u7 Z1981 7),Z6639,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2911,Z7300,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z308 7),Z4344,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R (R Z5371 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z6827,Z2171,Z2171⟩,⟨(R u111 Z3256 111),Z7546,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z493,(R (R Z4930 u78 78) u86 86),Z493,Z493⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6939,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7718,Z3521,Z3521⟩⟩,⟨⟨Z773,Z5098,Z773,Z773⟩,⟨(R (R Z1814 u100 100) u115 115),Z5827,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2715 u100 100) u115 115),Z7100,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4190 u26 26) u86 86) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R Z5289 u86 86),Z1002,Z1002⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6724,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2947 57),Z7375,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4534 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1215,(R (R Z5396 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6861,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5005 u78 78),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5576 u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2582,Z6976,Z2582,Z2582⟩,⟨Z3589,Z7785,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),Z5156,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1831 36),Z5858,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7174,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4256 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5308 u86 86),Z1044,Z1044⟩,⟨Z2070,Z6759,Z2070,Z2070⟩,⟨(R u57 Z3022 57),Z7455,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4640,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1347 28),(R (R Z5412 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6887,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3413,Z7621,Z3413,Z3413⟩⟩,⟨⟨Z638,(R (R Z5049 u78 78) u115 115),Z638,Z638⟩,⟨(R u65 Z1703 65),Z5737,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7021,Z2632,Z2632⟩,⟨Z3658,Z7825,Z3658,Z3658⟩⟩,⟨⟨(R Z885 u26 26),Z5187,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1898,Z6029,Z1898,Z1898⟩,⟨Z2827,Z7222,Z2827,Z2827⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4052 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z5218 u86 86),Z954,Z954⟩,⟨(R Z1949 u46 46),Z6421,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2877 u115 115),Z7276,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z268,(R (R Z4304 u26 26) u90 90),Z268,Z268⟩,⟨Z1129,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6804,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7506,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4906 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R Z5489 u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2454,Z6923,Z2454,Z2454⟩,⟨Z3473,Z7676,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5078 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1760 u100 100),(R Z5779 u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2681,Z7064,Z2681,Z2681⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4150,Z35,Z35⟩,⟨(R u28 Z981 28),(R Z5266 u86 86),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),Z6681,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7307,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4350 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R (R Z5376 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),Z6834,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,Z7559,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4945 u26 26) u78 78) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1577 u32 32),(R Z5539 u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2521 57),Z6947,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,Z7725,Z3531,Z3531⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5111 u93 93),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u36 Z1819 36),Z5837,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2719,Z7122,Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4212 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R Z5295 u86 86),Z1009,Z1009⟩,⟨Z2033,Z6732,Z2033,Z2033⟩,⟨(R u121 Z2957 121),Z7383,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1227,(R (R Z5400 u26 26) u90 90),Z1227,Z1227⟩,⟨Z2254,Z6867,Z2254,Z2254⟩,⟨Z3372,Z7603,Z3372,Z3372⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5013 u78 78),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1659,(R Z5586 u93 93),Z1659,Z1659⟩,⟨Z2589,Z6986,Z2589,Z2589⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),Z5170,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1835 36),(R Z5863 u115 115),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2774 62),Z7182,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4272 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1062,(R Z5312 u86 86),Z1062,Z1062⟩,⟨(R Z2077 u100 100),Z6773,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7466,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4652,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1352,(R (R Z5416 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u111 Z2336 111),Z6892,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3425,Z7626,Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),(R Z5056 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1715 36),Z5741,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2638,Z7026,Z2638,Z2638⟩,⟨Z3671,Z7832,Z3671,Z3671⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1903,Z6079,Z1903,Z1903⟩,⟨Z2834,Z7229,Z2834,Z2834⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u115 115),(R (R Z5224 u86 86) u93 93),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨Z1957,Z6469,Z1957,Z1957⟩,⟨Z2884,Z7285,Z2884,Z2884⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4308 u26 26) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1139 7),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7516,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z4917 u78 78),Z440,Z440⟩,⟨(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32),Z5495,(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u26 26) 28) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6927,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3500,Z7683,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5083 u26 26) u90 90) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),Z5783,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2685 36),Z7071,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4168,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R (R Z5272 u86 86) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),Z6695,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),Z7323,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5380 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2198 43),Z6849,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3323,Z7572,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1585 96),(R Z5560 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2550 121),Z6959,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z7770,Z3547,Z3547⟩⟩,⟨⟨(R u96 Z794 96),Z5142,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u36 Z1823 36),(R Z5844 u115 115),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2740,Z7147,Z2740,Z2740⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4232 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1018 u92 92),(R Z5300 u86 86),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2042 36),Z6742,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7390,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4570 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5404 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2281 76),Z6873,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3378,Z7607,Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z5018 u78 78),Z605,Z605⟩,⟨Z1680,Z5713,Z1680,Z1680⟩,⟨(R (R Z2607 u118 118) u122 122),Z7009,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3609,Z7803,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),Z5176,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1839 36),(R Z5868 u115 115),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u62 Z2783 62),Z7202,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3835⟩⟩,⟨⟨⟨Z194,(R (R Z4283 u26 26) u90 90),Z194,Z194⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5319 u26 26) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2081 u100 100),Z6786,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3048 121),Z7475,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,(R Z4674 u115 115),Z386,Z386⟩,⟨Z1379,Z5457,Z1379,Z1379⟩,⟨(R u111 Z2430 111),Z6896,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3443,Z7637,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z5062 u86 86),Z663,Z663⟩,⟨(R u36 Z1724 36),Z5748,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2669 36),Z7037,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3682,Z7845,Z3682,Z3682⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5201 u26 26) u86 86) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1919,Z6095,Z1919,Z1919⟩,⟨Z2853,Z7246,Z2853,Z2853⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z972 28),(R (R Z5231 u86 86) u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6581,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2899 u64 64),Z7295,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4330,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R (R Z5367 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,Z6816,Z2160,Z2160⟩,⟨(R (R Z3234 u47 47) u64 64),Z7537,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4922 u78 78) u86 86),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1470 u30 30),(R Z5501 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2489 111),Z6934,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3506,Z7706,Z3506,Z3506⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5087 u26 26) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z5788,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨Z2707,Z7076,Z2707,Z2707⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4178,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R Z5276 u86 86),Z993,Z993⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6717,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2940 57),Z7364,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4411 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u32 32),(R (R (R Z5392 u26 26) u90 90) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z583 76),(R Z4965 u78 78),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1597,(R Z5566 u93 93),Z1597,Z1597⟩,⟨Z2566,Z6969,Z2566,Z2566⟩,⟨Z3582,Z7777,Z3582,Z3582⟩⟩,⟨⟨(R u96 Z804 96),Z5147,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u36 Z1827 36),(R Z5854 u115 115),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2757,Z7158,Z2757,Z2757⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4244 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z5304 u86 86) u115 115),Z1023,Z1023⟩,⟨Z2054,Z6753,Z2054,Z2054⟩,⟨Z3018,Z7417,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4588,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R (R Z5408 u26 26) u90 90) u115 115),Z1341,Z1341⟩,⟨Z2295,Z6883,Z2295,Z2295⟩,⟨Z3386,Z7616,Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z5039 u78 78),Z620,Z620⟩,⟨(R u65 Z1695 65),Z5728,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7014,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3620,Z7813,Z3620,Z3620⟩⟩,⟨⟨Z864,Z5182,Z864,Z864⟩,⟨Z1879,Z5872,Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z7209,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4291 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z5323 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u28 Z3091 28),Z7490,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,⟨(R u111 Z2441 111),Z6901,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3452,Z7654,Z3452,Z3452⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5067 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1743,Z5768,Z1743,Z1743⟩,⟨Z2673,Z7055,Z2673,Z2673⟩,Z3710⟩,⟨⟨Z938,(R (R (R Z5205 u26 26) u86 86) u90 90),Z938,Z938⟩,⟨Z1923,Z6249,Z1923,Z1923⟩,⟨Z2860,Z7263,Z2860,Z2860⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z944,(R Z5214 u86 86),Z944,Z944⟩,⟨Z1937,Z6327,Z1937,Z1937⟩,⟨(R Z2874 u115 115),Z7270,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z247,(R (R Z4300 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1100 u30 30),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),Z6800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7497,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4720,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u92 92),Z5472,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u111 Z2451 111),Z6918,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3470,Z7672,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5073 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5776,Z1757,Z1757⟩,⟨(R u36 Z2678 36),Z7061,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z978 28),(R Z5262 u86 86),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),Z6653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z7301,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z314 7),Z4346,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z5372 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6831,Z2177,Z2177⟩,⟨(R u111 Z3257 111),Z7547,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4935 u78 78) u86 86),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1568,(R Z5532 u93 93),Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6940,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7719,Z3522,Z3522⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5100,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5828 u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R (R Z2716 u100 100) u115 115),Z7101,(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4191 u26 26) u86 86) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R Z5290 u86 86),Z1003,Z1003⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z7377,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4540,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1217 96),(R (R Z5397 u26 26) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2248 43),Z6863,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3353,Z7599,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z594 76),(R Z5006 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1640 96),(R Z5581 u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2584,Z6977,Z2584,Z2584⟩,⟨Z3591,Z7786,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),Z5166,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1832 36),Z5859,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7175,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5309 u86 86),Z1046,Z1046⟩,⟨Z2071,Z6762,Z2071,Z2071⟩,⟨(R u57 Z3029 57),Z7461,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4644,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1349 28),(R (R Z5413 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2320 u46 46),Z6888,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5052 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5738 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z7022,Z2634,Z2634⟩,⟨Z3663,Z7826,Z3663,Z3663⟩⟩,⟨⟨(R Z888 u26 26),Z5188,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1899,Z6031,Z1899,Z1899⟩,⟨Z2830,Z7223,Z2830,Z2830⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4053 u78 78) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5219 u86 86),Z964,Z964⟩,⟨(R Z1950 u46 46),Z6425,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,Z7278,Z2878,Z2878⟩⟩,⟨⟨Z269,(R (R Z4305 u26 26) u90 90),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5335 u26 26) u90 90) u93 93) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7508,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4907 u78 78) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),Z5492,(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u26 26) 28) u32 32)⟩,⟨Z2472,Z6924,Z2472,Z2472⟩,⟨Z3489,Z7677,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5080 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u100 100),(R Z5780 u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2682 36),Z7068,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5267 u86 86),Z982,Z982⟩,⟨(R u7 Z1996 7),Z6683,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7314,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4356,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5377 u26 26) u90 90) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6835,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3319,Z7562,Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4946 u26 26) u78 78) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1578 u32 32),(R Z5540 u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u121 Z2538 121),Z6953,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z7728,Z3534,Z3534⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5113 u93 93),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u36 Z1820 36),(R Z5838 u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2722,Z7139,Z2722,Z2722⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4214 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1012,(R Z5296 u86 86),Z1012,Z1012⟩,⟨(R u36 Z2035 36),Z6733,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2961 121),Z7384,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4564,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1228 96),(R (R Z5401 u26 26) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u36 Z2256 36),Z6868,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3373,Z7604,Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5014 u78 78),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u1 Z1663 1),Z5710,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2590,Z6988,Z2590,Z2590⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),Z5172,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1836 36),(R Z5864 u115 115),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2777 62),Z7190,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4274 u26 26) u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z6774,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3033 57),Z7468,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4654 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5417 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2339,Z6893,Z2339,Z2339⟩,⟨Z3427,Z7628,Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R (R Z5057 u26 26) u86 86) u90 90),Z653,Z653⟩,⟨Z1717,Z5742,Z1717,Z1717⟩,⟨Z2666,Z7029,Z2666,Z2666⟩,⟨Z3672,Z7833,Z3672,Z3672⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R (R Z5197 u26 26) u86 86) u90 90),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1905,Z6081,Z1905,Z1905⟩,⟨Z2836,Z7232,Z2836,Z2836⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u115 115),(R (R Z5227 u86 86) u93 93),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1963,Z6471,Z1963,Z1963⟩,⟨Z2885,Z7286,Z2885,Z2885⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4309 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6812,Z2145,Z2145⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨Z447,(R Z4918 u78 78),Z447,Z447⟩,⟨Z1461,Z5497,Z1461,Z1461⟩,⟨(R (R Z2480 u46 46) u64 64),Z6928,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5084 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R u36 Z2686 36),Z7073,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z988 28),(R Z5273 u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6713,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2936 57),Z7326,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4392 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R (R Z5381 u26 26) u90 90),Z1177,Z1177⟩,⟨(R (R u43 Z2210 43) u47 47),Z6850,(R (R u43 Z2210 43) u47 47),(R (R u43 Z2210 43) u47 47)⟩,⟨Z3325,Z7574,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u96 Z1586 96),(R Z5563 u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 Z2551 121),Z6963,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3548,Z7771,Z3548,Z3548⟩⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5143 u115 115),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u36 Z1824 36),(R Z5845 u115 115),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2741,Z7152,Z2741,Z2741⟩,Z3787⟩⟩,⟨⟨⟨Z87,(R (R Z4234 u86 86) u115 115),Z87,Z87⟩,⟨Z1019,(R Z5301 u86 86),Z1019,Z1019⟩,⟨Z2044,Z6743,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7393,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4576,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5405 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2284 76),Z6874,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3382,Z7612,Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z5019 u78 78),Z609,Z609⟩,⟨(R u65 Z1689 65),Z5714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7010,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3610,Z7804,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),(R Z5178 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1842 36),Z5869,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u62 Z2786 62),Z7203,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4284 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5320 u26 26) u90 90),Z1077,Z1077⟩,⟨(R Z2082 u100 100),Z6787,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z3057 121),Z7478,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4676 u115 115),Z387,Z387⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u111 Z2431 111),Z6897,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3445,Z7639,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5063 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1726 36),Z5750,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2670,Z7041,Z2670,Z2670⟩,⟨Z3696,Z7848,Z3696,Z3696⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1920,Z6149,Z1920,Z1920⟩,⟨Z2854,Z7258,Z2854,Z2854⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4120 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R Z5232 u86 86) u93 93),Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z6611,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2900 u64 64),Z7296,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4332,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5368 u26 26) u90 90) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),Z6818,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3237 u47 47),Z7539,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1472 u30 30),Z5504,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2498,Z6935,Z2498,Z2498⟩,⟨Z3509,Z7707,Z3509,Z3509⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5088 u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1777,Z5822,Z1777,Z1777⟩,⟨Z2710,Z7077,Z2710,Z2710⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4179,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z5285 u86 86),Z997,Z997⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),Z7370,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4516,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R (R Z5393 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u43 Z2243 43),Z6857,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4971 u78 78) u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1598,(R Z5571 u93 93),Z1598,Z1598⟩,⟨Z2570,Z6970,Z2570,Z2570⟩,⟨Z3583,Z7780,Z3583,Z3583⟩⟩,⟨⟨Z811,Z5151,Z811,Z811⟩,⟨(R u36 Z1828 36),(R Z5855 u115 115),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2758,Z7165,Z2758,Z2758⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4252 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R Z5305 u86 86) u115 115),Z1025,Z1025⟩,⟨Z2058,Z6756,Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z7421,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4624,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1343 28),(R (R (R Z5409 u26 26) u90 90) u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2313,Z6884,Z2313,Z2313⟩,⟨Z3388,Z7617,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z5040 u78 78),Z621,Z621⟩,⟨(R u65 Z1698 65),Z5729,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7016,Z2619,Z2619⟩,⟨Z3627,Z7818,Z3627,Z3627⟩⟩,⟨⟨Z871,(R Z5184 u115 115),Z871,Z871⟩,⟨Z1893,Z6005,Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z7216,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4292 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1083,(R (R Z5324 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u57 Z2091 57),Z6794,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3092 u64 64),Z7492,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4694 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1387,Z5463,Z1387,Z1387⟩,⟨(R u111 Z2443 111),Z6903,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3455,Z7661,Z3455,Z3455⟩⟩,⟨⟨Z705,(R (R Z5068 u86 86) u115 115),Z705,Z705⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨(R u36 Z2674 36),Z7056,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3712⟩,⟨⟨Z940,(R (R (R Z5206 u26 26) u86 86) u90 90),Z940,Z940⟩,⟨Z1924,Z6269,Z1924,Z1924⟩,⟨Z2865,Z7264,Z2865,Z2865⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36780 ok36780)
