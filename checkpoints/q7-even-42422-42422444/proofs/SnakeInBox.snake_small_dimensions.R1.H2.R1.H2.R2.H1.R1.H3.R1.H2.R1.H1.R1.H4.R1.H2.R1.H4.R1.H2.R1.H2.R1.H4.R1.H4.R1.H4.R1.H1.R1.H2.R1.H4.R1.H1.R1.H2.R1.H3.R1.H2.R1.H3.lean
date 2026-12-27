import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7305703380186586021930) (lf 57349)) (node (lf 990879889489035404) (lf 8855247886883911794712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535388921925) (lf 9150548943038434689100) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 7969669054559328321544) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 7046750217) (lf 7527082315773431414812) (lf 7046750217) (lf 7046750217)) (node (lf 1728595) (lf 123152013983834) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 5682263784414951669772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 94567060504620) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8855247897879028072492) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1130525561656688652) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 7969732111551181389844) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910025) (lf 117657073172566) (lf 1677910025) (lf 1677910025)) (node (lf 11953940561512599404548) (lf 8855392017465150701620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690051161) (lf 1130531060959739942) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227927) (lf 8560054946807259938842) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3473755) (lf 8781623053369664536624) (lf 1597573)) (node (lf 123705863938201) (lf 8855355973274968883224) (lf 123705863938201) (lf 123705863938201)) (node (lf 8707854107422429315212) (lf 9150621000632472748108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642341) (lf 7969714090555602108424) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479093893) (lf 810731505138958360) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 1116978477548388380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974726246480931749908) (lf 1080987063388242016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464107209818288) (lf 7231799293808627335180) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46732801155093) (lf 1008905281637974068) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466535) (lf 954857685714108460) (lf 1466535) (lf 1466535)) (node (lf 136904298930389) (lf 1130494776001740822) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 6051252714582900473878) (lf 2105565) (lf 2105565))) (node (node (lf 88520954912905) (lf 126450683117579) (lf 88520954912905) (lf 88520954912905)) (node (lf 14430036163) (lf 1008905279691817012) (lf 14430036163) (lf 14430036163)) (node (lf 123710025113761) (lf 1130534360165761072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 8560226083593100328986) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 8560226107782356140102) (lf 1409392645)) (node (lf 11476983971) (lf 9150548914451132366872) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 7315742821) (lf 8560036922513145774088) (lf 7315742821) (lf 7315742821))) (node (node (lf 647215) (lf 1080947482513244184) (lf 647215) (lf 647215)) (node (lf 90673421238057828838834188) (lf 8855392004271011168284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 1117024657037197418) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 8560009903114404757516) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 136348502523962) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414163272303001626) (lf 1080958476085919788) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12765561280206010400794) (lf 1130512368456482842) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 6641530511643681980440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15637995657) (lf 1080976068271767610) (lf 15637995657) (lf 15637995657)) (node (lf 6913024067) (lf 1130534362313244752) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 7674737335355692335136) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3391859) (lf 8781623070961850581072) (lf 73735)) (node (lf 94569074278532) (lf 8855473066865280729112) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396716473473078755344) (lf 117654858448982) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584211023) (lf 7674737322161552801800) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 1035913683047514123) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1080949679992897564) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 1130531058946473992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8781695091172493295628) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 1008922874092453972) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 1116991671687921716) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 1130534359092019232) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 8560262110191096102934) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 774702704831594520) (lf 51129505521677) (lf 51129505521677)) (node (lf 1044953874766004360) (lf 1080987063388209210) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 57731273252903) (lf 5682263782215928414216) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227975) (lf 6494019617145101828134) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 8781541985277836836906) (lf 548869)) (node (lf 2080595991) (lf 963853888912834584) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 1117004865827717196) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 6125012661583527231496) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 303113) (lf 8264952078723155656732) (lf 303113) (lf 303113)) (node (lf 14430150867) (lf 1117015860944044122) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074449) (lf 6272559594774731063308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1035922479140782124) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987481624) (lf 1130488178797658132) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1121531563521933528) (lf 7969786154746709934100) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214797333) (lf 1117010364661170262) (lf 2214797333) (lf 2214797333)) (node (lf 14295867589) (lf 963869283015376948) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018337) (lf 1130514568553513002) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 8191147086930162090010) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3375457) (lf 7969903274725300846660) (lf 1204363)) (node (lf 10805780625) (lf 8265096191712208519192) (lf 10805780625) (lf 10805780625)) (node (lf 5436465223) (lf 963886874530332756) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803303) (lf 6493992579054663139336) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046280383705464964) (lf 954846693215076376) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 8265060165114212745244) (lf 94569476931722) (lf 94569476931722)) (node (lf 117112149942421) (lf 9150621011627589025888) (lf 117112149942421) (lf 117112149942421)) (node (lf 974931) (lf 8559964867118130970636) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 1035926879402246196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023591) (lf 963864884968865836) (lf 2023591) (lf 2023591)) (node (lf 136903762026649) (lf 1130514567211335702) (lf 136903762026649) (lf 136903762026649)) (node (lf 1153058959936815324) (lf 8191075027137100775446) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 720660063086346376) (lf 136348502524004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503909063) (lf 98963160858676) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397716005191888) (lf 1130517868967493702) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 8781623041275036631066) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 8781623065464292442182) (lf 9463472261)) (node (lf 15235113123) (lf 1080947480969560088) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 1035944469373681748) (lf 14966972615) (lf 14966972615)) (node (lf 7584194637) (lf 7453250292487068925960) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695889) (lf 774704907143184412) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 963856089278496796) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 1130488177992351752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 6494001588452941152268) (lf 2056371) (lf 2056371))) (node (node (lf 117110136348821) (lf 112159514902604) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 1080958476085968940) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 1130525562596212762) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 7453376400973216923670) (lf 3285391) (lf 3285391))) (node (node (lf 10470252682) (lf 7895909108658213191704) (lf 10470252682) (lf 10470252682)) (node (lf 15638143173) (lf 116554944118842) (lf 15638143173) (lf 15638143173)) (node (lf 126459072495778) (lf 1130531064717836382) (lf 126459072495778) (lf 126459072495778)) (node (lf 3359035) (lf 8191291205416773091360) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3408249) (lf 8781695132953935151192) (lf 1122439)) (node (lf 6912598055) (lf 9150666008041444212760) (lf 6912598055) (lf 6912598055)) (node (lf 16174948559) (lf 1008923971389489238) (lf 16174948559) (lf 16174948559)) (node (lf 7449960495) (lf 8781541966586139164680) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715085) (lf 1080949681804935196) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061472918) (lf 1130484879725854732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974951) (lf 7969669061156398088212) (lf 974951) (lf 974951))) (node (node (lf 118207768879251) (lf 116557561544788) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 8265060178308352278580) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 1130512369127571492) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 6493974574551758274586) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736230924) (lf 774702705905336344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979623499) (lf 136347495727162) (lf 58829979623499) (lf 58829979623499)) (node (lf 61029808136231) (lf 7305577260705321746440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7674638259462424887334) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3490135) (lf 7674737344151785357360) (lf 548875)) (node (lf 53328528777241) (lf 1035911484024504344) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 8855446073854818779212) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 7969687068957837836296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 83571943604235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046832137) (lf 8855247889082935050268) (lf 7046832137) (lf 7046832137)) (node (lf 14430134419) (lf 136347495727194) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 7453151215494289850380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 918833289358835764) (lf 14161207443) (lf 14161207443)) (node (lf 4094074901) (lf 7896125292435443646508) (lf 4094074901) (lf 4094074901)) (node (lf 119311441764505) (lf 1130496974890811412) (lf 119311441764505) (lf 119311441764505)) (node (lf 892989) (lf 7674755343157132083220) (lf 892989) (lf 892989))) (node (node (lf 48930482233353) (lf 9329000538) (lf 48930482233353) (lf 48930482233353)) (node (lf 954875284410613892) (lf 9150548929844295155764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600517712) (lf 1130534359763107882) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8781623064364780814404) (lf 1597587)) (node (lf 1008894837687255184) (lf 8855392002071987912728) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6375989323) (lf 963886875604074580) (lf 6375989323) (lf 6375989323)) (node (lf 136355549880550) (lf 8781388844198808289288) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 253969) (lf 1008889888475185176) (lf 253969) (lf 253969)) (node (lf 33538393350187) (lf 8855355975473992138780) (lf 33538393350187) (lf 33538393350187)) (node (lf 9002984002601856041108) (lf 126450951569508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13651122103079349665842) (lf 7674539165976971395084) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108257235091) (lf 1116991672695062580) (lf 117108257235091) (lf 117108257235091)) (node (lf 434201) (lf 94565114265644) (lf 434201) (lf 434201)) (node (lf 16711884953) (lf 1130531059885998102) (lf 16711884953) (lf 16711884953)) (node (lf 25636487262) (lf 8560027923010472411158) (lf 25636487262) (lf 25636487262))) (node (node (lf 972865490711117960) (lf 1080990361923141643) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14027382981) (lf 8855473082258443518004) (lf 14027382981) (lf 14027382981)) (node (lf 9445746397715736690848) (lf 1130534361642156102) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391789) (lf 8191093047033168429088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8191291228506517274698) (lf 10000375941)) (node (lf 3557138469) (lf 1008889886529028120) (lf 3557138469) (lf 3557138469)) (node (lf 1712209) (lf 1035944469642133588) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 7453277314084833198088) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 918820095219302428) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 1035913683048022044) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 1130496974085505032) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 7674737324360576057356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309074) (lf 112159515033676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094009373) (lf 954862082686664756) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130496975696117792) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 7674755344256643710998) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 8486204919017992585240) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564335753) (lf 117653784674362) (lf 14564335753) (lf 14564335753)) (node (lf 107598678076773038304280644) (lf 5460866824533992112136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 8781695102167609573408) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 3288653861) (lf 7895981168451274506268) (lf 3288653861) (lf 3288653861)) (node (lf 14027432081) (lf 117654858530902) (lf 14027432081) (lf 14027432081)) (node (lf 131957436235982) (lf 8560199052099731406856) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 810742494819418156) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 6051252713483388846100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 117656804606038) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 8855355988668131672116) (lf 15235342531) (lf 15235342531)) (node (lf 6376087639) (lf 1130534359360454692) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 8781370839695903424538) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 7527082313574408159256) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 131948912394298) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777123) (lf 5903633718300100444168) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391821) (lf 8781442903887011250214) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 7969930285327948841008) (lf 1106053)) (node (lf 10625756950164884652048) (lf 918817892907712536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8707854109071898132676) (lf 1080976068271964236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047274597) (lf 6051252706886319079432) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293082253) (lf 702645113813434392) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827026571307) (lf 85768618328092) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 136347495776346) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419117745) (lf 8559955859918876213260) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 963869285364187188) (lf 1220629) (lf 1220629)) (node (lf 134152566751396) (lf 9150503889449974857772) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885015) (lf 1130534358286712852) (lf 16711885015) (lf 16711885015)) (node (lf 2056429) (lf 7674539171474529533974) (lf 2056429) (lf 2056429))) (node (node (lf 84122774184073) (lf 1035951066443415563) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736550504384708614) (lf 1080962874132348980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025212113) (lf 1130517867491098672) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 8781541976481743814682) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 3457381) (lf 8560199086184591867974) (lf 872488965)) (node (lf 11208532131) (lf 963853889852588056) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 116554944168020) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535475754) (lf 7453232278088559411208) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 385035) (lf 1035911486239457304) (lf 385035) (lf 385035)) (node (lf 33538393350181) (lf 8265096193911231774748) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 136347495776356) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251))) (node (node (lf 86321931657349) (lf 123154631229498) (lf 86321931657349) (lf 86321931657349)) (node (lf 171531867422744) (lf 8855446056262632734764) (lf 171531867422744) (lf 171531867422744)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952545) (lf 8560054944608236683286) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 131950724382826) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564335815) (lf 9150666023434607001652) (lf 14564335815) (lf 14564335815)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 8781442900588476366880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 8781623067663315697738) (lf 13221666949)) (node (lf 99517413499043) (lf 83569998069784) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396644407632502292496) (lf 1117009263874359380) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1957999) (lf 8781442887394336833544) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 85771235835932) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907596) (lf 8486511165991677591580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976631447) (lf 1130517864806744072) (lf 122609976631447) (lf 122609976631447)) (node (lf 958517) (lf 8560226075896518934540) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 963886877550231636) (lf 1237015) (lf 1237015)) (node (lf 2105505) (lf 98962757861428) (lf 2105505) (lf 2105505)) (node (lf 15101305045) (lf 1130517866417356832) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8191291199919214952470) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 774702702684110872) (lf 33537051025421) (lf 33537051025421)) (node (lf 972891882010476680) (lf 1117010363385823290) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 107598678076773038304034852) (lf 7674476113383164837896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178821) (lf 8560036937906308562980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 684626317392527492) (lf 3391869) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288653833) (lf 8486276978811053899804) (lf 3288653833) (lf 3288653833)) (node (lf 16175079633) (lf 9150621006130030886998) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 8560289124092278980616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 94567328596012) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 810742496966901804) (lf 16174686353) (lf 16174686353)) (node (lf 66526426882073) (lf 1130512367516958732) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023639) (lf 6272631656766815633428) (lf 2023639) (lf 2023639))) (node (node (lf 48929945346069) (lf 117657073123414) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 15034212558) (lf 1130514568285077542) (lf 15034212558) (lf 15034212558)) (node (lf 3195157) (lf 7305676349792728727578) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 8264952076524132401176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113263389532298) (lf 8265096220299510841420) (lf 113263389532298) (lf 113263389532298)) (node (lf 135805324288167) (lf 7231799291609604079624) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244369) (lf 8560199068592405823526) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7305793452179133595690) (lf 90117)) (node (lf 2214846491) (lf 9150395792063801491480) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 1008918473160212556) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 8191029983444245594120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 401445) (lf 7822230220953321111580) (lf 401445) (lf 401445)) (node (lf 5839167571) (lf 1035951066443415642) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 5903624713299868942348) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 94567328940076) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987498068) (lf 1130531059214909452) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854497302812360920) (lf 8191093040436098662420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48929945346057) (lf 1080981567373705302) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758931139) (lf 9150539922645040398388) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051153) (lf 1130534359494672422) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3490139) (lf 8781695110963702595632) (lf 1204359)) (node (lf 10805813393) (lf 9150503878454858579992) (lf 10805813393) (lf 10805813393)) (node (lf 8707854109071898083468) (lf 1080976068272013388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161893) (lf 8191075019440519381000) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552966797) (lf 83572212318232) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 7822338307344378200092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726248130400518164) (lf 1117015860944076896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464106941382832) (lf 7305586270103599759372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801187861) (lf 1008905281906409524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466519) (lf 954857686116761644) (lf 1466519) (lf 1466519)) (node (lf 123709622493337) (lf 1130496975025029142) (lf 123709622493337) (lf 123709622493337)) (node (lf 2007277) (lf 7305631311597431685142) (lf 2007277) (lf 2007277))) (node (node (lf 119307817394325) (lf 9329000548) (lf 119307817394325) (lf 119307817394325)) (node (lf 15503777987) (lf 8855446060660679245876) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 1130525565414785092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 8781587012478017601562) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 8781587036667273412678) (lf 4630618117)) (node (lf 12013854883) (lf 1008889885857890328) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 1008922871877861460) (lf 13893198023) (lf 13893198023)) (node (lf 7315742797) (lf 8781397851398063046664) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723245044590002182) (lf 1080947482781679640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90673421238059478307602444) (lf 9150539909450900865052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 138004682154094) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8781370831999322030092) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 136348770959418) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414163272302936090) (lf 1116987273641754668) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1810525) (lf 1130514567479771162) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 7453367393773962166294) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957988797898440714) (lf 702645108646051864) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14564335813) (lf 1117004865827602490) (lf 14564335813) (lf 14564335813)) (node (lf 6913024035) (lf 1130525566756962392) (lf 6913024035) (lf 6913024035)) (node (lf 3178809) (lf 8560181050895361425440) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3424627) (lf 8781650092559614853200) (lf 188423)) (node (lf 98967120789636) (lf 9150620972045170425880) (lf 98967120789636) (lf 98967120789636)) (node (lf 14027448525) (lf 1080981565830021206) (lf 14027448525) (lf 14027448525)) (node (lf 7584210991) (lf 7969885227341442498568) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 1035913685531148316) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 1116978477548732444) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 1130534357481406472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991351) (lf 5682272796012252938260) (lf 991351) (lf 991351))) (node (node (lf 10256777031044749778950) (lf 116557561495636) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 5033730115) (lf 7822338320538517733428) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 1130494776941264932) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 8781650060673777647638) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 8264916047727113371672) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 1117015860944044090) (lf 1663051) (lf 1663051)) (node (lf 61029808365639) (lf 5903624711100845686792) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260743) (lf 8560054953404329705510) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3359063) (lf 7969930282029413957674) (lf 548871)) (node (lf 6375596059) (lf 83568923983896) (lf 6375596059) (lf 6375596059)) (node (lf 100344827939109294114947084) (lf 1008918473428697164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8781695141208057757862) (lf 6272586614173472079880) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 860197) (lf 810733701544968220) (lf 860197) (lf 860197)) (node (lf 14295916739) (lf 126450683117658) (lf 14295916739) (lf 14295916739)) (node (lf 132507192074417) (lf 6493920523659648335884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 4094074931) (lf 94565114003500) (lf 4094074931) (lf 4094074931)) (node (lf 123709622509781) (lf 1130491477332590612) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410180968664) (lf 7969876226739257507860) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1677893641) (lf 123154631229530) (lf 1677893641) (lf 1677893641)) (node (lf 13758931077) (lf 8486466143189543338036) (lf 13758931077) (lf 13758931077)) (node (lf 53332689952801) (lf 1130517867088445482) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3408225) (lf 7969930296323065118788) (lf 1335435)) (node (lf 123705863905425) (lf 954846690597830680) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376005711) (lf 8265105231896812109908) (lf 6376005711) (lf 6376005711)) (node (lf 16175145191) (lf 7674584199774221926408) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046286980976582794) (lf 963853892201398296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11476942986) (lf 918820092602056732) (lf 11476942986) (lf 11476942986)) (node (lf 119311307415701) (lf 1080987063388291168) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 1035926877187244043) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023575) (lf 9150548925446248644652) (lf 2023575) (lf 2023575)) (node (lf 16711950553) (lf 1130517865746268182) (lf 16711950553) (lf 16711950553)) (node (lf 210014640652382) (lf 8560009908611962896406) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972865490711134356) (lf 136347495727115) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 127008023044291) (lf 1080962874132430900) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 1130522267014070342) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 8781695098869074690074) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 8781650087062056714310) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1116976278525394968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 116555346903124) (lf 16040714439) (lf 16040714439)) (node (lf 7584194605) (lf 7969759126551875895304) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695883) (lf 810733703893778460) (lf 1695883) (lf 1695883)) (node (lf 130303739125925) (lf 9150548916650155622428) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441748167) (lf 1130491476527284232) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 7305676342096147333132) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 1008918476045942860) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124061) (lf 1116987273641803820) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1130531060154433562) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163))) (node (node (lf 85772310036618) (lf 702645110793535512) (lf 85772310036618) (lf 85772310036618)) (node (lf 14564237449) (lf 116555346772026) (lf 14564237449) (lf 14564237449)) (node (lf 57731139264581) (lf 1130534363252768862) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 8560226086891635212320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132506252353743) (lf 8855446079352376918102) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 7674755336560062316552) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456909) (lf 1116978477548142599) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1080949679992946716) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1130485979237498892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 8191029990041315360788) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 1080980468130512980) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 918833286741590068) (lf 14161584323) (lf 14161584323)) (node (lf 6510338139) (lf 1130514568150859812) (lf 6510338139) (lf 6510338139)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 8855211858086892765208) (lf 88521223397525) (lf 88521223397525)) (node (lf 99739700883462732043010058) (lf 126450951569466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65427854647335) (lf 7969660047360073564168) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 7969786164642314584102) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 7969885249331675054128) (lf 548883)) (node (lf 53328528777233) (lf 1080947480969297944) (lf 53328528777233) (lf 53328528777233)) (node (lf 112713566560397) (lf 9150593979034708475980) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 8191047997842755108872) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 117656804573195) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 860169) (lf 9150395794262824747036) (lf 860169) (lf 860169)) (node (lf 963886882651390098) (lf 126450951569498) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 954862082686615559) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 918828888695078956) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 1130500273425743892) (lf 15101272279) (lf 15101272279)) (node (lf 761917) (lf 8191291198819703324692) (lf 761917) (lf 761917))) (node (node (lf 5972959257) (lf 136348502523994) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 1008905279020679220) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 1130511270421233712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490077) (lf 7674737332057157451802) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3375461) (lf 8781695121958818873412) (lf 1597603)) (node (lf 1335331) (lf 9150539907251877609496) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 8855401042256591503444) (lf 7449731147) (lf 7449731147)) (node (lf 59930564976683) (lf 6272640657369000624136) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 385041) (lf 1008889888743620632) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 1080990361923141732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 99516339626131) (lf 99516339626131)) (node (lf 991285) (lf 1116987273641672748) (lf 991285) (lf 991285)) (node (lf 9150593986187843240088) (lf 1130534358420930582) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018097) (lf 6272640665065582018582) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 14564253893) (lf 9150620987438333214772) (lf 14564253893) (lf 14564253893)) (node (lf 9445746396616225063072) (lf 1130517869235929162) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3440941) (lf 6494001599448057430048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 8560226109981379395658) (lf 11074117765)) (node (lf 6778363941) (lf 8855446045267516456984) (lf 6778363941) (lf 6778363941)) (node (lf 62128917192783) (lf 8855473099850629562452) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 7969786148149640167432) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 85769021243420) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415303) (lf 1130500272620437512) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 8560181039900245147660) (lf 991349) (lf 991349))) (node (node (lf 7822230218758660702340) (lf 1080976070084001868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11658617006051033448476) (lf 963869282075623476) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241820749) (lf 1130500274231050272) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 7969903249436533407766) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 8855139800492854706200) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638077577) (lf 1008923970718318650) (lf 15638077577) (lf 15638077577)) (node (lf 107598678076773038304280612) (lf 5534653800828964536328) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309885) (lf 6494001601647080685604) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 319525) (lf 774704903854850076) (lf 319525) (lf 319525)) (node (lf 132506252353741) (lf 1080981565830103126) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040902862) (lf 8191291192222633558024) (lf 16040902862) (lf 16040902862))) (node (node (lf 14026940553) (lf 810742494416699399) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 7527082324569524437036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603545) (lf 1130494775330652172) (lf 48934106603545) (lf 48934106603545)) (node (lf 2040055) (lf 7969714097152671875092) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 1008923973335646294) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 9150503893848021368884) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 1130496976098770982) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260687) (lf 7231862351899992031258) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 7822230218754297856024) (lf 121506840682645) (lf 121506840682645)) (node (lf 113263389532354) (lf 136347495776314) (lf 113263389532354) (lf 113263389532354)) (node (lf 128108608643239) (lf 6051207670890045292552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490125) (lf 7453376409769309945894) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 8781587024572645507120) (lf 1138821)) (node (lf 10625756950164884619280) (lf 918817893578801176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8117504253868195217548) (lf 1117004865827799116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642343) (lf 6125039683181291503624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479126669) (lf 702645114081869848) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 1035913683047759900) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995510293) (lf 1117024657037197402) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 8781316788803793485836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46732801122323) (lf 963869285632622644) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751380) (lf 7896161321232462676012) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384921) (lf 1130488178931875862) (lf 14564384921) (lf 14564384921)) (node (lf 2056413) (lf 7969687076654419230742) (lf 2056413) (lf 2056413))) (node (node (lf 119307280507029) (lf 1080987064931844192) (lf 119307280507029) (lf 119307280507029)) (node (lf 12027736550504854511622) (lf 1116991671688183860) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025212065) (lf 1130522265537675312) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 7674755346455666966554) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 8781560015069509140550) (lf 1409359877)) (node (lf 11476967587) (lf 8486466127796380549144) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 116555346821204) (lf 14027448523) (lf 14027448523)) (node (lf 13355929156955920744490) (lf 7674593206973476683784) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253959) (lf 1035911484024225803) (lf 253959) (lf 253959)) (node (lf 26941055082509) (lf 954848889621086236) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1117024657037197412) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007219) (lf 7453205258689818394636) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 126450682773515) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064422427) (lf 9150593961442522431532) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625001034) (lf 1130496975293464602) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105585) (lf 7674638250666331865110) (lf 2105585) (lf 2105585))) (node (node (lf 50031738740763) (lf 136348770959466) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027382921) (lf 963882476215304250) (lf 14027382921) (lf 14027382921)) (node (lf 6778806339) (lf 1130522267685158992) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7453367399271520305184) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8781695125257353756746) (lf 13221798021)) (node (lf 99517413499013) (lf 1080947480969642008) (lf 99517413499013) (lf 99517413499013)) (node (lf 12396716465226540220432) (lf 9150666041026793046100) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211051) (lf 7453367386077380771848) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731785) (lf 1008892087498440732) (lf 2214731785) (lf 2214731785)) (node (lf 1062944631225090188) (lf 1008892085552283676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211661586583) (lf 1103500665089097736) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040053) (lf 8781587004781436207116) (lf 2040053) (lf 2040053))) (node (node (lf 47830836387863) (lf 963886877818667092) (lf 47830836387863) (lf 47830836387863)) (node (lf 17248428193) (lf 1035926877187293236) (lf 17248428193) (lf 17248428193)) (node (lf 15101305037) (lf 1130522264463933472) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8560226081394077073430) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 7527046284777389129752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044949476048404616) (lf 123151745499194) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1892455) (lf 7969624018563054534664) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8560081973902582349860) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 7046832167) (lf 774704904928591900) (lf 7046832167) (lf 7046832167)) (node (lf 15101206673) (lf 1080981565830152278) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 8781650052977196253192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 954857688331354156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 131953275011216) (lf 8264952087519248678956) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769429) (lf 1130514566540247052) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 6493992585651732906004) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 1035945571099918422) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042021443) (lf 954862083760619572) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269340878) (lf 1130517866820010022) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227925) (lf 7453250302382673575962) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084564) (lf 810731502521712664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112163810721930) (lf 954875277900152908) (lf 112163810721930) (lf 112163810721930)) (node (lf 128108608413863) (lf 7305586267904576503816) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260753) (lf 8781559997477323096102) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 7674737340853250474026) (lf 155653)) (node (lf 2214846487) (lf 918817891968040984) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 112156897656908) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 8559964864919107715080) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 3288637449) (lf 7896017197248293535772) (lf 3288637449) (lf 3288637449)) (node (lf 6107603027) (lf 123152416637018) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107241) (lf 6051198665889813790732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 94567328989228) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 1008900880973905964) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438565912) (lf 1130534357749841932) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153058410315284712) (lf 6494001592850987663380) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5972893719) (lf 1080981567642140758) (lf 5972893719) (lf 5972893719)) (node (lf 14295802051) (lf 963869282344288308) (lf 14295802051) (lf 14295802051)) (node (lf 53332690051105) (lf 1130500274902138922) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326231) (lf 7674638252865355120666) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3539291) (lf 7674737355146901635140) (lf 1335431)) (node (lf 123705863938193) (lf 7896161310237346398232) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 1117004865827848268) (lf 1695823) (lf 1695823)) (node (lf 8121032805) (lf 8560009900915381501960) (lf 8121032805) (lf 8121032805))) (node (node (lf 6346382602072256233604) (lf 918817896196046872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 94569476931722) (lf 7896125283639350624284) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307530437) (lf 1035951066711900256) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818463007429755056) (lf 7453160222693544607756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46732801122309) (lf 98965107015732) (lf 46732801122309) (lf 46732801122309)) (node (lf 12013854871) (lf 9150539918246993887276) (lf 12013854871) (lf 12013854871)) (node (lf 16711885013) (lf 1130500273559961622) (lf 16711885013) (lf 16711885013)) (node (lf 2007261) (lf 7674566193072293806102) (lf 2007261) (lf 2007261))) (node (node (lf 119307280490633) (lf 131950724382820) (lf 119307280490633) (lf 119307280490633)) (node (lf 14430101703) (lf 9150593965840568942644) (lf 14430101703) (lf 14430101703)) (node (lf 123709890896033) (lf 1130534361507938372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309863) (lf 8191327230915257237530) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 8191327255104513048646) (lf 4630683653)) (node (lf 15235080355) (lf 83569595334680) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 8855446078252865290324) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 6494019600652427411464) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187979) (lf 1116976279532273688) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 963856088204754972) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056419) (lf 8191093036038052151308) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 954875280517398604) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584825526706189451290) (lf 8855473077860397006892) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321755) (lf 1130517866014703642) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 7674728322658879438870) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897410068490) (lf 7526974227183351070744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15638077637) (lf 963886874261880890) (lf 15638077637) (lf 15638077637)) (node (lf 15504007363) (lf 1130531064315183192) (lf 15504007363) (lf 15504007363)) (node (lf 3227961) (lf 7674755349754201849888) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3252619) (lf 8560289168072744091736) (lf 319495)) (node (lf 98967590576260) (lf 1080947480969691160) (lf 98967590576260) (lf 98967590576260)) (node (lf 132505178595533) (lf 1117010363385856086) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449960551) (lf 8191246156226359771144) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 85769020735495) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1035913683316555804) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 666609718516678668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 1035944471588290644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 7896125296833490157620) (lf 5033746499) (lf 5033746499)) (node (lf 1008927826794610844) (lf 1130496975964553252) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195149) (lf 8781695096670051434518) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280076) (lf 774702705502683160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 7114358842) (lf 50033081294923) (lf 50033081294923)) (node (lf 56631493189671) (lf 6051198663690790535176) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 7231916401692590342182) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3408215) (lf 8560262121186212380714) (lf 155659)) (node (lf 6375596055) (lf 1008889885857628184) (lf 6375596055) (lf 6375596055)) (node (lf 100344827939107644646129676) (lf 8486511192379956658252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076843046387410583718) (lf 7305604282303086018568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 401417) (lf 8486313007608072929308) (lf 401417) (lf 401417)) (node (lf 14295916691) (lf 7114358874) (lf 14295916691) (lf 14295916691)) (node (lf 132507191877809) (lf 7231790286609372577804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 98965106671668) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 1116987273641410604) (lf 3557187605) (lf 3557187605)) (node (lf 14564384981) (lf 1130493676355878932) (lf 14564384981) (lf 14564384981)) (node (lf 958525) (lf 8191237155624174780436) (lf 958525) (lf 958525))) (node (node (lf 5972893717) (lf 9328951386) (lf 5972893717) (lf 5972893717)) (node (lf 14295801989) (lf 963869283418030132) (lf 14295801989) (lf 14295801989)) (node (lf 53332555735073) (lf 1130525563669954602) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375389) (lf 7674728324857902694426) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3440993) (lf 8191291225207982391364) (lf 1597579)) (node (lf 15100813465) (lf 8486457120597125791768) (lf 15100813465) (lf 15100813465)) (node (lf 7449747535) (lf 963886875201421396) (lf 7449747535) (lf 7449747535)) (node (lf 16712016103) (lf 8191093033839028895752) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046286980775231620) (lf 963853892469833752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 8486421093999130017820) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406084) (lf 1117015860944126048) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059))) (node (node (lf 86321931657363) (lf 98965107064884) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577257623) (lf 1008900880974168108) (lf 16577257623) (lf 16577257623)) (node (lf 15101272217) (lf 1130522263792844822) (lf 15101272217) (lf 15101272217)) (node (lf 25636552814) (lf 8781370837496880168982) (lf 25636552814) (lf 25636552814))) (node (node (lf 972861642219094152) (lf 136348770959460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127008023109831) (lf 1116991671688265780) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005191840) (lf 1130525565549002822) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 6125057710773940551712) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 8781695123058330501190) (lf 11074084997)) (node (lf 1351717) (lf 1008889886126374936) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 1080980466318475348) (lf 16040845519) (lf 16040845519)) (node (lf 7315693645) (lf 8191120055436793167880) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695879) (lf 810733704162213916) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1008892084881145884) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441748119) (lf 1130493675550572552) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 112159514984524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 9150666019036560490540) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130534358689366042) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 7969885235038023893014) (lf 3326211) (lf 3326211))) (node (node (lf 10403070090) (lf 8264843990133075312664) (lf 10403070090) (lf 10403070090)) (node (lf 15637979273) (lf 1080980466318344250) (lf 15637979273) (lf 15637979273)) (node (lf 59930430971973) (lf 1103512766159634536) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473723) (lf 8781587015776552484896) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 774704901707366428) (lf 15503515811) (lf 15503515811)) (node (lf 15101206733) (lf 9150593984532266614870) (lf 15101206733) (lf 15101206733)) (node (lf 16108085478) (lf 7969903241739952013320) (lf 16108085478) (lf 16108085478))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 1116978477548781596) (lf 3288719405) (lf 3288719405)) (node (lf 1777753) (lf 1130488178260787212) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 6051225691885624573972) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 1117009264881107028) (lf 14429642899) (lf 14429642899)) (node (lf 15235326147) (lf 8486421107193269551156) (lf 15235326147) (lf 15235326147)) (node (lf 6510338135) (lf 1130517866685792292) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 8191075029336124031002) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 9150359763266782461976) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291179273090748661770) (lf 1080990361923141690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118798886) (lf 8191020976244990836744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260747) (lf 8191147093527231856678) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 8191246178216592326704) (lf 548899)) (node (lf 10625473221738958618640) (lf 1116976278525132824) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130306155323589) (lf 1035940071327170636) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243941) (lf 8559982879317617229832) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 126452897726475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920940892388130586632) (lf 85767947239452) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1744981) (lf 1080990361923141722) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 7969660049559096819724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 918828889097732140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930391) (lf 1103500665894404116) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711431637323710524) (lf 8191327227616722354196) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5972893705) (lf 136348770959450) (lf 5972893705) (lf 5972893705)) (node (lf 12027664488512300269574) (lf 98962758123572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738600452128) (lf 1130512369932877872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 7969885237237047148570) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7674755370644922777670) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 963853889181499416) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 6494001586253917896712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 83571944226840) (lf 647185) (lf 647185)) (node (lf 33538124898341) (lf 7896161312436369653788) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002018649834291348) (lf 1117019159478976612) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056437) (lf 6051252709085342334988) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 112159514787898) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606745) (lf 1008900881242652716) (lf 8120606745) (lf 8120606745)) (node (lf 51133398212635) (lf 1130491477735243802) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 8191102048734865047574) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029859676187) (lf 1117019159478976523) (lf 50029859676187) (lf 50029859676187)) (node (lf 15637995717) (lf 1080962874132480052) (lf 15637995717) (lf 15637995717)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7305703374689027883040) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 8781587038866296668234) (lf 13221601413)) (node (lf 6778429477) (lf 9150593950447406153752) (lf 6778429477) (lf 6778429477)) (node (lf 62128917192781) (lf 9150621005030519259220) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8191147077034557440008) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 954848892238331932) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 1116978477548650524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 1130512367248523272) (lf 135804250415255) (lf 135804250415255)) (node (lf 958565) (lf 8781541968785162420236) (lf 958565) (lf 958565))) (node (node (lf 7822230220957683957892) (lf 1117004866834595916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450145) (lf 98962086772788) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 1130512368859136032) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8560199059796312801302) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477275) (lf 9150287705672744402968) (lf 33537319477275) (lf 33537319477275)) (node (lf 15638143113) (lf 117654455763002) (lf 15638143113) (lf 15638143113)) (node (lf 107598678058756990325784612) (lf 7231754255613330292744) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 7674593222366639472676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 2617548809) (lf 8264916049926136627228) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556881) (lf 1117010363385938006) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 8191327221019652587528) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 810742499986800684) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 7822230229749414133804) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769431) (lf 1130496974353940492) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 8191075026037589147668) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1008923970718318603) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 7896161325630509187124) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340878) (lf 1130500274633703462) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293455) (lf 8560027925209495666714) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 7896017195049270280216) (lf 121506840682637) (lf 121506840682637)) (node (lf 927853687049044106) (lf 1117024657037197370) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777095) (lf 6124994647185017716744) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178833) (lf 8191246172719034187814) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8191327243009885143088) (lf 1204357)) (node (lf 10625756950164750401552) (lf 8486421091800106762264) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707800064226900869260) (lf 1035940071595622476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161895) (lf 6493974564656153624584) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552868493) (lf 774702708119928856) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831894059) (lf 85769020981276) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726248130400632900) (lf 1035951066443448416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 5903633720499123699724) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 29139004497941) (lf 98965106933812) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 954857685043019820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043033) (lf 1130491477466808342) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105589) (lf 8559982887014198624278) (lf 2105589) (lf 2105589))) (node (node (lf 88520954929289) (lf 1117015861950873696) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217821735768159698950) (lf 1008905279289163828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 1130525564072607792) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 7969930273233320935450) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 7969930297422576746566) (lf 2483101701)) (node (lf 12013838499) (lf 963853890255241240) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 1117009263874228308) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 7969741112153366380552) (lf 1941613) (lf 1941613))) (node (node (lf 385055) (lf 83571944275992) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 8486457122796149047324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1117019159479009382) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 7674566187574735667212) (lf 2056439) (lf 2056439))) (node (node (lf 117108525703317) (lf 9329000506) (lf 117108525703317) (lf 117108525703317)) (node (lf 32439015923739) (lf 1035922479141126188) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287955625000986) (lf 1130500273828397082) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105569) (lf 8191147084731138834454) (lf 2105569) (lf 2105569))) (node (node (lf 50031738707987) (lf 1117024658312331376) (lf 50031738707987) (lf 50031738707987)) (node (lf 15638143175) (lf 1035940071326974010) (lf 15638143175) (lf 15638143175)) (node (lf 6778806307) (lf 1130525566220091472) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 7674728328156437577760) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 8191327260602071187536) (lf 7231862348606289805445)) (node (lf 810742502000967812) (lf 1116976278525476888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 101553901350691461298487312) (lf 1008923970718351446) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211047) (lf 7674728314962298044424) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473609) (lf 1008892087766876188) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 9150593952646429409308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804653068487) (lf 1130522262853320712) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007253) (lf 8560262104693537964044) (lf 2007253) (lf 2007253))) (node (node (lf 10256524826167014998022) (lf 116557561413716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 17181311136) (lf 98963160514612) (lf 17181311136) (lf 17181311136)) (node (lf 15101304989) (lf 1130525562998865952) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 8781587010278994346006) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477269) (lf 7822194189957278826520) (lf 33537319477269) (lf 33537319477269)) (node (lf 1044953874094915720) (lf 123152013983802) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029942616135) (lf 8190984947447971807240) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162439) (lf 8191291207615796346916) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 319497) (lf 9150359765465805717532) (lf 319497) (lf 319497)) (node (lf 16174948497) (lf 1117010363385987158) (lf 16174948497) (lf 16174948497)) (node (lf 62129454063665) (lf 8781695088973470040072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 963864887586111532) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 810742497637990444) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1130517865075179532) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147481) (lf 7305649324896429572116) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214797335) (lf 1035945568885194763) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 8486457135990288580660) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967029966) (lf 1130522264866586662) (lf 14967029966) (lf 14967029966)) (node (lf 3162391) (lf 7674611231267590848538) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084556) (lf 8486313005409049673752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113263322349706) (lf 8855392030659290234956) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 8191327237512327004198) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 7969885246033140170794) (lf 286725)) (node (lf 6375612447) (lf 954846689523875864) (lf 6375612447) (lf 6375612447)) (node (lf 59928820162629) (lf 112157300310092) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394310) (lf 8781325793804024987656) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 7046832165) (lf 810733700873879580) (lf 7046832165) (lf 7046832165)) (node (lf 6107619411) (lf 1080987063388209242) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 6124985642184786214924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 1116987273641295879) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 94564711350316) (lf 1466515) (lf 1466515)) (node (lf 12691900403601495457816) (lf 1130485979774369812) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1153058410315284696) (lf 7969741118750436147220) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 18143619751945) (lf 1117010364392734806) (lf 18143619751945) (lf 18143619751945)) (node (lf 117111747289283) (lf 8265105214304626065460) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 1130512369530224682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7969786158045244817434) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3318163) (lf 8781541999571487998020) (lf 1597575)) (node (lf 15100813469) (lf 954846689926742040) (lf 15100813469) (lf 15100813469)) (node (lf 5436465227) (lf 9150666036628746534988) (lf 5436465227) (lf 5436465227)) (node (lf 8121098345) (lf 6125057697579801018376) (lf 8121098345) (lf 8121098345))) (node (node (lf 7526974222789667537028) (lf 954846692946640920) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11544125578) (lf 918820091930968092) (lf 11544125578) (lf 11544125578)) (node (lf 121510330785941) (lf 8855473106447699329120) (lf 121510330785941) (lf 121510330785941)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 98965375451188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1368215) (lf 8265105209906579554348) (lf 1368215) (lf 1368215)) (node (lf 14564368537) (lf 1130512368188047382) (lf 14564368537) (lf 14564368537)) (node (lf 1941725) (lf 7969714098252183502870) (lf 1941725) (lf 1941725))) (node (node (lf 119307817394313) (lf 136347495727111) (lf 119307817394313) (lf 119307817394313)) (node (lf 15503843527) (lf 1035926877187637300) (lf 15503843527) (lf 15503843527)) (node (lf 141302345375905) (lf 1130514570432561222) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408169) (lf 8560262112390119358490) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 8560262136579375169606) (lf 4630814725)) (node (lf 12013887651) (lf 83569997987864) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 7305676339897124077576) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187975) (lf 1116976279800709144) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8265105201110486532124) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 8560027917512914272268) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 963882479772155980) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124085) (lf 9150620983040286703660) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1130522264061280282) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619))) (node (node (lf 85772310036618) (lf 7822122132363240767512) (lf 85772310036618) (lf 85772310036618)) (node (lf 14027366537) (lf 1008922871206674490) (lf 14027366537) (lf 14027366537)) (node (lf 15504007331) (lf 1130534362850115672) (lf 15504007331) (lf 15504007331)) (node (lf 3277113) (lf 8781559994178788212768) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3375481) (lf 8781650096957661364312) (lf 581639)) (node (lf 1368103) (lf 1116976278525526040) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 1008923970986836054) (lf 15101206735) (lf 15101206735)) (node (lf 7449960527) (lf 8560181037701221892104) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 85771235967004) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8855473069064303984668) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 1103463281961631756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 6051207677487115059220) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 1035944469373550603) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 918833286070501428) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 8486276976612030644248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 50032947060803) (lf 131948912345146) (lf 50032947060803) (lf 50032947060803)) (node (lf 65428391780423) (lf 6124985639985762959368) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342663) (lf 7453277330577507614758) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 8781695107665167712298) (lf 286731)) (node (lf 1318945) (lf 83569595072536) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 1008918473831350348) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 7453178234893030866952) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 860209) (lf 810733701947621404) (lf 860209) (lf 860209)) (node (lf 14430134467) (lf 131948912345178) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 7305577262904345001996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 98965375107124) (lf 12013723795) (lf 12013723795)) (node (lf 4094074917) (lf 7822338316140471222316) (lf 4094074917) (lf 4094074917)) (node (lf 136903762043093) (lf 1130494775867523092) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 8191246162823429537812) (lf 893021) (lf 893021))) (node (node (lf 2214797321) (lf 126450683035659) (lf 2214797321) (lf 2214797321)) (node (lf 117111747289221) (lf 8855401024664405458996) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 1130531061228175402) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391773) (lf 8781532969282489057306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3490145) (lf 8781587035567761784900) (lf 1335443)) (node (lf 15100813457) (lf 954846691000483864) (lf 15100813457) (lf 15100813457)) (node (lf 5302214727) (lf 8486466160781729382484) (lf 5302214727) (lf 5302214727)) (node (lf 16712081641) (lf 8560027915313891016712) (lf 16712081641) (lf 16712081641))) (node (node (lf 139271) (lf 83572212580376) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 918820093004709916) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406036) (lf 9150666047623862812768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 98965375500340) (lf 99516071190675) (lf 99516071190675)) (node (lf 135251876954262) (lf 94564711612460) (lf 135251876954262) (lf 135251876954262)) (node (lf 136904298930329) (lf 1130525562327777302) (lf 136904298930329) (lf 136904298930329)) (node (lf 25636552798) (lf 6125057705276382412822) (lf 25636552798) (lf 25636552798))) (node (node (lf 972865490711134344) (lf 126450951569419) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8486466157489704943750) (lf 1035926877456089140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397716005126304) (lf 1130531063107223622) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375405) (lf 7674584212968361459744) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 7969930299621600002122) (lf 13221568645)) (node (lf 6778298403) (lf 8486511163792654336024) (lf 6778298403) (lf 6778298403)) (node (lf 8781650092566125297862) (lf 1117009263874310228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 8560054936911655288840) (lf 7315693613) (lf 7315693613))) (node (node (lf 113259362467974) (lf 85771235573788) (lf 113259362467974) (lf 113259362467974)) (node (lf 130304007577765) (lf 85768618590236) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881991) (lf 1130494775062216712) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 1035940071326973963) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 918833285130829876) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130494776672829472) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 702645111464624152) (lf 1286173) (lf 1286173)) (node (lf 15638143185) (lf 1117009263874179130) (lf 15638143185) (lf 15638143185)) (node (lf 59930162274341) (lf 1130534363923857512) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 8560262115688654241824) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 7822194192156302082076) (lf 126455045701766) (lf 126455045701766)) (node (lf 16174948557) (lf 1035945568885309526) (lf 16174948557) (lf 16174948557)) (node (lf 16108085454) (lf 8191264170624869285896) (lf 16108085454) (lf 16108085454))) (node (node (lf 10805715081) (lf 1116978477548142603) (lf 10805715081) (lf 10805715081)) (node (lf 7583703085) (lf 9150666010240467468316) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348821) (lf 1130491476795719692) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7969687075554907602964) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 1117009265149542484) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 918833287144243252) (lf 13624729795) (lf 13624729795)) (node (lf 6510338127) (lf 1130525563267301412) (lf 6510338127) (lf 6510338127)) (node (lf 3211535) (lf 8560009910810986151962) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 810731499703140376) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918090) (lf 1117019159478976570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 108203214782563847118569510) (lf 5682272789415183171592) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342667) (lf 8560081975002093977638) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 8781541988576371720240) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 7822338305145354944536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724033677) (lf 112157300392012) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 8781343808202534502408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136398098442) (lf 9329000455) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 1008892084880883740) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 131948912394330) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 8191020978444014092300) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 954862086377865268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 1130522263658627092) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105595) (lf 8560262109091584475156) (lf 2105595) (lf 2105595))) (node (node (lf 88520954929301) (lf 1035951068658057312) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027736546106338197510) (lf 98963160776756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 1130514568956166192) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178785) (lf 8560181047596826542106) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3424613) (lf 8191264204709729747014) (lf 1089541)) (node (lf 2886000675) (lf 8265105198911463276568) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 1008922871206723668) (lf 7449731143) (lf 7449731143)) (node (lf 13355938164705535475786) (lf 7305658325498614562824) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 253963) (lf 83572212662296) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 954848888949997596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 131948912394340) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7231844329804901122060) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 117656804573242) (lf 117110136283283) (lf 117110136283283)) (node (lf 991257) (lf 8486511174787770613804) (lf 991257) (lf 991257)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 8781397859094644441110) (lf 2105593) (lf 2105593))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277897) (lf 1116991671688314932) (lf 13356277897) (lf 13356277897)) (node (lf 6913040483) (lf 1130531063375659082) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 8560081971703559094304) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 8560262138778398425162) (lf 11074183301)) (node (lf 55528894341157) (lf 1035911484024848408) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843418129) (lf 1080980466318524500) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 8560081958509419560968) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 963856091224653852) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907620) (lf 1008892085149630492) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631495) (lf 1130514566271811592) (lf 122609976631495) (lf 122609976631495)) (node (lf 958549) (lf 7969930265536739541004) (lf 958549) (lf 958549))) (node (node (lf 7822230220957885309060) (lf 1117004867103031372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2105521) (lf 1008905279020417076) (lf 2105521) (lf 2105521)) (node (lf 6241755165) (lf 1130514567882424352) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 7969930271034297679894) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 6641602569237720039448) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874766020804) (lf 117654858416186) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 107598678076771388835266596) (lf 7453115184498247565320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8191102056431446442020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (node (lf 401447) (lf 774704904525938716) (lf 401447) (lf 401447)) (node (lf 132505178579089) (lf 1035945569153761366) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 8560262102494514708488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027071633) (lf 810742500255236140) (lf 14027071633) (lf 14027071633)) (node (lf 16174686381) (lf 7896017206044386557996) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348761) (lf 1130500272888872972) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 6125057704176870785044) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 1008923973604081750) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 954862083089530932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15034212566) (lf 1130512369261789222) (lf 15034212566) (lf 15034212566)) (node (lf 3326223) (lf 6494001596149522546714) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 810731501850624024) (lf 121506572181645) (lf 121506572181645)) (node (lf 927853687049044106) (lf 954875277229064268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777063) (lf 6272568599774962565128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211601) (lf 8781541983078813581350) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 8560262124484747264048) (lf 1335429)) (node (lf 10805813401) (lf 918817893981454360) (lf 10805813401) (lf 10805813401)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121032807) (lf 7453205256490795139080) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049477) (lf 810731504870522904) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 1080949679992553500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 123152416669792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 6124994649384040972300) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46731190542357) (lf 98965375369268) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566636692) (lf 8265096202707324796972) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272277) (lf 1130493676490096662) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 8781343815899115896854) (lf 2105581) (lf 2105581))) (node (node (lf 119307280507017) (lf 1117015862219309152) (lf 119307280507017) (lf 119307280507017)) (node (lf 13893165251) (lf 8486511179185817124916) (lf 13893165251) (lf 13893165251)) (node (lf 123710025179297) (lf 1130531061630828592) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 8191291202118238208026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 8191291226307494019142) (lf 4630585349)) (node (lf 15235063971) (lf 8855401009271242670104) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 1008922871475208276) (lf 14966989007) (lf 14966989007)) (node (lf 7584194667) (lf 8191102041038283653128) (lf 7584194667) (lf 7584194667))) (node (node (lf 647199) (lf 83572212711448) (lf 647199) (lf 647199)) (node (lf 90673421238059478307651596) (lf 954848890023739420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641470535) (lf 9150666050922397696102) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 7969714092754625363980) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 131950724382778) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414163272303001642) (lf 94565114347564) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12765570287955624935450) (lf 1130511268944838682) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 8560081966206000955414) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 6346382606463792283672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14564253833) (lf 112157300195386) (lf 14564253833) (lf 14564253833)) (node (lf 7181492323) (lf 1130531063778312272) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 8781532972581023940640) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8560262142076933308496) (lf 1105927)) (node (lf 98967590576290) (lf 1035911484293300248) (lf 98967590576290) (lf 98967590576290)) (node (lf 12396716473473078771728) (lf 117654455795798) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856897071) (lf 7453376393276635529224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435957257) (lf 85771235917852) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 85769021325340) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1130525561388253192) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 8781623033578455236620) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 1008922873824018516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 1080962874132086836) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1130531060557086752) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 8191327228716233981974) (lf 3260681) (lf 3260681))) (node (node (lf 33537319477261) (lf 7895981166252251250712) (lf 33537319477261) (lf 33537319477261)) (node (lf 1044953874766020744) (lf 1035951066443415610) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61029942616103) (lf 5534689829625983565832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211591) (lf 8560262117887677497380) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 860199) (lf 810733698726395932) (lf 860199) (lf 860199)) (node (lf 8855446076609906966672) (lf 9150666042126304673878) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 5534689831825006821388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 94567328858156) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 810742498040643628) (lf 1482931) (lf 1482931)) (node (lf 66526426865689) (lf 1103500665357533196) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 7674584206371291693076) (lf 8121032793) (lf 8121032793))) (node (node (lf 48930482233367) (lf 117656804737110) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021381) (lf 954862084163272756) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 7969759136447480545306) (lf 3211543) (lf 3211543))) (node (node (lf 990878240020267148) (lf 810731502924365848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 8781695105466144456742) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p33031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c405787a3016e44746c880810d8e1af40ac837b02ba1dfc3a28789037e070414d85371b72430c6d884eb09862b2451e82210ad631a2889c36303820fac3c588510fd943b607091248f47358438b911321da1e8c1ae51139ac21de40b88189031e3464671804b00f2442638b9108a1db444c1938d830e2e43b41ae80f104fa338a876d11d1b2202dc4679113064e360c17280651ac2446c3bc808121da449a467c71b010a021c0fe88e70536233a893c0cf084a449610a91218186445688a8796a1db35843bc80d501b6038c6828ce31b82021402490eca227358488d87171a66018c0be835d06f605743be87410f2e1e8c10a80d101aa036c0718d0519c63704042804905f611bc05447a3839e23cc6a687a303a603ac68248f3810e07223d1d11303a6021468247798d921af4035806d065d1a5e3c188510f45099e3cc88750ef102de05b8267223a36440409121024e35c412a828904e60a2c14188f515e22bfc47b88f319c6360c6e78da1053a03c41aa80cf05f6358419384250d2e34cc6e0817d01c6030c3b687410f2e1f0c10d83390b1e441a890c6c90d7a1ad418c831b00ae098411c91211b05448e0cc90c4a2430cbc13b827d19c606648628da0a23f221c42f511d81120a9a876c0cf08c602a2854c41107f1211e0728dc086f703f408190ec84cb423c6e0425f811642a2127c74b0f4905e611385ae8257222405dc87b108d02de88d8d61016e35341048d3300d6099c05d8197064e360c139827d1ae2338c02b8b2e81771b2435a80bb0636049e12f801f04c902ee36486b51ae20c7412a8af903762bc205bd11b1ac202ec05b80b104ce021c0e481cd03d6073c0f6801d005e03f40868d191a0a34cc02080910ec61d9c3a087470e7e1dec1308d7104aa093c093812b002e05e40ba837b1b8e338c1e58da4a237080c1028d4d1a66445e0439116a23308341058d331a9a445e08681cca22b21cc3b65113839e07440e98d191a0a444602880a4a21f10d4218910d9b62430c6dc510b80da08e413748598d021d4e3a98858a21303c41ae51078dc61cb4882d07520d543b64818d4c998711b42d383d9165f03bc03c4903810e07322f7c4490af9099e8768cc3168644146e385ef0ea21bfc13345efa1da330c5a191051b8e1c6c36386b50bde279437f84ff032a373c5908ce3079a12b23a8c6c90d7a0cba2f7d0ed19862d0c8828dc7160e2cbc481871b0d8e1ad40b58167165207342788d4d164206e4257813d14ed099e6e790ed19862d0c371872d220a222c3a8884104ce0c9c88383930bf617bc59e51079a66371c36386bd09ce36c425e8b28a20b0cdc29689e4998743b45978cc3220a372c398888511161d5c3a887ff101e441c27685150a5e14842cf8b2913ca2c846b086eb090e13240b98547093d441e38b86bd0d6a1c1a882cb2f0e2e1af435a85711652145438350ed965e2cd42b590ed1b95440e13b8d82a2031b741c4855f095943fe36e850f0e0d43f612182450da1026e2b1809aa1f31b6c292862d0e051d563aa8870a1ef083c1ae50ed966a159c8768b4321e622143ab87ff105215dc87c86d31202240c2b390fd164215342c9820f21ee0cdc4f250f782d6146c87b81ab0902046424f50fda1f224044818567091243f44f2851121ed43f636e833515fa0bfc18d814914ee43ee2a882110b2543de37c90f6a1f3240448184ed09ea13ec2808b291642279437c848921ef05ac2738449019e01dc11481aea1eb05ac19741e38372078a879c6e30e5d43c609d90e38dbe438a876d0ef09da437c5948b350ace1bac39788850eae1ffc298852513ca2c8487686d70906153424f50e385fe0c6a2cac7150b2a438c43c50ed824243b417f8afca1df1bcc86e50ed8db60464090831b15f918a636d87330c5143ae11e8034a1d3164c36b8483105a200c24f50e780a60982872c80121c721ec41550e18dba12242888561027a12ba86fc6f10a32437639b90db8db61c1a431c8630d611e463c8880390da200a40dc81b110e1e3286cc7ff21af221c40d46298c521c0a86ac6db0c5e1c0a869c2270b65202e443880aa1a31e443dec86d0f79433e17c80cea19b00bc01885c88137088c04d81fca1971cac33f8885110e214a864d06b218f1644435886d1059431603480f100f10fd61b783f4a187022c221836f07f9430636f8318a17f065c082814ca17b05340178262a177112426f8574a173032411850b78fc642d64288782a167032c0668034a163191c857c6d50bb242b638a883710da21f211ec23d047e1b42855c08b19be42a622283fca14f1a6c852c44d019d3c5608584929dd73c5477584bd1e1d1c2e39b870aa1471bbc38450a1a11e424284fc197213b04140a7509b8ab6108a84cc52b0e15425e1ca8459212b1f74849c8730fe913a6097825900690fd6045844307e9138e27486c109c5169e38b871b0b6516962d385a50e51424666b853719bd103e0458369081d423e2d0908d887e15e2207c40f08760fd2845c65721131b1c35c90878ac61ca2842c88710ed0a9612082a4a10721a441ac87b1069420615e907f8e2a1ed442d887ea0fb1b1c35c907b8cae41e62ad8728a0ef119c23d80cea0eb219c839c8871109071e08a81c6a0e341c462284f118d541c627a84fb186541be245848d006941b62a28569090e14ea835c6d30e01) (ReplayFast.packedGroup 6 0x35c606183970ee2347e43287e08f4b1e9441387e49a1b01940338d769a0b0d941cb4d03810a42a25a2c18102b924161b284c307391d1e3cc8d528e8b137c2be40b7968a19945a440afa18636b2005c0af05e244740368001016e361467a82e300fa035c20883271a461ee44828745001634123a2c063051a030c668877101de1d1c3a28cc38f020572482c42d0872362c8478d8c8f7303f408189031a751d160b8817700f2012c68840b78e2e02dc1ae41eb8206444a05bc745000202bc178911d064e02dc67581eb055e33c411c87b9051a33123dcc04d04c11e26002815c83d7018c173808103d61e2467e828d198a0a3c1e98d028f130394216874a85e70bcc06141eb8e321c5c104820d19da340447981eb211e087c67486a119fa05dc33d89ea816f02dc3a0c06d212e0a0c0778d1f047201343a040b7856602040368063016e082414682830f1203dc07787b9085a33623c4c0d705660b9c0408789019e006c04588ff11f224140dc86351192335c10f80788f13040c1048063084a030c3b887470f0205740b881770f1235c421e87b88f1301e4025804d1a1902de036800b051a330c6648d3701de08e4026911080171b2435a890311e607ac00e802f043e088c18d807904ba002c05b4745800202bc178806d19ee104419387451a4a018c1738081211e366406c842d0f1234f468c810301861dc43a3878102ca057425b81850aee167c6cd47898d921ad43c447459a4a0b9c04086c90d6a367421c87451a7a1e2648188f303d60074017821f04460c6c03c825d19a60a246b34745841a018c08187890f021d143a381d70ee2344c06180d101a6334c0d0804b00f11e26106806302ca057426184bb030236546cd83bf19a51d163bf87810e8a1d1c3c487710382030c29b80d101b2365c6cc808b0876033a88cd0a10185444e69980c2a20721943c050a18f0221943b84d338ee642d40ae4749851a0a3c67040af815e1e8c11c8053010a1fb403680010e2e033c1ae8327084a1e6469982ad1b2209bc2ed9103222242846c28d2505ce018c08191130bf61d046ca8cd3030205743c087830e8e1d243b887e30186037c6cc839708760d946cb51138d8a1af488950a18d8a1af48509113874e181a850c23900da17ec3a09097051a35c603184250d8e1af466a8cd10f7210ec21f90a119ae13ac66f8635098631823dcc2e31ae233643a5c0c30cf60bce3ba82f30e961ee2888cd3d051a1d0466451039a321d0484b820921770a346645097851a331a6e3cda51a92083468d4da58412082c69747418d921ad43a04d9180fe020469d4d7181ca037466c4d338472014c36486b5108e0c6c12e4d199a7a08246924d059a7608246914847810a07c488847a3908e01243d14cc3850634f2524c4c302c91e2e428878a908f1c6404287ed05ae01b438b80af06ba029410f80790f47002c6b380b7851a3332005c2830512334a000c7190016000404280b706f61e8c16b87ed84820aaa3d1c6c90d6a02dc1bd831906aa35846b886c70d7a0a2c1448dcf19c60f4c1e083d51b82169c6d88dc70b1e0c9c69984e7097a2e1c12a8c6686f70dec05bc00100160b346d091030002002c1668da10e2e0d7414680b719c51e7e104815c8f3307b447940b78002014c03480b70d921ad411c874180f2068418d8262882f21cc3cf44118e2e0d721f7c06900f10006005871907de022400043ef80161c641f7800185b6002c17883551ac2341415684110002073c0e988f31a99000606a911b00fa08543cb87990e821d143be8765012200040028037008200e40ae8d1919c6448c699441182e206240c78d1919c6015c86243ef80160bc416282ab04820dee6c182731ae10bc638c826585b20b74110c089044102de0058719018a0bd405b82d905ba088611d82aa816f002c17a80af8e2e03a41ae400ba23a364405b87a306aa36841598d0501d244746c887a306aa368405b82b31a0a02141578d7100a61de405281f11a3207b46a680af039e002a057c05302e2062c03c8ce2801702dc88e8d910f460d546d082b31a0a02141578d7100a602940f88d1901520b7c0408101015e002c6998063041205743bf87810e8a1d1c3c487710382030c110910f1b72372c2138264801702bc05b911d1b221e8c1aa8da10566341404282af1ae2014c05280a907fe0b7c3bc8081001608846dc85371b96423c6e082f1096e0dec26f8db086f7109c1b28067072a1f743a087f505de116a178c2270aed08861ff90c3082610446d88da51b82019c2148361037e372c22285790afa15fc25b9096838721cc3ee41bf8852019c10580c30eda1dc43a087470fea1f8422c85690729002e6d082b31a0a07c468c810105be0abc6b880530102002c6dc90c3082610446d88dc100ce10a40df8dcb04160704061878910ea1dba0dfd0c3088a15e4110859f1985002e6d082b31a0a07c468c810107fe0b7c0428081037e3704213800b2232372c17887ed0e921e2c0e1829b043e291a178c08107de0fac14d8365141636c411090ba801707043c4878b0e8a1d243b787ed0186002c1f541bf87fe423c20b8dcb1b4a443c1059112815f1e8c1aa8da1016e06fc6dc80e51b82423c6e580af0a6e34cc38c87171b420bc407280dd1b82338c1e9819d0d3a29220dfc08b0f461de41aa80cf1b4210ec42340af8ace)) (q (ReplayFast.packedGroup 6 0x18d41f851ad8b16424a8d5d14f0ff1330e0bd810310ca330a8d4c17b1a0d469e0bd8d80a22344446d8842f1b7146963b680c2a347367c2fa8d94815f02bc6da51a1847609d46b7486190f62184358519f830236028cecd730552358e1448d62a33712dc2bf8576a333018403951978b16130c5e951958c0619ca8c9c061007e01ca8c8c58b08bd443e21c910ea22b030c88a821a9acf359c1108d84855308ec154518f8fc20e528c6c06b09a205ba3f3c7d50fcd0b1e04282c7054d44a689480c2a3171dbc06150938186117c849876ca31323cc8a4518581121fb2154c089058a0aa28c0c0611a9e33cc06d8215007246143ce4d5ba302356a8bbc06101a645da8c2c07310a21d7a8bbc09100e642ee8a787669b03040c0ae4d0b8a8a121c2b4853c8823069c68584110f324422685cd0b051210441aa828d1acd342e0d380870d6a1b246858d371b02097269bc02f1205342e043801d0399104620881a700e2342688b916703511f2e43d87ca9a0f018406d8205042a0574597d1030f35072604381c90e36240c0838201011a445c5974411834e445c043871b22ce0724100808d08222cbe6858d07030e3472208c6c90d7a069c88b8779065e240c017826f0d6a459c18d871713fe0ccc533862d0e09069e2088d37034e34248bb8cc900d2012c5974d379a6e34f40d38d090822068485d44119a6e10428bbcd3722eb0a3469e4d37834e342438d86bd0e2e1b1c69b8069009603c403c81a5034206646a38d351a36352c6a4909109ce0e941dd9176a1231c6c38b90910aed352e38d86bd0e2e1b1c8ba4d378d7a1b1c664806106aa1de469a828904fa0a4c06d818f1a6e34e46a58239064e09bc68d91490bb617ec2fb8d411a9a10dc8c28d4909d6130c0b18c610efa21cc3cb856b043546160309185096e058c3c188510fc60e6a8c2c0db00c215dc2be857f088a086c6a1879b06ca219469fc7e1072d22f625b85771a91069e45e87171a7e0ccc8c281a706ba1c6c08c88bd1a7e0ccc8c281a703f60c4c69b91890a3a14bc2bb8d4922664594569856b15b544ce0429132a3131c6c0fd89bb15da4594899c0eb059a44ca0d3c1a719920a348c3c3551a79461608c871b0d6a1af438b86c7095e1c1c62c812315da087c0fd4d3f82321b2435a831b117a1c6c38b86c7230a2edc8c384af1a8e2dfc37f84fb0932352c5d08d3f078a08b42d95187972e461c6a4852d0a3615da8c3c56b0ae22e8428b8b8ca30b2e5c35a86bd0e2e1c1c28e852f171a15dc2b88d48917b04648c286b50d7a1c5c8c3833106660c4c45e8a671a6e43bc38283d5199209f469c82390c5a09ba8c3c6b50d7a1c5c4ff818b031a0cdc6648d47176e0f5438251858d6a1b2418d51838e2a21a443d8878a303460468e8191198d46060c1817f1995356e6968d5b02f633728bfc44122fb1a34337517b875213aa3aac755100d45e61aa86b50d92459c4818799063600bc00e82f104b945de2d98578a2eb162425d856709ca16b4634516f9112207643d881c90d721b443547758eea030a884c35505e142462be843f0b6520464088831111d200643d88009dd70d1c17e83409b871bac2b6872e9b030c6c08381cc9adb0d74423c0e9108d342e0bd81751a161e6467448fd88821a2433742f39a7618d46a140b785d60bcc00580010d8a1af438b871904ee0a3c1468d81199e0f4c35080b71af523ee0779108816f0f0433d8611016d0bce17586c90d7a1c5c1ae82f3065e0bac13b8283051a358c667804d033a458a3d1d09119911d2622a83e91b651d0613b8d7e85e71de488e83270e9219b4339826f0cea1094220844d005e08e44818d911b8e0c9c38b82eb06ba1d043d18063050635946788d6d05be036417947498e2e0bac1ae86030bee1d04175917322de1d2436386bd09d61ad438b87050cb223ec22088fd166615c459548fda2de0a3c38d87171b5e36fc88384c309da161c2d48b2691f703bc36386bd22e613ac38d86b50e2e1c6433780cf0d4a006c47f88fd22c60f441e38571034212bc6e18eeb1b46126447d51738e2e1c64847844d0d4a19ba8b8c103229545be1478dc8a2db1104067516b85be0b846b94a49889a15e23dcc0631b1a361c3dc820d14910a161428d62a2d3039c8915167820e240a8b2d16522ce33a40e88ceca2cf076c0e98d08a2cb342c69a81d719dd458e03487170e3201e406480f322c319cc337915f8c561a928aec66d0ce619d421282f2a2b7355c1028d28a293452468d82031a39451e6a88203040a34ec88b8d2285770aec8a38cf4a2b3039c03c51579b12430c6c35155846e17a4135515390ca1e828a8c27104f2333215dc2bb056635928a7c8650eb9453666b90c319a9452e03180c3214205923e4c8870f91452610282091a69451e1578cf0a28b35e42f48da6a28721d43b250858d621c54842885e8f531db43d480c303760a8a8a0d13d0e5d44fe36990f3227b1c548428884a2771b542e9913990661d5e3ab88850e5d44de8398832a26b36a43a28dbca23f174c358911f106544ce02980a4a26321d43d5512f844e0d723a2c4490e8944b6847835ca257080c0e980c3012644a63b688730ec5449602a80a8a247021402480a4a237196c5f54ae7992a2fb40dc8ae69a0710ec6815111886610dc6d3474f8fce030c3a78776a1531dc40614d9b86c2) (ReplayFast.packedGroup 6 0xe5425b85770afe197422f439d9b6e01fc1ce87ed1ae935a62be84b707291fb604482ab04760a121cec36500c2030c3b888650fc217a4682839d096e15f421f915e836f022403f8061018606fc15482c7054e0aac1568025046606dc67887ed1b4d33c638d8717089215f42bc80cf099e03e4573c0f50b651fb63b788750e861db4439876300fe01846b48cf9007a2b9a0dbc07f00c2030c3b788750e861db443987630fda00f413a8d7919e60d940db47ed8ede21d43a1876d10e61d8c03f80611ad633c41b28039036f06dc048474180c20d942f4839d1a0a12dc6c5845d887e15f20dfc1bf08ba368c8618dad0fda47048ed82031aba0d546ce800b0e81476e6e582e7086e01fc03080c30ee221943c0827d1afe002c1aa832723af35748d38d2ea383034c06f91c0a3a31c5c38c84510cf61a843328bf08fdb11746d18d8d01161fb26d1c45d1b46036c06e8d5d06aa36728e5c6111b9317a45f54da3837e11746e58db5086601fc0d9806123ae3634173827d1afe002c1aa83271aba063c6e381eb23712b9e6e4809107ce06de0db801688bb06fc6d18ae708ba036c06f8d3f001511760df8ae7001606fc887807f041611746d18ae700020b9c03080c30ee221943c087e10eda21cc3fa879717ae472c69f8327236f063c6c08d2a9b7311c40674d63851a35d2573cda315ce340e06d80dd01be340c69fcbd706aa3562573c45d037e00041738da32186443c105807f00c2030c3b6877110e621943fa91b723a61e843f0808b0ad62b9c6dc843b1ac60fe41fe802706be033c69f84750cca197465551b7837e443c03f820b08ba0004173806101861dc443287a10fc21db443987f50f2e368c8618bd7236e472e861856b15ce0d546aa91bf831e086a8dbcdb91b51455e1aa8d4f031e08525ebc08b17ad36e6173806122aa35ea6b1c43b23b92f5e21d80f923b60ff2573c061011615c42b5839508b20d7c1ff83fa88bb368c86181bf221e082c03f86bd0d8e000422e9185236e002c8ab832706aa348c2758d510206130c8d4914b037219a45eb445da37e06fc0008da30116455c155823b08ba0ba46b1445d81160aac01983fb07fe0ff421d823b054e0ab435e90c30d8a1844887820b00fe018438b871901861db443987630fea37246dc82c701461a842b58ae515ce11746bd85e91b512b9632d865d223606e457251bf84fa35ca681d1e31a0636626d0cd8304f236828abc08b01a2037406980df237e0aac01280cf087636641638cfc9b9300e404a4db999e609d46784da3837e14dc6dc8dc91b120b9c887820b00fe01846d180c3224b036c06e91571aad368e0df8537041601843b888650f0209f46bc8da30015372629b91ca9b470c9c1aa91b9234e355a0dfc1bf1b46022c861844707f20ff46d683ff06be37246de808b088e0ff401391cc9b9310a406f866f0ce619d42ed845b212a479a6d1cda3088206fc337868d0d1236741488dc89b4706fc6de8da323ca36348e89124a3d3367413c8d7ea24b19cc2ed81bf1b6a44948f48d05884e018468251e99b5a46542fa8d7f050237228f3c061072d47960df91d781121fb26d1c1bf1b7a032c064844b1b5a1fb46c68da323a3475c6d24da3837e36d41b2842701be474403f8061224a0e5c2ed866d0cea368c16f8d9d23431a2c1498dc89b47109c061876d0ede21cc43a87f50f56368a892cdb5084e037c03f80610fc21f8c43288510ee21e0c06182df05ca36746bf8355064e35748d391b89b47116c1ff83e90802100c1508da31a020ab489247ed8fda46828f1c0dd01a633da69fc0611a7d47866c282791ae5477e061876d10e61fd422d51d99af6457e13c8d989b6f47646cb41bf8a6e36dc38d87170e3206fc337867323be022c1fc83fd004e0da4067915f0845477e0df86730cde474429b871b0e2e36cc8ef8355239e16bc6ab858b1271477e38b87190d4a365c2fb91d984f235e28e7c779219d06fe8e881bf0a6e082c03f871b0d7a1c5c36384250896111c6d391cf1b6613ac8dc80df0206130c2b5914b17a60b7c2d7915786aa365a0dfc5370e2e1c648ec866f0ce6477c04583f9238a0ff41ff8d8b22ae009c1af90cf037e1a946c285f722d5477e6c480890fda0a9c6bc82f704f2365a8ecc0cb088e47268e48d889b6f110433791dd088219bc34686891b6d474e6bb82791b2947460dc81bd23a6474469791a91aba0d541468d9ca3a34744220866f23b2477604583f907fa11dc8edc027019d36de6cb82911b6d474638c91d90116111c1fc871b07fa0da4211802723a1476629b91d3037a06e48dc91a91aae0d541468d96a3a7474c8ebc32704fa35fa8d0c2ab234235fa8e9c537064e474c8ea88fd218636dc1408d78a3ab110436286bd11fa19cc193860ca3a71c6429b91cf0116111c1fc871b07fa0da4211806b23a31c5c33780cf0ce6457e075915ea39f0c9c8e351cd81160fe43378477019d472e04491c98fda471e13e8d78a38b02241558033088e0ff20dfc07f01be06fa8e1c66f232a36543468da8a38334046818dbca37f363467a8d8b0a6e340c6c44d65839e35928dec061001201ca6b2c1d319ea44cc1448d64a3771ddc06151b99a5e14dc69451b7a2ae14dc6c64d6f9a0244cc1448d6e9a2335440e88d10a36b01840bd815ea367007c13751b188220bce1798d4ca35f))) (q (q (ReplayFast.packedGroup 6 0x45c469247658af215f438d86c90d7a1c5c1aa85b309a20cba380c0c32142057a151c1bf036e0a8c22881b50bcf1c5c38c866f0ce61a9430985f50e02468a151c57d1b460ea433941b5836e06d415185e700150026061876d0ee221cc43287590fc201cc00483948bcf0e4c0df85790afa1af438b87190d8e19bc33985f70d4a16748ea84e685470a8c0da81b7037e01fc03085e7000210dc3c187410fc221943b880c3040606ec6a98765211e09e46a747658d7a0e4c36286110e2e1c646bd86a10bd21d922f3c393036e1b1435e866f0ce60fce315860c854706d40df81b70af215fc2be84b700c20a8c174800a854710a40da81bf036e15e42bf857d096e01fc03085e700021d043be81bb01860a8c1f9477d8d7a0e4c36286110efa1eaa2f3c06105d106d61c981bf036e15e42be807f00c21af436381b523ba179c1aa87a9000244443f682e715ce030c44287dd1b652b9e0d98327229122161b284b700c21dc4432918e8fdb46142bc857d0d7a1b1c6c587dd8b3a0c9c27347a98e361c5c337868d0a2616ca2f3c1b5037e06dc2bc91dd230a15fc2be84b700fe018421482e90002179c6c4835505ce355c193820322e234a22f3c061036e06fc2be84b70af215fc0da82e9000210a4228807f0e361c5c1b283950fba1f8443988650fea1dc422f845907d2198c06181bb127a47ac2898ae685d310a433786730cea176c3d441b5872606dc0df807f00c2368c00084370bce0ba43c187e110ca1dc40618203036a0d5469f8d56836b0e4c0db8da3000210dc03f85e705d201840df87830fc221943b880c3036a06ec10187dd10e61d8c0d9871b07c635848f3808d0072024c1f491cb153a423c0fe4783886e0e4c2be84b700c21e0c1af836507fa45141cd43fd81160ff2174c2e705d235cc6bd808901f21eb63bc80ce8f0710dc6b445e7872606dc6d18001086e06fc2bc857f0afa12dc03f80610bce0fcc3c185e90f5a0b9c1aa80c30406353a3c1c061036e06fc2be84b70af215fc1c98da30002179c1f984370d7a1b14308807f07361eac3ee81bb037221cc06187970f051eb61c991450bd2022c1fe8d7300660aaa3d5c43722361ea61cd909508bd0fce21b83930eda1dc443988650fea1f8422c839507360ffc1af83f32289179e1c981b71b46000421b86bd0d8a18440df85790afe15f425b807f00c20d941ca87dd0fc221cc43287970fea1dc422f85e7037606e4061878385d2455a2f3c6750cba1d920dbc1bf089211340db85e71b2a002c380c2791aed179e0df8449036e1134000842500fe01841aa8d550406063c3809185064e361c2f38d268e0306fc22481b70bc709f46bb41b7837e113421f81b70bc6366400582791af5178e0df843f036e1134000842500fe01841aa8d590406063c2f19185064e362c69585e785ce07aa2f1c1b7037e10fc0dec27d1af506de0df844d037a002c0df844d087e1c5c38c81bd0d4200040db82e7088a1124212807f00c21b1435e86111b6e18d415180c303761d9432e8bf085471dc443287e10eda21cc3fa806106ca34141ca85e9096e35d42bb867b22bd06f60df844d000206dc1738445084a01fc0d980610bc606f41aa8327229234a40c081ea837b06f42f181bf089a00040db82e7089210fc21280c9019a159c03f80610e2e1c641b286350f062fac2ee85e70cba2fc434d862f17ca09bc5f986d5046643cc15187a9110a1eb4439888710ca1fd443387e108be1c0427a83948f071b1435e85db0c0e341431587df05f621d415687ab054106f62f181bf088a06e40de878306aa0c9c6ab91a91a511e0e212807f037e113400081b705ce01840dd80c30ee221943f0876d10e61fd41b287ec8bc706fc0db84450f06471c0df844d0d7a112436286110002159c31a8beb0cba178c2ee85e717e20bdc5f28b0b0512193c89d4783837e113400081b705ce109403f8061037606e4061876d0ee221cc43287970f4245548ab41b7837e11340db800b037e113421f87170e3206dc3508001088a112421286c50d7a18448f0839d03761d943bec5e923a235d23b2d11b17d90e761ce874185c60ba46ba41b7837e111421280c9019601840db91851b120d941aa83271aa2451c6918181020646a40ae81cf03a634443be878319ea01444398851014e1fd43f183ff1ad506de0df844d00021114224843f084a032c03f80610d8a1af4308876523da2ef40db82c71ae60d541748741228e1d3a0dbc1b706aa080c6774bbd8e361c640468403083e2ef28f6cd89228a0a9c88d82f717d92ef65df866517791d960df844d0002109406480cd019601fc03081bb037247b43b281b7058e35cc1aa82e91aa2063c89341b7837e11340008445084a33d40db8cf2a3db06fc2268001088a10946c48d79036f0ba40db476580720d9420180930ece1d9443288750fc21fdc6b551eb80da033a6e4ccfd211e33ba6b0c3930d8a1af46d1861123d6423c6ab8d611a9e18d46e451eb9b66370431a91ca9aa7354c8478d98a3cf479c8478d51058e33ba8f3ccfd058e362a6d1c6c50d7a368a8e5c3930d8a1af48e58d7aa3cb1c5c38c8451085a44348cdd19b0cdd477604583fd06d2009c1fc871917ae033c075909aa38315fc22c519b8ce617dc352515f8afe117a6d1c66f0ce61a2c3064d6b80c20e548cd84589ad301846b447ed9a0a) (ReplayFast.packedGroup 6 0x35e213acd75037b09d46b3419b836a0bac0cd806d037a109417485e32386443c0008433099e03e406786671321178e1748425072610bc21a84cf17ae45f488844cf9b7a36cc8ee857885d31094214842d084e02bc8868579232a47746d341bd83360ba40de819b230a01b417581b500fe06cc030871b099e0d5419385e32386000433482e701861dc443287810eca03e45eb80cf010a26440fe863511b2355c0e98cfa8cd3362c6a88d2301f205ec08180cf1a0e02140e98cf48bc701fc03086690bc60b9c061877110ca1e043b2843d165d1d9603091b71ab1178e2f18dc1087a36c2334cd8b087a361a2f1c441089636a2267c1bd033646140da807f07260c9c267876500021df408186690bc615f43f684b705ce452a3b2c66f22fa1a2c1498dbe899f066c1938355037a46140da807f00c2133c000877d0cd2178c21f84451b1636cc17387648cd30e4c35e86c70ace13ac334477d83360c9c0de9185036a01fc0308d2b1a462f5c1738d290ecb030c5f683f90edd19a603f810309863184334914a899f0e4c03f871b0d7a1c5c363844d0882133c2d784eb1b1634ac5ed81030986318414e914a899f11342208dbc837b066c0de82e986aa2b9a0dec1bd08a2066c8c2807f0e361c5c1aa832705d2133c3b280010efa15f42bc84b70f511df603f80611b1a221417391188ecb46546d6857d0f0615e2267c2e903360c9c1aa81bd08a246140da871b0e2e159c3ee85af000246543378d55239e162c4c542e983360c9c0de86bd0d8e0e4c5f284cf05d2476c2be877d0af10ba633782e92341133e5f2839303360c9c1aa81bd08a246140da871b0d7a1c5c36385670fba16bc275800117b619bc8e782f713220a6c47f42e980c215f42bc84b70afe0ba20dec19b230a01fc030835515ce0c9c0de876500021f7426782e701861dc44328781110a1124597cd27234e3552442c06123ad1f7603f8061110a0b9c061876d0ee221cc43287970f02467c3ee488580c222146a88d2319861e6a3b2c061089a112c6d68d271aaa06042c58d81165e086a0dec19b064e0d545739185036a01fc0308765000206f42f1844517ca0b9c061876d0ede1dc4439887510ca1e5c3f487e10f022fac25b85770afe2fb46ab8d2902f6086a5f6c365235d2fae1ca801306ca05946944be583360c9c1aa91851aa2348c0bd81031aca341a2f1d1db1b1906f61c981b500fe018435e86c70ace178c27582e701861db43b8887310ca1e5c3f081bd09861f763ee8d1c8ecb066c1938355089a1d946ae8d2f02f6040c68381cf03a635ba3b2c6c703360c9c35e8393089a13ac22883550e2e1c6c2d78ae7230a06d403f80610bc61d940618bdb053a32142b68c6097b72f6c5dec56d17a11d96223819b064e0d5457380610ee221943c087651aae34a40bd81030986057a3b2c77110ca1f843b788750fd2066c19380c9019601b40da807f00c20d94682839507d6176c26183ff080619b48d98ceb05ee02a22f1c6c70d7a0e4c27584510e2e1c6c2d78d511a46162c2618c5c899f36342248d86837b3184332839a83371b2435e832f033610940de85e31b461d1426745e38002443c21b8433226a2f5c88887451b6906f6212845108521d94057419b8ef206d40cd81bd04fa35ec07c8bd722fa033c6bc80010112264431a8d72837b066c1aa81b50e361c5c22887650b5e09f46a78d7f0b1632144c591cf0cde321c32d800083370d540de819b04061d7421f8d58833706f40cd827d1af610f46bb419b837a066c000827d1af62f5c6bc83650bc60b9c8ce41bd81961de41aa81bd177a080c3ae8cf11aa92ef60de84510336000435e86c9065e0d540da807f00c21c6c38b827d1aee353c3a2818f0b5e35fc2c58c85043619a489041bd86aa06f4101827d1a9d06f635e819b0d8a0e4c308800106aa06d413e8d4f031e06f42228d7906ca178c1738d73058e33cc0e991808bc70d546a7818f0336000406480cb0ef206d403f80610186449c3b781d310ea33cc3f482c7235e35ca0decd4f08a21c6c38b85af1afe162c64286651905066e22081bd06aa11343ae844b0336178a3aec20b040635720cdc44106aa1c5c38d844d0b5e1af4364832f036a018413e8d7f1a9e162c0c78a43043605ac3cd8c5d10ca12e43ae8d7d00e6066c01d8d0e910b35443eec58b237d1eae2ab9084899f10946d1866f21861a346de84311b650fe643a87e88547022406741bf81160fe2057c42b084e02ba0dbc0f5046106d60df81b501a2036c06e80d301be354c6e48355010a356421f87ac836b06fc38b81b70f5606d400586730bee45cc1ae41b58f560a8c0da81bf036e15e42be81b300e21c6c1aa8327099e167407c8d5b035e47ac04288a303fa06e444d44cf8e361c5c6d484cf0b651eae15181bf0fba1eac8ec47dd836a06fc0db85790afa06cc38d86c90d7a0d543b2859d01f21de419780cf09be05ac0428d551b5633e40fe819103a6226a3d5c71722590a8e0df81b70af215f41518783001606dc0df857d0af206d41518783000210b48c28451096e01fc38d871706aa0c9c57387a98b66133c6c38d2705ce45c23c1c6bd0d8e4654193877d8a26139a151c451036a06fc0db85790afe15f425b82a3000210b43b2874123a61d143be8783041209e469047838cf610b403f806121251df603f81b31a32)) (q (ReplayFast.packedGroup 6 0x1e2069c071199e034c15482731999034e0388ccf00ca33241aa8ccb04061de40418cd105ca1d243b6808501d6179c0678001084a06f41428cf10172034c66a41bd800201c466783550d8a1af43d181cd0532335430881bc839b01c466f8ccb0e361c5c66c85af03991db61aa80711996332438d871903fa33143b681d30f46239c1428cd9083e100c557474980e233446648ccb04061c6c3a48635010a032c67181fd198a1dc633781d305ee233c464476f88de10623b6c0711996069c38d81fd198a074c56947638ec621cc3c3474980e2333c66882e50c6a179c67142f38e361c64179841e873b0e746c6474780620e42334c0870509179e041806500e245fc66c80b9084e030c3b888650f42179c1358233046e0aac66845e780e2176c33686730d16112c67085e119a9178e11c8260899f0ea427344118822356406c8cee8823038c06a8cfc873b18d46e542f3878e1082176c77301850aee29685b2853303e421e80ce850b03e413ac43f019d088e8948094839b162c64241c988f216ca0bac2f3034d034e061877110ca1e848aa40b980e2332c0718cd88163066403c407180e21dbc19380b101720d548a480d3088a09d205cc0b101721dba058c76f230a1c5c0ba80b106ba1e6417881c9016e45e415d41c98ede02c40058175010e01b4479871706ba088c067844d064e01c4692820d1b3902c60ba876f064e46141aa82750162034c226800082eb1dbc193918500e245246e384cf06aa0a12058c071016210448a3863522b5034e04381cd01fa23cc0e7911700e2034c8d4820d1ab9034e68e82071a5d01ce2268da280e301c43b78073017319a4005407380e2340c3b78327230a022c1aa807311e607343a38275039e03f4223839d05ce0002039c0711a061dbc5eb8355064e461403690c3011602c420880611a82364469d8d1b0bc6060403980c305ce0a746a687ad219e19ba039c0610eda1dc443988650eb21e043c4807280e302c4208876f230a0c9c03880d3224a1e0c04388f3039a179c0e780fd06aa45fc1ce8635000101c63b78327230a1c5c3d487b911e6459c0e7807106ba1e6417881c901720bb405b40b9817202c42088d131b0a33dc01d8175053245da0e4cd2505be348a038c7b9010e073407e88f3039e459c058841100e21c6c38b835504ea0724684839d04020b9c14e82990002282c4ec917f089a028c17b85af140a284c3a48a0c8f7302c420884cf1a760b7c14e82991a7a0d548bf87ad0cde473c17b88f88f5b351469a8d1b0e361af438b86c7089a112c6a484eb0b5e465c6a047a98ede01b403087170f52021c47981cd01fa1d1c1ae8223019e10943d680c30102020c8e447ad80c21dc44328781168a0c9c03890971a491d1e04381cd01fa23cc0e78327230a01b4030835504ea07241ce80c9084a020489380c30e8e34723d4c76f064e46140588d43099e364468d818122ea02c4030835522fe34d46a2842701861db43b8887310ca1e5c3c0821b02c615fc2c588bc8f07037406d80b1230e34d23bed117065d1dbe05886c90d7a0cbc88b827d1a710a16226908f05091d9603080c30e8f018469947418cf6116a334c06d088e473414246678b3e139a2f3c0db01ba1d1c8f142758e3609d2267c0b123610e7669191a91aa10a9e1d3844e84eb021c47981cd0046041c13a80ce81a702c406d80d301be356467e87991a8909d607580f5040106d60e1875883370184041874f1a0902c60cd80d101ba037c05891e31b32021413a84410f5902c60cd80df01a6036c05a80b101a206d403f806106aa34fc6ac8d5719de02141638779019e354421e84411aaa00045f687eb10ca1e0413e8d4f064e467c68e41bd8bd2324a0cdc28d033606f413ac00b054d06f60de819b1b3223f41498d9e837b066c22881bd084a10a42168427221a47942f341bd851a09d40cd839d00160dec8e984cf00fe06cc0308d75037a030c1058d190e8a36720dec76f10ea1fa40de90c31b2e06d403f91af06c60a046c983b51b3d0e7613a845103360a346ca844b232a179a13ac451033606d436286bd0e2e1c641c982750d42002c1bd8611073a199c6ba85e90cb6324a1cec67b0ccd09d613a845103361c5c38c9160850b1c5c38c919a84eb066c13a800b04ea113414283271b490a16223844d04ea46141c9819b036a018435e86c7064e13ac142866905be0e74630829d17a119a60cd807f00c2030c3b888650fc21e045f5828d073b36742618d24850b0e4c6c68d891a460d943dc84c30f0a1f9c1ca4275872611440cd81b50d8a1af438b8719050a1a84308839d04160004333867b1aea367413a85e9088a324c31a8db68ccf325c3328c94873b066c14284cf00fe0184061839d0ee221943d0837b22aa358a267c74106f50e760cd80cb08a20a148f082ab00660e4c03f806101861db443987f504ea133c227839d04f2360a267c3fb07fe116c33d8da0850b066c2268285041647a2142c44d033647a40cd8285052e133c8b582e51ae9133e142844703360a9c8e3807f00c2030c3b888650fc21dbc43a87e90eda21cc3fa81b506ca34141f883950bb612dc336915d0cea0a6c5de845e854f09f46ba42858196066c03f91e1055608ec15384cf05c20a12267c19b04e90a9e06591e1054e0ab4223806101861dc443287e104ea45742ed82791a0a) (q (ReplayFast.packedGroup 6 0xcc0a48390977b032433745b18a5a16ae2d887210b55238e17d835711c52d16093826106020c6a597c0d90086102404a4007a28644c40034aeb95d610ac21a903495d74144214903695cf17243684ae58ac21ca2556c56301512a9e2ad8418952b0bfc8604a73889202c2049c0390812466485d809294170d6c3944a05803a0fba482c06b019d085610a88ff8f36453c8cc46938d321a4c39448e580724662471c6530e51233e02480f122660b3417d80a906ae194c84348c986ae1ca245ec50d09124402443c58f08b122161b08394802b00541cb432b889a19c2191c32b06461b42441c2fd067d2206204809290ff163c10b42d385a61ca243ec23d04c121ee261816490f31c7c1ae487786ce02c243ac361072d21ce21e80b090db11bc35248658c8e1e7a048d0ad0bad001e0488007053d1da610187690f3a0852431c0f70461217e1b6836b0da1216e1ac8728834303bc0d0804b07dd214602683ee82eb01440f881748f4b1e941cb422380fa088a425c0d52255066e217819a908b13b46a544e9827e13a2421c42b2321210604191ae907f020c5f64839884e479241bc06722a920c62188904905f01f48bb482780ae42f214cc06f0531208e10291b48f4701c43d148198db642622eac6d50ba9175e36a85d6812b01f404a429f81020a7a0e0c07f0381071603f81c48733019c1cc439780ce0e5a048c07d01210fb604183ec872b019c1ca439b80ce0e6a135c06504d50596031816482bf018c0af416180c605820b1c06302c50576031815c87d7020c1f5409380fa024a04bc07d012d0c5636c831489471b5c25144a18dae128224fc6d7093d0fc604183f0893b1b5c24e42a181020a822ecc6d50bb1174636a85d08ba71b542e941bd8db606f240bc86d10c520564368840901f21b4407480790da20da3cfc87b0f3d1fc643d87f08f6321ec3d8478f90f61e3a3fec86510291f1643287c48ef721943bd47d790e6469239fc8730e7d1f463eb87d08f831f5c3e047b78fae1eda3cac7d70f291fce418882e8fdf20c441147ed9062201a3f4c8310fe51e4e41887928fc3216c42547dd90b6210a3edc85b10711ac644386b08fab221c42247d3910e20fa3e3c7d510311ee63ea87fc86a7209c1a947b590a2205a3d6c8510f8d1e76428879c8e8721d43a147a990ea1f6a38ac8830e291e8644087148f3f21e438a478990ee1c523c3c87f0e291d3643e87148d63217c35843538fa60d4a00bc74d002d1d0e3a180168e7f1cfc00b47838206018c3cf47818dde43e23bec6f121fd1dde39990d48ee71b6c851470b8db61c2a056c085015902a604280a8863b1b7c18e43f781160fda1fdc08b07f509be036826e8557022415542a581120a92381c6db0e0512be36e84ae814f021405340a5810a0292055c085015505be035816e896b1b7425a44b18dba12c2256c6dd095912ce36e84b286371b7c18d431f8dbe0c7a382c6db0e091c2636d8708838f021c0e341cb810e072a039c3e300e502be21480ae8ee301c48a646298dde18a23b6c07119bd1d760388cdc8e9301c466c474580e2335a383c07119a91ad60388cd2882301c466843af80e2333a1cec07119990dee0388cca86ef01c4663431980e23312179c07119910b1e0388ce0853b216c3da417581d2021405380a502ea08c20dec5190de21c0a0bac73d20f5034e32b8418818701240349158816301bc1d7407984ee09f472840738d921af43be83550e361ad436486bd0e2e1de419780d301e201cc04482a9058e4474155831903fa0bdc00f80b100f20bcc8b2819f0e0e030c0d38aaf153a2b4c5478aeb15da14dc29a8649068e44fa061c6c90d6a0c6406183e915020ccc55940c3950e0ccc56a407381a603c435e86c9065e1de41aa871b0d8a1c640ba81fd018606f43a280730c220004058916511ce0a1420f8567034e1c6c0fe80f10d6a1b2438b871901620c6c8b28a9d15a62a3c557853515ca0d1c57590a705ee29ec328913f0c5e2bb20dec71b06aa07f40788779016206f48b288e6837b0d540d3875d0e3607f4078877901061ad436480b1063645945478ad311ca14dc6bf8d5d1b1a3404172833101aa449a0bac0f10d7a1b24197877906aa1c6c0ba9123016207ea0bac0f1010a033c02483550e361b2436286c7059a02c48ac824b03f6059c01a80a7073e0e0c1bb40c38d7a1b24197877906aa1c6c362871903fa030c3a280730c2200040ba86351ae6354467a8d8703a617a44718ad1050a0fa420f8aac81871c6c1aa81fd01a603c435e86c9065e1de438b8719018634d46a4817519da45fc20f8d450b5e162c201829d1551030e38d835503fa034c07886bd0d920cbc3bc80c3037a0dec6ae41bd8e3607f407881bd06f714dc46c829d816245920dec0cb1b1a0e743b88d0081870d543ae80d301e21de404180cf084a06f46a78d5d1aa233bc03282e50a6e18d41bd917f089610446ac8d550186100c1b2877707d607363ea87ee837b0d543ae80d30ef206f435e86c9065e1de406980f1019e1c6c1aa81fd01061c640e6863506f645fc22584111a1a02c48b28a9505360a74539912705b605c42f3c04d218902c602580b0839b1c6c38c8d7319ea074c13f8d8f07a6362c20f8403154d06f607880cf084a0d543ae80830a6e0fa46bf8d8d1a02019417281d301aa44ac893803702e2) (ReplayFast.packedGroup 6 0x1b4137802b019d079629e881b03c943a6372906aa1ab1224862c6f90da121ce1ee887307c142f62dc85d0a17715742d748218c7e15ac41086ab0d5218dc095872a904315ac31f88210a75125e35584970bad21362a6884ca14f1c9c851c1fd03f6014405450a18df21382692c6470cb616e469286368a7715142b5853aa133195c05182d88e8f00743a3509780aa02b2849c80710ad41ee37790758e6e1c12294c7370a52436a7f8c6351fe141463ff880b099140de12985d89f7718bc3824ebb86fa42c2750cebb1d4e10047504ebb880610147a24e5785f60d72699cd330b25344e28c8d129ca314ac86d4dcb8a2a344a6cbc55b1b2d3726116835c9b8f11b42d94dbda0e61cb26dbc7ed093936d62b1841e9b63159c89f4dad8a4e12ba6d3c6590e593696371906a9b2f194c6cb4da3810a022417b8d869b2702140438d929b431bd42674d9f8ab2142c3e74d9d9de2074c7424d9984a2094c4934d9781160214239841e9b2b16e42e94d938aba089c0fe4d918c46174a6c7c4fd11ab121424f48a191aa363c45081231151363e08f811d122d235644d88cd024223526c6cee31cfe074c7724d89890613cc24f48098f8220226c3c65505b1216642c87869b0b44f43964d73869235ca6c1c6250ba536066c086470c8226e26c0c9a30c7e26926bfc56b0a791d563aa849e9afb0214043821f03f1338e671874c9af7346424e4cd18da633426bcc6f10a3a43726bbc24104dd35d60b58489095a0ed42734d738c8a0a6c3c4833f8f920cfa124c71d0e2e091e12382490da135be2cf857a9ad7040c3804d698dd21cb26b3c0f5019d35960188d2320de053a6b1cd631cae09f47f7485181de21426b1c28f04ee0a347204d618c8e25f26adc3a1006934fe0358d3e9aaf16e42eb4d53880610047464d518d021d4c43741b5836a0e520c1ce95030639fa6a7d16f0a79352e3e387609a7f01bc2714d3d8c6a0fb2699c7f30f411c0603187009a53016c01a4d238b8a1bdc3684d0d85ea195c04e82d899df081488c816290431fbc44788210fc2196c31b86a70e550b461688ced81d602a2669d0750e5d33262b180a30401331629685ac936b26d43138623175926d65dc8625175526664cc835c936341cc395470b8a621c2a4d7c7131099268611685591a51266614285b2931f1c4c27790e892fb16dc2e94967890613bc24f484d89062132386c7110e1a16dc88f494f8e2613bc470c56d1177370c44ac593109f1fcc447484d89de370c24f880311151fa609d831a8a43050c18d450f8ab2331a206c5590959055e399870482a3055c00e815083cf143c4708d0d03cd0d0e32d872c83cf25f4426834312fa213469188bb109e1e5403f807d0a1e238444a81e702321fbc3f487e10a422664669840d0f0e1b5c4b348bb912a1e4c03e850f11c201fc0f2820f0fde0d0c290899919a607242d989b108da19244a74343912a0d0a290c07f112a1fbc0418cee86871e4c03e850f11c201fc0f380830fde0d0c67789988687143c4708343136a14842978967023e22ea44ac50f11c2152c4c7453f820e072a287c53f133215741a189b50e6a143c44a807b1a6514fe041807f131e151429f88210fc225f64d0897d199226ba4bec641135d1036041807d096a0de41c489a1129e1934206450f931e0d0c4da807f010633144cc85450a7e1fbc4478ced12ce143c6e1897c99db15ac2768545010601fc29f881d1056164c40f880f068626d42428ced1a7a14644be4d3d89da0d0c4da86eb099205cc69e4cc5868626d44c7807f01061454290897d12ce1bac2b88cc50fde223c3974d3d8a6222ea69ac7370e5134ce1138d298b6616b4142835c9a4b1744424c8071091348e1a18737136934863c387530d0534663f687a09a271bc486d4d118ad6343e2a285929a1308b439e85b29a0f200441a85d10d561272679c6590e5533c637c84ea92771224258492b8e7a16a20e4c73903910d0e1a1833321c624aa3e7c489095d0d0e1a1898e8f1b147c25643438686152c2a38cf28687046403f808300fa263c68387110f1a079c470893b06861f3c3f78cc519e11e363c687c91a0e1c4403f8081131e020c86b85410d5e0d1449d4d079a12341c4708d0d869624ea683cd091a0e24ac1a3893a9a13263c08c86d300fe020c03e87890f42435c3c98cc503ce33ce67989669a0f263c08c81490276259c45d84ff19d9340e39e8d018dbe1ca2678ccf112cd0d0e03f8081068533ee3c987a099ef20ac2c84cf58df205ac28884e499e72384678c149027a24ac19a88ba99df263c29fc56b0a7d33b603f8083198a121440f8ce39006127a670c73b0e51337e3598728998b151c6624225844a033a66ec13d095d33662288cd78a3e16a2669c07f0106150c2ac8cd299ab0bdc1ae4cd3931e33144b34cd1a30641aa667c2fd0689333629287768817020c03e840a9993020c0408cc89997052418f440b88aa102a664c5b90c75331e39e8728998b12142a04cc3810a03a40674c978ac6026c067808503f9325602a80a69927450c3ef4c878892135c0e382250ae9318607b82749063018c2618831216e059206bc6df04c5025606b840500860252111c0d7080a010c1114bf18aba08025f6c03f072e06d60da919897d73aec2048fba97cb01240534bdb821a072a5ebc65708412f4602d8261024e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c35f84e0a423197430d9106a41f1abc24f520d8c421a02905c4470cdd48264108b9aa40f215433f52058dd2197439552038b7235aa138cd3b0d0209c42f651ffa3fe315a900c53121dd47fe32e8c50a3fb196c3328ca698a7196c3328c52985315ac2b68c28a3f7121429d51f989221b428fbc105065d47d6248816d19e147ce656856b193147c607291dea3df1ce42d74ccf868e333a5efcbe11a762f7a8f6c33713f147a619b89fe9a6b1b6c69a51e78fda21c46d251e589da436a8f1c65b220d47863f0888d0e594776577812318b5476e36986d71705476632e8d68a3af0bdc8bb4a97868e0d3c54b4cef80c633ba8eac5e12209471627a91c4a3a70d1c1a78a9c96bf2a441a58b5e909321242e951d18c7e32ea8e7c86920d547360918aeca39706ac1e581a8a39313d451251c79982191c65c51c58cba15b488251c396b20d2c54551bd89f613bc5c8511f96ba0d2c547510d89f613f450150d5a1aa2ea431f8baaa1ab191c3208bb483cb152c0f250ab8aba44326c8c44707f91d3e21a874e9b1f037c88f494f8a22253a418c20d1061066e06f819a908b05644224d6b8c8e36420f1c34b03c504060808d6a9ac3151c6c748218cb620820e2c20b0389355e36e90d491030364440440b8c92102a436c65310d9024e06c80929087038c42148418866210241fc42f107d20e62128838906f0b9c41b482f807220ba3c6c5590f191d6e2b1875a9a9b1cec66a4d438c82355a69dc6151ac1259e2a6896680e301c485548198e6a206269cc07f0106350c8618d41010234ec8c28d39238a353436286bd23791ade2f986b69b971cd46e551bf888a06fa8dec5e90c22079a8dbc4550b2146d612b82c0a367147c2d951b1844e42ea6c4c1211b11364612a8d90a35f0bac1ae51a98a1a12b28d3c51b09c5469630c82530c9e25f28d1c02f003a098a004c009000600440da51a18c8e17428cfc6cf065d46761b08398a22303b40554237846e44428cdd19b233a19243238c16a33b466c65b864d1845466e31f86430c8230628cbc34f06a22c0a8cac6971c0205dc6f551918ab212ba8c7ca270a96271a0c6c18d1bbd461e62a837d184117be26b85eea127191c2ec90930d01460e2c7845e97cb039c5f25181847609820f1c54b03c545fe368885f22fb171c01a51058dc6441439551798a9a13ec66851778e761a828bac115120545ce2228578a2e345c4535825514ed45c61288253151523062ae8739118145be045806b065a0c9487e86d106ea00d235bc6bf0d6e1b14365916ba1fa09ba8b2c0550149456e6f581811dd1451627984f709f2311a3a7c07f00ce12e4105874f1109418e32685d092b3418c4af84f512b1418e27d84f112e540de458806f00d613bc27d88ab118a138c2b3803a955b031c00c8aad014939ae2b182009bcf151c242849c9bb316742ba4d75898622aa6b5c04103ae04a23b1c0450ec5253e37c8d7491831954394474582fe081410d407380e61d1245ace6b080a3762448c54711a9212e3f18d1f216a42a4006815e901716e432085d2900b1b2c35f84e68c1f0b8c03f884a8c17183c35f860a8fa7440c0ae47a98dc61caa3adc6570146108a32fc2091ad5011e3f989670b26046410781a8807743bc292890121de011c01d4453807e46641c087a90eb5017e3279036808f008c00c8531228e054a01dc613129e43bc276806d00d200ec28c85310c5e18b445588b1114e22e446088b5090615342db8647093e20143ed8d610ba2011c02f91451bcd00ee877915b007614c402fc94f04fa229c45890ef20c6153444880df0c2613b402f85190c5e18b48cc88ab118222d445c875909060a2422985b70dda3584419883b10161f4c3f984c90bda164c32f82050fad456e87780cd00da01a428c91450af638fa8a2c0cd00d200640128273228e15ec8a2494fa1de14644a7512b80d601a4895494fa28e456487784ed019a15ec8ad894f21f30cc448c494f804605c400c815321f2083c4a7870f11754586414915da0e6370a87cc06b0d2e43e28adc3311241253e19889150dae15344a78d32a2b3149487750758de241d28abc483093945560368069229b39d48a4c27d1ff9451e3799128a28b098c7164bed86c22fb289ec06f00d61224273513b80de01ac0348e751c0612f47325063a0c643ba89ac0cd0af137c60c28df0a2571a5c8958189225b05f46ef512b80d61a5c0348ee59be205dc6f14697831e062c0c08ee482cb09ac34b8164a1f301ac0348e0302fa388a831d063019a14642bd890100d601a41e78f59030239ca831c0cd120243e42ed862f0a320f3c2988671118215ec32e9062a1f32404298862d117124964d8882892031bcc83a48d391a643e247ac92511ea094412a8900a25301b403582ff065d449e0369127051a0a247e9512780da01a471a82831c4d44964058828a23f1d7c3f191bd07291d8e06c820b03ae14dc4408763223d448e0a9814d0ac212b288fc10103ae07020e2c5370389446e104810302c944661ba86d0832f065c0b7511185ca09aa351c059072212ac1ef469f8d3e1c7c351510f83de14fa69fc5130b5234fc83b510d83fa459c5f850ffa1fe44344e781211575443608e8123145543fe4fd8a8b023e2dea87cc899114e048c44f48d3a1f2232c09088d2a1f3047c08e8914924b094c12889249037) (ReplayFast.packedGroup 6 0x9c034806f07220f6298bc019004e01a4037931587220f7294ec34d25394c4e22483dea62313e4518530f83420f62986c6e918f14c2e2dc8636a6130fa46005307a26e1cc2631c4850906318a6d3c6e310d222246d3906aa60b0ea428983dc9b2b144c6ca53038dee18226a8c65b1aa23692980c52d0391371e2898dc6a40f20d490352ff8a56072297ec62f10314b16962878890231bac408872aa35f46bc34052fb8dde1cd4295862d0e05353e3758571090e353c39550db819215f2297c7350a5e436a728c7351ca10aee23682baa5f312142438c34a5ef151c6404c67949a13e463352f589ea4bd2873c23b21cd4bd62808a38a5e713d46164dad827a36b292ec73b24b94bc637a86d122fb17148be476f8ca60e243b752efa52a00d2408c81109911abe357853ca5db04649764b1b89ea13ec58d52ed86f212d294ccdb92531495e32092ec946b13d42808a34a46714343e750f58ca6495a6cac3a907ad2d2e37c90f4855f196c31182ae856b123c69142b18c9e19045a542af8c9e1b54158879f0f1248cc42a87d50d020abc31c42b18562215441a80bb1b2a0ad431c4b238c9e190459152eda0d6420c6ca52eb89fe13c451b4dbd901e1322358cdbd10a5126e2dc86d509061ac441987bb1a86126c18a52e98dd6121c2b88d4f0e5d02860508e6aa5cf1cdc3be52e58c5e1c2a971c1b303f54b86403882ca0f718b40de4895912a1cba7ddc65b0c461cac89b8d949093184c83d412b8c7204ac39847778de214643bb42b98e661bcc7dd42b18b721a0415882b9109218e259fcb3f0c7e19143208b408e1314c43844925924a164a96fc54d16394b762b5856d146947868f086398b7218e2856d0ad21794b6e3db883ca5b315342a28c38a5af15342a28b769b730e24953446388c636e296ac0330925499e250921721792c5636a92668c87190c58a52d38d4a179c1ed52d18daa48ca967c37d1bce485c2ec527586fa49d2966c4e509ce11242bc485d90ba1642965c8570d014956415888924a914ee2a2853aa593123c36852c390064b0a963c3e306f21062961d2c3093d4b1686b853ca587046418d481f903e200c6f352558dd615b492a52418ada481242ec7f310b930462a98c1099ef153c2a68b628fb311141fb473f87520f7a1c0c73f0fb20e02601c3a924812fe637b83a90c192fde6018bf68a7733dc29d4bf797f2153c2a28bf697f32fe42a48c369aff12146bf52c1a186138295fc2ef05794af62a6854719114aee034806b035d4ae62a28c3ca56f11dc20f52b580d601a40d652b38ad62e5a5c2c56d0ad62e12958d2b113f213e45c352b18a0213d44fa520996e60fa49044b678a9e15145b352af93da13dc59552ad949613dc6324a198a9e151450c522ba45610828d4c4890ac246a2955c48923514aa62b48cf720d907ae03181eaa45b48b4395529fa53e191431f8b4ca54f158409e8527096949be09e926ea54b1974865461b8cba186c33f52a38ada13d4882454183661502950c62d20f51dce2988772a53f33043258b4a987715342a28c3aa53b095c857529b8ada43ea65bc5510a9e2aba5a4c78913631ba432e856d13612cfe5a4864b0c8e2cfa5a4ccb70c9e2d22914c56b24514a6694c85490a8a304a94ccc890a9e30223dec7bd0d5a0c5294bc34d14f94a5637b85c70da14a4e02880eb01494a462b8856b18d94a3e9478c890a962b72947c5450aa22b52946cb690a922e4a945cb950a8a2e72944d2891512152c5c952898a8a15445435287869e0d3453b52858ae2319a941c7bd100e0c542eb8379023212ca940cba50aa22a4a93fd27f1566153c56e527f8aae1544609527da4fa153c2a88aaaa4fb302c2ab8ad6a4f749ec5b48557151149ee2a78551150116fe33285bf025635a293cc62f02ad2c7658e8545163d475e32a91d6956f2adc2a2854b15712ade61b8551156d431e8638da4a4ef193c3cf5275a17a36de6db883aa4e7120c6324acd8aaa2b32938c5470aa63012937c21f0401495639592550b2132162a3854d190949b6326837d1af52b362a3854d159949ae1be8d06a4cf0d349335085861a4212934c5470a9a2e4a601c5470aa61534601526784ae48ca932c4790b61498e320864515f9498627d8b9ea4bf1bdc197451d8a3a1bc43814d7b8dae35ea907d20f06294976867835ca4b711cc34d52598dea0ea4270525788de18ac34d525588a2494e32c869aa4a3014c056524f8e761a6a926c22d0b5944661b99118a49713c427d8c668c87190432145bf8b7e199431b4da78c26369c34d4c1788f21a6a58acc170c9e193458a4c17967e194460b46438c8a190c5894aa99552492c551854f1571492e2a8855717f12aa62a9854d0aaa2aa2924c053014d491e561855717fd49163218641183503b607680a68b930dd42e452438876111c35051e58de2479268ccd190945490637a8606a47f15b4699523d87ae013c1ef523b890a120c62f523989e22b1a91bc6e30dd232d291ac4f118d148ce2dc8641246342b42e9522f8dea1842916c84f0b2148ae1fe843b084548a62b68c5ea44f041c0a652258da61b545d64cf7903a33da8f2c73723c9488e316860a9917199464552218042098a90fc48f006948760b591a6a3a70464664511fa3a6447a90dc6f70c2117b613985eca433128490bc7ed107548562488034a427)) (q (ReplayFast.packedGroup 6 0x24a632c91069243476489b8d3a8fc30d2c3cf46398b721f6c3f086390ba5247632d86e3068622343a991ae84bf097c96048ed80b64c220fac1f50e511d060728740919710a425e888484eb03cc0348274917710bc1b2839490f7083443d480f8ebe466201dc80f0076232c27680470a420ccc35f856d00de01b466986130c1a187c494480f80760ccc48c403b8076261c465880f0a6222aa407d0f9007700ec45d880f0a4122ee19889308077148448e88bb0232248401d89311b8621344a0888912da1f2c09e8eeb11da06e44c94921923a232c2908531132d22ee48e88cb09da148403580690352083c4908997043e23b42a888ba924314c4465491d92aa1482465c0cd0af6011c290806b00d2232c0d6891d124224dc4aac8c512aa00ea49bc4f70315248686e8986923b01ac03481ad123a22ac280818a923b01ac03481ad00da13d40c58955229244ea486c7e3216a057a465c0230032232c0a9815500d601a449048cb933600ec4658919130e25c408c806b00d20cd4455813d035e24dc46b820f21e6078c3c788889197266c01d80cd0af6148403580232276232c4c9890d118a04f447681cb12e6247425e8fa50372250248ec06b227601b413e8f34921b13dc0c08f5e91970ccc89d803b0a4201ac49884f51ebe2434465813d1339243648e8023039e072c7d281b9121926a60d7814c92bf158466e49158a9e46da447c1b91a1513062b08dac808f130419980468983148437c8919019a15ec2b6895f0a421be448c856d019a15ec02384f500da01ac034888f1ffa38fc79a8cd31232130427a8613122a26760c0889e922b24642b6852713522452447c88f0dee24a2447c5e923a9011e37c8521008e24c448c880f8ada00ea10ac0db0429011e290880f133a1be44cb80cd0af625b42a68987222601bc036888f1ffa41144d98889008e20046c488c493671b8439585e90dee26ca447c521101e267437c8997130e25b488986e10a661cbc023c54d00d601a4444888f1002011a4d4c54d00de01a44d48889111e20043f9849d236216424d4c6e10e5d267637c803b133714842b6856b12e125562b688aa901f1be436c86e10d8214844cd803b130e370c4a0888b111e0d1c40787f3133a255488084ed0a4e23144c984870a8a13240be8592933b1b842a791410c9a26a24cdc6f3132f15b44c349738ada257e037806d00d2399413e8ff49243087c0d748db8a1a44f2458c56719a51afe036806b0d9a1afc19745218a42267415c899a8a43009479b8997263a1b941998337124222c417f90f10a420c6c97c88db12be04644b989590aaa120c3aa906a8c7318e4126829705ad3fde32a873b05ee1a7279bc3331c0e24824cdc99b12420ccc198899d240222c24cdc99b1c0f1bdc894499b93360334338499b933601b4703899d06660cdc49088b105fe14845a5912912b21bdc90889969c0f488c01d806f00da01ac03489970cba381c7218f371fee060426188b11af225ca703c03b0ace01bc036806b00d209f4379832f1c0e39a436784c319e225ca138c5b70c8e2224445888d106a20543a98270a44701bc0369222a3630de422883daa22712dc4ac896d09de267285ec60304dd211687182628de3083c42245158de21452218c5670861363e051931e9acb190498546398c8218e23b7c55f0edd2b3639e91b0956f2b3455b48398c8242f2205c54f08150ba617484291071268636c9224832f04140cb452f8de614ba425c0331ac9208e0319112883b1cf44d0441b80c6212a0dac41d0e4e106a002c17b1b1e42d44118013000a06d29afc04d21d549de36a9276a6bb1644427872ea6b70ea428d83dea6b31b543cf535785ea033a381c5592365145628a8702a6ab147c2d653538752469a3c8c54b090a047c24f879103c54936291924ca6a319cc34d534f866e0ccc4f9534d889e48bc2bb4421810a022c210534b82da20129a4c16d065d4ca69939328a68f1b043618116a51b039c0544b6796ce4a329a2c5470aa625229a1c6f909cd4c36371930c8c0318043685341844e2fc299fc6f70c194a462468902986f4a4461b8c88a31715dc2274007800e462a964c6f925914cf66b98c7c903f207c8fd52af84722d2a691c2ff1a450af614d82bc8b7f4abc59d426787d216fa094c267025102de35a80b706314aa62a292a8a3f31bd48fc4bffa67a311c2a78bfea67b15342a98c12a613022c99e515b8a9a165a05bd11d016e0acc2084881808622020c5d15b031605dc7004c6598ca4c2463e533d86d200d2582c34d068e2c1299dc2f705b92bae27d8a06886310c45754883868e220a99cc6e319a10a7e31a829ea66f0dcc1fb53358d9e0c6a999c16f065d476e36c91daa61b1bac98652f984de2d2a32fc4c30cbd431617f90c4a4e74be49398c3ca6631bdc99386d0a65f0cbc996c1110da14cae5b0829b176d4ca637c91f8860704cc01a430186020c0c01a4cd38dc6334c6d25327860a4c9a26ac4d5099a1b42993c307006907be70284c31ccd07b60f681ef036130de2b68c64985330a461b53258df2124418386d0a64715848378035026a12ba96ec0a31b6930de6158571186d28de96e8a430ae228da004c0670011358e6b18293051e09fc71a53218212042c368531f8ac62f5a98ec61f132d14ee2b5853aa6371574663409981320bd416c53198032) (ReplayFast.packedGroup 6 0x4bec666847e9c1b019c06c8d709323347c1cb4515819615e428a857c92df040c4184735820620c4726470592de26b4045802d0036255c1c8837d07d2396a080c7350e0a021c7068101132a250c0dc8d9311e11c160438e0d0112391c0458e5f0196184c37787048e6b3cd439a861913592396016801b08f2365c1ef88e507b504060658579010e3834045810113291cd60438e0d0112391c0458e5f0196184c37987058e0a1cd4399866f0af239a4080863513213cd679a89b682d304c40b48511035946ce561854d15b946c62a8854d15753496211841f06f20f8c692514f86a215443cf51378e4e1a6a896c647241943262c582070435175e32782c325b6175a84fc5e706b9420e10f8ae29a77427c5c14cffa10634ea417c82f19fd42b61de84eaa13f0df45b9505b8ad627da7fdc3a509cd3fce5ce825315f53fbe12a825116693f6e11385ac9f03037c8c94f1b809206c2774c64121593b8e4ac89869cdb11343034e658ae634fa725cc410a0228b270ac4fb09fe293a708cac302422a4a6fdc4fb09fe294a47fc8ff0d3537a627f8a38868b0bf414d83449bc30d0c89b880a9bbf0bac31c4ae58dba2b926a5c2531015341e1b983fc99eb4c8401a42bd86920af2553cd07239d26a636883210c2102b602880ac926f4ca401a48ff889a359a472c51f07212366104820304163ca240cc06100c6019c6fd47b58e4e07f23d4c4890ef71be40b584e68e1b15ac3d445698dce15a486447038aba072a30ec72705b116762b08936809301249464539891233d2284cd9f0ab2142c02c84ac8967113433744aba13e096c54a44a58ac212ca246c473154d105663c8a6309e63152207c08100fe3e021f2c3e5051e0a2c13f8fd287cb0f9413982831fdd0f967ed82771fb10ec62af84b486170c2c7fc90390bd2416a185c30b1fe617747fd430b8bc2177c81d42158432085210ec25104a62eb210cc61f0c4a189c6594215842a32ec30e8cb4842b18643118cbe807b00f48cc41df82fa063c0c98e008083040c0af40398ab21cf41078039095616cc25481df01aa46c42bf86dd008208743cd8d1f229e103c39e8559095616cc10a83b100d61cf42ac84ab0b6616b422886dd0e520d7431e841505d60a1434986691b26226c47488d9078a206446881430a92239446f88f1119a26843108e711c2a399c73b8d2106ca10bc29c86fd061e0c2c3868396842b103c193807306b901060c9820f0e7a16cc082817102de103c37c83b101aa01f488b818f1cc639b4033842f1c221d742bf820304321e5c3eb80411c96061e12382aa80830b941938e3c807300e40c480408203399429b8e5e808303548d881df011a4d0401c84950afe01040c3820f225a1cf410e879b0ef6040428f85590b6616b41f2848d1bdd061e2bf80d50072077c0c3821d0f36453c4724039841e1cf42ac91b30e7a46c40ef808d2682083c89684a50ab200e49aa85050b3a12341f28ee91dc6064410182148a0b08140bd8214894b367c10785050b3a123425283b11bd114162ac9354894b37ac6ef817f097a2722246cd9f0ab21674257848d02dd0f9e2fb826e87cb15640e384ae83c323cc17941df8ab2129425583e5026e1c0c9038415039e46c424a83c50762072c107873d0b5a074c06a857f03be078447f83e71bde06444728d4b0a11078639e806b10320d7454a8285059e255c047890a83bf1cf410785ad0c7a159c0ef81e1227d0f9e06a817f23b10f9639e820f06ba15fc06a91b1094a016425589a90a0a1c0c90384150e32156439e820f0b5a10fc0e981cf0dba1a4c07c83c507620f94472875f07ce1ed424a8de11e3646dc78e4de1a3aa0a4c7d343e587ca38346fd8087020e01ac20e814c9353073c0b892271bc10f962ac873d041e16b421f80f90afe20641f283e7810e041c48289a887cb38547088def23aa241437f87e3011626f44ca8957135a383c1f283e70c2a0e5a282c703041e12942558059039e46c42bf849502b2141408389a88a0b08140ac805903a603546f088ff04361e6c8a787fd11ca141425e83b11c19481e2ac873d094a074c0e791b10dba14fc1798728a3b31d143cd914f0ffa239428284bd1c19475624a87b50a0a12dc0948904a36f1bfc2844de183a6073c0b8814d020a378447f4eef86ca10bc1cb4de1832205fc6f748ff81aa384478d8039040a05ec47f821a894b12946c6c51f2321129610780d5236244b46cf81db03a6073c046857f094a12340e38de11dde00e40c891990ebe1e743a2816f1b1944b629181b08e07083c39e8702913306241078697225905ce89588988253032c2be40ff885a10dc768404181fe08140b981db008204a410d51b18ab21cf410783c7079616ca8d7c04d04c545264fc856d13e921fe071887ea27b04340b7513b88860dbc05850f9824e178c3ecc2ff00ae0c6a395c3690fb110e621c842d0b21198632a82d68adf19842b7872aa1bb1bd41d48610a08b05ac0d74ffd874e2412687c5691a1d3fd619a8af29e6f109c22d45158e6a145279ac61312013bae1808035025e0c6a6d6c55908f21ce466b4d89890613c4691d1e7093d337617f89b3a55e4be24cec6d519a21a9c91849978292438a4b9c97313c613ec4ee4993964a2cec27e89ec92e7140427f8b1e92e31b7c69149558cb6481c40549418abe108a49bd06f0959))) (q (q (ReplayFast.packedGroup 6 0x3440648005098600f425b8e970eb21d843eb87b905ce3a6c195867522be15ea121c0d101e2374407c8e9301ea3a0c13e8e8704860914019817b019233a467380b109963a5401e858f0ebe1e743a244d799d2339c213842908563a447478e9709ae44ea843c42b23590a461488e989fb30a3c74c4f678e721a9479bc72703913cd604580391d223a641e98e931e230f041f38e8e9c9b01a407880ce9c3f0c9c70f8e7e97e32fc45ed4d2985263a62465c27d1d0d06760cf819c910f0a0474c419d833a221c4658e92910f01ac21388871d21232e46580f30361232e0d8806b084a0eec747842f1d22022c0674887811610ac2168e971d3601dc85247f590be34a21f3c7f507ce3a2a3fac0e306ca109c03480f1079a354c3fa8e971196393410282031cfe3a040cf80871d2a42944438e9b0ff2347c1cb85e9064e3a1a726c8cb02e20f346a98e4901c6109c2c788870ff61e7410d48cb879a354c74680f101c6109c1ea83ef1d2a007444387f91a3e22ec46584b702de39fa3fac3cd1aa6038c213858b08b21fe468f8e4d11750f9e1f382051cfe0c9c72f43e785c2019c041842701c61f5c3fa83d501c6109c74a8f11110d0b8616f82e105c63a247438e9b04820f9a788c3cd1aa53bb611c8e8505163a62772c42d1d353ad67428e7b850e3a2a737c0f11d160f041438e989c1f10d47078e969cd3117c72fc2771d0d117e22f8e9b0bee442c719c2831d09117e32c8e1708be28161aa8e8a88bf3a6c21b8a05079a3a341b083951a3e1fe42288e330cf603943a08e9508be225c2bf858722e63a5a502c4b71cbe281473f4e5f897a3922502c0ef033a28140b74e4d897239261ea8e949c8f0a2c7424e4381ca19f422f4e33851e0f5474c4e21888a341a70fc17d0f05385e1e98e929c1f10bc2148e911d26022c13a4e0d81f64292705c27b1d3138261468dd08f2f1e5c07185e702e2067c74a858f04351e963d2883784fe3a623d2c3cd1d1a0f041e98e8f01fe17a41b087a5106d199e33384ea9bfb12bc4af853e9bf3194c8534df7a182438c6f8c057029d37be4f289db8ca2286a26ec64d13b5134e27f8501187d132e26984cb0da1135e26b84dd21f9377679285871e51264e4c98e2103023c9a4c9c1951be125ce4b989929bb71be42724a6f9bb63774537812114d5377608e811f15e9376e4ee89bf0246275a6e9c5630831225e44b8f11080a3a4a44bc40908023a42003c07b05ce18d42198897000d367636f823904c5361e10284bd02c533ce214918292c310b44b04ccd80b60e424dbc40112ee18d43fbc7f707f20fb24d1c05902a925de2008f3692df1c1416d496181be117c8d591988d671acc35d832e92bb189463c495b9aee442c16d494b8e02106c0098394929325247ec82931c4d2526144828b1c8122664e88abd02422a3239accf30d391a5e08981ca82531a5c44c8ee4807300e431281290e6a249a384c709121e0d2447b48f98286438a094c01b005604a440948839106245a472c8e509e213ec4bb48e592b613d44b044c78ada131a2cbc4550b2d220e278891a9093120c278849e9027098454a47fd8a3e07223e6c7cd129615144a447cd8a92153c4c54735866600e2384c347069a23e2382c01b0056098a377d34512ba15244a241298072368c0948627134904a63128039807204a2351c645051e0af201cc039019600b4309884920ea02c2159c2b705663bea29ac5491329145632b90868a071b0c366860689b302140448d8689a3367477644c59d6a3d9c0eb8ef082af021400d80890056098c16a4039852600e2095c4870a7900e601c861302521bcc062801b0e120fba094c9ad003600ac31189bd137619046d1894304c2242c54a8253053624cc441828f0f9a0a7415e40398072184c0948901136d04a63098619120226b2080ce330c6a390a01cc6f7007204a40ac85db0202022c309812b02ae181c36584eb098a134473784c3130a188c4bc44d1810e134431a8e7b12de385a268c089010e1cd470544c59346188c4dc415789a204ae01c812902b20404309812b0d9613ac0ab85db0116021403d8089010e26544dd8989097a13142618e6f1bba384c726842f06ca18d41f482090a6a39ec4ab85fd1b2e38fc4cf82e51c1a4d72095c6130c0e19640ab8039010e184c4d6899513761b5432088e5133e15ac2a2812b0e62384c444879f0676250a268c0cb0cdd04a637780398072032c2bc857d0dea04a42898dd3199904a6244850b09cd00e62ed8101019602140168613025212dc26c84d10af214542bf89950e0a374c6668495095a1f3c351908f0a06376c01c8e208a07022c04280870a06204c3fe81c30f360e6c45d80bf016a383c6eb8e1f0326085e0e982169ba7184c23683de999b00b400d861326291c162ad85590e0a26ea377c08b0112021c30986ef1c1639246fb8e4d0a6e374a377c6ef199a022c193827f1c7133363098dd3019633341f486f7064e182c33781571375374e06586f7064e182c3378157132933360808365085e176c0438ccd072e1f941278327046e382429b8e3e999b0d942178ccc8ddf176c080808b010e37bc7018dfd0a6e10d41b286ef199b33341f546ef9c06022c6fe80871bde14dc0428dd3080637fc3778994999b26443f546ef8dde022c6fe80851ba6032c062802d00360ffc2028df90722) (ReplayFast.packedGroup 6 0x3a1c2f480bf007e3a3c21b80dd1cfe08241fa807f00c646ec3f38775049e02d474385e9002902d630081b3007e3a3c06e8023005203d405a8e8b060e045c2488113084a10d406790db1d2d044e06e8e7f041201fc1fa80fd10460a340be91ca816b01fc06e8e7f04120fd407a8063007e3a3c05a8e9308520bb485a8e1f12e902d60d980f500fe00fc74780dd1cfe0fd4011802901f20a148b680cf1d2e02d4212865f07a60d5409440f58bb602fe01f8e8f01ba39fc07e8023005203448f880cf1d2610fc21d8e9710623a4205ad3470a06181c3658116807f037473f806307ea03f401f84250892110c21e844b1d2e3a447498e9b041a020c8f891bb22961ee425d8e9507660ef47468e990cf225da01fc0dd017e42d43af803f1ba202d474380f51d16044c0c183bd0521044e8ea9193053103d601780f50222071205ac03f1ba202fc85a875f04f2044c74580b501e900fe05f87850f7205941dd83b7077e3a0c7498e8d1d2a163c41b803f1d1603d43eb8ee4822703741408e99077a0ed40c19222817f037473f820b017e081407a8e831d1605946e881130381082e06e8e7f01fa05748d68165077e483474140f581ba39fc1fa80fd004600a40678e4d01a203d46e88e8302f608140ae8823216a000c40741138052008c06780dd1cfe00bc6748ce7041a08141048e971d063a0464381130c0a09ba0e2d0bd1d35070613c8e8681bb00a406e83271d0e09dc745810d9c9a481a06ec3271d0e01940868e8100fe0fd407e8ce5084a03741958e890c663a3c3d28e9b089a111c74b8e91041614dc1b282ed215246ec3c58d1f039a07140e0887b11760fc41f5833b067a17942f584be8f4b3a243d292068c670c9c74380dd06563a242128065021a3a0403f83f50892110c2258e971d223a6c1058537237607343fb8840897f12fc31987aa81bb0c9c086868b12c2374406e80db1d1625d61aa8e8292c33a048f88e9308763a4421f8e970a6e10f474d816503f225841e9860a92c305947418e8723e23a4c21e8e8f0bd22b4410984671905221e7418165240d21ee21283968fef0d941b18e8f1d1a0edc1da88871ba11d6613d82811d1639346e8474f9b223a4235bc2791ba11a2e011802901a247c4135c0cf08823a4a00ac01504d518162ff86050da11806017826e87eb0fd43008e9b05ce198e8c28e888c0303f4300844b089a111c7478e971d22198c73f84c310f642dc45d4663864e0fd2300c3f5005200bc1558e8905be3a2c7268dd104de17c62fb8d2888c317f430043f59d0e0b94744832b805e0aaa14cce8d076a0a420c8c42d08a23a4444b88370c6a0d8c3fb4111885a10dc2198e931d1e3a44045829880bb3a3c02e85e91d0e1d6432e884280bb162c10785671d1e0d8421491f108a20e5c68f87f9108619e474c83d51d2a16ac25c86630d6e1d3c4ba8e81222e138a01ec08b088a3934045844502223a6c0c88e831d1e3a346748ce71ba20cac2ed85e91d0e442c8f58e8500ba35dc1378e89005e00f4683916f1cfd0cae21491f1031e2fb20c8c16501ea06446e84111888a3a3c74684511c9a37441ed83d902223a0c07a8191a3d6232a088c68b088a39346e8842923e233a4673832b0bb62fb40b8817b1cfe01ac8c6801d006204442f89330807f1f9c74691f1007e3a3c2148cf306c2221433a867b072e12e474d85db06563a5a01fc58f23e200fc74b842b23b100fe746858f07ea0f046cd8dd11d3600fc0c8867b12c10fd62c791f11d3219f41fa84609b37163c10791f108a201bc17583c1076a3744746819123261d843dc88370116383241bd1f108a23a4444b842708b11f5e2258e4d00721f5a150c43700ce0b9c04082a08d6f47c40338165079a3a0c74682071b350a868f883551d06081c890883684670bec15686590d6e0e4c6748ce7088a4a347488d050fbe44c41fc82330bf20b1474482e70c6a20fc0cd82a103763a048ba89a8858b0b1472342339aee09bc7448233053f0b9c14f528d8bb64a346e892af1cd23a1a957d207251b05947418f3507ce3a442228e4c8837106c1ca5227897a252a912c2e31c9a3a2a911d1931d1948360bf8e94a40f09f46e851f181be038c8e551d988b20fd61ff83f49b0f05fc6c351d581c203748e5ce8302ca37428dbc5fb04dd46b60c08dd0a35705f474151838f0a1f9c1cd515f9d32043c00750c9a16e058a736c4c30735132e1498dd087a30b1417d41678482059c087432d888a3a5a087ce7f02ca3a0c08780f11d3200e4036826f0bb61bdc19683ef02e206ac8e583d1077e3a347498e8f06c210a41cb87e3216a058c0ae84c301fa3a5c01a85c51cda3932196c4cb1d31059e74c80391dda132c137832d01f201b41dd83ef02ce393401a84410b8a181a734d10b1c8f0a247424e4381ea241241bc0df031e43223ebc3c11d311d661b080e30852019c3fc87b91a3e0e5c2ed8d771d120204173810f23751d1674c858b1c85117e1b2839682cb059474388370782117c74744d7879a3a3222fc3551cd23a2a0b2c1651d320f04747845f1409132e0268e4682cb0d54007c28f1d150036006800f02c9090e33d91f0821f08141938e7e80c3043c996403d81e2374407c8e9304fa3a1c01e84d704dd00f60788dd104fa3a1c01e8e8f048609ba01ec0f51d0603c46e8817b040a020403080f91d26)) (q (ReplayFast.packedGroup 6 0x3c01e810f1d1500f6007803d1d3603d474c803900d209ac00780090bb60174747803d1d3603d474c803900d210a40678447017e3a443fc83651321003e07a8e9901e2003a004c0f51d3200e405a8e87001203243ac400980ba3a3c07a8e99016a3a1c2f0803d1d3600e40b28e8300d204440898e8b0012045474980cf1d2210a422683651d2e0e5c84a884282273a1c07a8e0a8223017474780f51d3202d474385e1007a3a6c01c8069021e3a2c33e826a821f0174747803d1d3603d474c803902ca3a0c0348009022a3a4c0678e9123e210a422683651d2e0e5c103858b0fc6347c3ce87f9043611640b88d53009e0fba05ac0f51dda09ba02ec0f5007a3a6c3eb8fd91d1500f607a8e99007201a4001803d0bb6177c2ee8e871d1e35dc74483bb1d2647c4216867900ba3a140268239006a0d7c1b3836f1d1a26dc748405d81ea3a6401e85dd1d1e39bc07a8e99007a176c2ee8e8f07763a4c2ef8e871aee3a2401c81651d060edc1df8e8d1d2a163c0c8844323d500f607a8e99007a09fc743403d807a35dc885805c807b02d407a8e990cb200e403480030c1600f40268239006a171437b8606807b196407a80b50c163a6401e8e931d0a01740b38e7a80bb03d474c803d1d260f1c74280b51d1e10dc7468361072e1f7c89880f300723a2475a823523d610ec2348e9105f60ab414f403d82223a5405a8e8f01ea3a641478e8b0cf247c40b28e8307963a3406e805d1a3e3a5c3fc803d021d044608981e7016a3a3c07a8e990cf247c421b8067007205947418cf30ff21ee468f839707360d9425b84b9097a3a4474b8e7f0222111491291ba822702d474780f51d320a3c74580f10cf247c421b865900720594741860b23d6044c74683cb1d2a33cc3fc8d1f072e0e6c1b284b9065a3a42089c0b51d1e196407a860b1d3200e41478e8b01e247ac33c91f102ca3a0c06e805d1a3e3a5c3fc8445021f25dc74840b5821e0e9c08780f51d3210f4749867902ca3a0c2248e970b1602d465383bf0b5502d632c810f01ea10f474980b502ca3a0c2248e970b16110c08981170e4e19543298201166e32746068ca515b20d4412985b9112e175a08bc659249d044e8f78739226d02d608782eb01ea3a6413d8e87074e02d2087c0f51d32003c07a8e990072393207ac10f02263a2c17080f51cfe0f4c74981651d0647c4724810d885208140bf84bd021a00444a5410d82fe0432089c1651d063cd408b81131d35045e1e98e9302ca3a0c3eb81151d1e0f9c7484113879a3a341e98e9302ca3a0c1e08e8f00ba0f9c74b803d1d2103d670b811301ea3a2c1e6815b022e3a5c26f803c82b705947418f111d21045e07a8e8b02ca3a0c79a81151d360f041e68e8d02ca01747414115888e3932089c1651d06000c0b7819d033e3a541e083d31d1e3a4c1f38e91022203d474583cd064e3a34743836102263a5c25c839504e6070c3cb8e8482270f4c749816507823a3c74183e71d2203d474583cd00790446741820704063a5c740844517e215d207ac0f5021f0f0474740f589ae0f5472f82e102ca3a0c74a83e71d220d8421491f10326043473f80f51c65043610284bd083503d600180690116013411c803506e633a4673916e81bb10a443a40bf82ca3a0c2148447089a3a4474b83e70e8902d6745826f04720a1c742403f8bee206a00ace99002a17dc74383d3240d00562208e990d1219c2006c3271cfe06040068e8f04de176c2f88e9b02222fb406d8974801b0c9c8db8e99021e132a004c0f922d9000e018803f1d1e000c2128435085e10a474b8e911d260fdc23691728007003474b80bf001202d4740803f1d1e037473f83f501fa0074011802900063a2c3348e93002a3a0c10280051ba23934078844507de3a440b880830e01005650280038006397a004c00d1d2e02fc06e8e7f00063a1c0048205110d002601f8e8f01ba39fc25e8e95096e003474b83f501fa002474d80f5030646ac411400980063a1c01f8e8f01ba39fc03183f50bd200248548d1f22a60052004c00d1d2e008c01480831d22111408b4003800600fc74780dd1cfe03f408a8dd10c02176c1cd87e3216a06040b040038012003474b803f1d1e037473f83f5005e12dc25e8e950006056c08a8dd102f63a0c2cf81131d2204340cd40038006374408ac0b51d02045406e8031003a008c014802f19d2339c13793310be6457a001c03f1d1e037473f84bd1d2a12dc004800d1d2e02fc1fa80fd00061d941028e830b3e15da0c1c44d1add044e22285748007003474b80310106000c7489199088a0fdc3b0857507fe1ee48e04009801a3a5c05f803f1d1e037473f802300523a4c630843f1d06033c10280f31ba205ec00484b7097a376474a4009807e3a3c1fa8008817f008c01480d123e2033c21f8e92801b003474380dd1cfe083401f8e8f09860fd407e80bf2296020433140bf805e02fc086c5db04dd003601f8e8f021a3a6c2f480dd1cfe083426183f501fa02fc006914a821b037473f820d007e3a3c26183f501fa1a2c8a580f58062020c3a740b581ea3a2c05a8e87007e3a3c0c180f51d16475408940f581ea3a6c05a8e8700521a2c08680f51d36037473f820900fe00fc747806307ea1094223844d23763a4474b87e706ca130c1ca41839c1e1ada08bd0db019d03d601f8e8f016a) (q (ReplayFast.packedGroup 6 0x14b434a8b7f02f207945c68b970a8e15cc37186d30ace24b4497873d045a1ac4547859f125a24bc1ae935722820d4457f46b18e7a15744cc41e58d2a2dfc0bc856703ca2ed4278862719a51abe1c284ac8d2b148c496892f08391a2e2a581b9258919f63138bb48bbf1574869453d890a235429e811925c505e639e85df02f22eda33cc55324d5177e29585de833b1b5c0ce45df8bbe05e60bc91e88ce30ea437a848909c1199e2ae8fda8c5318845d4417982f208b4662417982f207945da85430ab215742ad8b7f16de1b5c2968649045a43bc5db835d0c4e0bac88f8d2082f305e4116817908a216c20bcc17916fe156466c417993fe11440f28bb50dae05e42d485ab0a8615742ad820f151e2dbc5cb811f0c9203b45ae45dfa1de2eda0bcc9ff0c522dbc2ef855b09da1b5c0f28bb5090605e45478555023e127c401867115fe195c33c8667176d19e60d38d348ce30d44325874c82f311442ad81788c5313b44ff81e5176a19242a9852b0a262edc5c686290cce089c5474667976a047c3138d888c53120c36b849513fe11440f28bb521762a3c0a88b97023e15c46c48ce31dea19e40ea8d4e8bbf144c5c6459fa1aa07960f2852d13fe4bf4112c337176d079697e8bb708f2079411285aa8b3715649264225845a47a20d3ca8f11e6069c5ae81b9172d079623c8629176e079439c892d125e166c350859f044a2dfc2788b8d0ae6433a112c59f09da1ce42ac82250b661a545c6459f8c522edc39c81e50b361a6c30988b08b3718a45db859b0bbe167c19b86708b3711342cd867c8bbf19643148bb703ca159c39c892d125e16cc2ef86130cce2e341128b7f220a13fc34546678e7216cc39c892f125a07942ef86130cb218a45db85670d2a4412112c739125e24b40f285590b66177c2b984891b3e142486786a10ce61bd42fa8667044a42fa34ac629176e13e4345c22d13fd1a2611785b28c5314ac31481e50e7218bc23c869b089a4d420f2c72703ca1a2497f8bb68d133cdc29691e883cb19543298b6f0c7a159c0f28b970a922bfc1138a8f06a244fc6e58bb683cb2e345cb84870ca62dbc107865515fe159c1138a8f06a2023c0f281b916b919f6496892f24b919c698089fe8cd32bfc1a48b5c8cc718b43b9465f8c964afa319c63f1aa118063008cbf0cca3302300c65b0cba32f22f8c6f509cd17ae775813f21c517a61a8808f0aae41fc16145e58b8e0aaa2f0c6b10cfd177e47f86a48bbb157c25645d785fa0d1c18a4587a2d60cba29bc65d088507760ee85928a0703ac47144df8b0e481226bccdd1529133e114835c89974a0c2408816897f0a6c667449d89de02d2148c56104010a1e148828688871a0442990730e6110f62268672887711ec2d94005885200121fecddb214205b46ad43f5a1e622243e5881d0d5e0d021f8c35106962c321f5c6d71a310f9e0c58959118900262198008877f39742018e5a87633a847a14395803e00bc0a7436f828a04cc8be436591320d9408f812313f90d96516811d16f902ae07480aa868b0ff40da433d86fa499a196c10b243d0cae39c822d19a90bb617f897125dd0b86399877c82d30e8437c84890dba0e341db83b5264e0b1c0b48b4b21fa00d2076c34b19f6078a028c05101d90b167e284051d790a8602880a6853f146c26742998ad62492148c27f12910a1e4a4827d04e638ba140c6551bf109ee017801d04c109e622a867e84d70dd41fd42358ca61ce483c42339916323210dc73b0caa0bdc352420b86fa418a0f3c7d91529077e0b58517038209b454a81d7091e0eac27341d78386071602b804d0359070e01a812f1089070617f8b4a837715642d9419f845616c20cec555023e338a090c19d023e0484548419d958204745c0418ba28a062c27f85011855066e70a8e4a83230cc45c8418ba28a062c636418d88da426a0c5d14509fa30d20c1c18314aa28cc2778a408307060c9758a28830713ec8e4417b82f63ca40c08e2282f7063c0be8e0282cf0ccc5004165896600020adc1df1325045e17e8641069e095c1a2829b236a075c18a41158a221f3a089c3890761044639d8d0081eb0f8c6c740f189e202d205fc34916ad02d6241837d0aa6127202ed1b30aaa1544623403fa57a4ae4623403d8cae4b72007c18b030a06540c6400d81d6014c05491330ac6338417d400986c634f2001c00f018e03140048dd1000633a4673805d1d0e0c84194828d05123a2c7428239002a0034746401584721fd2007c00f00123822007c0091ba23a2c0078e99002a017474385fb1cd1005605a800f007a005474d80bf001201b48f582a301163a247488635064e0d540d48129117d00f605f803d1d120224078403d801237444658e8f007a00246e88e9301ea3a4468287df07f202fc0078e99007e47ac74d808705ce18d441f8e81033606ec49e410fa2a608da07ac0bf011603c68f580b4817f3a3c07880b501ea0bdc393800f007a109474c895b0bee3a6c0878e9312ea00246e880db031e2fb405f410f81ea003c74c80091ba208cc74b82a1058a3a2207ac0091ba2017474390f91c8d03c60078e990012374467480f105f61a543488d010512049c74240f18012374407882cf1c8d03c66748ce7119102fe1e28e8c807b00f405ace8700bb0024903403d8bb600247348dd0801f132c004c0090bb6) (ReplayFast.packedGroup 6 0x224852487b8ae22e1a43bc407080218da43acf610b1e3d6a025c069009633d2429c34714d9212e92385550aa62aca421cb43169a24845a348418242274c0918a00848710b412141f9a22e07e241fc90303f120de368831b02161fd2418c08105be42a220fc41f22ca1062414c829183619445a148298c9e193458c42b185622d0c3228cb89037149c0894791842213f43c848178daa191c3f047d98daa3ba208fc11f10d10d9e22a86828213146c0b581ab0fb200bc2488109053e4be2122c4fb1121045624481152556199c1c2836702624c9c1228b4a902308f4131480f810a0b52404c3a90d391fde1e390448fb305ac0d59045009605521b3d3251aae053499383670d390fd60dc854b07e91f5e7c3867b1f51001e0e9820301aa001a3e5c4890819047e4008890823b1f2c708811f023a2e0a3e5ca3313aa048c50147ab917a49fa3d4c54d15111e9632d84428f2f191c5b8478b995e13f462d47818f02296c3208a648f03191c31f8a588efb286c3238a208947128c40485d68d93202418a46bb8d861aec36486cf030d1dde5af8347069e2a7a3bac34f06962d4a3b9ca9715122a5c1a58b56826304c40a08034842f080c10b46798c9a19e207bc0f722d90a7e37a829e8eb310d4736410d81c6043215ec64505791d0621687408ccf149c3ac459b8e7a166a23dc73d0ccd067e23d819e8ee310a444247658592439a378c04d0bc502de17880b6891b194c246466185ee198234ec5110f51142632a933a8773122428443938d8a18ac35e86070e321c5c34d83bb0c120c9c23c83a90aee1db434e835506f60e4c3b88001230a104431a83b90eba1bc41bb4761805a212a3a7c06926bd126e389849a8e8b0c1c99747358c824782399c64124e91c363208fba883b148c20e46b78c9a4b3a34aca35255919f627690368cd31b7c86242bb8ab60aea314c55b1b8d18562bf92de8b87151c6bf4597860a4a522b4c05721d5085e06a821680830824020400d859a003229cc55b0b661c7c20c451d8d82467a09ac147026a45f214cc3d3079a1d6a138c54f06fa13ec55342258c4a312a0eac54f0b2d06f62b6935c834f1954572417982f22e840d38b8d03aa13d427b8bb7037a27fa0eac22503aa2eda112c1bd13fe2e5c95081a7171a121c0bc8ba10a8a1bac2b68225176a2ebc32e881102fa0a620dec1a7171a1bac0bc8ba10ada08945da870b254206f20eac1a7171a1b9c0bc8ba109ea08945da8b970a8a09c45b7867d0c5215a4434887108a220743f9906d1a16343c1f186950cd2075432b92dd151d09c60bc8ba1172e15141128bb508aa09c21c0c5b70b860e02138c1791742069c5c684f5044a2e5c33e8568834f09c40bc8ba10a3a069c5db451da3ca09c611290df176e19f486f8bb704e22a3c28e8da510d221c4400881d0fe62e5c2b18179174215142b58593041e14f430a451d96de14745db873702f22e841128bb508aa153c5cb856b0b2220a483992050e6914760bc8ba1044a1472138cb9702f22e842b5822504e22edc33e8cd284e308945da82710cba1adc5d74271844a14e46bc8271176d1476959851c84e31b8c0bc8ba1176a18a4433907304e114e611289ff0a721c345db87370e661ba439ad07b175d1cce0bc8ba10422154414c8b968e1b20b4435867d1b4914e60bc8ba113fe08442a892b30b2509c63868b96844b08941388b8d0eee2edc0bc8ba1034f13ec5bf850113fe069c29c422582f22e8415c8bb725661b8c399874f02f22e84669913f0c26089457f864f17511cce5cb8733171a09c40bc866917421cd4687820f1a991cd63998b8d02f245845d0473382f22e843bb8bb70e6613ec2808b7f13fe438488f47338eee2edc0bc866905ee1c443a78ba11752447c3998777176e1954309862b175e43a42db8869106a25f42e8824d06f20b740518b6f0cf246a45bf47338dc64acc11241a78ace1b8c0d3470187c221dc1ef46298c5241aa28ecbb502f22e842a784550cfa431a138c179174213d427b8bb725ca27fa0d3c179034e12dc2bb41bd8c262ebc1388ba8834f2e3437c81bd13fe2e3438087450a3a2edc399873509da05e45d084fb16fe12243ac90e1034e1b74496892f0f520e84993816b053e161a3acc141071a12c2399c179174215342a88b7f21c22a3a28ec7330a391cd60de89ff0e8a1c045c6817917421cec6bc8bb70da6089433487350eb21d8466891050c7a494a3b0c62517511d66496892f05091cd639d90f70e6908967fb821b0cb2114491641bd8e8a1c045c681bd04491cd62c98d33105218f483987348e9f05e45d08545172d06f639d81bc8e8b2e3438087450eee2eda3a2c61302f22e84669833709da13ec4ff8b7f02d61be424492cc8e031c045d442798c9209e2380cbb5171a1c04309862120ea2eda380cb8d176a167c5d7874516fe191c0bc8ba1117a2dbc2a784550e021d3c444872e8e9f05e45d088bd16de153c37a84890a1a1b54496892f106a1e7c88f90e10ac227fc25684af0a020de41c68385026a2edc2ec932322fa4c9c3c0824d0492092e136824a8e8b1d1435b8cd3176d1d160bc8ba109fa13ec4ff8663176d1c060bc8ba1218e2edc35bc73720f5185645e8b7e8b3f1854138417982f22edc2cf8e508d2b2ea486a93588b3f05e43798bb684e31974138920483cb1b5c6714179a3d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3434c83930aca34021dbc4d9019d0a860068015047201341eb90bd23ae178a006c239001a09ba07ec13109610036057807707aa0f041e98015009a08e403485db0c5a17dc13183b7108a06840978143001a159c8d385b101fa0a847ab8d2d1e9a3d1c215858f01ba3d4c68f84010ff211640718f26854330dc2b390f111ca17ac1508ac718ba240c5e980cf0372113c68d83b0854313c461440fd8ace03f42c48ddc81fb117c7ab400d876e08e40268263015e17e44228143034204642f185f70be618b431583d507820f4c30980151b3a01a400682a1010a0b341e3857701f90a8611c804d0bc621140d082a10e3e0b3c1ae458f8116163a150c239009a098c1e980af002a01a415081b50846022c38d858f876217aa150c239009a367400a80af0c260f4c1e083d50bf218ac31685f30bee178c13183b7108a04640d08143001a01a4150808b0bd60ec48df8d2e85430edc05783d3002a0da4021c5f70472013413190f1108a050c554807707820f4c309824d00d20a841e3918b019d003617f90f100ee013412680690b62169c36881c700860bac167800d213623241ab8e212336150c1b482a1078e12e42538aa51b122a8a25ccc270f4a3092253c4a7177e24745e044a7869644fa150c8d1129a254449a809586964b42021c2ad00860224042861d05b21c7c2d940438b4e15fc87885db02e201a42f580cf06be0ec4212853917ca0da404a8f251eba3cec7a58f451e323a9c03380430c1d025604a80d901c63a7204ac2a108b21fe43fd8d1f0f3a0e5c0e98f411d4602547a4445f8b163c9a1e3c29f091e485207ecf5f1eb23cf407e8f62876f08e4026845f015d0ec61b9897086d33a841d88ea508123d42150c7670ed6347c3dc839708b23d342c78f22815f01342f180c30bce21444ac407b8cae063200ac04d1b3a08e403483cd076e01ec01c80af0bce030c88586f705420f1c00a8369081d0f2e0ac820511b208347b643c78d8a458c3034369a642178c13181370e8e195c2f282d885430bfc13140af847202bc137415d85560b6204bc09702b9074e8098fb51f063b3c2c78216815f01a402683cd076e01ec01c84290bfa1c2c37b85db094e01dc0b883cb078e367411c8263108a0c5c87881d7034220dc1af838306d20dac4799189214a0a842f8874b015e20c43b48d1b1a5a34bc68e8d2719d646e425c81d3158920c63c291030fce1e6c1cb8d551b5633e46a081d310fd1da63c181631a8e12ec6a4474b9b5236ec6958db3097a1bfc63244298dee08e430382630b8a17aa213c429085a109c81d46f1821a405a253c23908c3013422fc199108905fe2be85b081fb19ec49240d1886e460a04bc4bd230501ee20783cb076e0f1c11c804d01a21d2c0ac807b02fa025c82f9041097a20c40838fa1021608e402680c31db2442c0e985f1139204cc131409780f6041c07e8031005203443a5820507960edc11c804d00d20574881879b012e411c7cb858f10fe085c0e78ed322d2030c2748262812f03f4102815d0f0a1f9c071810b020e0c1c0268d9d047210a413785db07360e5c25e80111b8a233c230883120d2179c171901e80f71d2c06883cb076e0f1c11c806911da01ec6e28dbf1b5e240c0bf842904de176c22f407b80d208e4476874b01a20f2c1db83c7009a367443a83ef02e20ca425380872216176c03d904120a610bc22f407b8ed2021403d8087009a0fbc0b8874b01a20f2c1db80e30de2233c15680968ed3442c2ed8085010e01341f781710e9603441e583b7078e030422f90410ed20ab4378445f88be1f8c85a8d870f063e9a22fc39b08be12f482b47698166025e76990391f2e100c0e98769012d25860e988d0919f0814214810d1046040c7d34875809a367411c8069018a2584253474b81a20f2c1db874b078e01346ce823900d20c9c6988f5b1e9e21d479f842904de0ca419085e7119e176c0b88ea9106223b43fa8f55010e117c78e87e30f3a085a418c12f04c51d2e06883b7078e01346ce823900d203841938d311eb63d3c214806704de0ca419085db1062041c0858f1d08c201fc10185e31eca0ab4171874a9063019c69880e111da1fd47aa80870112117c78e8f391a3e080c41849618dee442a4adc19902c304140b740d1879606847e783b71f8603440cc8f2b097a05c41e38fcb085201346ce823900d209bc6af85db0dee0e6c3f190b5223605847b780fd010e129a068c3b703423f0c1e38fcb08520f2c7e78d5f009a367411c80690bce0fbc0618fb7018a0344760910b00fa1bdc25380fd060e0414083810b1e563dbc23084bd04123f44171914a894f1fd418b8262881f08e4026884481cf08e40268845064e3d940348dcd1b9e06847e8817d040a129c04280e7119e443c16480cf20463eac207900f084a038408182df1045129e0d089011fee0c8488586f7064e3d9411c804d00d237346e78959059e179c4648357034a41a4253904d0c0e12f42e2880504c6075c4c089851312360448e44a79b9a373c1d183a90c0a042c253849292b30d7438f8949a30a0b62254c4a91e2907260e48479261d24be4449204925b0d2c1a38a92924b41c46578c7f09de316a47fcca10ada31ca46ac3351755232e0868f86917722ec79682031e3d22ee10482051ee122668fe8caa912f13c498847718ee2221e6498b2e910b) (ReplayFast.packedGroup 6 0x3df480280138206025a006c0af0012442c11c804d01ce098c2fb80c1017a0f4c00a80690b1e1c6438d91850002108c17381bf1b15002607383c107a602bc03b8171034a103c0d0800704720134034807d0ace083413785db0bee178c131812f0276002416681cb00960034045858f09d2033c6d482e90bf9003600380af02e201f411c826f0bb6012c207804d01ce098c09780090276072c2f182cd07a606842b385b1041a0f040ac8015086206d4021800d002603640718eb88097083426190c90eb100367689035080a4092004c081015e103c11c804d01ce09bc131813b025e050c2f185f70be618ac33185db06420ca41e981a100fa159c2d883c1000e05648d3820d02e2069400a8d9d00d2002c4d4804b0a7e020c274835f001a2f941ff83b702c61dfc3c283f90fce1d6403f903501c240940049004801b08e413181430bee18ac33185db0ace16c40ac91a7041a05c4230806306c601fc121800d08ae249422f40638862178c15685db041a05c403180e1044610cc08184c302bd020e0168492810308e402680e704de178c31580af00ee1d941e882cb129101fe03f80e50c0501fe215820d00c601fc7cc84d91ed63de433d8081210d01f611c807d04dd00464a58011083501f620780af009a08e4131813b0a7e075c1ff810d0cb201346ce8015000e103c0d081a5015e05c407383d30782176c2fc85f30472098c09d831717ca03fc2168159038e08140df80e30027018c03f807d2376208c3f38013072e3e442018eac80fb01f40418eae80ff01fc0f541bf815e103c11c804d01ce098c09d8be50bc60f041e98171034a06840038069011613a447991bf0bfa06fa0e3c069038e2fac04583c70096169c2bb8d5c8097022c36883730095071e20184011d6d03fe1ff80ff1ab23ef47e486d1068a0b1207fc20507963b4407f8ed719fa12f40af86d10206071c75843cb840a01f406a83cb2056409421b9226879701f41ff840508b240fc6d490350da20d162229336821b075c1ff80e707820f4c0578171034a103c0d08007002a01346ce8239221617e42f985f704c604ec18b8be5021a370483090431f9a40bc76d86d1097a08141b080d5080a106c82a8425266d04361a283cb021a40c42048ede8797409c2048ed4868b3efc2048ec283af039c1e083d3081e02bc0d281a1000e005411c804d00d2075c1a283cb04de03860b882390bee098c6e0906120863f3480d902f0b1e12f410280e106c24154217841a8797075c1a280e70782103c05781a50342001c026823900d209bc1b1c17102b208e42ed85f704c604ec005858f0a7e109c45d83cb01ca0d8c82c903b021a3f1a1e5c42920410d8e04180632376208c3f381031dde3e621a2c0e707a6184c20780af00ee068400a804d1b3a08e403482eb2216198c31585f705f6098c16682cf027600041ab858f119206d42a1919b0972129c2218ab083af039c1e083d30c26103c05781a50342001c00a804d1b3a08e4034910b0cc618ac2f18263025e04ec2f8918506c60b340e581d7005a032c1a289530cb625420ebc2cf059a10b4131865902e205641e381d726ae14e41e585fc8a730d5c17590910aee111446485390a86466c25c84a71562196c55745fd86be176c22783b110621da21b1c239048710b409d85db0cb205c4005858f0a7e17f4121839b1dde037425e90288487090c7c88f8b06c610b426c8f791f223e2c33d80e5136d090e216806300fe082408182431046180e0718fb48bfb1f8c68f90b50ff21e0c3a084d88be3103c11c804d01ce442c1318317015e04ec09785f30bf20f041e98171034a068400380151b3a46142f8443388664092111cf8d1f0a3ac41118f9a8be3176c0e585f10bfa082430145fd9f3a3df47c98f8d1a8a12f421b86d1073638843ef85fd1f35180e0818603200a40946d486d11c4240d400487d30fd5180e21b815f097a36ec815900b0da20d847108397209e1f7c2fec3f90011057e8c1815e8be340fc82e902d1f3e0f2c25e919d0206243226ccf8311963da2073c23904de025620781a1009a178c6a6804d0bc602bc2078239002a46bc09d812f028606943858119000e056412680690dee136406580391b0219bc07385e50be2269449f896b1372155404a45f18072196c4dd8969127a1b4c3718555069636248a089810ace4d4a2f2c8e70cb623a22c4cca318ea2134627456583724ba226cd17d006a0e8c1eb83930c0d10ce03190111da240d47e082e30866081411144bb8df2139c40286c70d9e062a258c33302f11186040807d01063b3222fc0d901c63afa22cc3610019062e96489368307062c0c144298de23ee21dbc3b7097a249425d9015207e19ec82543b780c610a4261905d1f4a419c1db901c885340f47ca904920260ede03f82428543328c65d8cb910423242033c4bd0ee1001e11c80af08c208e4003826e801b019c21b8d70800f0a8411c8015001a46bc057804d00d20c8418d90f10342001c1dd83a31dd6021c042808b007206d41b48ea91e56258478e40078852178c0438089010a022c01c82ad1eca3aa47958f551e72001c78e42a1834a005400682a10c060f5c1c9c4410cdd069611c91af015e069487142a1815e08e402682a1034a2112150c0af00ee0a84234847908de08e40268069221646bc2f186550642438c3f48143076e)) (q (ReplayFast.packedGroup 6 0x6d200cc17312d9004609480110032011c46d803a8033006454a8e07004618c200cc0110dba1de40368069003200946b1828704c20b3c46440238e761de400c802505920374130401184460d6409480ff0446031c081823100221de4066806d004e008c00c802501c6035c1648729038e098416980dd0cae07ac23f83912632068c0e58575051a09f47828f771fca3b247f48fe70ec63fb20e3c0250032035c0638213059e068c0ed82fa81c704a407f8223018e040c1188779019a01b403480e3050e097417b8269063e34040d18657038d09a609480ff007509763bc80c705f61a44680803a8447004409480ff0206008c00c803b04ba088c134814f21c509a609480cd0af6148495d828d04fa0d5c03680691ac63ecc7f683cf0b163fa2111c77900320094111425d819a01b42bd899b03df0a2413e8fd6802303fc09480cd00da01a4008857b133638fc1398e2c802307bc3bc8019004a004416482239a020d741678260802303fc09480cd0af61c7c012801901ae07bc29082230022009400c80d70ef201b4034858b1c7e09dc4648e5484471de403680691c3609dc4648e1c83df03fc09481ef0a6603340368069034600ec36f831f042615ec4cd8e3f04ee3952109c7790032282c1678b4483df04a407f804b02060334037806b00d2380473181ef098615ec73a41ef8096031c0358069004600640f78231029e465445541ef80d201b471e92bb04ee0d54729404ba2263b8a008c0ff025203342bd820f01fe040c094806b00d2088c0d48103041e04a407f8223257605c4290806f00da01a4011801902aa1b7c13881ef130e235c10982c5002238dc71d83cf04ba012a008c2c503de224c103877900da01a400883cf0596358c31386931305004603780691cc210d4008826900950b2e3bc80c700de01b403483cf1ac60a1c733869307a2020421a82e519dd0b16036806b00d20b120f7c06d00d601a40f782c59bea37fc13f83cf1c0909c603680691c7e39cc13f83cf1cf107be037806d00d601a42618e611c6e0f3c13f81ee844701bc0358069004600640a783e70a6646547008e631aea39d207fc22301fd097630f8e40821b01b4035851d0219088e094913483d70334013865707ed074e1a5868a836b15ec4cd91548207040c10f820f025214840da81eb114e19f40e986e30a9a22520f5c3370369074e2b380ff133506d64b68103043e231409485210ef201b403583311262147435f90e30cd204640b9c84d130d058e2a6856b0a79044632981108207073c094852100d601a40b1830921e2438c89481190df2074c0ad8103109a229a0b1c129036a0064011815322560b12094c12902c611e410d862b23ae03343394163804607ac09484790ab6156498c85a302c600642ae814f155a1c0c00c802504c20c7c0b988f5002907ae0948019004a204c03680690032009412e81eb04460a1c00c816300460534012825d00da01a434888f504e2234c6f2827d1ded09c63bc86dd141602f2111c019004a097407141eb82c6008c00c8227017a054c16f81ea8253031c00c8025044604a417d827082530b7c3bc802300320b2c66385590aba053c09490e305910b2e03680690032009416580e31ac6098c703863085bf01b403586b285971afc066806f00da01a4167866f050e486c31842c9804a0064131412981c601ac034802300322a541aa814d02520b164628333113d09c613080e381c609f489342438a5643ba111c52d044507ae3bc80c700324d0446081ea844701ac034820d845a06ba0f5c2350151058e116816283b7194c98c868f262d075e367919083a714cc0a4803a82c702f439c82bb02c5071e23f9318837f028c32b82dc836b01bc035803b034b44d48d341638a5a11e498c415f8c9a09c20acc52702864ad2086c06f00d6146c9a1410380d601a4455891911ae04ec0d440ff80de01b4035851d19e1039e0a493350949039628c852b0075038e034912704e6038613b8e2881bb195468040d98ab2335a068c54b0fc103062e08380817b15643fe40b3a50e2bf41a88a8a815f20cc41e87c90f6e1f0408b409786920d2c53e40819fc609f4727407f90ee19fa03ecb1b164e13c458f406789f62bd2031cc9f05362f72026cfef1fe5005600a84d080871c8c38e869a802b13140ed81d11d55004e5c2887b172500362ac849280131edc15e4007809a08e40348015000e103c0d280af02e201dc07383d30782002405e80c12216176c31585f70bc6098c09d80130a7e003404282cd05922f94274800b07fe0d7c1d8804300c612f4864839680c7018c80b82e72001018e16f82e32011010e06080b30086018c80982df200d010e3f18d1f216a1fe43c187d708b500360268239081e02bc07383c10012442c2fb82630276001c29f81a502e201dc1e9862b0026178c15685db018202f40d08015001a010c033904920623b7c443806280cf019c0818783012e1dfc8138ed522862cba033cf991f1e019c7594043818202f417382e300fa01fc04084bd008502067c183d11ef101fe0818783012e1dfc88191430f36074c1e88ecb165e400a03ec07d0f061e1488187e70f36018c0e983d1200d01f67c383d11efd018e06e8eef2051010e06881628027176c06080bd0a7e018c17382e300860f44808901900263e12031cfa320c2004c8214043a016) (ReplayFast.packedGroup 6 0x18946d3879f06664a2a1d9c61304361cec22f83b30ca61a1c1ae820f0a81117e199845e876718941d984bd8a86107c93e43b3894e1b4c30986250f3e136492a853c82b745042ca8055a50a3202021c0950c263fdc39d826b0df61b4c01c82a70d36010c34f863d0ca60bac1aa82f9034a01540f38a95015209341308033097a0fbc2738997097e11fc31285750aee0fec227859d02b60ecc023459d939e17a44f244e787220f6c1f083a50a6512f604a86131fee00e413582a70e761a6c021869f06aa0be40d28055152a438c08c86530c7a04ec47c8cdd097a1894273861f18de31244d78c9c89cf09ac2cc405580aa134225fc50d022b0e94249405585d6025432987270e3218f41358115214e06cc27384bf0a4e04f402a44bf8dc615a436986250aea12fc0e5858f8aa630fa25fc7890f0e1f2414e9141097e15b40268bdd166a0af464f44bf98e22ca45ea84bf1711139e28d86f902d60e948ba84e6822b09ac2b48039097a163c08a85998dc61b4c3cf88890c4a45043968595250a08ca2cad2292281163e13586d302121b8c26c879f1112370c3968625193a199464f45758c3e30522b4c6250c3e2e9c1a68b3c8a832aa436986ff09b248fc312853d86662e7226cc4d90a570ccc5c444d98df6185c4ae426b812a14ac135444385160a4c716426b812a1cec2218613099e19ac34d869f0e4e0d5498080950c26110c267866b0e761a6c32986f7085e15dc13541bb8a4608b40dd44cf8e7600e40d284cf019d12ee01c8613017a136425d453982a20e5454a81e704c1110e04a852b012a184c10d84d10dee00e43098a9503ce09ec87c8261068a2fe4221452b80720a9a290ca37066a004a274c0c90af113661178355038e1a7a268c625098b0cdc19989fa897b189493e44bb8e720362234c073016d0a9e234847d019d09ae33583a7054e09ac30342a78cd60a9a253c4a70c4a12e69798c3e894f18949254271804209c2249c3df247a0fba23fc2ff02de041418d447b8e721c9c2cc869a8857052c21543878abe0e3c25784ad070e04c21c7c55f091604a4098838f096911862e3846088c715843658135095d118636585c5026212ba22fd26302f1116e39c865324b5116622c89f309f22dd222cc4f109fe27d222bc66b1209110e0178305266510d62aa87a88867482c48187a2885f0ea437c816b0a3648744028a490c0d109e0ac8689019d0256312809485230a4463584f914a50a4628084f5147d086609e8290812b1bec10a86270432025421784268863144c1ac442f8072184c1d4921d0ae6033c0ac807726b510b632885e8885704dc01a42198c4e2f9c639821915c2323c1fac57106960fd20cec483033910a627c84f11455067e86d819e843308643138095081e10a446a8a5a8853089c39e86f705fe2a54871835d026605bc19790f9059a42aa207c52d06b102563138095081e43c4213c33714b51076136933e881f189c1b1c3331755072e2a7854d17f502563138ca10072184c10c86f706660a4c19b8bab14b62a540f390e3081e04bc1a280950c124cfc1d3866e812b00e41a286f715c22f9c309826d012a0d8c1d18c8f0396181c0dc866f089a384a20dc48302461b2424f440f8ad6323a204d1b10aaa2b5a202c2ff21c605cc8604403891e0ca2083c107029d100632d827887fb142c3e543f98c8218e21fbc34924ed0f9e39e8dc881af196c06b43d18ab604321acc2271b260d6423d40dd8ac603721e5c379023224ea1e3c29b02f10da611480ce85a3084c16a420189120ca202ac561096a080402a82d0808f0da40c08047116a10042048dd6877f39dc0c08f60876f016c5a24011802222121c0c0110975062e008818a81fb004407e437380220f1a08ac01102290dbe0088568826300440984135802204d207bc01101ed0d8e00885ea86b300443584169802205a20efc01103bd070e00881c2865b00441964345802245f2194c01125e10c86008836e862f00441fe42ed80220bb2181c0110fe90c06008933085d300442ce42df80224d5a169c01126110b2e00893228593004418042c580224c9a151c01108c50a1e008925c850b00448bf427180221d82134c011054509760088d668447004420e42138022330a0f5c011192d076e0088c60838f004485241b580220a120d2c011219d05ce00884e8819f00440674159802241da01ac011006904a6008906e821b195c6804103890613c496140ff8c421c4c1be80e30d4e1aa46db91a081cb154c1be815f0d4e1aa46db906281c719e48e740dd8146363c0ff83e30a810026004880a81af1d4c3238ddf0d010026004883c819b00bc96a40c7841e1652037c567159901b61c385dc80d700440a2830280d31ce460b406184da4c0a025c06102dd011e1df8dd480230044877914701c900ee702818f1e55009e0c0817d1c49009624181e48047156c68140198e7a44ba008c02304d21de4036806b0a3a1afc3348011130e0cdc4554011825209a406686bf0ef201ac036851d0cd215ec87181190046004429080c700d2009446280190ada1584118817a804b09a470380230252148427a856d066e334c30f88b8804709a4094852102b2008c276851b21c6381c08c8019004a15b44268cd30c3e2592012c97b0c3e441c332897e804709a40ac812900de01ac01181a50095008e09480cd021a))) (q (q (ReplayFast.packedGroup 6 0xd14308420384060814179911706ed113e06482fa880747e42018034875b0eb422743bf8eb2495c3544195a2a20eba0c2c3bf032a0614702446588ca3532023ca67008e30922f5d1331ad90b2616485ea856f3cbc79982b71d3d169639b835c8987169443144659b461192002c4c30009035606a911480f309dc13e80788203040414687e8807700ec13b827d1ca500ee71e828d1fd5009e013803a8d1728bc52c8a470d6e287a018c34b0d1500860188021029d16b60da85ac8c6b0d2c4ec429385261f9c13f810085270a4c13e80811ffe18d47fc47eb851a0a2413e8fd280f301e472c86351c891fa67f08ff11fcd04060808e388fcf39c472786351cf9178632d85e08faf032485c8e568d9b1b342e285c70bd51f4e14d8b248f97217434147c9a1820c6c02b909c8bff17fc19747bf8ada036a2f7c483135e07920e4c559096a10346d685ef03911ee63dc8a870a8e2a0a3dcc5550a962dda3d8c835017620e49638d648ed3237c2a5898c8e472b840dc8c8e89431b9c27a8cd088eb13c466840a5908e029423a85b288731c8c2a6855515b50b8e435876884f3174435584a0840f13ec8ad41d588aa192413c81d5122a1a0c21c82e3040e43b23d4c089010a0b6a3d2c3f90f7d1e76044808512dd1e0e1268de08e171c2c96c92f68eff01441f047799902152c56b467d8cfa2dd427a8b788ee344ec1ec43d387a627023b5c5510aaa28a23a0c54b14850ede4e684f513910b4e4f984fb13f105263ad82d30079039e6658149076e039a347c74115bd17c642081211461167e2aa868e87a7152c4fb43bb87a60eea2cec6530be1039627d80e481b71ba42cf400581b60012254c3490b3906ee39e81ba80c3171c030436b86d612a20efc6f503bd070e0e182628ed31b543a6433d8c9a0cf2176c6df05d91d9617f8df6888f4a446fe4415888e10523b1c64712a91d8617f92f88e67154c39944a7894e13ec27a8ab48eb31d641a8834915391d66585834b14f51d2e55f884915911d060218aaf01c62afa39cc85f00b301641c846f18de21e32396c6df0912367c1dc813706511c8e6218551157d1c762a28551159d1c0e64287028e174b6461f47039876310a37fc8890685152637f8ad30a922aba37fc54b0aae301a303ccb70c0e155c60746f1871a0e1421581291b191b265c08347179903ce1ee83d701e60fba35fc851213d1ace1a3833513b11ac60f882d48d5f04f42b081fa8d531aa454c8351160d1aa61a4834b14ed1a964f28349141d1a7e97a8c668d3729342a889ce8d330b34676468b890e15c434546718a1a19c234bc5670b6117a62968d088bbf17a42ab85de8d270e941eb468f8aa62712346c73d045a0aea344c897186613fc51f46098c1229ac1a48a7e8d0f1a1c2a6855515b11a1e6208551157919fe33f8a830aa62a0233fc5550aae2d8a33ec4fb09e22e1a33dcc4d09e231ca331c1b1020a06ba322c50d127518e61c68057096912be29384af0a4e1abc0984055a452015230bcb9d09f62dea23ec4fb09ea30c21ddc3bb000e182a0d6c655035a198207dc47d04520be403b80fa8b1f49c45fd8549187101a630b80688973492c25c41cb8396163c605406980d22aea313c62714f20d2c584462786a20d2454d44d3a4c22df2135c4d304d5189634b853f0635188667b8b790aa62da218fd0c1063e051416445998b322d641a48afc8c3f0b24035831a8c2f15542a98aaa8c2b430418d827b1be1183e5e984f9141918261a8834b15e1181e65b8ada8c072c8c59086451895131e24184c6881346c42048c3e8bfb08b405e4049a22201222fcc1ad05ad080636e82008be3157c95b45eb88560c6a2f4cacf0a922aaa2efc54b18091706371872c8597155416545a39bce2e6220dc34f083516761a8834d14fd16661a3834d160d16561a286088aeb185458e8547165915a6990814e8a8313b41ee4435886a2a0c2a88b788a731b342c344e78a3e0d6226cc4d9188a153c5fe44d98a9a3042268cdfb188a140451844cf8b5a06d42d941998332147225fc3331761059e19b8166843711e410d44bd8a363fea25dcbc509ea2f1a253d239157106b692482d8809f013c0d644779a9a00e430984659fee03dc10d445b88ee11940674429885237a46164049a12e01241f04447888e30bc27c8a2c888f13fc2788a3a8767001c1ee42cb869e048c0f2426b949a13ec5154225870a0b2a04ac03300420982034c55717f5010e02180950e7609ac3098479043612ec03481e7152a438c1308033044a14e456685df003210f428985e708b629cc5e883da844b11e4309822d0276133c2d8844d08f501a603484d0803b00740544069812a010c23c822d099e16c422680950086184c034872709a204ee1169300820731bc64e89671891010e021826b0c4a0cdc30f8a568087040c47c804304d6025401c86130a4e0a9c10d84cf0ad2112c223869d07be1dbc02486430c4a16642a1926f24f9040e021826b012a00e41d981e7152a438c17f813b09ae0a9c26780c90896111c309821b0dc6093432c873b04c21894019872d1112222c3d884a70206194c343839106ba06841ed41038c261a9425e82eb02060892253c61f18dd08961128bc9057a2c821d9c04304d6025401c82a7099e0324225844d088e4874309821b0e7615a41d9821f06ba1a1c22f84a70da6) (ReplayFast.packedGroup 6 0x155e24985fd0666124c54a87a30952010c33f897f0aae2bf45c48b6b16f61b8c27888aa8aaf2a54249867f045a1e8c25482d11b624992249c333152a1b8c24984c50da61e5c19b8a0113e227042ab81790dfe271c3cf459f97ca32541ec44ff8cfe4ce2249c7a3152a12a402184c509ba13fc2cf80bd045e124c199894c8927147c6d684790c56225c249494d866e275c4fe89f11382094c2db894c8b3f11642cf897488b30ccc22c44ff8086139427f491d96d6194457e47a38cc214246a6822f014f029c00f82aa89ff131426e84ff0b3f0cdc1a844ff8da64d3c4ba84ff09da167c3a6880708f21e6431583a909260314064822f050d1e6619989fd234a275a272c51f0ab21cf437c83fd07721f3c1c2814d005e00a42728573084d0b46327864d15e509a613482d08c7f26bc8e1460b811e3b1a2e3cbab0c922daa245c2fd083502fe58280be8497171c125406d891601b22aad08f06aa02dc3cc87a282d305a434e44f38c7e24720cec4f3033906b617b81ac8837155420d41bd8dd606f226ec4dd0c9a193c7fa44a5a69a182c365813508c60f2425249c793820d2c4f742e38da649ec43489c301ca49ec3b982e2938b26645b849c395021f845a747978c9a1e5a4dbcafb15e6039457a40e99a9a42e40748268935f0d3c1a38a98934b0d3c1a389c2832b1cec17b86610a12069c8c280c30329268e0ca87288ef31de427a85011479266e6558c2301ca315a1f2cd770c620f924cccba301ca2e0203fc65b00fd264e293897a8b0f1b7424486f902d61a74333858707420b124c8cb3513ca29dc2f48b2886cf0bbc1b3415f82be0df402685d890830134129825500cd13766f7884109b9263634e85fb1695181e3038aaf0fc22efa07ec4890a2203f24c3c21f06b9214e19992b0803b00744294985866e27ba29cc6cb0d8a14e24c1c19f05f525fe1168108888f07c41ae41fb8ac204f410f844703f525ee09e821f1e3625de2b0926e803b240c00e896c90a7089c2ae90a28d6b12a499c4195832a1ad2304c3370666275a254c60909520d3c4294975a69e4ce419b859e84970c141254971866649ea22ec59b08ba06ea4b7c4890a221be40b592cc92db089c85549698da61b8c6c2462186661882169d34f09fe0ccc1694965843e41122d1c5a317010b065798349169d02fe05f8afa857f0afc1604961845a198e1e683c90362198c4d1495d8eea2a124acca830fc22d421a8c351069e0d344df435193ae0d444e042bf85060afa454cc37228117a627b929a8b5b150c55485e90e7a08b41f3852d0b590ec609982ff0dbe096403583030762363a452c8b31152229407288b692ab4b84405495386fa25a219ec0391372254c19e896a88470a8c2114951930a21244b5477f81861dfa1efc2a307bd25362ab8812929706e475549498dbe21f246bc62315dd020e01480828b7f235c2df494188de0f622f3c0c30bce0b6249fc511127524de60d8c9107d232e249ac30307b124c611e8ae692332f8c5e784ef17b124563118cc0921b188c64d48bb989e188c62d4699917632e2029c0530d3124162808aea91eb13fc506431d91ea2b8a02cc059199a0c7247acca31922313c3c88a5c91db307c3268cb291d32f845e08be701ca2f32473cbf50c462fa207fcbc501fe2eea307c8e90c1d21663698858876f0edc28088e691d3140427a8a0891cf13e456348e5854e475a46fd13b07ad236e91a8c4291b3068484f48d791ae140427a89de91af278c27c8b268877068421d83ee9177186465e477998d213e4528471d8e3a1de20a5c14b0401221644288ba91ab471c32091d091a729f42a88b3a81db152c0764701a6261c02468c6eb0dd231ba048c6d50121233e63a8c4f12ce328a3f4c7e9184d21ee43d8cb8919731e462a84ef1951231627b90fa913316dc44c44e5806a0cb408284e4816b41ac4348801106a495c4be8c77183a02d462848c3930a13e446148c18dce1b9463747b188a21ec23b8c771083112ee25d84f109f62f4a45dcca10c962cd245cc9e30aa226fa45ac29b14cd22ae3288cd084cf32e460d8cb51922491413348a78ca611bc1c48940913f27542a88a5491330df490c820a8aa7154c9364897874e15f2449c3850855221e533865b14d122163278647167121fe2898da090f72fa414d8b428ffb21dc2a6889923fa1ff23e9cc590fa62f3a43bcc5323fd20c641888751975125e3c383eb1af61f6c24b422b845606ba431c8630c9a193c58748758c8e19346134863964219445fd41d78a46050c0eb485f97b24cf4595485d94d2298c4908a5c908f279c4f5892113c9210632789da906f15344e348318c92191c60d46f182521bc2411c5b710252086654856d18f11df63be86490c9a296a0ebc1d70635204e36a9230900b32b42b68c7c8ffb197465247fba11a0f623fcd18f0aaa151c4e54569825215a227ecca314ba13f462743b38746217c1d9860c8f171e2c53447f5989a224464747e986fa316a3f3d25712fa297a3cac7950c9619243238b128f2b1e545a0865118311e56326864f162d1b0e3ca81e287e30fdc50342d58d861b3c16a431f86a20d244e142d5a15a13920c3c18705a9040618f825904b6187a04bc09707e22a8203cc07902010efe1df8cd08bff0bfc36f85690f9217fa37ac6f5051209f47ea46f59c5609cc71d42058dea)) (q (ReplayFast.packedGroup 6 0x19f221ac3330869181e19990d483a30ccc0e844418e0a208c318852710360e2488081310d9e08ec1368d0d24be256c06782a311e903de07b844121e212ee44190f1094f093402186e308fb495c25841a9813e04e403a81f9035111068cd824d01ee110402186d50dc6369492b868f10d2181c33c824488832aa402183c18976129c1a592d108f90b8e02180e911060ccc1718da481ef149c07b81ed92ee087c95383cd03da1aba07bc8f90e0a1bec31880e91046468c293824d008625c407b871f0e4e0a1425a8379215e1dcc3bb911f0dfa378207bc6fb0c6223e44b880e91046149c02183c10e4218e413182c5047609b492f80f712b60d5c1fd836b0cb201e425843c18df618c447c89711046468c293824d00860a1407b826d236e001c131805b07b2114425887630eee4b4207bc6fb0a4e18c437b83c100ea016c33381b10d9608a406783a711ea03dc30843c18df618c447c897101d2468c29386f700860d141b586590c220f041d3836903610dae2e08969111a1ddc06b911e850b149c47c86dd0dee050409882c5068a09b492f895b217e0d7416f83a70c22110490583d900e60dac14247738eee478c88f467d933a1dcc88f44d9924613ec48b440b8cfa271490880e581ca2db207fc6e320d6219c839886909b220d436a8cd108160c3c07f8dc317bd1dae21a83350ed620dc4e647b98ff20cd43dc4797861e1e5a0eecb9f17162df4546856d03ba259a3cbc801106a25f42e993590d560d3c188849f157919fe33f879685d302244074225844a0ba22eac5d50bb216dc32388ec895f04a425747bda4d24b5c5bc447d88fa236a3d8d19b016917863a687bd10250d0e32d83430bc21ec444445ed9b4a21bc3ee8869106a1b8c2db897d0cba17b2482c5631cd604b60fe812d120523d631883a707b123a62b1911703f922ae1e483cf0eb520be4178cda912f1af466f40a182720282441c3330cf921965ab8b5102c62d52411c03324411fc648288f5178d136636a84d911d2102e1a3879e83ab21c43f9886f0ea621a43f8840b03a903c65c38b7901e22da240accff21d10d0638a87d103720d023cccb5709f62d423c4c1b90b851dd639e83d10d1a18523b9c6e31b4a334443780d70eed19462768cd28c931b5432782572101186e323864f1601185e39e907d0f190916122834b1795091636a843910ca315a0e8cab715222e645c08ba309f609142b585c303a2164a2e3c5571a9a368c2e3460b8aae35346d184750b8f42e4153867323ad11d66a6865505ee08a415585f88393147c0e440af815e202a168c379127d05a6228876281cb2e7c0728b7c823f049c03f40c782d20ff2053c11f1b4901fe03f8a950c7e01fc54a847524fa0ccc54580a716b22a541998b6b173a03a426280430da61f84250885517124ce42e388090c2d029e23a8a9500fe029c1998b6b15fa19445ce84c5008649f42508b89267225bc30b407f80fe2a54063833315020d2c5a740c7808611d403f82d1152a0ccc19b860b01ca1c443bb89c708aa19243b9834b0dc6031c5ad861b10ae21ac83584f510121dd23b9c07f152a0ccc021847505a20cdc30580e50c921ddc22a89c70e221b8c0638a8d0c36215c435906b09ea20244ae461b8eee100488f40c78dc6186c32e80c68c932a0c1a58b508c172a543b942d1952a01fc23a80a70951031e26e885680ff11d41688a95008625c43cc8333066e01fc37389f109422d9499c84fb10122d8a03fc475152a25c43cc86d30666182c168879f10aa010c03f84a10c92031c4048b8f080205e2063c0430942039436989c516ea11541d48109018e4872324c4a101ca0cdc199934f13ea36c4338407f88ea2a544b887990666182c36987890faa1e7c42a8043174601fc0bc460b866e0ccc3cc8475152a25c402182d1014e4ce430586fd0dce27c48bc84a116c620245b2460b808611d454a897106660b443cc881509421b4c3a68807066e4ce427688230c560124324880915ee2a14129860a8c930ccc0218a9508ea19244db88410c15208e4eb8d4b02f120561998a9508ea0b4402189710aae01343fbd2d102f101fe2dc807f0fb11e6654a864109611b9e1998b68818f159c06345578c561192168c47505a22a54053850981d225c402185090aae0ccc02184a10da61e7c99c86e709be134c4b78b8a8dcf010c5b8899912de2e3a26fc88910aa137c30d45578dc64ce428083330aae27c2284c9710da60ccc5d18b9f0dc619743a684dd8b6e201c40a85ed12f903a61998492814f19842848d4d01d208a405342d189ba11d454a833312e2010c168879900861b9c27a80430dce0b44369874d100e1fdc4b78af7234a2e2a3fbc4d3234a26da3ccc04d10462e7a373c2d12671137623a86d3152a010c4b884dd26721d3440386e70a021e62373c04d12fa0ccc5cf467f866a1df2324ca8301ca2a022e3cbab174e115430d4557940227f422a865d20b6432a291c257133913fe19a89a485c72aa4369886905c62562249c7970b8d11d6249822d08ea06ec2cd843f0afa13c629187f707f911d62ab8493152a0ccc4bf80430cfe0fd45ac8b8917562dac5458b7b0dc619241a5847487eb25fc021879709fe257437387a309e22ddc5a883f515051e8e33f86d320d621a44ac8679138513fe3cb867f12fe010c27f88830d2f08b489f81590d2d) (q (ReplayFast.packedGroup 6 0x2a5412d90e305fe1b7c3e481070eca497c2fb85fb0be62064990800103c2002c1bb8d39230a1c1c21b82cd06aa0824208831906f60b9c0be80d483db1cf454a825904b6438c36f86312216195417b8da31a9a071437884ab05561d440ba82d8838b0bfc2ae8133112e4cca071c01100861cf407181c503da19546d182f71a9a08bc067846b0ae619ac92183ac83db038c008873d0a2607b432b855b08da18a4495822f0ae61e7406741ed81c600442898043010607141d48167027e10c439e807f049a208c66686bf07b211443b184b0838b1bec318865505ee11e48eb84b10cb20fe444685c081c7020c00880e3038a368c6a6822f019e11ac33591d6838b020c008804302ce04fc22c84208287191c37187a309fe25d209fc6e30a3e12c41ac85b90dfe20d440591a1049a0de430b807e81c71bec39e80430c62195417b84790d421964339844d220e36b422c40838022020c0b5851701c62a540e080070419038e00880830a2e1bec1f3835905ee25fc40486308117145c0b5829f07521ae428e921d04da15cc1c080cf00ea08aa041c01100861bec04586df05fe438c54a81190286093439e83e7045a0cac17582bb0c621bdc04e80cb1b02020c377857d198a05fc38d84510da216d46c1883b106a1fb442a868312a1027619586310dee14b439e822d05760f9c871812f028604fc54a82ff0dbe10141a284cf05be05641d1871b0b621ce422688f5000e1842045c0110df61cf41f3822d05ee18c437b868d081e14b403f91a310461c1411184cf05be05644b0871b0e4a00343a788f48023022c32a80110dbe0bfc87190c104b2027407182f71b46353431580f7035a07cc0f882f110b506b637c82ff21821f24885832e81ef143424482ff2182015c1648893062e0e8427483ef0ff5038e04e86fb0116010c6d180e303060a9c0f640e38022265c04e85c7011502760458da300221014871808b013a11bc1c18d4d0452475c0d081a3019e112c1ec40118116010c6d180111a9a083c37180f7038a4d3c16980e31b4a441c43886590fe6475c228845b0359071639d82f70caa122437c88bd0a1a0a9c3508a4909c20ed48d48645104e01fa0d6c2070dcd004604581ad013a18ac6d1816b0a3611bc07e86611a9a08a48eb80111aee0b545a540fd82d6208c0e282c51365013e0b585110d3a09244c683ab060a0b1407e8131009d09262c3871b129d06b60d6809d1106022c021846f03db24a48eb409d81160bdc39d898700fe088404e41ad811618ac293808b035a206c1c4846f0ede44ec1ec81a11a9906b604581ed035a01fa0f6c52703d906b6293808b035a07b64af86c70e76069a0d6c08b035a007c23a41ad84c608ec04ecd4d045206b2045c0430df618c404e81ed04922a54871825b04b20e141c7802901161d9420c8d8f078a00f220cc33711490e3e37d8631013a07b412490e3152a096c12c8385065a0e341c788ab026605248468316871f195c54a825904b6438c19682ff0dbe0ea437b876500421f248fa8da124be159c25983c907aa0f3c2f989a900e21c6c20c438d952a096412d90e3065a0e1436f824d075212dc2ed80430dc60e2c099861f05da0d7c38c82ab0bce104438383990fca093c11b83af071a13b492b83370d150e36193838087172a5412c825b21c60cb417f83a900861d943e491f51b42159c328438587521434338813709d242341f7857907b20e148594249813a0924169816700860a666d2886f0716092e169829884930e3c37d863103da22f4338807f23520f3412480cb0af109262b091a9070a0e3437b850d09121b7423182250602097c125824104921c6403989a2871f027437d81ed00860934371838f05a611f21c7c7051046468c31883a9117a19c4100882700ae46a413183c50e5609b42bc8a49094908063229233071a1c6c162820083db0e3c54a81ec8717195c06bc0d709610a666d28869100220d49a781670dc6038c323862107161b2414c4421a3c612c21c7c09d049a0e3c0218337146e334a1c7c6fd05230a4419b8a370e1a1de21c5d34f01d2188437391790ba61aac24f831105330cdc4f841ed813a010c07bc8530a42334a04ec6fb0c6202741d4851b02d648743bd8491091e147413681ed01ee195c3d48373054601d41c583d881ef01fc10f81a901ed07b60e280f7a16615e204ec0f7152a1bec07b81ed013a0b6c05188ab0532087c47481ae85b7010c333843511060b6c99c830f0026334a16dc8830c8e173c371906b10d2200419985a2813b195c31885271036157c1c4910108421b3c1c7824b0482497c211895b0546027447a80ce83db03dc03f81ed01e107560438089010a1ed416d40f180fe43c43108043110603a40e7817108821b246d2933910d2219c0ea880120e619e40788dc316c91b2618793388883188403f888301d2073c0b8899d0dc6110492b831102f1110607488831b4a21a441a85d30d5620044ce849f03ab220c6d2886910021b241998b631226075407841ed8a4e07b207bc0f7048b438c08c88f921e209340218ab7048a19043238c7b1b12315a122cab707821b8c6d2925710d220d440085d30e961aac24f824481ef03dc0b886fb0c621bdc15691a310461c1422088830cfa073c051821f11560a6466480a1105e1d741b780cd04c519f612680430ccf10d444186570c0e) (ReplayFast.packedGroup 6 0x10c02d80d7022a1b8c0088465152a093487180570eca041c3a3919b02620e340d6413195521bec0c1853324ae1a3c668877f1f4e076476e411580b6004423280d7152a096412690e300ae0bfc36f8043132e0b2409b80f701fe466c07e40ff8dee09c4036933281fb1b8c148906b10d220d419b87e681af004402d8a9501ae119412240d7885e337205dc9451b12251a04fc12f00ae0bfc36f8cdd03820cb4194806d800e0b1a02dc01100861194036805b02ce027c1ac84ed0841027e008846500da059c02d873d0086027c06b865701fe0d740ab822f0176033a06bc06d013e0044232816700b6010c06b82f50f3a12c48f184ed08b20b7c0ac811481af01b404f801108ca059c323805b0e7a010c1ae8157045e033c37180bb0ab60d0c25840bb80fe050c41184ed08b233340ac8692813f0044036805b0086119409f816680eb17c4490836480b7027c03680d700b60044232806d013e059c1758075008603f438c8657096204c43e6865b0b72191c896885910aa20d405d8d830c6e0c3c48883e9123d04c62b086dd00861b8c8f186ff09da214c41a84630f9e122441c9325028e0de489140fd8f3a016c07e801101e201d202dc09f00da016c06bc2d3002211940b382eb0086035a07fc657059e01fa02dc01108ca01b404f816700ea03f402d88bd00fd016e17586f70086209c02d84ed01ad03f6008846500da027c0b382eb0086214c06bc6330961027e036801108ca010c0b3809f05a6108204fc06d0dc60044232816701ae01d437b80430dba158404f87190e3e0d7425891e31bc213b4429824d0f9e12240ba8186813f035c0ab801100ea027c078c5610dee48cc1d4850d028e04d4306826d0449035e036801108ca010c06b816705a60a6206bc06d0022119402181670dc6035c32b807f0f0612c206bc06d002201d40ab86dd0086027c24480d705ae0b7406182c70b2e0aaa06bd1a31046209c100409f80da0044371846502ce010c429906b01ae21ba03ac06d00221194021809f05d6059c03a86e501e20b4c835886f0ea6197489640f180da027c03a85b7002211940b382eb01fa010c32e912d10aa215c41a886b23423694072c3792352214a04fc0fd01ca01b40088465008606fc0b380750dca092c32e8561013e1c7c1ae84b123c61cd42768853052e1ac43e7409f8086039407e81bf0022119403682e904961b7403a81670cfe0b5c16e809f01860b1c07886f9091217b412384ed044903f6036801108ca010c0b380750c8e03f416985ec81fb0044232806d02ce039403f8075008622f4078c65d10a6148488240e580da0044232824d02ce248403a40e38112021416c405b8dba1f3c49d84890e36016c4084075866e0ccc4fe406d80da01d4071840f00fd038e346806c80eb01b41f3801108ca1c1416682230d1a25b419983f480db0044071842f00ea01b407280a3043e2412072c01104821194078407581c60044217806d0976087c4bb813d0d5e027c69b884480db038c008842f00221194036807505b601fa03ac06d0022119433e82e280db038c00884650a4e01d403f86571036157c03687a9028204c4104839300c101d607186f70a4e004423280432346208c38280fd01d225c407282f5059e0664390828506aa06ac0d8832700ea165432c836a81fb1c14293855f070e066411d8d0c81cb1c148d185270dee1194072822900ee06bc0d8832702822ef42ca40e58e0a149c0cc924904421872071c0e30022039437c816b0a3603f40e8821f12ca06ac07f835703aa393425e908b03bb146c0b586f9074a12f490e86b90d8e1b3c21f873907ad03fe0b5851b12ca01dc37c8157130e033c38f80fe83a305ac37c810900fe08a432b835504d203fe16b84bd1aee147207ec70501f90396071801108ca010c44181fb03a21b8c8358869106a039425f85b701fe195c2b180a30f52108c1bc86070ba103fe19989c481cb03fc17580e3043e0394096c563014604b466440e580861b8c441906b10de1d4c896865d00860ccc07240ff81c6220c0088465008606fc31080e901fe102a0e8c0e31106004423280430dc641ac4348871100220743f9820d05d6074402186e3110641ac43787530c8e44b432e86e3110641ac43887f310d221ac0ee420d83f601fc32b801108ca1bec1f282d683f7038c44184a681c725bc008820d01c607ec03f8241843e08e626092910d5d07ee29386dd0cae157c88086c71191038e293815703f601fc32b855f07120e1c03682d710e60904071420d8022208c38282390a4e11940fd85090eee004441187050472149c0fd820c8473149c2af8389070e21cc11c80e2841b1b8c00884650a1209340218de1223d077640086d50d0e1d343cb81dc84130e2425783e104da038a0ccc4610dee208c31c81c3058a09b41978ffd267d034e46f80d281c717740cc84b48107001c822401180861bec008857f0106038c8718a95049a096c12c873d11b208242898359041a18ac00083fd0de219c41bc8d810ace1764115c6e3227108362898359152a096412d86311b461bc40d6420981c62a54008873d21c6020c46c825904b6093437d857f008607b431580d500021bc4065857d01b211b43718207220e369492b85e510d226e42a488171279081e37188c31bc2260427c88be81ab157400c8227059a459c0fe40018dee))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc839872f0b0204fa05fc0110026019c0f38a95049a098411f811f05fe039c05f833700861b540a18813027a1ab44e68a0d0682290a0a1c31f0c6a26fa09ec0430daa204c85786ab06f204f40a0cd570e364aaa09ec3b7146a183c51b81d2817f019c00880e70026047c19b80be823f019c54a801121f209ec12690e30232004c02186e31b4a21a408f8337049a010c41a85d30d56200409e849f07e2277209ec043027a04fe5148547148504f638991790a8a289a08fc043106a17641bc897d05fe004436a80e7027a0cdc08f413d80860efa08fc54311724aac99986f7149e453c4e840678022004c033864f0c11019e033801305a6004c08f91ed00ce047c3de80130022010c09e8da5267221a443888010fe604fc1a48140827f2bd409f8af882832d445aa813f9ac20624688413d808604d64eb89ef06924ce208fc067002600440218335023e00b44ee89e126720c44053411f8aea095c37192570e05016e12b805b25da041a05fc1350e822732033c0130022019c05f8333256222f408f412f8796041a05fc06700260044021833325120cdc03ec3512671019e00980110df6158409784ed017e16fc24484ad00fa0de4009801100860cd44f089e30a8a019a05fc12f0026004419984ed0ac2010c9588489095a0de445e8b6702f21f641a480bf0a0227ba09ac6fb0a8a286445e8694825f004c00880430c1236944348333025e47b42a283f7130904be19b89f680fb275c2808afa80cf0cd435987d913d1004e008804300261b7c87190f1152a079c47c8119025e02540e190f90382019c39e822d07ce1a3429684cf01fa16b409a85a7001a16c42cb85670dc61a5c39787590c4e222c33284dc80cf00440098a9521f20704871811911f2010c03386410c9e01f459180a71661019e0098011152a43e40e088f921e22adc1268043078209340218066826b1934327870f10c6362458840678dc6495c21c83be80270044033801301a7049c05dc68d00fd004e0338011024e01fc00980d30c7a02ec09a8883021211bc11480cf074a4874524835522ed04d6327801100863694434881d06662be457a8a6b15f61e2457840d380ce004c21a8011008604d4254833310821fda009c0110046004c32780d306662bdc27a8afa81a7019c00880130c9e008c0218da501a621a440e833315f22bdc57d888f15e1004e008802300ce04141998013095244fa09cc257020d04d6008806700861ad4082c3332511034e53a80d314e1019e207806681fb03e4067846b05f5019e008845f00cd02ee199861a80cf087c0088043017613b4082888302d606ac09c80fd06661e64420811509a616dc40980bf0692019a08ac16b053e0dcc136851c820f1b542f04105827a044c4bd40bb843e004402180bb1b4a21a4400881d066603fc57c8af515f626dc2b1816281ff010c0088da510d220d440086e301fa4ce4199881d043e0d244328b510ac6057c16040fd86661ef2069cda522ba219a05dc011016b36e44c9409fa4be0414999405b8c9e4a72016c64f069a148a011c043018e25ba008c0430022016c36f82ff21c62a5402b824d016a008c014802d018a027c1f782c708ca1cf46c987650a1e147c167835d01761be4244893124b2168439f40bb8dc60584103818524ae22fa04fc023019600b405a805b152a0934871811905fe004402181d708ca0f9c116868d05d60164337809f19ba4c141dd8d94813f360437780cb017605fc228809f0d06215441a880b12a6176204fc6ef12d6318c19e4023816a016c54a80110086027c06986570e7a008c35f82c681a7027c07e80b500b62a5487182ff0dbe0044021873d0d7e0b1c06986f90a261ce41ac93050359034e0218a950e7a1afc16390e300ae0bfc36f80d30dee1ce406a85ff02b20f6a069d0e308ca034c0218a95049a1b8c3d840d380862a5439e86bf058e093417f86fb0dbe13b4344835912421d943e484150e8e042c92f86050a81027e05a805b152a0964871805705fe1b7c0088043025e101404f80ff0ab614b4236838300da034a07fc0430022016c8718a95080a04bc05a824d00ae0bfc36f846507ce08b429682f500da056406785b10892159c1eb837904561752036c6f7068a0e8c1d9806d267d03f605a805b01af2a5412c90e300ae1bc205ac05b152a438c02b86df0022010c06b80b5010e022401480c501960fbc16380fd029e106484c81eb06b6145207ec0430022016c54a90e300ae035c05a80c507de0b1c016846504b2093417f86df132e08c407e86f9070a122449840fd8dc60a440b09257004e22fa05ac05b01ae2a5412c90e300ae0bfc36f801100861bec05a80fd01fe04cc30f85630292028c1c1847117ae0fbc1ba90c3058e0f74964853281ff016c06b80fd01fe0e2c0d640ff81ae03f402d82ff0f92004405a8465152a0934871805702321bec02181830a66371407f86f724be17fc00383de81ff1bec29981830cda1b8c83492570ffa21dc6c48337147903f605a805b0022119406b8a9504b20934871805705fe1b7c0218997059204dc45e80ff01fa0cdc3c040b580b6004423280d7152a096412690e300ae0bfc36f8043022a1b8c08381330c3e466c05a838d026a495c4cd8337102a297a09ac19b1242134205ac24d00861bec0c18533016a371437b8345076504c637b83b2820f) (ReplayFast.packedGroup 6 0x33407f800481c303e487140cda402051406680050de649e4480861322b22adc070854317ee1ef43818657014609540b48d24828b4804066800521de15342a789010a4a0f3c1e48ab70eb633dc1988a16819b480406640db8c8e036a090c075062217ba066c005019a03fe8718a9504b203e617f86f30e6e2404689862d003d03ae075818902fa41444b340eb8906164c4c7882d02ee36f206dc6230dd203aa066c6f324f2456400289012542184c06680db174603fc5cf40db8de649e406690ef0e6e344c950890101b613b407c812117622e2c32384830dd615b42f7818902ee164c89284c88243184c2db80ff171e04844558b710416485c24e412182422a444b390e50bd103fe374864701d71974075892081f32e045be87bf16e9036e50089fd2292036a066d2a10de649e406680e104aa0cc44908a4e819b43bc48087371a264a84379927904aa0cc407c84ed0c2603fc455877d019a284450e8a61068e3aea066c5b71242033440940ff934a03fc323892106ca041a07fca3f1426122c4e940f99462281c5168a25068e03fa075c4dd05064b2a070ca5306622e8a066c347142501d62b686eb228101368578499020d00de8859332805f0bfc54a90e3028a04cc2f19332803f09bc8fb9332800b43bc29880048017002c2c285831f5d002e7d8858d1fb9001639b86f3000a0bfc54a827b21f2344c9994005920218bc00290ef22b2002c28c873706ba0bec07580f9089e19bc48090ef07aa44740e781270de61b6c2bd816f0c5a14e4026839d009600bc423883f02a6007c01b826f030e1bd40bf81850b1638c48fe8a50809b01340af825304aa05ec2b68af6809705d470c81811e41002e877851921de24041ea9159024e1bcc36d83550c5a19b4070826f00160332017c6f30db600bc1378744800b24043178157036e240487783d5024e1cdc37986db089e45640a8818d073a18b468983cf077a012c2bd80751dce3bc47818de51dfe001477e418d82a201348b8815f04a60a241088a6f1bc5055e2d289010c5e43bc48083d5041e12a42768737167e18b4689852502a2049c0c6807502ad063636a804d22e2094c12a8551247e2bda0c3c1ef1c590616282827d056d05fe7d6827d1c3105d60be818f1be505be0b081f881c305bc3f580e11c4d05be1418273051238d2066c0cd21f9057e129815e82cf1334191415f84aa275a0abcefb051a3792057ca67015e27520a6c14d1665053e5018a93033a2e420a6ca7d161a00c45954149860e4d22025c04b219a05ba0a3c18f031237b20a1ccad14ce47cc87d8aec827f32b45338c7d100a2314576413d8d4e16e48f9872e826b4c34397411f8d8a01cc861920b245d044e2bb8c3720c903fe36a8647169103f652a854d146502be12b80ae81cf1b54857874d0626201c401827881cb095c17e86d5093635ca062c92d16c20d3c55040bb97060d1c5e740a181422c0c1a48b6081430d341a38b0c8113048c2eb407d843e0282033c3e3255100b624190850049004e36a83eb0626125a008cc0118262f0c559888f1811000e00880130056022400d8029010a0314016826100fa019c54a8d9902a602ec6c9807f1142365c0018ef905f60aca05dc04300ce00b40098419002201f4327801b005236640a982d301761c243b5899c80cf0044009801b0056098454a806680fb0cdc44e406780ce004c008801b005a00a436a86091b26193c0a68d9f01cd019e0088013003600ac1308a950026004400d802b04c200b401480430c12019c3278d990e1203940a6807f00fa2672072c013005a004438486091b32193c02180672672039485740e781ce0cd4466890f123e00c448d40e7915a22bc4518031113502ee04280870ac607fa03ec4ed0225019e0338335115e151445940679246151448f402d8026006c015801104c2019c0088013003600ac1308043152a00b407384350176193c384807d2671039e01680110026006c0158261152a02ec32780ff00fb0ccc26c402d802602144bb896f0022004c00d802b04c22a5408280bb0c9e010c016807c81770ccc47b402d8e121b54016933880fb0ccc48d40679b2602ea02fc2eb001100b627a8939131600c446e40138022004c02f873d005a18f4327860905fe438c54a90f900ce18542f5864307120632033d0e30e7a0d6428981c4805b017c39e80130022010c01682ff21c62a5435f824d04f643e403384ed0dfa0d6430a85eb00fa4ccc360840d06f205642ec80d91066159c3ab407d952a079c130823f21f2025417f86f90912355c037c25f08d1019e008802d152a43e413d82ff0dbe017c00980670c2a00641ac855d0a264ccc4b686bd0a06014a033c05f0e7a010c0ac88b101b100b602f873d00260044016806709da0d64093845900fe156c23686290b5208bc2b980ce80cf0cdc008801300be01bc01680430f7201f2016c05f00260044021802d066e13b41ac860906a2094c03392d1096100b619b802c817f1b0c412406f8086006407e806f19a500b602f80130022010c30480bf005a04d205fc4e700cf0ccc1e9405f8022004c02f864f0c820cdc4f4405f80ce2a5400881e721f209ec126801300861bec08f80bf0eca25cc0c187f10692240c02f881312d216dc32c819b0752081202fc6fb03061bf42768bf70546026c19b83ef019e0e941ec837900be)) (q (ReplayFast.packedGroup 6 0xe5c08a84c71655017e0078003000a017a061d197252d01c602d810680bf017412a929f0daa028408392d10f0e0a7402d91dd0cbe47343e9405b964a048c53e400f800600140078bb9253e00240b883390f861eb406d84170ebe02d4025cb0304a62e9417786d525022a4c8cb914f215e348484087a71f0208dc14a403da5324a3a007c009016a000c00280a104aa4a7c00486d5001e00f4293928f1012016c40993590f4230dc2af86ab10aa1fbc008805f00962fd202fc2ef06ce10b456e404b95de074c64d403d8142003c12a929f0a4e4a3c409935900b616dc42a855f195232fc1b38c20801f095494f86d511a6041c857811906f224fc0a64009800a000c007803d0096002423b828b051e2c0c327817926562d842dc82bd0f661ebc40387d51a8618ec1bc83e30392123469d4009809600f4002800f0006002417b8d4d0caa08bc067846b23ae05e432c866b07f22ecc4468d688013012c01e805f000600145818253024e2d840bc932b00120bac13b801902a2047477c82a51ded017e0018005007a2c0c129804b16c201c402f817880e30014001803d1526012c2ac8b030c9e02840078179265616e46a58833107a1f543db863b057e0f8c046808f16e6194c239859d083d012e0018005007a003c36a804b08ee0a2c1478b030c9e01c2057cb0301422d841e3908080e32c0c5d280a12656055c840404b800a00f40018ba5001e012c17b8d4d0caa01c45c1910d015e05e413280a316e61ccc2428b9a815f195417b90b904260992038cd4d05ee2e9439d8b9b0ad602bc0d3819510461afc03885550eda29248eb40af974a2e6c2b58b61152642e411888f3037215e40778f89051a384a033cb83014215343fb404b8006001401e8b0304a62e94050817902ae4b4201ec00f000a000c01e847701420cc412a828f13da299c50a829b057a0bf419f87ae807b012c0078005000600f417b8d4d0caa006411780cf08d6475c32c844d1b5a04741988255142a299c3d285d6807b012c0028003066209544f68a67007a285402fc05f003100f601e89ec8097003c002800300ce012c23b8331051e27b407e834d0c9201ee45a8a1480cf001400780030daa012c30984770662095430c828f13da298c327834d00ce15840788a151482299c17e86eb0b720af426587b280cf227c4ea8715085a1edc51182c3011a229a026c2fd0daa35ca025c00500060cc412a80cd149628542a2834725a2299a01ec0af1429003e0028003009601344da8a031772191c01e873d06b2019c0a8811d01a2036c5d986f70186345c78b8d1500f63c048d186bf1bd6003c146827d031e3c247838ef3059e09b42fd8325098624d203dc359023a0544144807a81870014001835915261b540c98b9b01da2d8203dcf171bd6030c1e6807b1a763c2a068c003000a2ee40938b0304a60bbc7808efb03260d5477840678096001401e8359000601345dc8647140605e403386ff0dd613940c8406795261b545cd80d116c100f60018005009a2ee44da804b019a03740338b83221a03e40978003000a2e0c5cd86b716e600f40b48178825f03345c1910d14062a4c0a8811d04223bcc78090b910a237ac007828d1c863c2207cc04d000600145dc80cd00ce2e0c4da910d01ba191c14180f901ff2e6c2a6856b0f96114422a803d16e503ae2a684830dd615b407540f9800600140268283019a019c5c1910d1406012c5498151023a08447798f092172097207ac56b03a5019e0018005009a2ee406680dd0c8e1b540ab8b9b00ce22f4904817880cf280c5c88b6109ee019a06ec003000a01345dc8b0305de094c4da8b61001205e2026c04b000a000c07c833104aa188c026835913aa0d3c4ea8a6725a2152c525404d8006001407c86230c8e095419880f51466037407e8a15068e013207ac003000a03e4066862304aa0cc40258a15068e03fc24480f50c8e04bc85840ff8006001419880f901fe033207ac5430a9e12b41c48a228097001400180f501f2191c311814502de012c2898b8309da2e443758b610daa2e6c2b88031152625b4051872f16e619e4444404b81ea144c002816f00062c0c129812701ea02840a28b83140603e432384ed1722053c2418019044e154c2278b731c9a07ac89e804a82df0514001800501ea13b41988255146605bc0ba8513148105d650a82fd068e120c20d855313aa288c11380a3215505be001800501f20cc40508a330c8e1cf427685131482120c165855313aa288c0a9c0190aba089c236844f0afa16ba0a2c51f01eb13b40028003028a033407c80dd000a000c5018b8302a62d845cd854d0c46191c276856b0f222a4c07a8b7308aa1adc14187ca81eb1214276803d08a20f0c07a853a807b1d6c01e837907c6207a0a9c003000a2c0c5c1854d055e05e206ec003000a03e431186470daa0cc412a80fd1466054c4f68a15068e125c40981070f420de41be86ab023204743f78a2301ba292a0a9c623162a299a0a2c00500061b5428680cd01f2191c0a9814502ae14345c88b6109da2e6c033c6eb0ada00c4549806716e611549ae406787121d6c6c7845100cd054e0018005019a14340a98b03172215b4375825302bf1c340bc41578a8a2e6a0a9c50d028b0cc407fc255148215b4375870d14cd03e65dc833114d103365d2833114a900163798e512402) (ReplayFast.packedGroup 6 0x7ac5ff8106802f00140048003133e26f4323893312860d1c19888c704aa00e436a88f10aa2017c0838813008a42c2009c99f1b46242c327893312860d1c12a803911e2016c2a8804b002d002e05681b08013002c004840f000a000c0098a930012002c116868d16c2010405e8d4d002234ec0938b0311e6198c5cd825303723dca020c0050006004c00580090d1a2dcc3268b610daa2ee406d8bb30116024a009c00b0012103c004800b045a004c1118d4d000a000c36a80c50d1a056443a884b0b621c542b387c104aa010447388d7011222ea020c84b10ea00b636a88130d4e4502009c00b0012103c004800b000a000c009802d0c260042016c255014217f409d868d0022150c414862b020e204c2db80a28027002c004800500260854045802593060f9a009c00b0012004c063897e802700240028003253e095400580a1024e08b40b886d50a5a1a3422e884b0e2a1e7c0838813215e01c43db811923ba16dc0d581b117b645a400a807c802308b42968479027649947b3847b05f2071a007c97f09e206ea005c0050016000c004800f051e0a2c4da86d508ee2c0c32780af174a4a042a6804f1705002e0088003000a003c30980090016438402084770c3210bc34c8b4717de00fc026400b8012004410f8003000a003c309800b08ca239c11c88bb068e09543118caf18fe24942a684830aa6309c664811909461734012400b80060014004800f0022087c09380a10c461864009873b009e261c0d28003000a09540058b3b17c631b462386eb01ca32b2005c73b0daa0a9c158802d0a9a2ffc0058c55089a43d2016c79f1112370c5ec82fd10bd004e00180050daa4a7c6578c7f016a1bac45d89250a9a004c2e5802c8023003c00480050022010423b8003000a00240078011018a184c36a82b112de017438a87b70f821f4430c842f0d3201245a3811717dd0106309842f042900460018005018a003c309801108ca019c46a88d70daa15443d087ef11ae239c486888f0c4631fa008c003000a03140078009024e02340088b3b17c60104656408d8562095436a805d0e2a1d343db87c10fa2200c0468a7d15421a8c576408d811a2f3c592811718b10236091920f0bae2462008c003000a004453e8aa115da0106147829b251e1922008c003000a010415882550daa15443d087ef05621b542bb8c37029a0a3c221842d22d2229c00840418082019e3118cae80931864574404184aa184c36a88e7253e235c2a887150f421f043f785d70232048c45d8527103605342bb8c37002201240478ec4801f003c004800500061b5439d8041174a019c17b898716c203149408a9302f2190496887e1049a22243308dc30d7646145a58b9080cf2e945818253011a013c033408da5022a4c8cb87f68083003c00480050006010410f8d4d04aa0284027803f05624d6440988890279013e10f8d4d016901060078009000a000c02082f71a9a195410780c504ca0234027805d04aa4b445f98aed0176175c86881e8809f1194027928f04aa4b445f98aed1932159463e40418186010459d80cd0c9e2b7402e8c47024604e2066cb3b0c9e030c12a80cd0f56012a066cb3b15ba2f8c32786d518da00c464440418082016e02e80c304aa03343278a7d161a2c9402d85d70f76435c3c48b32819b4b4408380bb95da048c62c40a398aa048c5744041892a09540938171002e12dc0b5804f0a223cc47ef88f31eea01043c287c70a0d012e08390af02320b4200bd28f0186095496886d505622fcc5768c7d00623262007c0050006005c004800f17722e9406d8bb3009609045c1821f014606a408a8b910dd615b40af8647050603fa051d1bd03520452025c003002e00149408bb915262d8440b8855018a191c02582830fed024e5c880311735012e340865b02f1005e004800f002e090410f80050006012c388864710ea32bc62d8bf50146158c664825505fa07f408c831503661eec86b85c31935012e004801704820014001803f0012003c00b82410006001410f804b17ea09541a390af020e474c3f4404b80060014004821f00960c441a380bb01b62fbc002800317c606a408a884d17b1012e0018005043e095436a90af020e204c08c86a70b6e33248c381a9022a22a200bc00500062354002800300960174062801723ba09540834017800a000c025805d0daa03143d087ef0f0e1f6c3cf888900be2b7447788eb158609549018d6b01ce041c35385bb0b7a0dfc1be811b0ade005c0e683ed23f62b5202fc0050006017406286d50f0e1f6c12a8d6b020e1aac0918c47179e03d461e404b8006001400488d5251e00140018255018a1b540838813215e011608c86a706f224fc454400f800a000c94f800f008a2ee402581cf000a000c5d28b830a9a2c0c004817101b6028412986d526b21e1c857829d00f9012e0028003008a2ee494f8005000600240b883390f861eb406d84170ebe012a022c00f00120014001805f0142000c002821f04aa4a7c0b88045007e4d640e786d5020e1e1c40990af0e9a1e8414e85b710061fbc03e8caf18b61fa424c856302c6326a03ec8550f4e0bbc32f8683058622040498767021e0a52022c0050006095494f8b3b12122d344838b250a9a036c9ac8107102642bc5a3880d1112011408d84990d4e16ec2de837d0ade1d0c58c87df00fa))) (q (q (ReplayFast.packedGroup 6 0x217433686011cfa06047b2404d85fe1cf454a910b21c611fc19786bd0a3a056408c824d11b2079c36f89970ab2147c37880d90f1a16cc3949101047610f438083790e56083c1aa863d0c26176441d879300f22bb45f981e31931012609b814a808b2a5417f8015000e1b7c2158577186e1db413840158dee027a009c00905fe1b7c54a81e721c6005439d805100261be40168033002e0cbc35f861308ee04cc13082a7047e240c02281f103ee0a1c1ae80c9074a014c471828125a6104c0394045812a01145e883fb08d20132022c56310da0d540fe401380122a5400a805121c6079c17f80050006004c309847704c208fc022804924be4cfc0cb83a7050d012636a8048808b002439d8a9500a2001400190f1132e1afc0224049a61a11dc04b804911f2017434c82b12282361433288208093012494788a880a343e42ab910a8067438c36f80170066353432a81f103e6442442d403385fe1be4153832f02da1cec54a802d0d7e438c0f382612302025411f890300662f441fd804d00e6111c234404d85fe1b7c33484d509b60f62019c2a70e7619d41ff85630ca6026c8448d01019e0b1c2088d39075e1d24212806505ca00cc0f8837b0172080c8ef40338ac636d491583c904bd005e17f86f9065e1cec54a802d0d7e438c0f387c90a1a122445e80f70b8e2524056803300dd004e00a873b0012438c0f38a9505fe004c87880170c56155c014c2610bc617ac030925f01f6115a00bc009002643c400a90e3152a0a9c00b84051a9a0bdc32a825923ae08a40d181a10ce60aac22585f90706250200bc00500060ac4004801321e2000c0028a9521c623e408c80168027005400490e303ce2a5417f8005000600a431585570082178c02480128053005439d8009152a1afc0028003221600a44cb80458a66060c2bb8c37229900a654a90e305fe011431e80491a9a0bdc01440498e7618542f588a71051011654a910b0026353417b86550053096485c821302b9004e39d8a95049a438c0f382ff04c209ec30a85eb047e229c04b927f00250056004800500061b5400a90f111f200b446a802911ae243461b927303a6239a016c1e7022a135a014c003001200548788005005223e461b90f100ba2a54126802c802f017412686d5012e204c3a686ab0b6e200c62a88cb093d005600490e303ce2a5417f80050dbe000c00a813311aa005c30982150642010460183a9267e24341368007031612cc2194041a1c60c8437b8133132e2a5417f86df0a66060c999802f000e04043ae83b2802f002487180150266000c0028997039e079c54a82ff0dbe0c2400b84b7008a010402485db06420ea402682ad04b2062c38c87170556026435f8411019e240c38382f3084a0e6c19d83530fc9013600b800905fe1b7c00a90e3000a000c4cb80450082012419083a90df22a5412681e70bc60cbc86e933f0cb219bc9058393177a113c1f7804b07b200ec1bc878b12e60bbc849404b82ce012c05480b68097059c1e487191ba5012637c800921c604cc4cb8a95049a0bfc00286df000618c40248259020219b43008dcf060644648198d8f0fd224848c3404980122a5412680050006210c1a48bf501b62fba020d0e302322a5412686d525a21d344018cad18b2299c6b08c98802f002487180150266265c00281e7152a0bfc36f80030a66060c02280170082040402486f700da4ccc2bb8c370bee001c8338e75110e06040b08f5e8093265c0c185330c62044a020c009132e001454a824d000600bc37b80410692210a022c997007d005e871899702322a54126881325a21aac0f28c58802b00140048a95049a438c17f8003002a184c46b8215002e01743b286150f920e5492f80070556245446a88e70b720d2c0488379008a0ea48fa83db03b606d4151805110f20b62022ca9505fe1f2492f80070dee438c0f3853303060f743ae85fe802f085437b88d70c26438c0f382ff026e14fc48688e70372005c9998577186e09b46a4812905d9005e36690e301ee0ea420e4015801200140018015008a005c3238a69195e2fd45778c5b0f22326a022c00921c600543b2810b05fe1f240028a95049a000c02281ad1b420ea427691f50ace01245778aed0cb64c1c405404986962f8c50a8bf312aa43ea022c18300820d2c56e89d5158603ac565404183062f8c50a8bcf01d62f6200bc2ff21c61d9408587c900ba046454a824d25a24d64409882b0d56005c0d68da109da050a00bc05d030607945198c47158617a461a4015800a00248718a950006005412c80f7005223549478016805300140048a95049a000c014834b15ba2bbc565856d0dd61c345764029800a002454a824d00062f8c5fa8bd90dd615b43868bf2802f2a5412c90e301ee09349689359105604fa00ac00921c604dc0028a95049a079c17f800304c2178c94f823f012e4a3c009d359102642bc41585b706f2050499986f714c632a457485e918f1002600280030012021c00d8029010a24cc382833104aa231c4a180131b2608b44788015023205542eb81bb0b361eec4ca84f10ace435c0dc854b02562622009c0050012000c4998331118e005c6d1890b0c9e24cc0438943068e095401c80cb010a010400940178006001400489330662231c4a1834704aa26f400b86470072032c0428087008335f410f82190232) (ReplayFast.packedGroup 6 0x72c004806f002201cc090807501d627ea026c00122b20904009403185be0d7200dc001000a006c0188071009a3534107805f002608a406788e50896113490e405f800235e487790ff002201f4276805e80e300041708078806300040188409003600146a6820f08ee01ec02a807f00e2220c01f8c7480f70ae400d40318036001417b86550002353410784770e3a00c4009822900aa099403d807f8a7a328a03dc73b0caa0bdc067924300e213b4153876f23ae112c2cf407199a622543758c748063000437990ef0a5213b400488e100dd006e0008031009a01ec00d404d801214f46bc8ca28037000438e807f002605ac011801b09da13ec0848c9117d22eb45718071041e02fc3c4401b8002008c0268bad19222fa400d8ae28047008c627407f800218fc6bc90ef21fe0044276807d090a22440f287ff21ae170c03f872317cd01f603e8b9480ff15ac44887ff100241cc41585910cee1cc203ec331148901ee018800125ce01e64b78013898a004a018c00100620d8c03c852a80cf0ccc0334079800214f42b68043020a18fc036c4a1254613d433b90c6806301b44d08001006101b6000890121de13b41e483d5079e149429883bd0812054487f801100da0022039c49306621df2037cb89066228e2036c63f0aee015491d8f0d1e2637b4787849f03ca101c06f83611002114c41581470b25017e68890e51121013e37c8148807f12e42778c4e801b200437689a1175a26ac4d38c4f119e15342778483001900c663a8ae317d223540188c90807b48dc60d8c75106232d422a856d2549002e6518c7515c6297465d8cb50bd2213c9204005807a002c002840f01a500f600084c50015003e116851706b2003a005c005024e00041218bad1686004c128840f0d1a14b4571800b18362fa404788f312963242008cb7b066228aa002c0050086000401f86f900da004427d854d009e1cec01e816b0b324ce431e805f00f20132008c011000a0004011406d800a000429e404f807e0044002800106c6008c27d806e80230044002403f800a000429e8005007a00fc0278883008600040368da510ce41cc6e18b8880db0ccc002404f8e76013c293812700fe194c23783891036229c2af9169252625041f087710bea1a8201fc03d000a00041b1853d007e153438e80b5004500fe0008005007e192c01e806d110601be000803f0c96010c2cc933880db000429e8043016a02cc250852a807f0ccc57e403d800a00042624005800a0004651803f007a01bc036896f000a146c050816b000226845d68b43043a2fa462780710bae1eec3e090d70e2a20a40b5873b0df2194c0398079843e422425e828680e700046278be915c61e2464840718232048c84181aa80df001400089a1168632ec94f80a105de01ba005d1690156002a01fc005000200fc036928f039e328c2a68070807f01b4002800113422eb46518c75007e313c27782b1024100fe0008ca318ea15b4158849500e20004648848703a62fa201ec06d000a00f401f407180022b8c05a8c4e80df2d0c10e887b210101b600280010025019e5d58b89238a2e9a032c0650c9623fc63984f519a5019646086d319a21e7c2508c7309be31ba02fc333123901360218da510d22074000833316b22a2c3c48b9480470ccc5bd401b82461e2486c889080272eb41988a5c8023000401184c4801b046c092830d22ae03044304005a5421bcc93c915921de000459f85990a320004001870b000900265ce833114990016468815a80071b5c36c8b7a8003000c0028009000200ac00d8a9504c2438c4dd800d133e093401c880b106a21543208943010a1cf46d180d5137a23c432d834b0d024b4417585430a6a0bc40868956801b000c002800900022a5412680390056006c13089bb101620d442a8641001a00e432d84010d02255c175865701c500366d189bc800300240098001001a2a540ef8cdc801b00240008013000a0044006802f880a171454a82ff0dbe08b439e83e7013a14b4267871b0261003600880010026002436f8a9503ce08b439e83e7012a09ec29684cf068a1c6c00683008023002400090f102e2004c2bf80050612000c54a822d07ce0ce489986250f8a05643cd819f0b62071c008832b013a08543008fd11dc2085c7d5401187ce2a5487188f924e643c434685ad023209344c180970022184c9688c59197a22646124001802600042188001009a004c00482ff005e438c54a825b04b20cb406b805e80c32a5412d90e304b20cb417f805f8f9221fa017c001009a004c00482ff0c2a1bdc17f85591b3e1cb424483b90a161c5c21d8a95012a178c12f8469014a4942000c04d0dee004c0048001005e017687180d51529000602680130afe002417f800500062a540f390e30e7a236400a826d00a243e4378800102b2017416381e111ae24340dc88e680bb008437b83d10bfe33341ed405b8dbe0bfc36881e70ad2438a026c0130012013402cc6f905fe2a5439e910b0a260cbc1ac87c90ab2399421340538d221a146d681c90e5601e2026c01300120bfc36f800500062a54871873d11b2442c23f8159065e1af40268053044e006406a931b21760aa404a8a7300b60f6c02c805d0ca6085202ec027010201ec4f6405b8d2218c2029c00905fe1cf454a90e308fe093446c8005000618540f6821b042a)) (q (ReplayFast.packedGroup 6 0x400188b70662249a001c003000a00b400182ff000a002c54a86c70636015c00480070bb612dc1d487070022096415584110026003c3e4887f0019003e099806b12060d7c17983990fc61f9485a824f22360ddc1938237075d00360018005000e002c36386f905fe0c6c54a80572542004412c8013075200043e4800d09d609ac2b3800e8027035c1c2401187520bfc37c8a950d8e1b1418d805700121c6c38b86df04f6178c102925f0c1a196447e862b02ca047c337920b177a496469f804b0fad002e0028003005a001c00286f900062a540f383a90022252487c800b0d960fca008c003000e001417f90e300920ea495081e7152a1b7c15a86f904b204042018035065a01843e4917b2696159c276800f800200340218cd2801b0c745f4400b8006001c00282ff21c601241d492a103ce2a5436f86f90002252487c86150d96497c917843109aa19bc5de844f07de00ec13584fc801323ec1f74007800a000c0038a9519ba0bfc18d871721be016488588d9075e002413f8032801318c410a82c6800f0014001802d00120014001800b0df20bfc36f8a9503ce014402c800700660cbc00b861308ee00344a44009800a1be400182ff0dbe000454a81e721c6437c01681190c62085402c910b009e0cbc0038765001a19a411e887d06de0db42e483710cda363c004921307ae09d41ee400989da004c0078008801b136c2669117001a1ce4079400d81360fbc1ef40078df21b7c244823d01ed0016002800305fe2a540f390e3000e43c4006862b0aae1cec014400d8006438c00388f921e2046400292a1000200342c484090972010c00891e72476127a008c409185a2aec6268bc9187e30a41a5806c801b4a840178024800f000c8718a95000a0bfc00a8051000a1bdc00182ff21c6005436f800d06424a844cb801b152a001c08c800121f2017429980410e161d7430983b10da212040088d230011004649b82a0801b00040068043002210a419b8a5b23c62962008c003152a0bfc00290e3002a09b400381e70dee000436686f100b615dc02a876c801b000c000800525422b8c52e8c7517d20d2c0068c4f11aa0672006c2ff21c6005413692a103ce1bc40224005802200340218003000a43c454a82ff21c604cc01b86f30dc21af44cb86df00021cec00f801905ee353432a81f504c9006600d86430032072c00e401f8ac60442008c00d000600148788a9505fe438c09980370dc2010c4cb86f3003641ac433907310d2200408c8001003e01740088102803f0004001800d000a43c44cb8a9505fe438c09980370de6006c02186e1003e1e542c7801c803f000c0028a9521c6015c8c0800d21e20bfc09980370dc2010c4cb86f3003600040048631167e00742a6801f0e7a054a00fc533166a018c806401d99a20cdc352400d800600148788a9505fe438c09980370de604644cb8001001a01742c4400d800a000c8788997152a0bfc8718133006e1bcc35e81190dbe00040068589046a006600c82f90039006e276835903050036001800521e22a5417f90e3026600dc3798119132e000452e800d042a18c439e822708fe2364013400ba1c6000a002c00300022a54002920111f2002c39e868d07ce08b488585ad05d618940ac82a9033e16c406785670892071c222801b06561aa4321869715c62fa4648893710f606e47bd401b842a18c48cd801319a619ec29b84f31961004e65a89370615002e001800511f248048718119152a0004005825902e6004c6a681a303420da4153839f0c160e0c1ec4013842a003446084b920d621a4433880120e6040c40084b90023015490287f4801b328c65a88cf18ea32ec4d887fe80170004900871d21c623e408c86a90b12010c46084b920d6334443488010c0621244488c5e800b000c871811903ce2a5417f8001000a1cf4121910b0d7e11fc19781590d7a1b840058615072a00843ba81ed00d20e44232887307b619b4155821509da44ec05880c924920034004906b24761d52007d107014e08ca006c293008d002e0018a95000a1cf488582ff08fe0cbc35e81590a3a1afc12181e700021564378851f01b2340c12c823b2202159c380863d0d52177c89f863100a632e2004c3371455001600190e305fe2a540028259003e1b8400080e1023200246a68477041e015409a888911161e3c435800b15c62fa40f18c9080171a7c83540098002000c54a800504b2038410a800b0d3e01546694005952a0bfc000861504f6456401b86c10d7a1b84354800524fa190c13380430d3e3342002c6a90abe440408884ed042a002c6d288710fe62644002870f00ca2212002c005066e1a6a002c21500161a7c99c400380061cf40028009045a00c46a6852f0446476c0078001001a1bac296868d081e119c31f80690b56159c8a080e91061002600180010486004a001c01b00060014000804d21be004c10f816b0a36353482281ab035201dc08a8631019e04b40ee40038006006c0028001009a4a842ab8013004601fc006803f0012017c000800d0046153401e801080bf0d8c65d403d88aa06f2008cc1b06662daa006c52b18e9002610f8cc902322132001c01b000a000402680030026087c6a6821500fe019c0048cbb07fe00f2004c21500ce31d465a8cbb0ada003449740038002000c3799279120243bc27688ab0a62) (q (ReplayFast.packedGroup 2 0x8b4296800101060702001c0050006032c005800102d6146c1d4857909c5000600390e30232001447c920121e2000c00080088017001c8718119000a23e490090f1000600ac0008761001300e44bc8963135a1da46c44007800a000c0008927066648044d640058002000c45b802b000a038419b89ac800b) (ReplayFast.packedGroup 0 0xe0bfc00290c10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33031 : (runProg 6 (evenMask 217) (s33031,get4 s33031 0) p33031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h91 h94 h95 h96 h100 h109 h114 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7636,(R u1 Z3 1)⟩,⟨(R Z704 u94 94),Z4796,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1925,Z5723,Z1925,Z1925⟩,⟨Z2657,Z6760,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z980 20),Z4941,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2083,(R (R Z5817 u109 109) u114 114),Z2083,Z2083⟩,⟨(R Z2900 u64 64),Z6885,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4230 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5205,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6092,Z2261,Z2261⟩,⟨(R Z3092 u64 64),Z7091,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4608 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1735 u36 36),Z5379,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2455,Z6444,Z2455,Z2455⟩,⟨Z3425,Z7341,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,Z7729,(R u65 Z23 65)⟩,⟨Z797,Z4856,Z797,Z797⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨Z2677,Z6789,Z2677,Z2677⟩⟩,⟨⟨Z291,Z3988,Z291,Z291⟩,⟨Z1047,(R Z4977 u93 93),Z1047,Z1047⟩,⟨Z2161,(R Z5840 u114 114),Z2161,Z2161⟩,⟨Z2928,Z6909,Z2928,Z2928⟩⟩,⟨⟨Z456,Z4286,Z456,Z456⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5271 u114 114),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2280,Z6184,Z2280,Z2280⟩,⟨(R u126 Z3202 126),Z7188,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z583,(R Z4675 u114 114),Z583,Z583⟩,⟨(R u100 Z1793 100),(R Z5399 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2489,Z6532,Z2489,Z2489⟩,⟨Z3501,Z7390,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,Z7825,(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2777 62),Z6816,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1101,Z5018,Z1101,Z1101⟩,⟨Z2204,(R Z5869 u117 117),Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z6944,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,(R Z4414 u93 93),Z481,Z481⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5300 u114 114),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2320 u61 61),Z6268,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,Z7265,Z3318,Z3318⟩⟩,⟨⟨Z621,Z4735,Z621,Z621⟩,⟨(R u100 Z1854 100),(R Z5539 u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2521 57),Z6688,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7469,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7845,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),Z4895,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z2056 u36 36),(R (R Z5792 u109 109) u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 Z2833 63),Z6864,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4103,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5044 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,Z6024,Z2236,Z2236⟩,⟨Z3018,Z7036,Z3018,Z3018⟩⟩,⟨⟨(R Z517 u27 27),Z4564,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u1 Z1663 1),(R Z5338 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z6348,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,Z7288,Z3359,Z3359⟩⟩,⟨⟨Z667,(R Z4776 u109 109),Z667,Z667⟩,⟨(R u100 Z1870 100),(R Z5569 u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2623,Z6732,Z2623,Z2623⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7672,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z4817 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,(R Z5730 u109 109),Z1937,Z1937⟩,⟨Z2661,Z6766,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4945,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u121 Z2112 121),(R Z5821 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2910,Z6889,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5230 u93 93),Z1288,Z1288⟩,⟨(R Z2268 u36 36),Z6108,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R Z3121 u92 92),Z7124,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u28 Z558 28),Z4616,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1749 100),(R Z5384 u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2461,Z6472,Z2461,Z2461⟩,⟨Z3443,Z7350,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7804,(R u65 Z28 65)⟩,⟨(R u96 Z801 96),Z4861,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u7 Z1984 7),(R Z5753 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2697,Z6795,Z2697,Z2697⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨(R (R Z1074 u93 93) u117 117),Z5005,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R u57 Z2940 57),Z6915,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,Z4294,Z462,Z462⟩,⟨(R u95 (R u91 Z1385 91) 95),(R Z5279 u114 114),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2284,Z6212,Z2284,Z2284⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7199,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4686 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1799 100),(R (R Z5404 u114 114) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2501,Z6636,Z2501,Z2501⟩,⟨Z3517,Z7394,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7829,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4880 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),(R Z5774 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2786 62),Z6823,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5025 u117 117),Z1108,Z1108⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R u121 Z2960 121),Z6960,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z485,(R Z4524 u109 109),Z485,Z485⟩,⟨(R u62 Z1509 62),(R Z5307 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),Z6284,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3324,Z7272,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4742,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u100 Z1858 100),(R (R Z5545 u93 93) u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6704,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3589,Z7480,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,Z7851,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z924 20),Z4901,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z2062 100),(R Z5798 u117 117),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2840 63),Z6868,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2240,Z6032,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7049,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z523,(R Z4576 u117 117),Z523,Z523⟩,⟨(R u65 Z1692 65),Z5366,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,Z6376,Z2402,Z2402⟩,⟨Z3376,Z7296,Z3376,Z3376⟩⟩,⟨⟨Z678,(R Z4780 u117 117),Z678,Z678⟩,⟨Z1879,(R (R Z5575 u93 93) u114 114),Z1879,Z1879⟩,⟨Z2632,Z6741,Z2632,Z2632⟩,⟨Z3663,Z7583,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,Z7713,(R u1 Z14 1)⟩,⟨Z771,(R Z4821 u93 93),Z771,Z771⟩,⟨Z1954,Z5735,Z1954,Z1954⟩,⟨Z2665,Z6775,Z2665,Z2665⟩⟩,⟨⟨Z268,Z3895,Z268,Z268⟩,⟨(R u20 Z989 20),Z4949,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2125 121),(R (R Z5826 u109 109) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2917,Z6895,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z428 65),Z4272,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1300 28),Z5259,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2272,Z6124,Z2272,Z2272⟩,⟨(R u62 Z3192 62),Z7158,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z564,(R (R Z4636 u109 109) u117 117),Z564,Z564⟩,⟨(R Z1763 u114 114),Z5388,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2475 u64 64),Z6492,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3454,Z7377,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7814,(R u65 Z32 65)⟩,⟨(R Z806 u79 79),Z4865,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u7 Z1992 7),(R Z5757 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6805,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4022,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1078,Z5009,Z1078,Z1078⟩,⟨Z2186,(R (R Z5853 u114 114) u117 117),Z2186,Z2186⟩,⟨(R (R u57 Z2948 57) u61 61),Z6927,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z470,Z4306,Z470,Z470⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5288 u109 109) u117 117),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u100 Z2288 100),Z6228,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7213,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4699,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1845 100),Z5409,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2505,Z6652,Z2505,Z2505⟩,⟨Z3528,Z7408,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7834,(R u65 Z66 65)⟩,⟨(R u20 Z875 20),(R Z4885 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2030,(R Z5779 u117 117),Z2030,Z2030⟩,⟨(R u62 Z2792 62),Z6833,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z334,Z4080,Z334,Z334⟩,⟨Z1118,(R Z5031 u109 109),Z1118,Z1118⟩,⟨Z2222,Z5984,Z2222,Z2222⟩,⟨(R u121 Z2964 121),Z7017,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z489,(R Z4540 u117 117),Z489,Z489⟩,⟨(R u62 Z1520 62),(R Z5330 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z6304,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z7278,Z3333,Z3333⟩⟩,⟨⟨Z653,Z4746,Z653,Z653⟩,⟨(R u100 Z1862 100),(R (R Z5551 u93 93) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2581,Z6713,Z2581,Z2581⟩,⟨Z3596,Z7488,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R u20 Z971 20),Z4928,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z2069 100),(R (R Z5803 u114 114) u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6872,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R Z5194 u93 93),Z1198,Z1198⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨(R u121 Z3047 121),Z7068,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,(R Z4590 u109 109),Z546,Z546⟩,⟨(R u65 Z1701 65),Z5370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2413 63),Z6400,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3385,Z7306,Z3385,Z3385⟩⟩,⟨⟨Z689,Z4788,Z689,Z689⟩,⟨Z1897,(R (R Z5581 u93 93) u117 117),Z1897,Z1897⟩,⟨Z2640,Z6749,Z2640,Z2640⟩,⟨Z3672,Z7587,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,Z7723,(R u65 Z19 65)⟩,⟨(R Z782 u32 32),(R Z4851 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1971,(R Z5740 u114 114),Z1971,Z1971⟩,⟨(R u20 Z2670 20),Z6779,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z287,Z3974,Z287,Z287⟩,⟨Z1027,(R (R Z4973 u93 93) u114 114),Z1027,Z1027⟩,⟨Z2151,(R (R Z5833 u109 109) u117 117),Z2151,Z2151⟩,⟨Z2924,Z6899,Z2924,Z2924⟩⟩,⟨⟨Z440,Z4278,Z440,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5266,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2276 100),Z6168,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3197 126),Z7183,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z574,Z4655,Z574,Z574⟩,⟨(R Z1789 u36 36),(R Z5394 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2482,Z6516,Z2482,Z2482⟩,⟨Z3470,Z7382,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,Z7821,(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z4870 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2741 u61 61),Z6812,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4030,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1087,Z5014,Z1087,Z1087⟩,⟨Z2194,(R (R Z5858 u114 114) u117 117),Z2194,Z2194⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z477,(R Z4396 u93 93),Z477,Z477⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),Z5295,(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨(R u126 Z3304 126),Z7236,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,(R Z4712 u117 117),Z609,Z609⟩,⟨(R u100 Z1849 100),Z5415,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7443,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7839,(R u65 Z70 65)⟩,⟨Z895,(R (R Z4890 u114 114) u117 117),Z895,Z895⟩,⟨(R Z2052 u36 36),(R Z5784 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2825,Z6838,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4092 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u94 94),Z5037,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2228,Z6012,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7029,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,Z4554,Z493,Z493⟩,⟨(R u96 (R u95 Z1642 95) 96),(R (R Z5334 u93 93) u114 114),(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨(R u126 Z2386 126),Z6332,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7284,Z3351,Z3351⟩⟩,⟨⟨Z660,(R Z4770 u93 93),Z660,Z660⟩,⟨(R u100 Z1866 100),(R Z5557 u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2586,Z6726,Z2586,Z2586⟩,⟨Z3632,Z7499,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3874,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z976 20),Z4932,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z2073 100),Z5809,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2884,Z6881,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z370 71),(R Z4200 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u96 Z1228 96),(R Z5200 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2252,Z6076,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7083,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z550,(R Z4600 u114 114),Z550,Z550⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6428,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3413,Z7336,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),Z4792,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5710,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2648,Z6756,Z2648,Z2648⟩,⟨Z3691,Z7621,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7660,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4797,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z5725 u109 109),Z1928,Z1928⟩,⟨Z2658,Z6761,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4942,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u57 Z2086 57),(R Z5818 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2904 u64 64),Z6886,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4232 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2263 u36 36),Z6096,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3118,Z7092,Z3118,Z3118⟩⟩,⟨⟨Z555,Z4610,Z555,Z555⟩,⟨(R u100 Z1739 100),Z5380,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2456,Z6448,Z2456,Z2456⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7732,(R u65 Z25 65)⟩,⟨(R u96 Z798 96),Z4857,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1976,(R Z5747 u117 117),Z1976,Z1976⟩,⟨(R u20 Z2679 20),Z6790,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z293,(R Z3996 u93 93),Z293,Z293⟩,⟨Z1049,Z5002,Z1049,Z1049⟩,⟨Z2162,(R Z5841 u114 114),Z2162,Z2162⟩,⟨Z2929,Z6910,Z2929,Z2929⟩⟩,⟨⟨Z459,Z4288,Z459,Z459⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5273 u117 117),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2281,Z6188,Z2281,Z2281⟩,⟨(R u126 Z3204 126),Z7195,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z585,(R (R Z4680 u114 114) u117 117),Z585,Z585⟩,⟨(R u100 Z1794 100),Z5400,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2493,Z6620,Z2493,Z2493⟩,⟨Z3503,Z7391,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7826,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4876 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),(R Z5770 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2780 62),Z6817,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4040,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1102,Z5019,Z1102,Z1102⟩,⟨Z2207,Z5950,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6945,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z482,(R Z4416 u93 93),Z482,Z482⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5301 u114 114),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨Z3319,Z7266,Z3319,Z3319⟩⟩,⟨⟨Z624,(R Z4737 u93 93),Z624,Z624⟩,⟨(R u100 Z1855 100),(R Z5540 u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2522 57),Z6692,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3581,Z7472,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7847,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z914 u84 84) u114 114),Z4896,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u100 Z2057 100),(R Z5793 u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2834 63),Z6865,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4104,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5045 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z6028,Z2237,Z2237⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7037,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4568 u114 114),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u1 Z1666 1),Z5363,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),Z6352,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,Z7291,Z3372,Z3372⟩⟩,⟨⟨Z675,Z4777,Z675,Z675⟩,⟨Z1871,(R Z5570 u93 93),Z1871,Z1871⟩,⟨Z2625,Z6733,Z2625,Z2625⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,Z7678,(R u1 Z11 1)⟩,⟨(R u7 Z720 7),(R (R Z4818 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1948,(R Z5732 u114 114),Z1948,Z1948⟩,⟨Z2662,Z6767,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z4946 u114 114),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u121 Z2117 121),(R (R Z5823 u109 109) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2911,Z6890,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1289 28),(R (R Z5231 u93 93) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2269,Z6112,Z2269,Z2269⟩,⟨(R Z3123 u92 92),Z7148,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4624 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1751 100),Z5385,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2463,Z6476,Z2463,Z2463⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,Z7808,(R u65 Z29 65)⟩,⟨Z802,(R Z4862 u114 114),Z802,Z802⟩,⟨(R u7 Z1986 7),Z5754,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 Z2698 100),Z6801,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z297,Z4014,Z297,Z297⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5006 u114 114),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2177,(R Z5847 u117 117),Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z465,Z4295,Z465,Z465⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5283,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R u100 Z2285 100),Z6216,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7200,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4687 u114 114),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1805,(R Z5405 u114 114),Z1805,Z1805⟩,⟨Z2502,Z6640,Z2502,Z2502⟩,⟨Z3519,Z7397,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7831,(R u65 Z63 65)⟩,⟨Z859,(R Z4881 u109 109),Z859,Z859⟩,⟨(R u71 Z2022 71),(R (R Z5775 u114 114) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2787 62),Z6825,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4058,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1109,Z5027,Z1109,Z1109⟩,⟨Z2217,Z5972,Z2217,Z2217⟩,⟨(R u121 Z2961 121),Z6975,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4528,Z486,Z486⟩,⟨(R u62 Z1510 62),(R Z5308 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),Z6288,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4743 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1859 100),(R (R Z5547 u93 93) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2563,Z6708,Z2563,Z2563⟩,⟨Z3591,Z7481,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z943 u27 27),Z4921,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2064,Z5799,Z2064,Z2064⟩,⟨Z2857,Z6869,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5051 u117 117),Z1182,Z1182⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7050,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u91 Z529 91),Z4580,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1694 65),(R Z5367 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2404 63),Z6380,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩,⟨⟨Z679,Z4781,Z679,Z679⟩,⟨Z1893,(R (R Z5577 u93 93) u117 117),Z1893,Z1893⟩,⟨Z2633,Z6744,Z2633,Z2633⟩,⟨Z3665,Z7584,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,Z7714,(R u1 Z16 1)⟩,⟨Z773,(R Z4823 u93 93),Z773,Z773⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨Z2666,Z6776,Z2666,Z2666⟩⟩,⟨⟨Z269,Z3939,Z269,Z269⟩,⟨(R u28 (R u20 Z990 20) 28),Z4950,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2131 u109 109),(R (R Z5828 u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2920,Z6896,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z430 65),Z4273,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R Z5262 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2273 100),Z6128,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u62 Z3193 62),Z7164,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4642 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1765,(R Z5390 u109 109),Z1765,Z1765⟩,⟨(R Z2477 u64 64),Z6504,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3456,Z7378,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,Z7817,(R u65 Z33 65)⟩,⟨Z811,Z4866,Z811,Z811⟩,⟨(R u7 Z1993 7),Z5758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2729,Z6806,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z305 7),Z4024,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z5010,Z1079,Z1079⟩,⟨Z2187,(R Z5854 u114 114),Z2187,Z2187⟩,⟨(R u121 Z2949 121),Z6931,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z472,Z4308,Z472,Z472⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5290 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2291,Z6232,Z2291,Z2291⟩,⟨(R u126 Z3301 126),Z7215,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u100 Z1846 100),Z5410,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2506,Z6656,Z2506,Z2506⟩,⟨Z3530,Z7412,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7835,(R u65 Z67 65)⟩,⟨(R u20 Z877 20),Z4886,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2038,Z5780,Z2038,Z2038⟩,⟨(R u126 Z2812 126),Z6835,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4082,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R (R Z5032 u109 109) u117 117),Z1121,Z1121⟩,⟨Z2223,Z5988,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7020,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z490,Z4544,Z490,Z490⟩,⟨(R Z1521 u32 32),(R Z5331 u93 93),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u62 Z2365 62),Z6308,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3335,Z7279,Z3335,Z3335⟩⟩,⟨⟨Z654,Z4748,Z654,Z654⟩,⟨(R u100 Z1863 100),(R Z5552 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2582,Z6714,Z2582,Z2582⟩,⟨Z3603,Z7490,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4929 u109 109),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z2070,(R Z5804 u114 114),Z2070,Z2070⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6875,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4189,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),Z5197,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2246,Z6052,Z2246,Z2246⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7078,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z547,Z4594,Z547,Z547⟩,⟨(R u65 Z1703 65),Z5371,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z6404,Z2432,Z2432⟩,⟨Z3386,Z7312,Z3386,Z3386⟩⟩,⟨⟨Z691,Z4789,Z691,Z691⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5582 u93 93) u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2643,Z6750,Z2643,Z2643⟩,⟨Z3677,Z7612,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7726,(R u65 Z20 65)⟩,⟨(R Z783 u32 32),(R Z4853 u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1972,(R Z5741 u114 114),Z1972,Z1972⟩,⟨Z2671,Z6780,Z2671,Z2671⟩⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,⟨Z1032,(R Z4974 u93 93),Z1032,Z1032⟩,⟨Z2154,(R Z5835 u109 109),Z2154,Z2154⟩,⟨Z2925,Z6900,Z2925,Z2925⟩⟩,⟨⟨Z450,Z4280,Z450,Z450⟩,⟨(R (R Z1337 u92 92) u94 94),Z5268,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2277 100),Z6172,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3198 126),Z7184,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z576,Z4662,Z576,Z576⟩,⟨(R Z1790 u36 36),(R Z5395 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2484,Z6520,Z2484,Z2484⟩,⟨Z3471,Z7383,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,Z7822,(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4871,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2744 u61 61),Z6813,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z311 7),Z4031,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1088,(R Z5015 u114 114),Z1088,Z1088⟩,⟨Z2196,(R Z5860 u114 114),Z2196,Z2196⟩,⟨(R u121 Z2953 121),Z6940,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z478,(R Z4403 u93 93),Z478,Z478⟩,⟨Z1455,Z5296,Z1455,Z1455⟩,⟨(R Z2316 u61 61),Z6248,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7243,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z615,(R Z4716 u117 117),Z615,Z615⟩,⟨(R u100 Z1851 100),(R Z5533 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2515 57),Z6676,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7462,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7842,(R u65 Z71 65)⟩,⟨Z907,(R Z4891 u114 114),Z907,Z907⟩,⟨(R Z2053 u36 36),Z5786,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2827 63),Z6857,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u94 94),(R Z5038 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7030,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z500,Z4556,Z500,Z500⟩,⟨(R u96 Z1652 96),(R Z5335 u93 93),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u126 Z2388 126),Z6336,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨Z663,Z4773,Z663,Z663⟩,⟨(R u100 Z1867 100),(R (R Z5559 u93 93) u109 109),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2613,Z6727,Z2613,Z2613⟩,⟨Z3633,Z7520,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u20 Z977 20),(R Z4933 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u100 Z2074 100),(R Z5811 u117 117),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,Z6882,Z2888,Z2888⟩⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨(R (R Z1231 u84 84) u87 87),Z5201,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2254,Z6080,Z2254,Z2254⟩,⟨Z3071,Z7084,Z3071,Z3071⟩⟩,⟨⟨Z551,Z4602,Z551,Z551⟩,⟨Z1720,(R Z5376 u114 114),Z1720,Z1720⟩,⟨(R (R Z2452 u79 79) u127 127),Z6432,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩,⟨⟨(R Z701 u94 94),(R Z4793 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5711 u114 114),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2649,Z6757,Z2649,Z2649⟩,⟨Z3692,Z7622,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7668,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z4815 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R (R Z5726 u109 109) u114 114),Z1931,Z1931⟩,⟨Z2659,Z6762,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z982 20),Z4943,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2089 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2905,Z6887,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5228 u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2264 u36 36),Z6100,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3119 u92 92),Z7096,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u28 Z556 28),Z4612,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1740 100),(R Z5382 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2458,Z6452,Z2458,Z2458⟩,⟨Z3430,Z7348,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7798,(R u65 Z26 65)⟩,⟨Z799,Z4859,Z799,Z799⟩,⟨Z1977,(R Z5748 u117 117),Z1977,Z1977⟩,⟨(R u20 Z2681 20),Z6791,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z294,Z4008,Z294,Z294⟩,⟨(R (R Z1070 u87 87) u93 93),Z5003,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2164,(R Z5843 u117 117),Z2164,Z2164⟩,⟨Z2930,Z6911,Z2930,Z2930⟩⟩,⟨⟨Z460,(R Z4290 u114 114),Z460,Z460⟩,⟨(R u91 Z1381 91),Z5275,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u100 Z2282 100),Z6192,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3205 126),Z7197,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z587,(R Z4684 u114 114),Z587,Z587⟩,⟨(R u100 Z1796 100),Z5401,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2495,Z6628,Z2495,Z2495⟩,⟨Z3505,Z7392,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,Z7827,(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z4877 u109 109) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z5771,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),Z6818,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4042,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,(R Z5021 u109 109),Z1103,Z1103⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨(R u121 Z2958 121),Z6956,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z483,Z4516,Z483,Z483⟩,⟨(R Z1472 u61 61),Z5304,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2351 62),Z6276,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,Z7267,Z3320,Z3320⟩⟩,⟨⟨Z625,Z4740,Z625,Z625⟩,⟨(R u100 Z1856 100),(R Z5542 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2547 121),Z6696,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3583,Z7474,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,Z7849,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4898 u117 117),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z2059,(R Z5794 u109 109),Z2059,Z2059⟩,⟨(R u63 Z2836 63),Z6866,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4105 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5047 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z6029,Z2238,Z2238⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4570,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),Z5364,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u109 109),Z6356,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3373,Z7292,Z3373,Z3373⟩⟩,⟨⟨Z676,(R Z4778 u114 114),Z676,Z676⟩,⟨Z1873,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1873,Z1873⟩,⟨Z2629,Z6734,Z2629,Z2629⟩,⟨Z3649,Z7580,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,Z7683,(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4819 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1949,Z5733,Z1949,Z1949⟩,⟨Z2663,Z6772,Z2663,Z2663⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u28 (R u20 Z987 20) 28),Z4947,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u121 Z2119 121),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2914,Z6893,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),(R Z4258 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),(R Z5233 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2270 100),Z6116,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 Z3190 62),Z7149,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4628 u109 109) u114 114),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1753 100),(R Z5386 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2469,Z6484,Z2469,Z2469⟩,⟨Z3451,Z7372,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7809,(R u65 Z30 65)⟩,⟨(R u96 Z803 96),Z4863,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1987 7),(R Z5755 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 Z2700 100),Z6803,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z298,Z4016,Z298,Z298⟩,⟨Z1076,Z5007,Z1076,Z1076⟩,⟨Z2183,(R Z5848 u117 117),Z2183,Z2183⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z467,(R Z4298 u117 117),Z467,Z467⟩,⟨(R u91 Z1387 91),(R Z5285 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u100 Z2286 100),Z6220,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7201,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4688 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1808,(R Z5406 u114 114),Z1808,Z1808⟩,⟨Z2503,Z6644,Z2503,Z2503⟩,⟨Z3521,Z7398,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7832,(R u65 Z64 65)⟩,⟨Z864,(R Z4883 u114 114),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z5776 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2789 62),Z6826,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4060,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z5029 u109 109),Z1114,Z1114⟩,⟨Z2219,Z5976,Z2219,Z2219⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,(R Z4532 u114 114),Z487,Z487⟩,⟨(R u62 Z1518 62),Z5310,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2360 62),Z6292,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3327,Z7274,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4744,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u100 Z1860 100),(R Z5548 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2572,Z6710,Z2572,Z2572⟩,⟨Z3594,Z7482,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),(R Z4923 u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z2067 100),Z5800,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6870,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1183 20),(R Z5052 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z7054,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4582,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1695 65),Z5368,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2407 63),Z6384,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3382,Z7304,Z3382,Z3382⟩⟩,⟨⟨Z680,Z4782,Z680,Z680⟩,⟨Z1894,(R Z5578 u93 93),Z1894,Z1894⟩,⟨Z2635,Z6745,Z2635,Z2635⟩,⟨Z3666,Z7585,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,Z7715,(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R Z4824 u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1962,(R Z5738 u114 114),Z1962,Z1962⟩,⟨Z2667,Z6777,Z2667,Z2667⟩⟩,⟨⟨Z270,Z3955,Z270,Z270⟩,⟨(R u20 Z993 20),(R (R Z4971 u93 93) u109 109),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2136,(R Z5829 u109 109),Z2136,Z2136⟩,⟨Z2922,Z6897,Z2922,Z2922⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R Z5264 u117 117),Z1313,Z1313⟩,⟨Z2274,Z6154,Z2274,Z2274⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7167,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4644 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1787 u36 36),(R (R Z5391 u109 109) u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2478 u64 64),Z6508,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3458,Z7379,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7818,(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z4868 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z6807,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4026 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1081,Z5012,Z1081,Z1081⟩,⟨Z2188,(R Z5855 u114 114),Z2188,Z2188⟩,⟨(R u121 Z2950 121),Z6932,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z473,(R Z4380 u93 93),Z473,Z473⟩,⟨(R u28 Z1410 28),(R Z5292 u114 114),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2304,Z6236,Z2304,Z2304⟩,⟨(R u126 Z3302 126),Z7224,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z603,Z4703,Z603,Z603⟩,⟨(R u100 Z1847 100),(R Z5412 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,⟨Z3531,Z7437,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7836,(R u65 Z68 65)⟩,⟨(R u20 Z879 20),Z4887,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2044,Z5781,Z2044,Z2044⟩,⟨(R u126 Z2813 126),Z6836,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4084,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5034 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,Z6004,Z2225,Z2225⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7021,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z491,Z4546,Z491,Z491⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5332 u93 93) u109 109),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u62 Z2367 62),Z6324,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,Z7281,Z3337,Z3337⟩⟩,⟨⟨Z655,Z4749,Z655,Z655⟩,⟨(R u100 Z1864 100),(R (R Z5553 u93 93) u114 114),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2584,Z6723,Z2584,Z2584⟩,⟨Z3613,Z7496,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3868,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z973 20),Z4930,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2071,(R Z5805 u114 114),Z2071,Z2071⟩,⟨Z2878,Z6878,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),Z4190,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1222 96),Z5198,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z7079,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,Z4595,Z548,Z548⟩,⟨(R u65 Z1704 65),Z5373,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6408,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3388,Z7318,Z3388,Z3388⟩⟩,⟨⟨Z693,Z4790,Z693,Z693⟩,⟨(R Z1919 u109 109),(R Z5584 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2645,Z6751,Z2645,Z2645⟩,⟨Z3689,Z7615,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7727,(R u65 Z21 65)⟩,⟨(R Z784 u32 32),Z4854,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1973,(R Z5743 u117 117),Z1973,Z1973⟩,⟨(R u20 Z2673 20),Z6782,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,⟨Z1038,(R (R Z4975 u93 93) u117 117),Z1038,Z1038⟩,⟨Z2157,(R Z5838 u114 114),Z2157,Z2157⟩,⟨Z2926,Z6902,Z2926,Z2926⟩⟩,⟨⟨Z452,(R Z4282 u109 109),Z452,Z452⟩,⟨(R Z1339 u94 94),(R Z5269 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2278,Z6176,Z2278,Z2278⟩,⟨(R u126 Z3200 126),Z7186,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z577,Z4666,Z577,Z577⟩,⟨Z1791,(R Z5397 u114 114),Z1791,Z1791⟩,⟨Z2485,Z6524,Z2485,Z2485⟩,⟨Z3472,Z7388,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,Z7823,(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4872 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),(R Z5766 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,Z6814,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z314 7),(R Z4034 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1098,Z5016,Z1098,Z1098⟩,⟨Z2198,(R Z5864 u117 117),Z2198,Z2198⟩,⟨(R u121 Z2954 121),Z6941,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z479,(R (R Z4408 u93 93) u117 117),Z479,Z479⟩,⟨Z1464,(R Z5298 u114 114),Z1464,Z1464⟩,⟨(R Z2318 u61 61),Z6252,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7245,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z618,Z4724,Z618,Z618⟩,⟨(R u100 Z1852 100),(R Z5537 u93 93),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2516 57),Z6680,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z7463,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3831,Z7843,Z87⟩,⟨(R Z911 u84 84),(R Z4892 u114 114),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2054,(R Z5789 u109 109),Z2054,Z2054⟩,⟨(R u63 Z2830 63),Z6858,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4096,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),Z5040,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2232,Z6016,Z2232,Z2232⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7032,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4560 u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z5336 u93 93) u117 117),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u126 Z2390 126),Z6340,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3353,Z7286,Z3353,Z3353⟩⟩,⟨⟨Z664,Z4774,Z664,Z664⟩,⟨(R u100 Z1868 100),(R (R Z5566 u93 93) u114 114),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2619,Z6728,Z2619,Z2619⟩,⟨Z3642,Z7558,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4935,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u100 Z2075 100),(R Z5812 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2897,Z6883,Z2897,Z2897⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5202 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6084,Z2255,Z2255⟩,⟨(R u28 Z3081 28),Z7088,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z552 28),Z4603,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1729,Z5377,Z1729,Z1729⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6436,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3422,Z7338,Z3422,Z3422⟩⟩,⟨⟨(R Z702 u94 94),Z4794,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5714,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2652,Z6758,Z2652,Z2652⟩,⟨Z3696,Z7627,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z7669,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R Z4816 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1936,(R (R Z5728 u109 109) u117 117),Z1936,Z1936⟩,⟨Z2660,Z6763,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z983 20),(R Z4944 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2095 57),(R Z5820 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z6888,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5229 u93 93) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2266 u36 36),Z6104,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3120 u92 92),Z7103,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨Z1743,Z5383,Z1743,Z1743⟩,⟨Z2459,Z6468,Z2459,Z2459⟩,⟨Z3441,Z7349,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7802,(R u65 Z27 65)⟩,⟨(R u96 Z800 96),(R Z4860 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1981 7),Z5750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2684 20),Z6793,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z295,Z4010,Z295,Z295⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5004 u109 109),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2169,Z5844,Z2169,Z2169⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,(R Z4292 u114 114),Z461,Z461⟩,⟨(R u95 (R u91 Z1384 91) 95),Z5278,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u100 Z2283 100),Z6208,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3207 126),Z7198,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z590,(R Z4685 u114 114),Z590,Z590⟩,⟨(R u100 Z1797 100),(R Z5403 u114 114),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2500,Z6632,Z2500,Z2500⟩,⟨Z3509,Z7393,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,Z7828,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z4879 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),Z6822,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5022,Z1105,Z1105⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R u121 Z2959 121),Z6957,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,Z4520,Z484,Z484⟩,⟨(R u62 Z1507 62),Z5305,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2354 62),Z6280,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z7268,Z3322,Z3322⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4741,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u100 Z1857 100),(R Z5544 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2548 121),Z6700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3585,Z7478,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,Z7850,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z4899 u117 117),Z917,Z917⟩,⟨(R u100 Z2061 100),(R Z5796 u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2839 63),Z6867,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4108 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5048,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R u57 Z3021 57),Z7039,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4571,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1689 65),(R Z5365 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩,⟨⟨Z677,Z4779,Z677,Z677⟩,⟨Z1876,(R (R Z5574 u93 93) u114 114),Z1876,Z1876⟩,⟨Z2630,Z6735,Z2630,Z2630⟩,⟨Z3651,Z7582,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,Z7687,(R u1 Z13 1)⟩,⟨Z758,(R (R Z4820 u93 93) u114 114),Z758,Z758⟩,⟨Z1951,(R Z5734 u117 117),Z1951,Z1951⟩,⟨Z2664,Z6773,Z2664,Z2664⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4948 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u121 Z2123 121),(R (R Z5825 u109 109) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2916,Z6894,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z427 65),(R Z4260 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1299 28),Z5258,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2271,Z6120,Z2271,Z2271⟩,⟨(R u62 Z3191 62),Z7155,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4631 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1756,Z5387,Z1756,Z1756⟩,⟨Z2472,Z6488,Z2472,Z2472⟩,⟨Z3452,Z7376,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7811,(R u65 Z31 65)⟩,⟨(R u96 Z804 96),(R Z4864 u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u7 Z1990 7),Z5756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2709 100),Z6804,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4020 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R Z5008 u117 117),Z1077,Z1077⟩,⟨Z2185,Z5850,Z2185,Z2185⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,(R Z4300 u117 117),Z469,Z469⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5286 u109 109) u114 114),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2287,Z6224,Z2287,Z2287⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7202,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4695 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1817,(R Z5408 u117 117),Z1817,Z1817⟩,⟨Z2504,Z6648,Z2504,Z2504⟩,⟨Z3527,Z7406,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,Z7833,(R u65 Z65 65)⟩,⟨(R u20 Z868 20),Z4884,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2024,(R Z5777 u114 114),Z2024,Z2024⟩,⟨(R u62 Z2790 62),Z6827,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4068 u93 93),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1115,(R (R Z5030 u109 109) u114 114),Z1115,Z1115⟩,⟨Z2220,Z5980,Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,Z4535,Z488,Z488⟩,⟨(R u62 Z1519 62),(R Z5329 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2362 62),Z6300,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,Z7276,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4745 u114 114),Z652,Z652⟩,⟨(R u100 Z1861 100),(R Z5549 u93 93),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2579,Z6712,Z2579,Z2579⟩,⟨Z3595,Z7484,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z966 u84 84) u87 87),Z4927,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u100 Z2068 100),(R Z5802 u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6871,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u20 Z1195 20),Z5054,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2243,Z6044,Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z7064,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4584,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5369 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2409 63),Z6392,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3384,Z7305,Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4785 u93 93),Z683,Z683⟩,⟨Z1895,(R Z5579 u93 93),Z1895,Z1895⟩,⟨Z2638,Z6748,Z2638,Z2638⟩,⟨Z3670,Z7586,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7717,(R u1 Z18 1)⟩,⟨Z780,Z4849,Z780,Z780⟩,⟨Z1963,(R (R Z5739 u114 114) u117 117),Z1963,Z1963⟩,⟨Z2668,Z6778,Z2668,Z2668⟩⟩,⟨⟨Z271,(R Z3958 u117 117),Z271,Z271⟩,⟨Z1023,(R Z4972 u93 93),Z1023,Z1023⟩,⟨Z2145,(R (R Z5832 u109 109) u117 117),Z2145,Z2145⟩,⟨Z2923,Z6898,Z2923,Z2923⟩⟩,⟨⟨Z436,Z4276,Z436,Z436⟩,⟨Z1322,Z5265,Z1322,Z1322⟩,⟨Z2275,Z6156,Z2275,Z2275⟩,⟨(R u126 Z3195 126),Z7168,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z573,Z4654,Z573,Z573⟩,⟨(R Z1788 u36 36),(R (R Z5393 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2480 u64 64),Z6512,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3469,Z7381,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z7820,Z35⟩,⟨(R u1 Z823 1),Z4869,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z5761 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2740 u61 61),Z6811,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4028 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5013 u109 109),Z1082,Z1082⟩,⟨Z2189,(R (R Z5857 u114 114) u117 117),Z2189,Z2189⟩,⟨(R u121 Z2951 121),Z6938,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,(R Z4386 u93 93),Z476,Z476⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5293,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7226,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨(R u100 Z1848 100),(R Z5413 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2509 57),Z6668,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7442,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,Z7838,(R u65 Z69 65)⟩,⟨Z882,(R Z4889 u114 114),Z882,Z882⟩,⟨Z2046,(R Z5783 u117 117),Z2046,Z2046⟩,⟨(R u126 Z2818 126),Z6837,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4086,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u94 94),(R Z5036 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2226,Z6008,Z2226,Z2226⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7027,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z492,Z4548,Z492,Z492⟩,⟨(R u96 (R u95 Z1641 95) 96),(R Z5333 u93 93),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R u62 Z2368 62),Z6328,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,Z7283,Z3341,Z3341⟩⟩,⟨⟨Z657,Z4768,Z657,Z657⟩,⟨(R u100 Z1865 100),(R (R Z5555 u93 93) u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,⟨Z3620,Z7498,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3873,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z4931 u114 114),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2072,(R Z5807 u117 117),Z2072,Z2072⟩,⟨Z2881,Z6879,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z369 71),Z4192,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1223 96),Z5199,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7082,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4596,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1706,(R Z5374 u109 109),Z1706,Z1706⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6424,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3390,Z7321,Z3390,Z3390⟩⟩,⟨⟨Z696,(R Z4791 u109 109),Z696,Z696⟩,⟨(R Z1920 u117 117),(R Z5709 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2646,Z6752,Z2646,Z2646⟩,⟨Z3690,Z7617,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7728,(R u65 Z22 65)⟩,⟨(R u96 Z796 96),(R Z4855 u117 117),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨(R u20 Z2675 20),Z6787,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z290,Z3986,Z290,Z290⟩,⟨Z1046,(R Z4976 u93 93),Z1046,Z1046⟩,⟨Z2159,(R (R Z5839 u114 114) u117 117),Z2159,Z2159⟩,⟨Z2927,Z6904,Z2927,Z2927⟩⟩,⟨⟨Z453,(R Z4284 u109 109),Z453,Z453⟩,⟨(R (R Z1340 u92 92) u94 94),Z5270,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2279 100),Z6180,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3201 126),Z7187,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z581,Z4668,Z581,Z581⟩,⟨(R u100 Z1792 100),Z5398,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2487,Z6528,Z2487,Z2487⟩,⟨Z3498,Z7389,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,Z7824,(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4873,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),(R Z5768 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2774 62),Z6815,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4036 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1100,(R Z5017 u117 117),Z1100,Z1100⟩,⟨Z2200,Z5866,Z2200,Z2200⟩,⟨(R u121 Z2955 121),Z6942,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z480,(R Z4412 u93 93),Z480,Z480⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5299 u114 114) u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2319 u61 61),Z6264,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,Z7246,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4734,Z620,Z620⟩,⟨(R u100 Z1853 100),(R (R Z5538 u93 93) u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2518 57),Z6684,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7467,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7844,Z88⟩,⟨(R (R Z912 u84 84) u114 114),(R Z4894 u117 117),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z2055 u36 36),(R (R Z5790 u109 109) u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2832,Z6863,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z341 7),(R Z4100 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5043 u114 114) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,Z6020,Z2233,Z2233⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7033,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z515,Z4562,Z515,Z515⟩,⟨Z1659,(R Z5337 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6344,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z7287,Z3355,Z3355⟩⟩,⟨⟨Z666,Z4775,Z666,Z666⟩,⟨(R u100 Z1869 100),(R Z5567 u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2620,Z6731,Z2620,Z2620⟩,⟨Z3644,Z7562,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z4938 u93 93),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2080,Z5814,Z2080,Z2080⟩,⟨(R Z2899 u64 64),Z6884,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4224 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5204 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2258,Z6086,Z2258,Z2258⟩,⟨(R u28 Z3091 28),Z7090,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z553,(R Z4606 u117 117),Z553,Z553⟩,⟨Z1732,(R Z5378 u117 117),Z1732,Z1732⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨Z3424,Z7339,Z3424,Z3424⟩⟩,⟨⟨(R Z703 u94 94),(R Z4795 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2655,Z6759,Z2655,Z2655⟩,⟨Z3707,Z7632,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33031 ok33031)
