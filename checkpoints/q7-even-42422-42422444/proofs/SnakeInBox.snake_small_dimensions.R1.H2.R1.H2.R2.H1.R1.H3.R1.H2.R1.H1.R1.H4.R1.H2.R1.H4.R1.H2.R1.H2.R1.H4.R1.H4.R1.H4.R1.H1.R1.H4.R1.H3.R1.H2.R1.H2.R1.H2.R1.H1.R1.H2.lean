import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s11641 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 15034097868) (lf 85766739165212) (lf 882786895388639240)) (node (lf 14161240211) (lf 6913040483) (lf 98962757828660) (lf 936825693676175372)) (node (lf 55528894341157) (lf 3490121) (lf 116554944118838) (lf 7674737329858134196246)) (node (lf 116561924366468) (lf 123154631229484) (lf 1053962166686400584) (lf 116561924366468))) (node (node (lf 1409359877) (lf 14832803989) (lf 963856087936090140) (lf 84664543035400)) (node (lf 954862087519248516) (lf 15906717900) (lf 7896125296833490157620) (lf 882786895388737556)) (node (lf 3691405331) (lf 3244383) (lf 6845923382) (lf 111055640772640)) (node (lf 1477220814650114056) (lf 9328721978) (lf 981896876469731404) (lf 1477220814650114056))) (node (node (lf 106507) (lf 52232909905995) (lf 1053928082228723740) (lf 107756703236104)) (node (lf 3825475593) (lf 3195139) (lf 963869283149594676) (lf 693636808403271702)) (node (lf 1482900) (lf 3457387) (lf 116555749425210) (lf 936842186350477350)) (node (lf 130306155323595) (lf 9328951368) (lf 116555749572692) (lf 130306155323595))) (node (node (lf 81605370723245044590002182) (lf 15101305037) (lf 7516782636) (lf 6272559594774731063308)) (node (lf 86321998758028) (lf 3473717) (lf 6711361590) (lf 891795194289373206)) (node (lf 15235375299) (lf 810733704162213916) (lf 112157702848584) (lf 7674737355146901635140)) (node (lf 1712335) (lf 116557561593940) (lf 1053962167089184858) (lf 1712335)))) (node (node (node (lf 1335429) (lf 14698586323) (lf 85768618213404) (lf 81370168852488)) (node (lf 5704687637) (lf 195719848542276) (lf 963869282075623476) (lf 675621311724306452)) (node (lf 32438747504683) (lf 3391829) (lf 981902372551442486) (lf 84664945737754)) (node (lf 47834058006599) (lf 9328607286) (lf 1053965465221333064) (lf 47834058006599))) (node (node (lf 10000375941) (lf 1761367) (lf 963856087936204828) (lf 2416181256)) (node (lf 10134634630) (lf 811059) (lf 8633995059783214399540) (lf 81370168950804)) (node (lf 12148170899) (lf 3391845) (lf 128650377510966) (lf 108856349229088)) (node (lf 113813212455107) (lf 9329049658) (lf 963886875201421396) (lf 113813212455107))) (node (node (lf 1269899) (lf 1558297154224275482) (lf 116553870131244) (lf 909820588183601160)) (node (lf 120407060603027) (lf 3326217) (lf 8634058110177997701172) (lf 7453178242589612261398)) (node (lf 171527639580724) (lf 3424627) (lf 123152148201530) (lf 936857579513495590)) (node (lf 8707854109071898132676) (lf 954875280248963148) (lf 981902374027870294) (lf 8707854109071898132676))) (node (node (lf 2214731789) (lf 14832738461) (lf 116555749425196) (lf 7231799293808627335180)) (node (lf 120956816359564) (lf 3408183) (lf 119852807815222) (lf 7453250300183650320406)) (node (lf 46734412161093) (lf 954848892238331932) (lf 116554944118856) (lf 936859779476357194)) (node (lf 62128917192783) (lf 117656804786262) (lf 1053965465624068192) (lf 62128917192783)))) (node (node (node (lf 1597575) (lf 14430134419) (lf 810733702350274588) (lf 82465922400264)) (node (lf 99516339626117) (lf 1612353544697692230) (lf 98963563167796) (lf 693635708891643924)) (node (lf 11476942986) (lf 3539285) (lf 117655261069366) (lf 84668703883290)) (node (lf 113263053914246) (lf 119856096297014) (lf 7517012040) (lf 113263053914246))) (node (node (lf 73735) (lf 12618104422856248573974) (lf 85769423749148) (lf 108856349032456)) (node (lf 1543675913) (lf 1728691) (lf 8265096207105371308084) (lf 909808493555810324)) (node (lf 1387139475112869924) (lf 3539301) (lf 119852807815226) (lf 107758448312352)) (node (lf 8634058124478226456714) (lf 116557292929096) (lf 981901273845153876) (lf 8634058124478226456714))) (node (node (lf 42334217707533) (lf 120960977551514) (lf 7516635180) (lf 114354578456584)) (node (lf 1286173) (lf 3293455) (lf 8634085131775761973300) (lf 82467130441750)) (node (lf 4765294659) (lf 3449251) (lf 128650377510970) (lf 7674728333653995716650)) (node (lf 1695823) (lf 112159246549068) (lf 1053959967663243350) (lf 1695823))) (node (node (lf 1812111379) (lf 12913153249393488019486) (lf 119853613269036) (lf 6272586616372495335436)) (node (lf 2080595991) (lf 3473723) (lf 128649974579254) (lf 909809593067438102)) (node (lf 55531042021381) (lf 85771235917852) (lf 981902372551442504) (lf 55531042021381)) (node (lf 62128917192777) (lf 1053962168901124186) (lf 882782497342062600) (lf 62128917192777)))) (node (node (node (lf 1335443) (lf 186922681647124) (lf 1053928081825644572) (lf 891795194289242120)) (node (lf 810733704834072708) (lf 15906726091) (lf 98962757976116) (lf 7453178241490100633620)) (node (lf 1466419) (lf 3359067) (lf 119854284357686) (lf 84668704030746)) (node (lf 40136939708425) (lf 128651921014838) (lf 954875278034370636) (lf 40136939708425))) (node (node (lf 1237127) (lf 1843415) (lf 981870488190664732) (lf 107756703219720)) (node (lf 3825393673) (lf 7986667575) (lf 954862084565925940) (lf 7674737328758622568468)) (node (lf 1387139475112755220) (lf 3506535) (lf 128649974579258) (lf 891820483057057828)) (node (lf 44535388921925) (lf 119856096297032) (lf 8634085149367948017748) (lf 44535388921925))) (node (node (lf 81000833945388945089052676) (lf 14832853205) (lf 117653516124204) (lf 909835981346619400)) (node (lf 18143888187405) (lf 3309863) (lf 1053941276368257076) (lf 936831191234117654)) (node (lf 15235326147) (lf 3383707) (lf 1008918473160097864) (lf 107758448312376)) (node (lf 5302214727) (lf 1008922873824018516) (lf 8634085152666482901082) (lf 5302214727))) (node (node (lf 12013707411) (lf 6510338081) (lf 98960878780468) (lf 882782497342275596)) (node (lf 6509830173) (lf 3342661) (lf 1053954470104891446) (lf 7453367393773962166294)) (node (lf 116561924366530) (lf 112159514787884) (lf 117655261069384) (lf 116561924366530)) (node (lf 123159329751244) (lf 123154362843232) (lf 693635708220506120) (lf 123159329751244))))) (node (node (node (node (lf 1106053) (lf 5839167571) (lf 954848888547016732) (lf 891794094777597960)) (node (lf 1220629) (lf 7181475939) (lf 98962892046388) (lf 7674728317161321299980)) (node (lf 56628540137507) (lf 3195211) (lf 116555078336566) (lf 891795195900248086)) (node (lf 1630279) (lf 128652189450284) (lf 119854284357704) (lf 1630279))) (node (node (lf 4630585349) (lf 14295802005) (lf 85768618328092) (lf 84666153648136)) (node (lf 3691175955) (lf 1925327) (lf 8265060178308352278580) (lf 891794094777696276)) (node (lf 3959840803) (lf 3342687) (lf 128649974808630) (lf 114354578309152)) (node (lf 1477224663142137864) (lf 116557561364538) (lf 1008918473428697164) (lf 1477224663142137864))) (node (node (lf 352267) (lf 52232909840411) (lf 1008905279020367916) (lf 108856349081608)) (node (lf 1261038684136980500) (lf 3318163) (lf 963869283820683316) (lf 693636809745448982)) (node (lf 31339772698647) (lf 3482023) (lf 1008923970718318650) (lf 107756703383590)) (node (lf 130305886871693) (lf 9060532296) (lf 1053958868554301524) (lf 130305886871693))) (node (node (lf 1695883) (lf 15101304989) (lf 963886874261880876) (lf 5682272791614206427148)) (node (lf 120956816408724) (lf 3506485) (lf 128649974464566) (lf 909809593067290646)) (node (lf 8338874188302428700867) (lf 85771235541020) (lf 963886874261880904) (lf 7674755369545411149892)) (node (lf 13893198023) (lf 981902375839809622) (lf 123152148234336) (lf 13893198023)))) (node (node (node (lf 1597573) (lf 14295916739) (lf 810733699665920028) (lf 693636807732150280)) (node (lf 46732801187861) (lf 195719848542244) (lf 1008905279020417076) (lf 7231799298206673846292)) (node (lf 32438613270563) (lf 3424597) (lf 117654455762998) (lf 765696601867157530)) (node (lf 56630687899719) (lf 9060286518) (lf 123152819290184) (lf 56630687899719))) (node (node (lf 13221601413) (lf 52232641372183) (lf 1008892084880998428) (lf 2550398984)) (node (lf 117657878806662) (lf 1666396739890462770) (lf 918833287546896436) (lf 81367618846740)) (node (lf 98968060313746) (lf 3424613) (lf 112155286896698) (lf 111055640920096)) (node (lf 120410416455883) (lf 112155286896647) (lf 963886875335639124) (lf 120410416455883))) (node (node (lf 1400971) (lf 1558295504352788506) (lf 123151745204268) (lf 107756703383560)) (node (lf 85772310036618) (lf 3326221) (lf 981883682330198068) (lf 693636812295585814)) (node (lf 172627285393450) (lf 3506547) (lf 1053965465221333050) (lf 936859778536783910)) (node (lf 8117504253868195217548) (lf 963882479772155980) (lf 8634085150467459645526) (lf 8117504253868195217548))) (node (node (lf 2214731785) (lf 53332690034775) (lf 981902372551442476) (lf 7453160222693544607756)) (node (lf 2214846491) (lf 3227961) (lf 123151745351734) (lf 7674611229068567592982)) (node (lf 55530505183301) (lf 963856091493089308) (lf 116555078336584) (lf 55530505183301)) (node (lf 53331750395977) (lf 117657073221718) (lf 128649974825060) (lf 53331750395977)))) (node (node (node (lf 1204363) (lf 14698569875) (lf 85766739247132) (lf 765694402843820040)) (node (lf 117108525670533) (lf 199018786078794) (lf 918833285130944564) (lf 693635709025861652)) (node (lf 15704875146) (lf 3359063) (lf 1008926169741606966) (lf 765696602806763546)) (node (lf 117661100425350) (lf 123154362794038) (lf 128649974825032) (lf 117661100425350))) (node (node (lf 188423) (lf 14430036119) (lf 954848890426392604) (lf 111055640723464)) (node (lf 3825393685) (lf 15168323762) (lf 954862083760619572) (lf 936830091722686484)) (node (lf 1387139475112869908) (lf 3408231) (lf 123151745351738) (lf 909835981346619424)) (node (lf 8634058123378647646346) (lf 116557561364552) (lf 981901274516242516) (lf 8634058123378647646346))) (node (node (lf 24740957888517) (lf 990912328639266970) (lf 4832313388) (lf 6308691976)) (node (lf 18143888236565) (lf 3408153) (lf 98962892423220) (lf 882787994900365334)) (node (lf 5033730115) (lf 3187075) (lf 954875276826345544) (lf 891820483057057848)) (node (lf 5436465227) (lf 112159515082828) (lf 1053959968065929302) (lf 5436465227))) (node (node (lf 1812127763) (lf 1843297) (lf 119854284357676) (lf 693631312187310092)) (node (lf 6375596059) (lf 3522875) (lf 7516782646) (lf 936831191234314262)) (node (lf 97926090784102505085681668) (lf 85771236016156) (lf 1008923970718318664) (lf 97926090784102505085681668)) (node (lf 62128917192721) (lf 119856096477274) (lf 909804095508938760) (lf 62128917192721)))) (node (node (node (lf 1597587) (lf 1531270608053633044) (lf 85769423601692) (lf 909809593067159560)) (node (lf 954848892909928580) (lf 15772442827) (lf 1053941275965325364) (lf 7674539170375017906196)) (node (lf 3691421747) (lf 3440987) (lf 123152013983798) (lf 7674728324857902694426)) (node (lf 44535120453641) (lf 128652189450294) (lf 8634031101774372962380) (lf 44535120453641))) (node (node (lf 1630343) (lf 1843413) (lf 1008892085149630492) (lf 108856349065224)) (node (lf 2214764553) (lf 1941725) (lf 8043744285419708792884) (lf 7674755343157132083220)) (node (lf 1482930) (lf 3359083) (lf 7516782650) (lf 936856480001851428)) (node (lf 44535388921869) (lf 123154362794056) (lf 116555078467668) (lf 44535388921869))) (node (node (lf 112710479093893) (lf 14832853197) (lf 119852807815212) (lf 936857579513495560)) (node (lf 1279039888305635348) (lf 3522861) (lf 4832313398) (lf 82469680578582)) (node (lf 13624729795) (lf 9060286475) (lf 112156897542216) (lf 936857579513495608)) (node (lf 6375989323) (lf 1008922874092453972) (lf 1008926170815397978) (lf 6375989323))) (node (node (lf 14161191059) (lf 15101305041) (lf 954862082686631988) (lf 7231889365801174908940)) (node (lf 2886000675) (lf 3162439) (lf 112157702848566) (lf 7674728322658879438870)) (node (lf 954875284410613892) (lf 116557561364524) (lf 1008926169741606984) (lf 954875284410613892)) (node (lf 14027440332) (lf 1053965467436007520) (lf 81366008102920) (lf 14027440332))))) (node (node (node (node (lf 1138821) (lf 6107603027) (lf 963856087935975452) (lf 909808493555515400)) (node (lf 3557007381) (lf 7181492323) (lf 98963563135028) (lf 5682272796012252938260)) (node (lf 56628540203047) (lf 3178833) (lf 1053958868151468086) (lf 7674755344256643710998)) (node (lf 47833655337027) (lf 9329049644) (lf 123152013983816) (lf 47833655337027))) (node (node (lf 4630618117) (lf 121510330671253) (lf 85769423634460) (lf 891797393312530440)) (node (lf 3691241495) (lf 1917134) (lf 918833286741590068) (lf 909808493555613716)) (node (lf 3959840787) (lf 3514795) (lf 7517012022) (lf 909820588183601184)) (node (lf 58829979623499) (lf 117657073008698) (lf 112157031956556) (lf 58829979623499))) (node (node (lf 614411) (lf 50033349713947) (lf 98963563118636) (lf 111055640772616)) (node (lf 32437539397651) (lf 3178761) (lf 8265123228703135580212) (lf 7231817313704694988822)) (node (lf 11437512781245968695318) (lf 3359091) (lf 117654455763002) (lf 891820483057057830)) (node (lf 130306155323533) (lf 9060614216) (lf 8265123247394833252438) (lf 130306155323533))) (node (node (lf 1695879) (lf 14832804045) (lf 981901273039798316) (lf 675616912067182604)) (node (lf 120956816408716) (lf 3522869) (lf 7516667958) (lf 765694403783507990)) (node (lf 1613893) (lf 85771235573788) (lf 981901273039798344) (lf 7674755370644922777670)) (node (lf 1695947) (lf 1008923973335646294) (lf 1053965465221365856) (lf 1695947)))) (node (node (node (lf 1138823) (lf 14295916691) (lf 8264952078723155656732) (lf 82465519747080)) (node (lf 117108525670547) (lf 1603336999258325028) (lf 98962757861428) (lf 7305586274501646270484)) (node (lf 58827831877675) (lf 3473749) (lf 117654589980726) (lf 84666153697306)) (node (lf 98530627489893313900199942) (lf 112159514787894) (lf 6845923400) (lf 98530627489893313900199942))) (node (node (lf 13221666949) (lf 12618104422856248672278) (lf 85768618442780) (lf 3758358536)) (node (lf 14362534022) (lf 1859795) (lf 7896161325630509187124) (lf 909808493555662868)) (node (lf 1482805) (lf 3457381) (lf 116553870278714) (lf 114354578456608)) (node (lf 129207314784459) (lf 112159246352456) (lf 8634040113371674230868) (lf 129207314784459))) (node (node (lf 1663115) (lf 120960977617098) (lf 6711328812) (lf 108856349229064)) (node (lf 119857237680266) (lf 3162383) (lf 1008905279289163828) (lf 82465788264470)) (node (lf 172627285393434) (lf 3539315) (lf 6845923386) (lf 909820588183715882)) (node (lf 8707800064226900869260) (lf 981896878281670732) (lf 117654590095446) (lf 8707800064226900869260))) (node (node (lf 5435957257) (lf 53332690001999) (lf 117654455762988) (lf 7674521151578461880332)) (node (lf 2214846487) (lf 3359035) (lf 6711476278) (lf 882787994900561942)) (node (lf 55531042054213) (lf 981870490002604060) (lf 1053958868151468104) (lf 55531042054213)) (node (lf 62127843418185) (lf 1008926172627337306) (lf 128650377511014) (lf 62127843418185)))) (node (node (node (lf 1335435) (lf 1744981) (lf 1008892084880850972) (lf 82467130359816)) (node (lf 117110136348821) (lf 199018786078762) (lf 981883680853655604) (lf 6272586620770541846548)) (node (lf 164929764409380) (lf 3424599) (lf 119853479051318) (lf 882790193923817498)) (node (lf 117661570228358) (lf 123154631229494) (lf 7517028424) (lf 117661570228358))) (node (node (lf 319495) (lf 118211594469526) (lf 963856089010061340) (lf 114354578259976)) (node (lf 2214780937) (lf 7986798679) (lf 954862083894837300) (lf 7305793440084505690132)) (node (lf 11363446580124630417428) (lf 3424615) (lf 6711476282) (lf 108857959956512)) (node (lf 8634058124478159274122) (lf 117656804573256) (lf 1008922871475208276) (lf 8634058124478159274122))) (node (node (lf 42334217674757) (lf 120410617757850) (lf 123151745237036) (lf 909834881834975240)) (node (lf 18143888236557) (lf 3440925) (lf 98963563511860) (lf 891795194289324054)) (node (lf 5033746499) (lf 3219847) (lf 963882476215304264) (lf 909834881834975288)) (node (lf 5436465223) (lf 963886877818667092) (lf 1008926170010091610) (lf 5436465223))) (node (node (lf 10134659219) (lf 6510338129) (lf 123152013983788) (lf 7231817308207136849932)) (node (lf 2214846493) (lf 3350935) (lf 954875276826345526) (lf 82469680775190)) (node (lf 117111747289283) (lf 9328574508) (lf 117654455763016) (lf 117111747289283)) (node (lf 101553310987325458780586000) (lf 123154362826848) (lf 936825693675814920) (lf 101553310987325458780586000)))) (node (node (node (lf 1597603) (lf 186922681532436) (lf 85766739279900) (lf 936831191234035720)) (node (lf 954862087519248530) (lf 1062978719843958954) (lf 98963563282484) (lf 765693303332274196)) (node (lf 3959857203) (lf 3473755) (lf 123152148201526) (lf 3758391328)) (node (lf 44535120437257) (lf 9060614198) (lf 8043744298613848326220) (lf 44535120437257))) (node (node (lf 9740205138888510980100) (lf 15034138836) (lf 8634085118581622439964) (lf 114354578292744)) (node (lf 3825475605) (lf 1933532) (lf 8265105214304626065460) (lf 936830092662407188)) (node (lf 12148162708) (lf 3391851) (lf 963886874261880890) (lf 936857579513495588)) (node (lf 42336231399437) (lf 123154631229512) (lf 1053958868151599188) (lf 42336231399437))) (node (node (lf 85771370446980) (lf 14832853149) (lf 123151745351724) (lf 936859778536783880)) (node (lf 1279038238836817932) (lf 3375413) (lf 116553870164022) (lf 82467130490902)) (node (lf 14161600707) (lf 119856096296967) (lf 112157031759944) (lf 936859778536783928)) (node (lf 6375989319) (lf 116557293060180) (lf 119853613351002) (lf 6375989319))) (node (node (lf 10403111059) (lf 15101296848) (lf 963869282075590708) (lf 882782497342423052)) (node (lf 3422871587) (lf 3408201) (lf 963886874261880886) (lf 882787996645490710)) (node (lf 116561454579844) (lf 117657073008684) (lf 119853479051336) (lf 116561454579844)) (node (lf 123159329751244) (lf 9060614244) (lf 81366410756104) (lf 123159329751244))))) (node (node (node (node (lf 1204357) (lf 6107619411) (lf 1008892084880769052) (lf 936830091722391560)) (node (lf 5704491029) (lf 128658095751330) (lf 98960878813236) (lf 675621310113693716)) (node (lf 10847144907794593103878) (lf 3375445) (lf 116555749425206) (lf 84664811520026)) (node (lf 56629748359235) (lf 98965375467572) (lf 123152148201544) (lf 56629748359235))) (node (node (lf 4630814725) (lf 990909030104334484) (lf 918820090991411228) (lf 936833390257324040)) (node (lf 5838921751) (lf 811091) (lf 918833286875807796) (lf 936830091722489876)) (node (lf 12148170915) (lf 3375461) (lf 7517028406) (lf 107756703383584)) (node (lf 99739700883462732043010058) (lf 123154631229498) (lf 1053954470105088076) (lf 99739700883462732043010058))) (node (node (lf 1155211) (lf 1558297154224275530) (lf 4832280620) (lf 114354578309128)) (node (lf 50031738724379) (lf 3211529) (lf 981883681659109428) (lf 7305604289999667413014)) (node (lf 3825655861) (lf 3391859) (lf 123152013983802) (lf 936856480001851430)) (node (lf 130305886822541) (lf 9329049672) (lf 981902373222563926) (lf 130305886822541))) (node (node (lf 13825556614) (lf 14832803997) (lf 1008922871206674476) (lf 675616913677795340)) (node (lf 990878240020267148) (lf 3359031) (lf 116553870278710) (lf 7305676347593705472022)) (node (lf 55531042021443) (lf 85771235688476) (lf 1008922871206674504) (lf 909835982688829510)) (node (lf 1695943) (lf 1008923973604081750) (lf 1053965465221382240) (lf 1695943)))) (node (node (node (lf 1204359) (lf 14698602707) (lf 8633886960198017777692) (lf 82465788182536)) (node (lf 117110136283283) (lf 195719848296484) (lf 98962892079156) (lf 675621314274443284)) (node (lf 58827831894059) (lf 3490133) (lf 1053959967663112246) (lf 909811792090497050)) (node (lf 963883583311200390) (lf 116557561364534) (lf 128649974808648) (lf 963883583311200390))) (node (node (lf 1105927) (lf 12618104419007622332438) (lf 1053928081825792028) (lf 107756703186952)) (node (lf 2214780949) (lf 1859763) (lf 8043735278220454035508) (lf 891794094777892884)) (node (lf 31339638464533) (lf 3506533) (lf 117653516124218) (lf 6308692000)) (node (lf 8634004080183119200394) (lf 112159514787912) (lf 981901273710936148) (lf 8634004080183119200394))) (node (node (lf 24740957921293) (lf 120960977617050) (lf 6845546540) (lf 111055640920072)) (node (lf 119857170497674) (lf 3211535) (lf 1008905279423381556) (lf 765694402843901974)) (node (lf 172627285327898) (lf 3252619) (lf 128649974825018) (lf 936842186350592042)) (node (lf 8707854107422429315212) (lf 1008918476045942860) (lf 1053959967663226966) (lf 8707854107422429315212))) (node (node (lf 5436088337) (lf 12913153249393756454942) (lf 1008926169741606956) (lf 693631310979350540)) (node (lf 6375612447) (lf 3440955) (lf 6845694006) (lf 891795194289520662)) (node (lf 55531042086981) (lf 1008892087766876188) (lf 116555749425224) (lf 55531042086981)) (node (lf 62128917192781) (lf 119856096378970) (lf 76969572139016) (lf 62128917192781)))) (node (node (node (lf 1597579) (lf 186922681647172) (lf 85768618295324) (lf 882787994900283400)) (node (lf 117110136283269) (lf 15906726115) (lf 1008905279020531764) (lf 693635710233821204)) (node (lf 3154468903) (lf 3490135) (lf 1053962166686400566) (lf 936833390257569818)) (node (lf 44535120453701) (lf 9328951350) (lf 128650377510984) (lf 44535120453701))) (node (node (lf 581639) (lf 1761493) (lf 8634040082585348653084) (lf 6308495368)) (node (lf 3825475607) (lf 7986798647) (lf 8634031088580233429044) (lf 7674728321559367811092)) (node (lf 1387137825643986964) (lf 3457383) (lf 6845694010) (lf 111056983244832)) (node (lf 1679437) (lf 117657073008712) (lf 1008922871609426004) (lf 1679437))) (node (node (lf 42334217805837) (lf 15101305051) (lf 116553870278700) (lf 936856480001851400)) (node (lf 15944730714125) (lf 3522845) (lf 98963563528244) (lf 909809593067241494)) (node (lf 14161584323) (lf 3416479) (lf 981896874993221704) (lf 936856480001851448)) (node (lf 6376005711) (lf 981901276328181844) (lf 1008926170144309338) (lf 6376005711))) (node (node (lf 10403094675) (lf 53332689952801) (lf 123152148201516) (lf 765688905285763084)) (node (lf 2214830097) (lf 3547567) (lf 112156897542198) (lf 7305793441184017317910)) (node (lf 117111747289221) (lf 9328721964) (lf 117654589980744) (lf 117111747289221)) (node (lf 123709085573325) (lf 123154631262304) (lf 675621309442588680) (lf 123709085573325)))) (node (node (node (lf 7158066364012550996100) (lf 14295916693) (lf 954848888547131420) (lf 82469680496648)) (node (lf 954862087049461892) (lf 15906726093) (lf 7822338320538517733428) (lf 81367618813972)) (node (lf 3959873587) (lf 3211615) (lf 1053965465221333046) (lf 3758407712)) (node (lf 1477224663142154308) (lf 9329049654) (lf 8634040108973627719756) (lf 1477224663142154308))) (node (node (lf 1138699) (lf 1794139) (lf 85769423978524) (lf 3758407688)) (node (lf 3825377289) (lf 925793) (lf 963869283015376948) (lf 693636808134836246)) (node (lf 12148162708) (lf 3441003) (lf 981901273039798330) (lf 909820588183601190)) (node (lf 44535388872717) (lf 9060515912) (lf 116555749556308) (lf 44535388872717))) (node (node (lf 112159649513604) (lf 15101305045) (lf 128649974579244) (lf 5534689831825006821388)) (node (lf 86322065875085) (lf 3391797) (lf 123151745237046) (lf 882787994900414486)) (node (lf 15235342531) (lf 85771235459100) (lf 1053954470104891464) (lf 114355518177336)) (node (lf 14027448519) (lf 116557293158484) (lf 119854284439642) (lf 14027448519))) (node (node (lf 12013756563) (lf 1859683) (lf 1008905279020384308) (lf 909804095509299212)) (node (lf 6644097059) (lf 3457353) (lf 1008922871206674486) (lf 7453376400973216923670)) (node (lf 954875284410613892) (lf 119856096297004) (lf 119853613269064) (lf 954875284410613892)) (node (lf 15034097870) (lf 128652189499498) (lf 81367618715656) (lf 15034097870))))))
set_option maxRecDepth 524288 in
private def p11641 : Prog := (q (q (ReplayFast.packedGroup 6 0x1a12079c049046e0f9c1b580f905821c340a1870880e705fc1828063009601cc13480f303fa0424085837f07da0fcc1e6810d03de1bac3a081430e9d042e03181fd009a042c1c0838506f207bc0d283430e95042e026804b021a042c374874d02861cfa085c1a5079e0afc1e9410987f60afc1ff40f380e60aec00a8305009a012c14e806300a60316156815f046901ce023804901c9014e1f382bf07d50146026804904ba094201fc03f0cda06e4334403f837606f437d4015807e0054114823c802b01340238013002a012413380e7057a01cc10f8223012a072c09582b3052e0a82027c26900a900fe114806300a205fc18280170092061c0c480a7058200fc1b7826b06d900fe079804d008e00fc02580c7018a0dfc1ae83ed04da03e436786650dae1b54084810b009e014c0aac15506790b0636186bf0182182a0c4c0a70dea1b6c060861e830b031c38c86cb02861c42039c06303fd0146026804900a2094202ac063009a011c00b800503fe05f40e540518d6205fc15c811f008e005c002804b0576096c0bd8051077a0e041b783db079e05a402b8203058219ec08683fa80a3096c3588305057e0e141f083d30452018c023803f002e00140258049030e07e40bd83c702d207ac38d86fb0ea21d8434180f100e600cc084810b030a062402a8051067905fe0bf8395057e0e7a0bfc305072208ec3308363018e0dd40238017000a01241c785f904c20e3402b839702fe0fda2fcc38f0cc20d8c06383750026001402486730136021c2fc80b90d090e4634e83908ce7011c02580490e2619cc0868057073616741c6466f809a011c00b8005053e1a42331c6730cc6050c33743f782de19d2160c04d00960a741fb827f02de0b04383c30f042d1b0618782c08d3b095c371469182fa073a33bc2f905c119c608d81328cc3011c024877a86c30d84024837102021a4438380af0d81036606c86be81af0a0c14540d3809619c406980d501ae1a72069c671008e012c33080d30ced1ac6026804904b21ac2378c6850cbe0354343414585720512371c04d00920942364c2e506210cd60238013000a012419a80e08d6308241294693808e0124384869301b219ba178c32d05e11a5617c82888ce3011c02580490ce21c2c06c86948d5b0134024820f04a91a660b486988d2f011c024870d0ce6036434b41b5835e06d4352c25b06b10b0e02281db0585063e0f3818e87a31a941d6816d07a11a960b78169077d1a660d287628c930a04142852282bf057c0c842c780fe1e02000c001058d06060f181808c8b0a041454605840608621acc20f049d028603b80ca813b0284003809c8303056c0c8417982f2002c0c0413185ca04c2153c30906520a24153821686ab082411342dd85ba1e221a9c30b05dd0d4612d81ad04990d3e104824c84970814125434d84d2019c02380e48697096c129434983c20a921a2c20f04990d0e3ae81430e0900d606580cd01020932010c0210c921c94060874c804300841a2806b069200d43954021868a008438780bb016a1a643c586c880430d141a183490f1600841a5872a8043045c0608020869702d437841d78696075c0ee876486971da40ea876686930d2405f80bb0e550d2635280c10d610d1631983450c9e02dc3c5861a868b18cc30280bd0c9d0d0e3228721017602d4356878b0dc505760af815d05650d06021814a8677055c0bd433783ce0642182c013015103ee14f829c80e3026c0508079027501860ab817c80870bcc1554021808603ec01086a5006b02e43c586d6804300d4038802101621b5c05682330e661cdc079806083eb071402f4159860a07d20abc15902ae0aca19ac09f034f099c072403d806200f20c6c0370319016602281a68083010402c432b86a20d22192c35106690c561a8831485ef0d4419542eb869e0baa161c35305850bce17b82f285cb0bdc17242db85ee0b6a16bc2f705ad0c5e1928316861f0c941874301864a0c02196c34306810c8e1a1833685ff0d0c17f42f986860cb20d9c35903650bd61ac833a859f0bd419142cd85ea0be2000c35500010aae1a682aa85830d2c15541b3868a0aaa000c2c10001017e023805e835f01340d74195809a06ca088c04b0221064601d8190815b00e4056405d808e0172055c0390155032e02480ca832700ec0c9418f807606520c3c03b031d041e0ad877280c307740308107059a0b3c1a98355058a0b0401e81870001167614f82bc86af08ac2ce434785220d1c199430386aa0c0a0d8c04d036106d602681b485870b3403041078586041a1a3c357068e0aaa19ec00100c20cf4160478b80ea02a2124c20704d60922184c35706111e2608e81328f0f04740a64785823a04c23c1c1e100cd02a601c80a885db0d6417642d985560b6419342fb86a60bea19ec355059d033602480cc85b30d641a241138096044a168c35706790b0e16c806105860b42067c04900fa033a3c0c049019d0b7616e82ec81b7031c06d42df86ae0b7a173c35905cd0b761ac82dc8eff081410c4145814e05121a4c34905550b5616a830b86a20c2a3bec07f05650c661ac83188ef7098c072431386b20c4a3bcc2b3050f006400d82868eef0ae4053822c8eeb080c10b47738076078c0c7432986ae0ca23b8c26105791dbe0d2824a8417082c106801e8edb07ac3b5c18b033d) (q (ReplayFast.packedGroup 6 0xdc615c86c085bf0a0c14a402182020082169c2df05a50c5612580d9052509ae197830103450926103826b062a0922147c35d051d0dbe07180e506db00a404f436b8112078a0f7c1690ee906c60f781f10925039e0f281b080930a1414a40478092011c073431b83de07ac2c1431586360c543bb4369855204da1b2c20506cd018e1b2806286cf05b403983658e0e0cba1b1c16f02da157a1b0c08904310a9e0b782a6835f06bc19742e3804a0ec20f1c13305c606be187821c82b7056c0f181ae85ef0cfc17b806286bf006c005809e8437086c1aec30f065d0d0e0c58290859f05b43ba404f84b6013a03ec07d01510b2e104824e83bb09a4074415f80720d740cc819b0df503fe132822680d3081410b4025804a020c052402580ca00940ff815f068600ec326864b032e1942020c62f0c6a065c3184025804a057c316402584e6057c1a180ff007603bc326864b032e194413d81dd004a0d7c2f74025859601940078069004a07ec0db804101a20354065862283bb00ec32680390c2a08ac0ee82ce86bf0af403281c503f50d7601c8617069b065c30e434584f60af20afc15f068600e40cc82c48687091c111869f00721a2405a85fe859f0b3c13840ff81fe194a19ec223048d0c7632e81bd0be905fe1e883c902d60f7207fc0ff033200ec01c8703016a1cd207fc17f01fd0c16396819b0e5105fe008800302fe0bee111817c82ff00e437e80b50e6103fe304803902fe1a3a07ec0ff01fa06ca162c6ed016a1c9a14ec1990ead0a36158823484db040414741f3834e19320f4c2810511069e0cd819d0ea5059e12d82bc8263066c0ce86b4820b180c0cb8600814b00e40d340a3826200ec01c80a3014a04140cd819d02ce02fc05c868d04461bda0b3c03b00721bbc3a980b104461aba082c0a302620eec03283c503de0eb41328103857a0a7c15240a5807209b40518237007202941c583b5014e0c1430a40a5814608dc09880a503e20fa41ce80a70072187a052c03b00720e4c1f280a70c32062c1fc40a380720044001828d053a05f4051839307760f6416283f481470044001813102fa00e401782fb06b60e2c1d883bf0786041408183c503e607a418286150c9602940518166860b00e40a1861e85f707c401c83df073a0ff4162c16d0c96050c30b416782e2059c19e429d82620044001817d053a0ab61dd82bf07890a7601d819b033a1d4c008800302fa02e401c86fc851b04c401c823d04520a3414e82ad0172091c36f42ad8022000c0be8742853b00e414e86dd016a1c7a14ec023033a01b401d803901721b8401e81d502a2063616282fb03190a3601c826d8c7e184405b862a848f0044001817c83f3022410e4017802e19120d3c189034e07e40fec5ff016e17da0fcc039017a073e0578614834f00e40c4860d0bf602cc31641898312030405a80bb0d1106260c4869f01721a1a0c4c0b1017e1b420c2c0b50e5d05fe05880b50d5105ee12e82bc82c31b243c4415f807600e4377864d016a1ca2098c06503fe00e409881358de6194405a872c826300e4098861d016e18d2098c0c101721b62085c25b03560d12084c0770f0103ce0f2829b02c206ba06cc32d0639034e14182850b4903160b6821d061a0c4417c82e5051a0aa409a407382da018e141828880af098c13e405582da0a9a029c0e501c600a402f404f835a073a025c28505250086141828b002f04c4198400d801a005c1d382bf0751005e1c48305008e004c00280490cc208e41b283a504760e8c04d8020801b0c140bf800d0cc208e400b837d06be011c0098005009208ec04d837b0043021c05386f0802f1984182802104720dac00b8013000a0dc411d836901360d9c0be80a702da1a2c30b80bf0dd9008633083050042031c00980050476026c06c402184721984026804b0092013c086802100a608ec1828047002e00140be805504c2095c13d83e3079a029c01f40558cde0c140238013000a026c37183e307ae0f3402b8087014e197a029c04d00920fc4028c25704a1013e0098005009e097c04d80d2809f08e408f814b05de0c2c37183e304760f5c00ac0870c0900360bf830500c6011c00b800500a2015407980150d5a013c0fc817b001a0f6c1de83ed079e08140b4821700e60c1c18c8247037600fc3a381430ead003602a80f3057e0f8400a86ad060a05fc02a80f3023e018c006804d008e005c002804b00920384072834d01060aec0bd81f9018a014c1bf838306ee0de40f58698818b031414e4053857e014c1028219060e0bb40a5810d07fd014e02583b9079a0fc40f58169021a1d4200ac01500a503ce0238049034d0156028801502fe0c1402a86b1046e03cc1b5405580aa0dbc15f837280ab00540bf830500c6004c00280550136036406383ed07ae0ee407c808707e607fc0f886a681e701240c283e280ab0c140238017000a1ab41be83d5076e01541e5805702d205ec039405584b60152039c6690cfa050c33c4051802a018c0268047002e001402480730d621ab4128805106fa0f9c1b583d504b605ec0fc83cb076e015c0b481eb0d0501ce00a817f060a005c009800500e603cc1f6836d07c608dc1eb809b077205f41f780f9010e05b435040f3809a012402580210026001412180f3013603641af814106c1036602480470cc61a4c34b814301b2) (ReplayFast.packedGroup 6 0x12406b404b80020dda024c0ef066100de026804b0aae14ac2a982050ab6157c14183ab0ac215740318171057e156411c8555056a020421380c701e2036c18a830d060e03dc07a8323065a06cc1488049024a048c087803681030a841bd404b809a020402585650b060dd42c082bf0af608e42b8820300c5012e0408121019e0a0c06c856f057e159c0d2856b009608e419f8563040e0ad4195811f09cd03660d2816f00d20c34196837c819f0204026856d06c605442c94081809a04842be85690b22081415f85850b1e163414280d9018e10b415281e100ad013602680cf05461e0400d807f010203340c882b3046a0a5c1bd823c824314d4116852c809b08ac0bf812102de01340be8582809b04840b7804d03a615fa0a2c2bf0af501360908145009a079407e414582f20512116c16f045a14c2090c1210a6a15f42c884ed057e16141318239085a15d405680c7014e0b02090c12105320af2123c2bf0acd08b60a8853682430484115c3af02050486090857d0aca160c2bf837503a707a419782bf061e15ec11c87750ae104860bc8121028a05fe1d98102828b05bc0a2817d8b2a0546034830d05f207a20a2c20500d20c3418382f9062607a415f8587047215dc27782b9014e02b411686c504861be2090c3c102070a8c07ec00100cd02f611582430ae102960808016814708240fb834f05360d42041c25704b61562032c62f017a02dc30080750c2d00ee17885f0807306643a3402f850a0d0a008c05f01d1003e0a88172800718b432982770ca1000600080650072000c00782bf03fe028c13c8275073a1b640a187228007000411d80650022000c0be81d302fe0984081402582da0a0412f4001804a000411c82ac80030d541718025076a080c1ad803b007200bc1c580a705721b743778615014a020c3028247060e1b4437682e701fa01ac0a88023028a04840004355804a08ec156425984b20d5216dc22b0e510b0e04a82bb056204f20bfc3d102fe0ec2105c0830efd074e01c81cf0c2e056605b862e822b0a040bb40ef85b60452037c27700dd03b61058226807f00fc161866b037e1c12075c0eb0c4203b4305406f83a601bc077815886b315742cc816d0b4905de0b781af02ed067e3ba81cd033d093e140824e86af03e406d416182c21dfa0fdc1fb060d0c160aa8779019506362a0842501161242079c0f306ad009e39387290c5a1c74396830502a2009c0c640f381e60932149c6c905250d5e107835906a30554159434f84b20d3a0f9c1f30eb50d2e1b9876c867b079415240e781ce134415f84d8867707ac135c24f02d609aa18dc11f0289097e18c82ce81cf136418d825f04c6098412b827b0952039c19d81ed09350cee264840f096e027404386bd0d76090c066869a86370d2413e41ef83de05a418682ff0ed5039e12b826101cd0c6634a830c85170a2c33b829283ab088c0ea42fb805a0bea061c0f9014e030a149c11d026d03660d280d905250c26107835086030da414542ab85020ad415542f18cae06ec32a42c3807e1be20eac02d06be05f20aec15d030d01860168060831b0b0c0ea818c808b039401480e2806f011401b42d3821a012214ac29505e2052a061c085028e030c169867085db0e0c18d85a082ef05bc14440ff82ee03fa16ec30103410b6600d800b01310b5e043808908190b5616a80870112104216ac433010a12e20c2c18505aa1b6c05c863685ab030405b861e8597022c0b0821c81ab1b0c06a8666858b090c1ab406d8046067403642c3833601b20fec1e103fd03be07782c280db01b401e41d985ba1e1a0e7c2c5018202e4369418988fe112c080851a82ab01fc06540b38312073c0fe85fb01661832095c09504ce011a078c205010e086201bc1d902a9007600e801b025500ce16c8288806300c401980370c3103ae07880eb0c190aee1338226849f05ac144414d823e05320fec0bd031207f20abc01d003604ac0ab424b835a0d2a03ac0750155085e043821c83f70bb40a641f784b20b2a0e6c30905f9061637a81850ca5057e08e81b28003000401e400f839a00ec01c800f00060eec012815f03ee0f9411b8235056202cc05c85fd0276027a0fbc3bb004a0734051803b045602e432141cd8726057c0a181cc82bf019401d8039077607fc012815f0e0218640ce80bf0dee0cf4346415f80ca07fc1dd83f90022000c0af818b02fa08dc1f241cd804a0eea027c29f009d032612e80c88397073415d81ca81bb07dc11d823909e21414287820304fa015c12b8261042e1064271851709f20c1c1888087018e03340b4831905da0b5c12580dd029a06ec08c869b0e3600b419d41f783f613e40fb839b0732019a0fdc1e1036e07ea10bc261042e05a427c40db840a021c10c82d501b5076e2588069098904560868114839f062431681cf0bfd0326064824e83af076c0eb4397840a080c2844305860a18b21c8c1270252007a1c6c20f07190e3e0f6876a80f301e403d82b2871b09741264389823a046c26f424f8426093a1c2c4ab03d612721c1c1f10636155a1bdc2630579004e009837a87031bec30b819b0ded0dfe080845086fb0a0c149437b800a027c023437985420af21bbc2f700ad0dd60b7816d0aad0bde0fb806681b303643b742df85ee0b7a062c089018904ce08d8147011204ca1b9c301065d))) (q (q (ReplayFast.packedGroup 6 0x17c14e8650804f088c0ba8026806f0afc28e4003800604f200fc01f000100ce0f6826a803f007c01980370b9a11b42a28285021a0a5408f850a806f01cc19382f5006e10d420282d3084100de043806c8067044c00f8043040600cc1b3804d09c21484025844c8067080c05382b90dca00cc01b8015084604342044037861a0c1c19182e7063601aa019c28302da1bb40198119006d007e00f84fd0a7a047c2d5806f08c5007e0218113011e029c372801f083e0434201408f8a061374224802f0097012c169401f80320504368801f01a901be14280f080db05b40d7807280bf069c0cb864a80b7062c1a3405582da0a3c167402383da01b200dc055003608dc2e98441004617a407c80430a52029c368401b8882008c2f4823d0b86154400c83570bc2083c12a86a502b6079400d81b480ab0154011805a80ab015401182370086006415f843d0a3e179c2a585cb014e062c36186ef018e041c1a785d880b70afc2c4405580460152023c0470281015602a82bf0b7101560008055057e179202ac16d057e10f42f38087006306bc0f44023847208ec01185290b86174c2cb805f04060ae40538219060e0c4c117818b0bd9008e11c823b008600c40bc80550a0a15b401185bd0b3605ac3764055806208e402d800101ba015421b859f00de1742018c261001a00c202ac055004a0ba418d854e811b07b40f7405b8b4e173c2c7805b03da01e60b4819e80df021c08a406d82d2021c0d181cd043901ae017854c80c30a0c0194027804e04f202fc0870881016e2f5818b0b1d01362908523005e142a013c2b1004d00be15a802e808f00b4038404380ea02ac094813c807b05b427a403780c204fa018c06304f9009e093800301fe032a011c0a70b59007e014807080330554050813c801f0a1c03c4007800e017a001c097011e007a000c037004e000421880030b16003c29d82370af200640118582804f003c01b8001004e00c401e8023046e08ec15f811f0ae615ec0638207029a0bcc1558586807b00dc11d804c806300dc11d800101ad009e01b823b01dd008e051804303ed00660638248801f13cc07a8003847600da000c03704ce000c07280010126023404080cf0f01000e01b8001043e037c1338093057a070c12981c5012a0cd4111823b046e02040db8215022603f405681e7030a003c00c8003016e18c431080bd0c65000e001864f0c46090c2bd4019816a02e416d8026801f00c4007861d0c1a186c3098611022e01ba007c1cf0046003c16682c900da00f403586d88003024c01b8267057a011c0ee80e300b6071c0e1800100320362007c173001e054c37f4093806e042c04a833504ce087c04980f701c9024e01b810b0126017a01dc03f007602e40878121037606e433e41218eaa06fc33f403b80760c740dc81bf0be5043e340875d037a1d5a085c03704ce042c104820d0f02038a085c267057603a4015c02b00bd03de07e81e505460364143877c81e7003407e40ed838e03a206cc34f0f01033e19e834e803b00740ae4001800203b2065c0010721018e00082f6803f000400f404b85a20cca00dc235003602a2021c0cb04260c1201bc03700c6010c2b78051048d010e01b80630096033c2c880f30b2e0a0c2308597021a13cc08f80830296010c2bc40cf806e018c028804b01b20afc06780f3853e059a06cc03700c60144077404384060ae402140cf88ba1624141810d09d6047c14a408382160a92028c69d00a1018e0678063048e15ba031c037021e032406c806301060afc2b04063806e043c06480f7019e05bc07982bf0862021c10e830d05f2018a079c42b010e05dc140858681b3083c07940c9841e097406480d90719043e067823c81ef033c077859081b30af4054829902b608d2067c037006b1a7412b806701fa079401a825080cf00043c1805680c707a42ca404b8a5a14d41d080370a76012c295804d00a3000412d806705ee079402880570069012e026816f047214bc3ba830d05f207a429b4037806e012c296856f0ad215942738457048e047c13082390b3a158c2b682070245012e01b804b00c61642040c2690b39018e29d846100c61274044810105160a042ca40638a76160c23084f3023e020421882690b3a03dc2cb404b806e036403180cf0096125422d811d0112040409b82e105f219142bf404b806e036403180cf009608140878125057e125a025c04b040a043c09081258112051c0b041218102102a087c44708f20404044829306c1012e330804a819f15f424c808902c2051c2764063806e03640068063019e116c274811f021e160414f87710289043e14180f1821a0a52067c10f01e2033c06b40f184c208e42ce8121023e08140788081085210bc091c2b9050604341a04081818e0202078c20508be100422c828306e203c2090c447082613c406380f1021a0d4c0a7410f801a09a42ce804b01ea047c15f845d0b1203de086814b05de0504185820a81eb0afc27540638afa13b408f80f5085a031c03140f5809603be15f858481b314d42988453040a0364243810101120d84186831105f20b9418040d98a62136c06c841d040a03c415f83070a66098411c859d0a5e14e415c82830366046409d40d980020e8415f83770a65035e15f842a819f031c15f84eb0103047c031c1fb01e1013615f85328093) (ReplayFast.packedGroup 6 0x176c06184390236001c239802101021782006c5af023a00342d880a508c9003609680068013000c003c007028e002400884d509ae0a04000800d0956017403584c3046e12e2006c007028e0004008849109ae135400a80e70032130c0c780ad014e062c22281130019006611b806d09720d942654015800e051c0088491001202042088015098608dc03684b906ae132a00ac009000e051c0088081082203e400084d70452029c0c5818f015a1b52008c2bf0011003608686e6801300340048007028e010c0144009800e051c014823b0012000411c801109aa12fc259808d094900460038147005208ec004800104720a0400a8011095a1284019811480230094008849e802b12e4261804f095500360038147005208ec00482b7000208e40738035001a005424484bb095a047c102816d00c1005600382b7028e062c053802f06660ce419482d1062e01cc1be822f04620904257400d850a0adc24684bf00a212ca004c007028e123c014823909820ae42698001047612d40b68203023e018407384d7070e010c253817903da0a9c03c82fd0306068c05680fd03c201ba003c0070a4e00dc0038039000208e411d85030a1a148402a8101089d001e01c8009047608dc0038059011d001e00680090476001c0c48092800f00e40068007010a0a0415f837f05150036004823b00b5002600380390002006400680d10472006c270850b0a020ad40c5801504060c3418382ff0626057c117827f0c9202e405b81a10046036c0b284f70012145200dc0850502006c26e828b0202112200dc16d0632085a00cc001000e034404e8039003201c428d828102da0c640484019847a021400c806d057e139428383570a31006601f820102f2006435b401182d6093c1b9838e800f00e4003801b0022105a00dc001047208ec01a80ad003602240b6839700c9006e2248101004d003611c85250a2208ec0128506800f001c20a82bf0835001e0008039001a03f40f381e1000e09a415e801b003f055c17d80ec803700f43c5801a800f003407e81e103ce001c000401b803604bc00f4007800e00ec059822302f100e62418479007200a411c8481047611f4012847a80730afc03d401f808200e40ce801e800f01f43c580a9000e038200cc01900be05a428040938126112a019c0bf0065024e28e8645064e0bd41ca801705a6040c28f40878116031c0ec4029899e125c04384cd050200a411b807102da0a24197830f03b6087416b8081019100a624b84cd099e0a0423f84bd047a062c053818f015a1bbc014816503aa0a24346832f017e0b72014c017010e1bdc0b584a3010200a420684c5019a031c3634087899e039c2668443092e005c08682d305be0cfc0b6832500e200bc11b84bc802f000c245854708aa040404385490712005a048c07102da07e2047c08709be150c05380ad0a8614cc0c786ef03161522043c14709bd013e167835d049d00a6027820904b200a41254083821a047c142829480f7000c242403f83d600fa022c0e5008a07d2014c02900ee037c04c407188ce13fc00184b1023616dc2da8101028e005a036c309010501ae19d80bf02ed019e32786530486188a00ec01d030d009e013862901721b32013c0b70182183a00dc01b004d019610d81e880bb05ac1a5824e80831ce439d819b007100260d6804f0082002402e4063821203a202fc16b0001016e29282bf0a35016615f84e480a3080c08f805a809b029c025c18b0ddd011e108877880870a7c3b84041822203ea01fc1f109f500f6025803b80de00ea016c07b02f1000e001800d01fa050409d81e70f160a3200fc1990e79001600f8005008202bc013401b82621adc0cc86b8800b02c4002801a804f0414303401b8d4206643514005817602d434581990d19000e001800504d2006c11e802d027a009c071402d8006001400d823d012209a409d837b004e03940fa827c804f0144163401b8256009c161400580060014008c66100cd0016001823d04ce0254161802d0021000e001800504460502001c01b000a04ec0a0800d05620abc09380970442000c15e818f0532058a00dc01b0476001200fc38100da007a00dc0050276049c0a08097001a000c00d822502ea0de200dc0050276049c0a08097001a000c15782b104420af400d805d0542072c0d480fc8077010402f80b7003f0d3430c401b840207fc0e081df02c5000e0658002800b001415180f2803300f427b4005847a05040388029001600140238043001a006c0c9800101ba03f401d81e500f600640a18381007e0d642d3859b004a167a00cc019003d00ee1a28063054100e631d863d032e18e200fc6470c82065c3214019803206740cd8744803300e43a4400580020d2411e801f0282011c096804d000a002c014813b023201ac17581490086064c00c807b05420af412b81950076030405c81cf033a1b6201dc03b030a0164043405f82b20e0202cc0eb0076034c0c281d700ca017c0cb8359063e196431282b7068e0c0c0a9824500b1021e32d865d0c4e0b1430e407b84c209f2035c01f047a05040268005001604ec08c8043032600a4023801900d601be0e780b900db06740cc870080d70c84075805f84e603f40e881e500ca06140e5803b06b209bc13880d3056a081c02d404d813604a403d8778805b00b40a0404b83e6)) (q (ReplayFast.packedGroup 5 0x7400b811d000201c4001800f0876008c01781e2801f001400e80710032021c1658165004600b42d1829f002a0a8c0ff400d800a005c000800d08ea17942f180830a35003600c801d000a008400681010091003600e80710032101c0458477004600c2005c02303c50006005800d000a0804001801d02f2003c04f807700a600fc00380010302006a005c00d000a0804001801d001605e400383370001003e1008003003a08f400380b304660002006c01d000a08f4001826900260204006808104d2000c00e80e3001e0dba006c0fd003e010c01e800d0069007e03f80468033006400e80050479006600e8003047200a400f8045004a006425c84d500460a7c07384450922043416f4019800608e400c801e804b000c11c8029003e011400e84d50972135c01182810632000c00e821d00d200dc16a401f803e000c003823903fa1e2c027401f8006001c11c81fd0269007600e8237044602b4059401d847608dc00e801f0402099401980b2803f000c11b818f000e000200ec2370006007416c8193047607f40048000803b08ec0fe8237003e0024001801d0001007e13382bd04ce088c00180e9003e00aa00dc04d0036012c0334001804a000432580270ea50006000804b0c99005600a80410391013e359865101761cb2012c7570ca200943ad404d8eba1d7c12187168003065c000404b833a0002022c1f10001010e11f8780801b06ac0064041835a003201fc25d001900f6107800c80771e140c68138806f05ec0064035849a0032016c1690001006e3ac875504861c52002c01b047600b411d80030036015c04e8239003a02b40028000803b079c00e401b806e08ec001809d04f6006c03b804506f5006e001809d006a0db400d4037806e02ca01cc445011611a201bc239015900ce03a80ab041a089a00ac25b001b005400685d5057e177a017c071011200a2013c19b000100960cc8000804705b40004019803200a2008c01100e20afc2df4011847214040008003000e16ec2d4818f00210086010800102da000c073800703f20dac18682a90d29008603882bf0b85006e03180e4803306c41c24015800208e40068003000e171c2ee818f0a2a0046056804c801b004400a80190006003425740198002000c15f8019005208e426380250975006600080030032001c062401980020afc080846f047211c4012846a802b00440008003099616cc239816d04da0cc417281330a310036006853e802308dc11d8011002a08dc056823b0006001c00082bf0a26029c0c7804b0bad005615f85c48023000c00382370b9208ec2ed8519015a029c008820105da1bca008c0030996) (ReplayFast.packedGroup 2 0x12001c00c800b003a0004001800500760b8417c800d013a1aaa006c019003a022c2e08645002100160058007001a00140008003003a027407c869e801b0064001801d011600e408080108017002400e80010032000c0038425087e10cc16a811d0015001e15f80058006001c0068019000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11641 : (runProg 5 (evenMask 217) (s11641,get4 s11641 0) p11641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h91 h94 h96 h100 h108 h111 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u124 (R u96 (R u84 Z1438 84) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s11641 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R Z4925 u86 86) u100 100),(R Z6740 u68 68)⟩,⟨(R u65 Z431 65),(R u57 Z2509 57),(R (R Z5321 u91 91) u114 114),(R Z6996 u92 92)⟩,⟨Z882,Z3658,(R (R Z5467 u91 91) u114 114),Z7273⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z4228 u86 86),(R Z5683 u100 100),(R (R Z1764 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z37 1),(R u108 Z2175 108),(R Z4970 u93 93),(R (R Z6764 u68 68) u80 80)⟩,⟨(R Z492 u76 76),(R (R (R Z2821 u86 86) u114 114) u120 120),Z5364,(R Z7074 u80 80)⟩,⟨(R u57 Z1251 57),Z3753,(R (R (R Z5494 u91 91) u114 114) u115 115),(R (R Z7417 u80 80) u83 83)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z4376 u93 93) u100 100),(R Z5729 u120 120),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2306,(R Z5051 u120 120),(R (R Z6810 u68 68) u83 83)⟩,⟨(R u12 Z563 12),Z3319,(R Z5385 u115 115),(R Z7174 u82 82)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z3806,(R (R Z5548 u93 93) u120 120),(R Z7573 u83 83)⟩,⟨Z1953,(R (R Z4492 u100 100) u114 114),(R (R Z5780 u115 115) u120 120),Z1953⟩⟩,⟨⟨(R u7 Z317 7),(R u126 Z2388 126),(R (R (R Z5255 u86 86) u100 100) u120 120),Z6889⟩,⟨(R (R Z699 u80 80) u94 94),Z3568,(R (R (R Z5425 u91 91) u93 93) u114 114),(R Z7220 u83 83)⟩,⟨(R u65 Z1704 65),Z4060,(R (R Z5660 u100 100) u120 120),Z7798⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z4580 u120 120),(R Z5832 u120 120),(R u119 (R u71 Z2013 71) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z2115 121),(R (R Z4931 u86 86) u114 114),(R (R Z6745 u68 68) u111 111)⟩,⟨(R u12 Z456 12),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5331 u93 93),(R Z7043 u92 92)⟩,⟨Z1025,Z3708,(R Z5473 u91 91),(R (R Z7294 u80 80) u83 83)⟩,⟨Z1770,(R (R Z4316 u91 91) u93 93),(R Z5689 u100 100),Z1770⟩⟩,⟨⟨(R u65 Z66 65),Z2189,(R Z4993 u100 100),(R (R (R Z6779 u68 68) u80 80) u82 82)⟩,⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R u57 Z2946 57),Z5369,(R (R Z7079 u80 80) u111 111)⟩,⟨(R u121 Z1271 121),Z3776,(R (R Z5503 u91 91) u120 120),(R (R Z7446 u80 80) u92 92)⟩,⟨Z1898,(R (R Z4412 u93 93) u120 120),(R Z5755 u114 114),Z1898⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z2318 u46 46) u61 61),(R (R Z5212 u86 86) u91 91),(R Z6823 u68 68)⟩,⟨Z632,Z3359,Z5393,Z7182⟩,⟨(R (R (R Z1416 u20 20) u32 32) u60 60),Z3837,(R (R Z5567 u93 93) u115 115),(R Z7613 u83 83)⟩,⟨Z1971,Z4514,(R Z5793 u120 120),Z1971⟩⟩,⟨⟨(R u7 Z336 7),(R u126 Z2394 126),(R (R Z5274 u86 86) u120 120),Z6909⟩,⟨(R (R Z704 u80 80) u94 94),Z3574,(R (R Z5446 u91 91) u100 100),Z7232⟩,⟨Z1723,Z4084,(R (R Z5666 u100 100) u114 114),(R Z7834 u111 111)⟩,⟨Z2038,(R Z4610 u120 120),(R Z5847 u120 120),Z2038⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2125 121),(R Z4949 u120 120),(R (R Z6751 u68 68) u83 83)⟩,⟨Z483,(R (R Z2634 u52 52) u55 55),(R (R Z5337 u93 93) u120 120),(R Z7054 u82 82)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z3715,(R (R Z5478 u91 91) u120 120),(R (R Z7329 u83 83) u111 111)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z4340 u91 91),(R (R (R Z5695 u100 100) u114 114) u120 120),(R (R Z1814 u100 100) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2214 u44 44),(R (R Z4999 u100 100) u120 120),(R (R Z6786 u68 68) u80 80)⟩,⟨(R u12 Z548 12),(R u121 Z2963 121),Z5375,(R Z7131 u92 92)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3783,(R (R Z5524 u93 93) u100 100),(R (R Z7465 u80 80) u111 111)⟩,⟨Z1921,(R Z4474 u100 100),(R Z5763 u115 115),Z1921⟩⟩,⟨⟨Z263,(R (R Z2345 u111 111) u125 125),(R (R (R Z5219 u86 86) u91 91) u120 120),(R (R Z6843 u68 68) u92 92)⟩,⟨Z652,Z3388,Z5399,(R (R Z7192 u80 80) u92 92)⟩,⟨(R u1 Z1663 1),Z3861,(R (R Z5581 u93 93) u120 120),Z7662⟩,⟨Z1977,(R Z4530 u114 114),(R Z5807 u115 115),Z1977⟩⟩,⟨⟨(R u1 Z392 1),(R Z2426 u63 63),(R (R Z5287 u86 86) u115 115),Z6920⟩,⟨(R u7 Z716 7),Z3594,(R (R Z5450 u91 91) u100 100),(R Z7251 u92 92)⟩,⟨Z1732,(R Z4100 u114 114),(R Z5672 u100 100),Z1732⟩,⟨Z2047,Z4636,(R Z6723 u68 68),Z2047⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4962 u91 91),(R Z6757 u68 68)⟩,⟨(R Z487 u76 76),(R u119 Z2748 119),(R (R Z5357 u100 100) u114 114),Z7062⟩,⟨Z1235,Z3733,(R (R Z5485 u91 91) u120 120),(R (R Z7359 u92 92) u111 111)⟩,⟨Z1822,(R Z4354 u91 91),(R Z5712 u115 115),Z1822⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u124 (R u108 Z2274 108) 124),(R Z5033 u120 120),(R (R Z6798 u68 68) u82 82)⟩,⟨(R u12 Z554 12),(R u57 Z3034 57),(R Z5379 u120 120),Z7153⟩,⟨(R (R Z1314 u30 30) u58 58),Z3791,(R (R Z5528 u93 93) u100 100),(R Z7539 u82 82)⟩,⟨Z1925,(R Z4484 u100 100),Z5770,Z1925⟩⟩,⟨⟨Z269,(R u126 Z2380 126),(R (R Z5249 u86 86) u100 100),(R Z6863 u68 68)⟩,⟨Z663,Z3505,(R Z5412 u120 120),(R Z7197 u80 80)⟩,⟨(R u65 Z1695 65),Z3881,(R Z5656 u100 100),(R (R Z7745 u92 92) u111 111)⟩,⟨(R u7 Z1990 7),Z4562,Z5819,(R u7 Z1990 7)⟩⟩,⟨⟨(R u65 Z421 65),(R u64 Z2464 64),(R (R Z5315 u91 91) u100 100),(R Z6963 u83 83)⟩,⟨(R u12 Z771 12),Z3641,(R Z5460 u91 91),Z7266⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z4212 u86 86),(R (R Z5677 u100 100) u120 120),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z4654 u115 115),(R Z6732 u68 68),(R (R Z2078 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2086 57),(R Z4927 u86 86),(R Z6741 u68 68)⟩,⟨Z440,(R u57 Z2512 57),(R (R Z5322 u91 91) u115 115),Z7011⟩,⟨Z932,Z3663,(R (R Z5468 u91 91) u115 115),(R Z7275 u111 111)⟩,⟨Z1765,(R Z4240 u86 86),(R (R Z5684 u100 100) u120 120),Z1765⟩⟩,⟨⟨(R u1 Z39 1),(R u108 Z2177 108),(R (R Z4973 u93 93) u114 114),(R (R Z6769 u68 68) u92 92)⟩,⟨(R u12 Z496 12),(R u127 (R u119 Z2865 119) 127),Z5366,(R Z7075 u80 80)⟩,⟨(R u57 Z1253 57),Z3757,(R (R Z5495 u91 91) u114 114),(R (R Z7418 u80 80) u83 83)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z4384 u93 93),(R Z5732 u114 114),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2310,(R Z5201 u86 86),(R (R Z6811 u68 68) u83 83)⟩,⟨(R (R u12 Z569 12) u44 44),Z3326,(R Z5387 u120 120),(R Z7178 u92 92)⟩,⟨Z1349,Z3830,(R Z5552 u93 93),(R (R Z7589 u83 83) u92 92)⟩,⟨Z1960,(R (R Z4494 u100 100) u115 115),(R Z5783 u120 120),Z1960⟩⟩,⟨⟨(R u71 Z326 71),(R u126 Z2390 126),(R Z5268 u86 86),Z6901⟩,⟨(R (R Z701 u80 80) u94 94),Z3569,(R (R Z5427 u91 91) u93 93),(R Z7221 u83 83)⟩,⟨Z1706,(R Z4064 u91 91),(R Z5663 u100 100),Z7803⟩,⟨(R u71 Z2016 71),Z4592,(R (R Z5838 u114 114) u115 115),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2117 121),(R Z4940 u100 100),(R Z6748 u68 68)⟩,⟨Z459,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5333 u93 93),Z7045⟩,⟨Z1028,Z3710,(R (R Z5475 u91 91) u114 114),(R Z7295 u80 80)⟩,⟨Z1773,(R (R Z4322 u91 91) u100 100),(R (R Z5690 u100 100) u120 120),Z1773⟩⟩,⟨⟨(R u65 Z68 65),Z2207,(R Z4995 u100 100),(R (R (R Z6780 u68 68) u80 80) u83 83)⟩,⟨(R (R Z541 u76 76) u79 79),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5370 u120 120),(R (R Z7085 u82 82) u92 92)⟩,⟨(R (R Z1282 u91 91) u93 93),Z3778,(R (R Z5521 u93 93) u100 100),(R (R Z7447 u80 80) u92 92)⟩,⟨Z1899,(R Z4469 u100 100),(R Z5756 u115 115),Z1899⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z2320 u46 46) u61 61),(R (R Z5215 u86 86) u91 91),(R (R Z6840 u68 68) u92 92)⟩,⟨(R (R Z646 u79 79) u93 93),Z3380,(R Z5394 u120 120),(R Z7185 u111 111)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3840,(R Z5568 u93 93),(R Z7618 u83 83)⟩,⟨Z1972,Z4520,Z5798,Z1972⟩⟩,⟨⟨(R u7 Z339 7),Z2402,(R Z5277 u86 86),Z6911⟩,⟨(R u7 Z707 7),Z3583,(R (R Z5447 u91 91) u100 100),Z7233⟩,⟨Z1724,Z4088,(R (R Z5667 u100 100) u115 115),Z1724⟩,⟨Z2041,(R Z4612 u120 120),(R (R Z5853 u114 114) u115 115),Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2128 121),(R (R Z4954 u91 91) u100 100),(R Z6752 u68 68)⟩,⟨Z484,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5352 u100 100),(R Z7055 u83 83)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u93 93),Z3716,(R Z5481 u91 91),(R Z7333 u92 92)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z4342 u91 91),(R (R Z5698 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u108 Z2224 108),(R Z5018 u120 120),(R (R Z6787 u68 68) u80 80)⟩,⟨(R u12 Z549 12),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5376 u114 114),(R Z7132 u92 92)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3786,(R (R Z5525 u93 93) u100 100),(R Z7468 u80 80)⟩,⟨Z1922,(R Z4476 u100 100),(R Z5765 u120 120),Z1922⟩⟩,⟨⟨Z264,(R Z2346 u125 125),(R (R (R Z5223 u86 86) u93 93) u100 100),(R (R (R Z6845 u68 68) u92 92) u111 111)⟩,⟨Z653,Z3433,(R (R Z5403 u114 114) u115 115),(R Z7194 u80 80)⟩,⟨(R u1 Z1666 1),Z3866,(R Z5653 u100 100),(R Z7741 u92 92)⟩,⟨(R u7 Z1981 7),(R Z4544 u120 120),(R Z5811 u120 120),(R u7 Z1981 7)⟩⟩,⟨⟨(R u1 Z398 1),Z2454,(R (R Z5289 u86 86) u120 120),(R Z6922 u92 92)⟩,⟨(R u7 Z720 7),Z3596,(R (R (R Z5451 u91 91) u100 100) u120 120),(R Z7252 u92 92)⟩,⟨Z1734,(R Z4112 u120 120),(R Z5673 u100 100),Z1734⟩,⟨Z2050,(R Z4640 u120 120),(R Z6725 u68 68),Z2050⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2161 u46 46) u58 58),(R (R Z4963 u91 91) u120 120),(R Z6758 u68 68)⟩,⟨(R Z488 u76 76),(R u119 Z2757 119),(R Z5359 u100 100),Z7063⟩,⟨(R u57 Z1239 57),Z3737,(R (R Z5488 u91 91) u114 114),Z7372⟩,⟨Z1825,(R Z4356 u91 91),Z5713,Z1825⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u124 (R u108 Z2280 108) 124),(R Z5036 u114 114),(R (R Z6799 u68 68) u82 82)⟩,⟨(R u12 Z557 12),(R u126 Z3207 126),Z5382,Z7158⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z3801,(R (R (R Z5529 u93 93) u100 100) u120 120),(R Z7541 u82 82)⟩,⟨Z1928,(R Z4486 u100 100),(R (R Z5774 u114 114) u115 115),Z1928⟩⟩,⟨⟨Z291,(R u126 Z2382 126),(R (R Z5250 u86 86) u100 100),(R Z6864 u68 68)⟩,⟨(R (R Z675 u30 30) u46 46),Z3534,(R (R (R Z5419 u91 91) u93 93) u100 100),(R (R Z7199 u80 80) u111 111)⟩,⟨(R u65 Z1698 65),(R Z3927 u100 100),(R (R Z5657 u100 100) u114 114),(R Z7749 u92 92)⟩,⟨(R u7 Z1992 7),Z4564,(R Z5820 u120 120),(R u7 Z1992 7)⟩⟩,⟨⟨(R u65 Z422 65),(R u108 Z2491 108),(R Z5317 u91 91),Z6974⟩,⟨(R u1 Z823 1),Z3642,(R (R Z5461 u91 91) u120 120),Z7267⟩,⟨(R Z1760 u100 100),(R Z4216 u86 86),(R Z5680 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z4660,(R (R Z6733 u68 68) u80 80),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2089 57),(R Z4928 u86 86),(R Z6742 u68 68)⟩,⟨(R u12 Z452 12),(R u57 Z2518 57),(R (R Z5324 u91 91) u120 120),Z7037⟩,⟨Z935,Z3689,(R Z5469 u91 91),Z7278⟩,⟨Z1767,(R (R Z4244 u86 86) u120 120),(R (R Z5687 u100 100) u114 114),Z1767⟩⟩,⟨⟨(R u1 Z42 1),Z2180,(R (R Z4976 u93 93) u120 120),(R Z6772 u68 68)⟩,⟨(R u12 Z499 12),(R (R u119 (R (R Z2874 u87 87) u115 115) 119) u120 120),(R Z5367 u114 114),(R Z7076 u80 80)⟩,⟨(R u57 Z1254 57),Z3763,(R (R (R Z5496 u91 91) u114 114) u120 120),(R Z7428 u80 80)⟩,⟨Z1879,(R Z4388 u93 93),(R (R Z5738 u114 114) u115 115),Z1879⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2313,(R (R Z5205 u86 86) u120 120),(R (R Z6812 u68 68) u83 83)⟩,⟨Z605,Z3351,Z5390,Z7180⟩,⟨(R Z1364 u31 31),Z3833,(R (R Z5553 u93 93) u114 114),(R Z7605 u83 83)⟩,⟨Z1966,(R (R Z4502 u100 100) u120 120),Z5789,Z1966⟩⟩,⟨⟨(R u71 Z329 71),(R u126 Z2391 126),(R Z5269 u86 86),(R Z6902 u80 80)⟩,⟨(R (R Z702 u80 80) u94 94),Z3570,(R (R (R Z5428 u91 91) u93 93) u120 120),(R Z7228 u92 92)⟩,⟨Z1712,(R Z4068 u93 93),(R Z5664 u100 100),Z7818⟩,⟨(R u119 (R u71 Z2019 71) 119),Z4594,(R Z5839 u114 114),(R u119 (R u71 Z2019 71) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z2119 121),Z4945,(R (R Z6749 u68 68) u80 80)⟩,⟨Z473,(R (R Z2585 u54 54) u58 58),(R (R Z5334 u93 93) u114 114),Z7046⟩,⟨Z1032,Z3712,(R (R Z5476 u91 91) u115 115),(R (R Z7297 u80 80) u92 92)⟩,⟨Z1787,(R Z4328 u91 91),(R (R (R Z5693 u100 100) u114 114) u115 115),Z1787⟩⟩,⟨⟨(R u65 Z70 65),(R Z2212 u44 44),(R (R Z4996 u100 100) u114 114),(R (R (R Z6783 u68 68) u80 80) u92 92)⟩,⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R u121 Z2961 121),Z5373,(R Z7101 u83 83)⟩,⟨Z1288,Z3780,(R (R Z5522 u93 93) u100 100),(R (R Z7448 u80 80) u92 92)⟩,⟨Z1905,(R Z4470 u100 100),Z5757,Z1905⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z2342 u111 111) u125 125),(R (R (R Z5216 u86 86) u91 91) u114 114),(R (R Z6841 u68 68) u92 92)⟩,⟨(R (R Z649 u79 79) u93 93),Z3382,(R Z5397 u114 114),(R (R Z7188 u80 80) u82 82)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3841,(R (R (R Z5572 u93 93) u114 114) u115 115),(R Z7646 u92 92)⟩,⟨Z1973,Z4524,(R (R Z5802 u114 114) u115 115),Z1973⟩⟩,⟨⟨(R u7 Z341 7),Z2406,(R (R Z5279 u86 86) u114 114),Z6912⟩,⟨(R u7 Z710 7),Z3589,(R (R (R Z5448 u91 91) u100 100) u114 114),(R Z7249 u92 92)⟩,⟨Z1726,Z4092,(R Z5668 u100 100),Z1726⟩,⟨Z2042,Z4624,(R (R Z5863 u115 115) u120 120),Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2136,(R Z4959 u91 91),(R (R Z6754 u68 68) u92 92)⟩,⟨Z485,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5355 u100 100),Z7056⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z3719,(R (R Z5482 u91 91) u114 114),(R Z7354 u92 92)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z4344 u91 91),(R (R (R Z5699 u100 100) u115 115) u120 120),(R (R Z1816 u100 100) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2241 u111 111) u123 123),(R Z5024 u115 115),(R (R Z6788 u68 68) u80 80)⟩,⟨(R u12 Z551 12),(R u57 Z3032 57),(R Z5377 u115 115),Z7145⟩,⟨(R Z1312 u58 58),Z3787,(R (R (R Z5526 u93 93) u100 100) u114 114),(R (R Z7471 u80 80) u111 111)⟩,⟨Z1923,(R Z4478 u100 100),(R Z5768 u114 114),Z1923⟩⟩,⟨⟨Z266,(R (R Z2347 u111 111) u125 125),(R (R Z5228 u86 86) u93 93),(R Z6857 u68 68)⟩,⟨Z654,Z3454,(R (R Z5405 u114 114) u120 120),(R Z7195 u80 80)⟩,⟨(R u1 Z1672 1),Z3868,(R Z5654 u100 100),(R Z7742 u92 92)⟩,⟨(R u7 Z1984 7),Z4556,(R Z5817 u114 114),(R u7 Z1984 7)⟩⟩,⟨⟨(R u65 Z415 65),(R u64 Z2462 64),(R (R Z5292 u86 86) u114 114),Z6924⟩,⟨(R u12 Z759 12),Z3613,(R Z5454 u91 91),(R (R Z7254 u92 92) u111 111)⟩,⟨Z1743,(R (R Z4196 u86 86) u91 91),(R (R Z5674 u100 100) u114 114),Z1743⟩,⟨Z2052,(R Z4650 u114 114),(R Z6726 u68 68),Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z4967 u93 93) u100 100),(R Z6759 u68 68)⟩,⟨(R Z489 u76 76),(R Z2770 u125 125),(R (R Z5360 u100 100) u120 120),(R Z7070 u80 80)⟩,⟨(R u57 Z1242 57),Z3738,(R (R Z5489 u91 91) u115 115),(R (R (R Z7401 u80 80) u82 82) u92 92)⟩,⟨Z1831,(R (R Z4358 u91 91) u120 120),Z5717,Z1831⟩⟩,⟨⟨(R Z164 u20 20),(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5038,(R (R Z6801 u68 68) u82 82)⟩,⟨(R u12 Z558 12),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5383,(R Z7164 u111 111)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z3803,(R Z5542 u93 93),(R Z7547 u82 82)⟩,⟨Z1931,(R Z4488 u100 100),(R Z5775 u114 114),Z1931⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R u126 Z2384 126),(R (R Z5251 u86 86) u100 100),(R Z6869 u68 68)⟩,⟨(R (R Z677 u30 30) u46 46),Z3563,(R (R Z5421 u91 91) u93 93),(R (R Z7217 u83 83) u92 92)⟩,⟨(R u65 Z1700 65),Z3942,(R (R Z5658 u100 100) u115 115),(R Z7754 u92 92)⟩,⟨(R u7 Z1995 7),(R Z4566 u114 114),(R (R Z5823 u114 114) u115 115),(R u7 Z1995 7)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z5318 u91 91),(R Z6993 u92 92)⟩,⟨(R u1 Z825 1),Z3653,(R Z5464 u91 91),(R Z7269 u111 111)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z4220 u86 86),(R (R Z5681 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2080 u72 72) u120 120),(R (R Z4682 u114 114) u120 120),(R (R Z6735 u68 68) u83 83),(R (R Z2080 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2095 57),(R Z4930 u86 86),(R Z6743 u68 68)⟩,⟨(R u12 Z453 12),(R (R Z2556 u114 114) u115 115),(R (R Z5328 u93 93) u100 100),(R Z7038 u80 80)⟩,⟨(R Z940 u20 20),Z3707,(R (R Z5470 u91 91) u120 120),(R (R Z7293 u80 80) u82 82)⟩,⟨Z1768,(R Z4296 u115 115),(R (R Z5688 u100 100) u115 115),Z1768⟩⟩,⟨⟨(R u1 Z45 1),(R Z2187 u122 122),(R Z4991 u100 100),(R Z6774 u68 68)⟩,⟨(R u12 Z503 12),(R u57 Z2945 57),(R Z5368 u115 115),(R Z7077 u80 80)⟩,⟨(R u121 Z1270 121),Z3775,(R (R (R Z5500 u91 91) u115 115) u120 120),(R (R Z7445 u80 80) u92 92)⟩,⟨Z1893,(R Z4396 u93 93),(R Z5739 u114 114),Z1893⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z2316 u46 46) u61 61),(R (R (R Z5210 u86 86) u91 91) u100 100),(R (R Z6813 u68 68) u83 83)⟩,⟨Z609,Z3352,(R Z5392 u115 115),Z7181⟩,⟨(R u12 Z1397 12),Z3835,(R (R Z5566 u93 93) u114 114),(R Z7607 u83 83)⟩,⟨Z1969,(R (R Z4504 u100 100) u120 120),(R Z5790 u114 114),Z1969⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R u126 Z2393 126),(R Z5270 u86 86),(R Z6907 u92 92)⟩,⟨(R Z703 u94 94),Z3572,(R (R Z5444 u91 91) u100 100),Z7231⟩,⟨Z1720,(R Z4076 u100 100),(R Z5665 u100 100),(R Z7820 u111 111)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z4596,(R Z5843 u115 115),(R u119 (R u71 Z2022 71) 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2121 121),Z4948,(R (R Z6750 u68 68) u82 82)⟩,⟨Z476,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5335 u93 93) u115 115),(R Z7050 u111 111)⟩,⟨Z1038,Z3713,(R Z5477 u91 91),(R Z7301 u80 80)⟩,⟨(R Z1813 u100 100),(R Z4332 u91 91),(R (R Z5694 u100 100) u114 114),(R Z1813 u100 100)⟩⟩,⟨⟨Z88,(R Z2213 u44 44),(R Z4998 u100 100),(R (R Z6785 u68 68) u80 80)⟩,⟨(R u12 Z547 12),(R u121 Z2962 121),Z5374,(R Z7130 u92 92)⟩,⟨Z1302,Z3782,(R (R Z5523 u93 93) u100 100),(R (R (R Z7450 u80 80) u92 92) u111 111)⟩,⟨Z1920,(R Z4472 u100 100),(R Z5762 u114 114),Z1920⟩⟩,⟨⟨Z261,(R (R Z2344 u111 111) u125 125),(R (R (R Z5217 u86 86) u91 91) u115 115),(R (R Z6842 u68 68) u92 92)⟩,⟨(R (R Z651 u79 79) u93 93),Z3384,(R Z5398 u115 115),(R Z7190 u80 80)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3854,(R (R Z5577 u93 93) u115 115),(R Z7647 u92 92)⟩,⟨Z1975,Z4528,(R Z5803 u114 114),Z1975⟩⟩,⟨⟨(R u7 Z343 7),(R Z2425 u63 63),(R Z5285 u86 86),(R Z6919 u83 83)⟩,⟨(R u7 Z714 7),Z3593,(R (R (R Z5449 u91 91) u100 100) u115 115),(R Z7250 u92 92)⟩,⟨Z1729,Z4096,(R (R Z5669 u100 100) u120 120),Z1729⟩,⟨Z2044,(R Z4628 u114 114),(R (R Z6721 u68 68) u92 92),Z2044⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z4960 u91 91) u114 114),(R Z6756 u68 68)⟩,⟨Z486,(R u119 Z2746 119),(R Z5356 u100 100),(R Z7058 u92 92)⟩,⟨(R u7 Z1141 7),Z3722,(R Z5484 u91 91),(R Z7357 u92 92)⟩,⟨Z1819,(R (R Z4348 u91 91) u114 114),(R (R Z5702 u100 100) u120 120),Z1819⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u124 (R u108 Z2271 108) 124),Z5025,(R (R (R Z6790 u68 68) u80 80) u111 111)⟩,⟨(R u12 Z552 12),(R u57 Z3033 57),Z5378,Z7147⟩,⟨(R (R Z1313 u30 30) u58 58),Z3789,(R (R (R Z5527 u93 93) u100 100) u115 115),(R (R Z7476 u80 80) u111 111)⟩,⟨Z1924,(R Z4480 u100 100),(R Z5769 u115 115),Z1924⟩⟩,⟨⟨Z267,(R u126 Z2377 126),(R (R Z5248 u86 86) u100 100),(R Z6858 u68 68)⟩,⟨Z657,Z3458,(R (R Z5409 u115 115) u120 120),(R Z7196 u80 80)⟩,⟨(R u65 Z1694 65),Z3875,(R Z5655 u100 100),(R Z7743 u92 92)⟩,⟨(R u7 Z1986 7),Z4560,(R Z5818 u115 115),(R u7 Z1986 7)⟩⟩,⟨⟨(R u65 Z418 65),Z2463,(R (R Z5293 u86 86) u115 115),(R Z6934 u80 80)⟩,⟨(R u12 Z769 12),Z3620,(R (R Z5458 u91 91) u114 114),Z7265⟩,⟨Z1756,(R (R Z4208 u86 86) u100 100),(R (R Z5675 u100 100) u115 115),Z1756⟩,⟨Z2058,(R Z4652 u114 114),(R Z6731 u68 68),Z2058⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u108 Z2166 108),(R Z4969 u93 93),(R (R Z6761 u68 68) u111 111)⟩,⟨(R Z490 u76 76),(R u126 Z2806 126),Z5363,(R (R Z7072 u80 80) u92 92)⟩,⟨(R u57 Z1248 57),Z3752,(R Z5490 u91 91),(R (R (R Z7413 u80 80) u83 83) u92 92)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z4360 u91 91) u120 120),Z5721,(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨Z194,Z2295,(R (R Z5044 u114 114) u120 120),(R (R (R Z6808 u68 68) u83 83) u92 92)⟩,⟨(R u12 Z560 12),(R u64 (R u62 Z3278 62) 64),(R Z5384 u114 114),(R Z7173 u80 80)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z3805,(R Z5543 u93 93),(R Z7572 u83 83)⟩,⟨Z1937,(R (R Z4490 u100 100) u114 114),(R (R Z5776 u114 114) u120 120),Z1937⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u126 Z2386 126),(R (R Z5254 u86 86) u100 100),Z6884⟩,⟨Z683,Z3564,(R (R Z5424 u91 91) u93 93),(R Z7219 u83 83)⟩,⟨(R u65 Z1701 65),(R Z4056 u86 86),(R Z5659 u100 100),(R (R Z7760 u92 92) u111 111)⟩,⟨(R u71 Z2010 71),(R Z4578 u120 120),(R (R Z5825 u114 114) u120 120),(R u71 Z2010 71)⟩⟩,⟨⟨(R u65 Z430 65),Z2507,(R Z5320 u91 91),(R Z6995 u92 92)⟩,⟨(R u1 Z827 1),Z3656,(R Z5466 u91 91),Z7272⟩,⟨(R Z1763 u114 114),(R Z4224 u86 86),(R (R Z5682 u100 100) u115 115),(R Z1763 u114 114)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R Z4712 u120 120),(R (R Z6738 u68 68) u92 92),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11641 ok11641)
