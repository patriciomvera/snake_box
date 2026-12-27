import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 6125057697579801018376) (lf 57349)) (node (lf 32438747488291) (lf 6040223768) (lf 7674737351848366751806) (lf 32438747488291)) (node (lf 51132727140427) (lf 918828888023990316) (lf 51132727140427) (lf 51132727140427)) (node (lf 59930565173291) (lf 15435907174) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 614411) (lf 116557561364504) (lf 6272613637970259607564) (lf 614411)) (node (lf 3557187603) (lf 3489988636) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 1117009263874179124) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1103492968776024076) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 425995) (lf 855765298966937620) (lf 46732801155093)) (node (lf 1581121) (lf 1144024264971190300) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 109964048269376) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 1103492970386636836) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 1026943867054456843) (lf 101166076330020) (lf 87046201075363972919820304)) (node (lf 12027736546106405347334) (lf 102261695397928) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425541) (lf 123158993305676) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 138001863344196) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3457383) (lf 8560036922513145774088) (lf 1597573)) (node (lf 3020251149) (lf 1116994970222805016) (lf 8560226109981379395658) (lf 3020251149)) (node (lf 121509793849485) (lf 8412724198492798189612) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 1103458883646619656) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 105562444922908) (lf 891813890684928012) (lf 918828891648401546)) (node (lf 1564839) (lf 954857684640038940) (lf 1564839) (lf 1564839)) (node (lf 51132995624981) (lf 1144039658134208564) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040507) (lf 138001058529300) (lf 1040507) (lf 1040507))) (node (node (lf 1261056276323049492) (lf 1035930178205564986) (lf 828750302701420570) (lf 1261056276323049492)) (node (lf 5570617411) (lf 1144030862041055260) (lf 5570617411) (lf 5570617411)) (node (lf 69825364451407) (lf 1008911876761583680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162383) (lf 1103492970520854566) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 136348770959466) (lf 999900283486847014) (lf 11476967587)) (node (lf 48933166964745) (lf 14227767336) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780423) (lf 14227816532) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277119) (lf 1130525565817438282) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 8560172030501967134728) (lf 9463472261)) (node (lf 1062952877763625100) (lf 1008918473160097816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747535) (lf 12482723892) (lf 7449747535) (lf 7449747535)) (node (lf 139654017433774) (lf 1130507969201946632) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1433739) (lf 9328558120) (lf 8781343814799604269076) (lf 1433739)) (node (lf 105015911211163) (lf 126450682724380) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827027) (lf 9371810782835944980538) (lf 1827027) (lf 1827027)) (node (lf 2105565) (lf 1130514567479771162) (lf 2105565) (lf 2105565))) (node (node (lf 12483518602) (lf 1144019866924613643) (lf 101165405241370) (lf 12483518602)) (node (lf 55531042086981) (lf 1144039658134208540) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600452128) (lf 8412670170690432434248) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 1130517867088445482) (lf 3195163) (lf 3195163))) (node (node (lf 88255274378863047984037892) (lf 125351036682264) (lf 1044936280029069354) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 1117018059967332392) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143297191) (lf 139652204838996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 1103509466953613406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 828743704692031500) (lf 40134926082057)) (node (lf 16040452263) (lf 123152416636952) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1117002666804314164) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 1130534357481406472) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 738671708655091732) (lf 10805715085)) (node (lf 69823350956063) (lf 954868679756480540) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691900407449987383320) (lf 102261695660090) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544365527102) (lf 936836691678330912) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375596059) (lf 116555346771979) (lf 1044936279357980704) (lf 6375596059)) (node (lf 117111478853765) (lf 94565113888808) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 13422641224) (lf 15504023779) (lf 15504023779)) (node (lf 3211559) (lf 138004682702958) (lf 3211559) (lf 3211559))) (node (node (lf 10847144907794593103878) (lf 94561490010136) (lf 936857586492899398) (lf 10847144907794593103878)) (node (lf 58829040083011) (lf 7084387488397454164012) (lf 58829040083011) (lf 58829040083011)) (node (lf 66527500509225) (lf 1144050653250650202) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 6051198663690790535176) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548869) (lf 3408225) (lf 7231862342004387381256) (lf 548869)) (node (lf 90068884478223274941366282) (lf 7113965592) (lf 999903577189843006) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 9371864818334892130348) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076604459) (lf 16643981418) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 9329000472) (lf 8781370831999322030092) (lf 1663115)) (node (lf 29140480991253) (lf 116553870016540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322190992) (lf 126450683035700) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528440295513) (lf 137998105247756) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83418980732527781374738436) (lf 139647305891892) (lf 8560172037099036901396) (lf 83418980732527781374738436)) (node (lf 106115691389089) (lf 1026932871938015260) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820701) (lf 112163071557696) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 134701180977188) (lf 3383707) (lf 3383707))) (node (node (lf 15033704592) (lf 15033524320) (lf 8560226089090658467876) (lf 15033704592)) (node (lf 15503794375) (lf 954868679756480552) (lf 15503794375) (lf 15503794375)) (node (lf 128108474179749) (lf 9150611993433217990732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 1130534361507938372) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106663500660868) (lf 3391851) (lf 7305676339897124077576) (lf 106663500660868)) (node (lf 7315234829) (lf 1026926274868150296) (lf 8781695128555888640080) (lf 7315234829)) (node (lf 121509793800333) (lf 9150611975841031946284) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1103466580228128776) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 6040027143) (lf 1044936278015803404) (lf 647185)) (node (lf 1531963) (lf 1035922479140667420) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 139646433312820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 1130525562193559572) (lf 2089211) (lf 2089211))) (node (node (lf 32437673631771) (lf 12482723851) (lf 7453223280784909303834) (lf 32437673631771)) (node (lf 15235326147) (lf 737308) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 125357211287616) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293455) (lf 134701315194918) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 17046683659) (lf 8560145025396877279270) (lf 12013854883)) (node (lf 44535120437257) (lf 125351037190184) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 123159530176596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 1130534361910591562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8781541966586139164680) (lf 10000375941)) (node (lf 516143) (lf 1026937269984591896) (lf 516143) (lf 516143)) (node (lf 6375989319) (lf 954868679756480564) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1130512367248523272) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 123151745089543) (lf 828750302298767380) (lf 1187857)) (node (lf 9224227824150619963546) (lf 139646432870428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332425) (lf 918836585679126586) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 1103509462390210586) (lf 2007229) (lf 2007229))) (node (node (lf 51129237069837) (lf 13422911560) (lf 891797394520850458) (lf 51129237069837)) (node (lf 97926681079912863791333380) (lf 139646433312796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 13422510152) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 1103509463463952426) (lf 3375389) (lf 3375389))) (node (node (lf 94569074278532) (lf 136347495137304) (lf 1044928579018358826) (lf 94569074278532)) (node (lf 114912455598217) (lf 139646433312808) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071984270166769830) (lf 15033172058) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3408201) (lf 1130534363923857512) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 7453151215494289850380) (lf 79791760605869319544422404)) (node (lf 4362461229) (lf 125351439925272) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 1008918473160097844) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 1130484879725854732) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 747678907909849108) (lf 14027071633)) (node (lf 96114251527134608856825886) (lf 1035933474257109020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 52232909840411) (lf 123157785346106) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118423230) (lf 1130525562998865952) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 35736342749213) (lf 123151745499147) (lf 8560145022098342395936) (lf 35736342749213)) (node (lf 125907840311429) (lf 105557411659816) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 8265096220299510841420) (lf 15504007331) (lf 15504007331)) (node (lf 3326247) (lf 1130514569895690302) (lf 3326247) (lf 3326247))) (node (node (lf 2751782949) (lf 954857684640038936) (lf 936859785516154954) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 837764095804915756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608659657) (lf 126458870415456) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539285) (lf 7231790284410349322248) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3539297) (lf 8560027915313891016712) (lf 286731)) (node (lf 102815948431523) (lf 864793387331960856) (lf 8560181070686570725444) (lf 102815948431523)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288167125515646877738) (lf 137997837049864) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81000833945388945089052676) (lf 94567328481308) (lf 828753600296828940) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 327708) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107603027) (lf 139646433181748) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 1130534357749841932) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1736853) (lf 900822189384204346) (lf 909808494495481876) (lf 1736853)) (node (lf 1153027620231151800) (lf 1144026463994478620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14832804045) (lf 116561118134336) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 1130496976098770982) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 1144039659006836836) (lf 7305676356389798494246) (lf 1335331)) (node (lf 44535120453701) (lf 109958276907048) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003056068993060733092) (lf 13691076684) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 138001997561926) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 936849886690279432) (lf 2483101701)) (node (lf 95119232770189) (lf 1144019866924613656) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1144008871808679980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 1103472077786349576) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253959) (lf 123154631229468) (lf 1044912086343942156) (lf 253959)) (node (lf 11585104751532957909034) (lf 1144008871808172060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 117112149942421) (lf 7379562422871689527354) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 1130491477735243802) (lf 893021) (lf 893021))) (node (node (lf 50031738724379) (lf 1144016569262653498) (lf 7305658335394219212826) (lf 50031738724379)) (node (lf 14161633475) (lf 1035951066443415580) (lf 14161633475) (lf 14161633475)) (node (lf 139653010940110) (lf 136352327729216) (lf 139653010940110) (lf 139653010940110)) (node (lf 3227925) (lf 1130534359494672422) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 3489890328) (lf 7674737338654227218470) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 136347495645224) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 125358553464916) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 1130525566220091472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 1044909887320686600) (lf 13221666949)) (node (lf 7449468971) (lf 1117009263874179096) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 105560230330420) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 1130517864806744072) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 327687) (lf 720657310145576980) (lf 5435957261)) (node (lf 12685107373) (lf 954865381221548060) (lf 12685107373) (lf 12685107373)) (node (lf 48933972287513) (lf 954865381624414266) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445858999802391134396) (lf 1130494776672829472) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10478164982626875818004) (lf 1008918476045942860) (lf 828752502127362080) (lf 10478164982626875818004)) (node (lf 125907571876035) (lf 94561490010152) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564941984) (lf 123158724870216) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 134703463465030) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 102258474024984) (lf 936853188446388286) (lf 1026915284114751620)) (node (lf 936859236700815496) (lf 918828887084269612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 15301640282) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293515) (lf 6051162634893771505672) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960827576452) (lf 9328459800) (lf 8559955859918876213260) (lf 109960827576452)) (node (lf 4362412049) (lf 15435874328) (lf 4362412049) (lf 4362412049)) (node (lf 12396644407632502292496) (lf 1117004865827602484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1126034062429536434) (lf 1130493675819008012) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1220629) (lf 116553870114827) (lf 8560054943508725055508) (lf 1220629)) (node (lf 140200686117051) (lf 1144019866924613660) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608357357895706) (lf 126456320278586) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067233) (lf 1130494776941264932) (lf 17249067233) (lf 17249067233))) (node (node (lf 53328528777241) (lf 7114276875) (lf 1044923081460219936) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 125351036878888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 9150539935839179931724) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260715) (lf 1103509464806129726) (lf 3260715) (lf 3260715))) (node (node (lf 7046766631) (lf 94565113888792) (lf 1044949475108126800) (lf 7046766631)) (node (lf 113263389532354) (lf 8265006130714777223212) (lf 113263389532354) (lf 113263389532354)) (node (lf 136355080093924) (lf 136354475212896) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277145) (lf 8781316786604770230280) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 7010510420318724866056) (lf 548899)) (node (lf 837764100167843978) (lf 102260621656088) (lf 8781560015069509140550) (lf 837764100167843978)) (node (lf 121510062301387) (lf 1026915279752085548) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 138001460928574) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 102258473926667) (lf 765688908372852748) (lf 112711552835717)) (node (lf 1564857) (lf 837764092583575580) (lf 1564857) (lf 1564857)) (node (lf 1728707) (lf 1117015860944044084) (lf 1728707) (lf 1728707)) (node (lf 140754200461496) (lf 1103472078591655956) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 48930482233365) (lf 102263910252602) (lf 1044916484390453268) (lf 48930482233365)) (node (lf 1597507) (lf 1035944469373550620) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 12885639232) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 1103489671985922086) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 1144040757645852683) (lf 891813892429758502) (lf 2886000675)) (node (lf 48933703852103) (lf 13690830888) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616135) (lf 139651667968076) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 1103512763877933126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 855758701897170952) (lf 4630618117)) (node (lf 1062952877763674276) (lf 1026930672914726936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 954865381221548084) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 1130496974085505032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044590002182) (lf 136348770959388) (lf 828747003763834900) (lf 81605370723245044590002182)) (node (lf 105016045559979) (lf 116553870114844) (lf 105016045559979) (lf 105016045559979)) (node (lf 1098995421161226388) (lf 8265006138411358617658) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056413) (lf 138001058578458) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 1026926277485690944) (lf 7305676349792728727578) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 1144037459110920220) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 112163608428616) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424537) (lf 1130511270018580522) (lf 3424537) (lf 3424537))) (node (node (lf 55528894308389) (lf 112155286536216) (lf 1044926379995103270) (lf 55528894308389)) (node (lf 99135754527527676485861384) (lf 1117015860944044072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608413863) (lf 14227947604) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 138003608223832) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 3391869) (lf 5903624713299868942348) (lf 319495)) (node (lf 11745452199) (lf 136347495645208) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 1008916274136809524) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 1130525561388253192) (lf 679987) (lf 679987))) (node (node (lf 270353) (lf 139647305891880) (lf 6125057704176870785044) (lf 270353)) (node (lf 35738356244527) (lf 12482723868) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769369) (lf 9371900854828492554298) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1103490771094913056) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 13691347020) (lf 765699903489130528) (lf 2214846491)) (node (lf 117111747322053) (lf 94564040146984) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 125357748158536) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 138003608961118) (lf 3277089) (lf 3277089))) (node (node (lf 56628003282983) (lf 125351036780568) (lf 909834889216999492) (lf 56628003282983)) (node (lf 1044949476249731208) (lf 94565113954348) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731273269289) (lf 136347495776346) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244369) (lf 7010393326728413020168) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 9328558104) (lf 828747003226963980) (lf 1138699)) (node (lf 1369129474180055056) (lf 16643981336) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 123709085573321) (lf 1026937269984591924) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 1130496974353940492) (lf 958517) (lf 958517))) (node (node (lf 46731190509587) (lf 123154631229492) (lf 936849887495585812) (lf 46731190509587)) (node (lf 17114325179) (lf 1026930672914726940) (lf 17114325179) (lf 17114325179)) (node (lf 6510321755) (lf 139650460008506) (lf 6510321755) (lf 6510321755)) (node (lf 17248821441) (lf 138001058660388) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293657) (lf 1138778) (lf 828755800930730020) (lf 53330676293657)) (node (lf 1630279) (lf 102260621656104) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 13690945612) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 1130512371275055172) (lf 3457325) (lf 3457325))) (node (node (lf 57727112224777) (lf 102258474123288) (lf 1071984267011932264) (lf 57727112224777)) (node (lf 112163810721930) (lf 900814489514475564) (lf 112163810721930) (lf 112163810721930)) (node (lf 136355080077512) (lf 15301689444) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440987) (lf 6051252706886319079432) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3277151) (lf 6272631650169745866760) (lf 90117)) (node (lf 58827831894059) (lf 123151745187864) (lf 891817185730150462) (lf 58827831894059)) (node (lf 59928820162635) (lf 8265060173910305767468) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930564976683) (lf 1144040757645885542) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155211) (lf 6039994379) (lf 828750301761896460) (lf 1155211)) (node (lf 1532083) (lf 105557411561500) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 1144030862041055284) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 1130514566540247052) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509573) (lf 1138740) (lf 7453367392674450538516) (lf 46731190509573)) (node (lf 4362592289) (lf 954875276826345500) (lf 4362592289) (lf 4362592289)) (node (lf 6510321741) (lf 9150485886046581620800) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 1130514568150859812) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 1026943869671735392) (lf 1044936279626416164) (lf 87046201075363972919787536)) (node (lf 12027736546106338197510) (lf 12482723880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474425509) (lf 9150593979034708475980) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326257) (lf 1130525565414785092) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3309929) (lf 8781397851398063046664) (lf 1335435)) (node (lf 24741897609229) (lf 1144016568389681176) (lf 1044946171204403274) (lf 24741897609229)) (node (lf 130305886871693) (lf 1008900881645305900) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 1130480481410842632) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 116553869918215) (lf 909828289194442764) (lf 918828891447050372)) (node (lf 104465954128038) (lf 94564040146972) (lf 104465954128038) (lf 104465954128038)) (node (lf 51133264076821) (lf 15435874356) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007723) (lf 1103489670777962516) (lf 1007723) (lf 1007723))) (node (node (lf 1261056276323049480) (lf 102261695397899) (lf 7010483408616565243930) (lf 1261056276323049480)) (node (lf 13356277955) (lf 123151745499164) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 123158187999296) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211535) (lf 1130514568285077542) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 16643981319) (lf 1044936279760633894) (lf 12013838499)) (node (lf 57729259986953) (lf 1117009263874179112) (lf 57729259986953) (lf 57729259986953)) (node (lf 65428391780391) (lf 1144030862041104468) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 1103509465611436106) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7674737322161552801800) (lf 10000343173)) (node (lf 1433647) (lf 13690830872) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1116994970222805044) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 1103489669972656136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695883) (lf 102263909990440) (lf 6051252713483388846100) (lf 1695883)) (node (lf 102816351084699) (lf 7113965596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 109963645616186) (lf 1728711) (lf 1728711)) (node (lf 2105533) (lf 1130517866014703642) (lf 2105533) (lf 2105533))) (node (node (lf 18143888236565) (lf 918844284475113544) (lf 1044936278955327514) (lf 18143888236565)) (node (lf 46734412128261) (lf 15435874332) (lf 46734412128261) (lf 46734412128261)) (node (lf 12986944727638820388896) (lf 116561655005256) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244315) (lf 134701583630378) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414894044026257412) (lf 126450682527768) (lf 1071957877793341482) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 15435874344) (lf 114912455614601) (lf 114912455614601)) (node (lf 1071984270166999238) (lf 1026943867054456922) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260743) (lf 1130531064717836382) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 7010429357724455305228) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 15033171992) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 1144024264971190324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 666609718516678668) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 1035922481624170540) (lf 8560027921910960783380) (lf 14026940557)) (node (lf 69823216705583) (lf 105559156588572) (lf 69823216705583) (lf 69823216705583)) (node (lf 52233044189211) (lf 12482986042) (lf 52233044189211) (lf 52233044189211)) (node (lf 140203773386943) (lf 1130517866417356832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858207) (lf 14227767307) (lf 7674701306558673305632) (lf 6375858207)) (node (lf 125907571875973) (lf 11543085096) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 136352864600136) (lf 15369789635) (lf 15369789635)) (node (lf 3227943) (lf 1130511271360757822) (lf 3227943) (lf 3227943))) (node (node (lf 15503515811) (lf 864785690750451736) (lf 108863999901766) (lf 15503515811)) (node (lf 58829979623499) (lf 7379535393577343860780) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282128667113555558440) (lf 125359358771296) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 6124985639985762959368) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3440993) (lf 7305649318299359805448) (lf 155655)) (node (lf 90068884532267570048622602) (lf 426008) (lf 1044939574134636606) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 954857685043019820) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 17046683754) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 1138712) (lf 7674584201973245181964) (lf 1155085)) (node (lf 1387172460461703204) (lf 123151745089564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322158224) (lf 7114276916) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164312) (lf 1130525561656688652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83418980840614172431630340) (lf 864793387331960839) (lf 891794095985967124) (lf 83418980840614172431630340)) (node (lf 141300197744801) (lf 112157300195356) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241755165) (lf 9150503900445091135552) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 1130525563267301412) (lf 3178761) (lf 3178761))) (node (node (lf 15033958561) (lf 1035953267949748324) (lf 1044925280483475492) (lf 15033958561)) (node (lf 15503777987) (lf 105559156588584) (lf 15503777987) (lf 15503777987)) (node (lf 130307497435301) (lf 9371972922318135263308) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 1130514570432561222) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3441003) (lf 882806691161735176) (lf 1089541)) (node (lf 59926403915789) (lf 105560230330392) (lf 1044957166320730200) (lf 59926403915789)) (node (lf 130305886822541) (lf 9371972904725949218860) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 6040027147) (lf 855760900920426508) (lf 253963)) (node (lf 34638576115739) (lf 94565113888796) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974708232082422267924) (lf 16643981364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056379) (lf 1103509461987557396) (lf 2056379) (lf 2056379))) (node (node (lf 50029859676187) (lf 12483387450) (lf 738675007189975066) (lf 50029859676187)) (node (lf 13624729795) (lf 136347495645212) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382577569822) (lf 126456722931776) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326223) (lf 137999850078246) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 17046790270) (lf 7674728331454972461094) (lf 15235080355)) (node (lf 57730333745221) (lf 126450683035688) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 9150593983432754987092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 134704133767248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 936823495189987336) (lf 11074117765)) (node (lf 909359) (lf 1035944469373550616) (lf 909359) (lf 909359)) (node (lf 7449731143) (lf 105559156588596) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1103492968507588616) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 125353654517800) (lf 7010483405318030360596) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 864793387331960860) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769429) (lf 112162668904506) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 1130531060154433562) (lf 1941725) (lf 1941725))) (node (node (lf 18143888187405) (lf 954875280517398604) (lf 909811793030365210) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 16643981340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 1144024264971337800) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391773) (lf 1130531061228175402) (lf 3391773) (lf 3391773))) (node (node (lf 125355869642914) (lf 139646432673816) (lf 882809992917844030) (lf 125355869642914)) (node (lf 128106595131529) (lf 16643981352) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071983720075411622) (lf 1117015860944044122) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162443) (lf 5460866824533992112136) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 7674512144379207122956) (lf 79791760605869320014209030)) (node (lf 4362461225) (lf 15301640216) (lf 4362461225) (lf 4362461225)) (node (lf 53331750395977) (lf 1026932871938015284) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1130488178260787212) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 102263909990452) (lf 8560036929110215540756) (lf 1812111379)) (node (lf 11732696719070832476190) (lf 105560230330396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 50033349713947) (lf 9150593969139103825978) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099197104318) (lf 1103509462792863776) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 35736342749209) (lf 123154631229530) (lf 8781532972581023940640) (lf 35736342749209)) (node (lf 125908377182341) (lf 112155286732840) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 8412670172889455689804) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162411) (lf 1130517868430622782) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 94564040146968) (lf 111063023157322) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 102266124582956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 9371981940512506298464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 7305577260705321746440) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 8781388844198808289288) (lf 548875)) (node (lf 6862972516324592599178) (lf 900822184887795736) (lf 936856480538820676) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 9150539918246993887276) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176132714901618730) (lf 137998105485324) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 81000834017446539126980612) (lf 3489890315) (lf 7305658327697637818380) (lf 81000834017446539126980612)) (node (lf 12416606375) (lf 136347495235612) (lf 12416606375) (lf 12416606375)) (node (lf 5704933395) (lf 1026943867054456884) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 1130488178797658132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14228299908) (lf 918836587893719098) (lf 8560199058696801173524) (lf 14228299908)) (node (lf 1153027620231151776) (lf 116554273030172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123160135106764) (lf 9150539929242110165056) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293449) (lf 134702523793446) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 15435874315) (lf 8781415882289246978086) (lf 2617548835)) (node (lf 48933166964805) (lf 13422362664) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074083391570215076) (lf 1117004865827848268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 1103503967784779846) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 101164197281800) (lf 4630585349)) (node (lf 103915460059277) (lf 954873077803057176) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 136350985551916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538449985582) (lf 1130493675550572552) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385055) (lf 126453166161948) (lf 1071933684510818316) (lf 385055)) (node (lf 11585104751532957909018) (lf 102258474123292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510330671253) (lf 7527136375461634375738) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711434936395595868) (lf 1130493676758532122) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738740763) (lf 954868679756480523) (lf 7453232287984164061210) (lf 50031738740763)) (node (lf 15235375299) (lf 123152416636956) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 139650862661696) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 138001058709546) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 102258473926680) (lf 8781541983078813581350) (lf 1351717)) (node (lf 48933703852041) (lf 139646433181736) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643239) (lf 9150611997831264501844) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 1103509466014089296) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 1071931485487562760) (lf 13221798021)) (node (lf 4228243495) (lf 1144030862041055256) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 12885426228) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 134699301928968) (lf 1007667) (lf 1007667))) (node (node (lf 2214731785) (lf 327691) (lf 8191075026037589147668) (lf 2214731785)) (node (lf 12953559213) (lf 102260621656092) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865689) (lf 954865382698156090) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 1130496975696117792) (lf 2089087) (lf 2089087))) (node (node (lf 10478164982626875817996) (lf 1035940073810214988) (lf 828753601639006240) (lf 10478164982626875817996)) (node (lf 117111747289283) (lf 837764092583575592) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005126304) (lf 9150593976835685220424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178785) (lf 138001998348358) (lf 3178785) (lf 3178785))) (node (node (lf 125355869642884) (lf 105557411561496) (lf 104465953390654) (lf 125355869642884)) (node (lf 8560226109437932765320) (lf 954857684640104492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731273498665) (lf 15435874394) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342667) (lf 6124949611188743929864) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109960827576452) (lf 94567328481304) (lf 8781316788803793485836) (lf 109960827576452)) (node (lf 11215908652483279650832) (lf 1144040757645852696) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12396644407632502259728) (lf 1144026463994478644) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1103473177566429196) (lf 991349) (lf 991349))) (node (node (lf 15944596496403) (lf 116557561364532) (lf 855785094202769428) (lf 15944596496403)) (node (lf 17114341567) (lf 918844280247222300) (lf 17114341567) (lf 17114341567)) (node (lf 104576584816600607743361050) (lf 12483117114) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067201) (lf 1103475378200330276) (lf 17249067201) (lf 17249067201))) (node (node (lf 35736342732817) (lf 9329000538) (lf 828753601907441700) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 426024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 9371900864724097204300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309867) (lf 1130531062570352702) (lf 3309867) (lf 3309867))) (node (node (lf 57727112241161) (lf 11543085080) (lf 127555697705048) (lf 57727112241161)) (node (lf 927853687049044106) (lf 105564659515436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 139653010145376) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342681) (lf 5903651732698609958920) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 1026922976333217816) (lf 936857580050448454) (lf 837765199679471754)) (node (lf 130306155323595) (lf 94565114265644) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 138001997799494) (lf 7315742765) (lf 7315742765))) (node (node (lf 774698310208405636) (lf 102263909990428) (lf 8560054939110678544396) (lf 774698310208405636)) (node (lf 1515687) (lf 864785690750451740) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 1144037459110920244) (lf 1744981) (lf 1744981)) (node (lf 136905574121656) (lf 1103473178103300116) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 48929945329673) (lf 1008908577555300359) (lf 1071938082557329428) (lf 48929945329673)) (node (lf 4765294659) (lf 116555346771996) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 1144019866924826688) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 1130511269750145062) (lf 3244301) (lf 3244301))) (node (node (lf 3422904355) (lf 1144040758518464614) (lf 909828290939273254) (lf 3422904355)) (node (lf 57729796874311) (lf 1117004865827602472) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 1008922871206723668) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162431) (lf 1130534361642156102) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 7305793433487435923464) (lf 2483200005)) (node (lf 1062944631225090188) (lf 109958276907032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 102260621656116) (lf 5436465227) (lf 5436465227)) (node (lf 139654017630414) (lf 134702523547656) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1187979) (lf 139646432673803) (lf 7010456383720266088468) (lf 1187979)) (node (lf 103916399583387) (lf 6040223772) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002017000365523092) (lf 864793390150582330) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 1130507970409906202) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897477251082) (lf 1035933476740448320) (lf 7453250302382673575962) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 125351439925276) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 9150503904843137646664) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490073) (lf 1103490771766001706) (lf 3490073) (lf 3490073))) (node (node (lf 55528894341157) (lf 116553869918232) (lf 1071947978161979430) (lf 55528894341157)) (node (lf 114912455614661) (lf 1144037459110920232) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 1117009263874359380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 134705744511064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3416479) (lf 6051198665889813790732) (lf 581639)) (node (lf 12819226795) (lf 139646433181720) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1026930672914726964) (lf 16040714443) (lf 16040714443)) (node (lf 111830139851395718072385586) (lf 1103509461182251016) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 837764092583575559) (lf 6272631656766815633428) (lf 5436088337)) (node (lf 35738356244511) (lf 1116994970222805020) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526426767385) (lf 1008908577555562554) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902529118) (lf 1130512368859136032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128799) (lf 1117004867103031372) (lf 882806692772347936) (lf 4228128799)) (node (lf 125907840344261) (lf 1008900880973791272) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 9150611991234194735176) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 134705745166440) (lf 3195173) (lf 3195173))) (node (node (lf 10846892702916925472774) (lf 327704) (lf 936856486981271620) (lf 10846892702916925472774)) (node (lf 1663051) (lf 11543150636) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 139646433312858) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260753) (lf 7305541231908302716936) (lf 3260753) (lf 3260753)))) (node (node (node (lf 106507) (lf 102263909990424) (lf 7010456379322219577356) (lf 106507)) (node (lf 1466419) (lf 17046683672) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1035944469373550644) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 1130507969470382092) (lf 2040053) (lf 2040053))) (node (node (lf 15944596496389) (lf 125353654517812) (lf 101165002588180) (lf 15944596496389)) (node (lf 140200551866543) (lf 1035937872303685660) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241869909) (lf 9372062984415078187066) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 1130507971080994852) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 136348770959450) (lf 7674611236765148987428) (lf 53330676293649)) (node (lf 12027628456416746422278) (lf 1008908577555300392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678058756990325784612) (lf 1144026463994593356) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178801) (lf 1130514570298343492) (lf 3178801) (lf 3178801))) (node (node (lf 7046766601) (lf 105557411659800) (lf 7305793463174249873470) (lf 7046766601)) (node (lf 113263322349706) (lf 109962706092076) (lf 113263322349706) (lf 113263322349706)) (node (lf 61030211084387) (lf 1144039658134257764) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490139) (lf 6125039683181291503624) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 828752500516749320) (lf 155653)) (node (lf 58827831861283) (lf 125351036878872) (lf 936853182003937342) (lf 58827831861283)) (node (lf 44535388921869) (lf 112161729380396) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076801099) (lf 136354877866086) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1269899) (lf 123154631229464) (lf 7010483400919983849484) (lf 1269899)) (node (lf 1466531) (lf 109955994943516) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 123151745499188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 936825696159399948) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 136348770959412) (lf 7674728321559367811092) (lf 46732801187861)) (node (lf 175926223028256) (lf 112156226453532) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 1103496268921569316) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454609) (lf 1035951068926492768) (lf 855774095059959844) (lf 123708011454609)) (node (lf 13490512067) (lf 1116994970222805032) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 9371954907919625748556) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 1103509465208782916) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3342697) (lf 828755799051681800) (lf 1597579)) (node (lf 3020201997) (lf 954868679756480536) (lf 8781650089261079969866) (lf 3020201997)) (node (lf 114912724033677) (lf 123156845821996) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1103463281693196296) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 116553869918219) (lf 936849886958714892) (lf 139275)) (node (lf 16711688377) (lf 1008900880973791260) (lf 16711688377) (lf 16711688377)) (node (lf 48933972254741) (lf 1144040757645852724) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 1130517865612050452) (lf 1007707) (lf 1007707))) (node (node (lf 10330573015638421438472) (lf 102263910383674) (lf 7674566195271317061658) (lf 10330573015638421438472)) (node (lf 13624713411) (lf 125351037190172) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 9150593972437638709312) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244303) (lf 1103496269055787046) (lf 3244303) (lf 3244303))) (node (node (lf 15235063971) (lf 16643981323) (lf 1071957877524906022) (lf 15235063971)) (node (lf 48933703852101) (lf 1144030862041055272) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 8412724220483030745172) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 1130531063375659082) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 891787498916200456) (lf 11074084997)) (node (lf 385067) (lf 116554273030168) (lf 385067) (lf 385067)) (node (lf 6375989323) (lf 1144016568389681204) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 1130511267736879112) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695919) (lf 105562444922920) (lf 6125039689778361270292) (lf 1695919)) (node (lf 9224227824150620029098) (lf 426012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827015) (lf 918836584605384762) (lf 1827015) (lf 1827015)) (node (lf 2007277) (lf 137999044771866) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236557) (lf 1008916274136809479) (lf 855768597501820954) (lf 18143888236557)) (node (lf 55531042021381) (lf 1144040757645852700) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212065) (lf 9150539933640156676168) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 138000118513706) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 7113768984) (lf 8781541985277836836906) (lf 125905692565667)) (node (lf 128106595147913) (lf 868392) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166999206) (lf 1035951066443415642) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293511) (lf 1130534363252768862) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 7231790286609372577804) (lf 79791760533807327459983364)) (node (lf 1071961176664260774) (lf 1117015860944044056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 954875276826345524) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 1103463281961631756) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 11543085067) (lf 828753600833699860) (lf 10805715081)) (node (lf 69823216705567) (lf 1008911876090232860) (lf 69823216705567) (lf 69823216705567)) (node (lf 51133398212635) (lf 1116994970223067194) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061709118554334) (lf 134700912541728) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1318945) (lf 14228217940) (lf 855771896036704288) (lf 1318945)) (node (lf 125908377247941) (lf 1116987273641295912) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 139651399532616) (lf 15369789603) (lf 15369789603)) (node (lf 3260711) (lf 1103490773108179006) (lf 3260711) (lf 3260711))) (node (node (lf 15503581351) (lf 900814488306286616) (lf 1044943977549987910) (lf 15503581351)) (node (lf 58829979639883) (lf 7527109346167288709164) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757367775272) (lf 9371972933313251541088) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424597) (lf 828743704423596040) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3490145) (lf 7453223270889304653832) (lf 286727)) (node (lf 90068884532267569981440010) (lf 136347495333912) (lf 7674737355146901635140) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 8265096202707324796972) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609034) (lf 1144050653250650218) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 42334217805837) (lf 139646432641035) (lf 738667310608580620) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 125351036780572) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229187940496) (lf 737332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 1103509461450686476) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220740) (lf 864793387331960843) (lf 8560181044298291658772) (lf 1220740)) (node (lf 106115557171361) (lf 13690830876) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101305045) (lf 954868680159297600) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 1103509463061299236) (lf 3211529) (lf 3211529))) (node (node (lf 123158188531856) (lf 15301640203) (lf 8781695104366632828964) (lf 123158188531856)) (node (lf 1035941177416278210) (lf 1008911876090232872) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9003074085041039229124) (lf 126457528238156) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 1130517868967493702) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3457387) (lf 891813890416492552) (lf 872488965)) (node (lf 11068532857727317475340) (lf 12885426200) (lf 1071984262045827160) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 126455380754476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1103469878763061256) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 9328869404) (lf 8560145011103226118156) (lf 385035)) (node (lf 34638576050203) (lf 11543085084) (lf 34638576050203) (lf 34638576050203)) (node (lf 102762974726246480931749908) (lf 17046683700) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007725) (lf 1130531059751780372) (lf 1007725) (lf 1007725))) (node (node (lf 32437539397651) (lf 1116994971498381370) (lf 6272640667264605274138) (lf 32437539397651)) (node (lf 14161600707) (lf 139646433181724) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 9371981922920320254016) (lf 15101321423) (lf 15101321423)) (node (lf 3178773) (lf 1130525563401519142) (lf 3178773) (lf 3178773))) (node (node (lf 12013887651) (lf 2684583960) (lf 882796792335859750) (lf 12013887651)) (node (lf 48933166948361) (lf 7114276904) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 9371954912317672259668) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506497) (lf 138002668650576) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 8560226073697495678984) (lf 13221601413)) (node (lf 3154468903) (lf 116555346771992) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1008911876090232884) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1130514566271811592) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 126450682626059) (lf 7305631310497920057364) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 900822184887795740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332377) (lf 9150503897146556252218) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941693) (lf 1130534358689366042) (lf 1941693) (lf 1941693))) (node (node (lf 51129505521685) (lf 112156226453515) (lf 1044919782925336602) (lf 51129505521685)) (node (lf 97926681115943860034904068) (lf 17046683676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564942032) (lf 8412724213885960978504) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440925) (lf 1130534359763107882) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284114751620) (lf 94560953106456) (lf 891817192172601406) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 17046683688) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1144037459110920282) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 5682227753418909384712) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110510650499205) (lf 3539327) (lf 666609716570521612) (lf 110510650499205)) (node (lf 4362444841) (lf 1144039658134208536) (lf 4362444841) (lf 4362444841)) (node (lf 101553310987325458780586000) (lf 112157300195380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 1130491476795719692) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 105557411659787) (lf 828755799856988180) (lf 3422773267)) (node (lf 12953575611) (lf 12885426204) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608357357961290) (lf 125356808634426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555359906676926) (lf 1130534359092019232) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 53330676293663) (lf 125351037190155) (lf 7674755349754201849888) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 116553870114856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 954875278302806092) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 138001460691006) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241189) (lf 1008900880973791256) (lf 1044946176573243466) (lf 57727112241189)) (node (lf 99740291233317385855918090) (lf 9150422824656682041388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835899593) (lf 15033253984) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211609) (lf 666607517547266056) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 6272640657369000624136) (lf 286739)) (node (lf 783720904639398026) (lf 918836583665713176) (lf 8560226106682844512324) (lf 783720904639398026)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 137999716098084) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 9328558108) (lf 828755799320117260) (lf 81000834017453136398098442)) (node (lf 1515699) (lf 139646432772124) (lf 1515699) (lf 1515699)) (node (lf 1745107) (lf 1035951066443415604) (lf 1745107) (lf 1745107)) (node (lf 140754200461544) (lf 720657312494387220) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 14228299908) (lf 954865381221548043) (lf 936830092259754004) (lf 14228299908)) (node (lf 1153027620231119008) (lf 1008922871206674460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826911) (lf 9371900858127027437632) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 138001058676774) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 15436177510) (lf 855785095410728998) (lf 2885984291)) (node (lf 57729259987013) (lf 954875276826345512) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 1144026463994724428) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 1130525565549002822) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1044936277747367944) (lf 1409392645)) (node (lf 103915460010125) (lf 109957203165208) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 139649520484396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538181550126) (lf 1103473177297993736) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 229387) (lf 5903651739295679725588) (lf 647199)) (node (lf 11585104751532957843482) (lf 105557411659804) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1098999269653364932) (lf 7822284280641524072506) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105595) (lf 1130494776270176282) (lf 2105595) (lf 2105595))) (node (node (lf 50031738707987) (lf 105559156588555) (lf 828755800259641370) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 15033171996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 7822338331533634011208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 1130507971483648042) (lf 3326229) (lf 3326229))) (node (node (lf 29140078370853) (lf 105557411463192) (lf 8781559997477323096102) (lf 29140078370853)) (node (lf 57729796874249) (lf 1026943867054456872) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777095) (lf 126458065109076) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 1130534362313244752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 8781695088973470040072) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 125351037190168) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 1144019866924613684) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 137997836812296) (lf 811091) (lf 811091))) (node (node (lf 139273) (lf 1138728) (lf 8560009907512451268628) (lf 139273)) (node (lf 105565801365676) (lf 1008908577555300380) (lf 105565801365676) (lf 105565801365676)) (node (lf 66526963769417) (lf 116560715481146) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826975227967) (lf 134702523744288) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478164980977407000588) (lf 112159515033676) (lf 7010510433512864399392) (lf 10478164980977407000588)) (node (lf 125907840311491) (lf 864785690750451752) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564843680) (lf 9371954905720602493000) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211553) (lf 138002266783818) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 109955994943512) (lf 1044939579503476798) (lf 1368103)) (node (lf 1044945627757707400) (lf 94564040212524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500755017) (lf 1144040757645852762) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178833) (lf 6272523563778688778248) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13422895236) (lf 3489857543) (lf 6051225687487578062860) (lf 13422895236)) (node (lf 1369119578441187344) (lf 868376) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 12396644407632368042000) (lf 116554273030196) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958565) (lf 1130494775330652172) (lf 958565) (lf 958565))) (node (node (lf 46730922074131) (lf 6040223755) (lf 882806691967041556) (lf 46730922074131)) (node (lf 140200686117039) (lf 109957203165212) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584825607806998102042) (lf 1144016568390074426) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018081) (lf 1130496975964553252) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293661) (lf 737287) (lf 747687704002871332) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 136347495333928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162274341) (lf 1026932871938129996) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326251) (lf 1130534361105285182) (lf 3326251) (lf 3326251))) (node (node (lf 2751766537) (lf 1116987273641295896) (lf 130854232637528) (lf 2751766537)) (node (lf 927853687049044106) (lf 7527172396562072010796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 9372063005305799114848) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359067) (lf 6051225685288554807304) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 747672310840082440) (lf 1138821)) (node (lf 1417261) (lf 102261695397912) (lf 8560226107782356140102) (lf 1417261)) (node (lf 114912724082829) (lf 11543461932) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 138002266234954) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 105557411463175) (lf 855785093665898508) (lf 918813498284261508)) (node (lf 1564851) (lf 900814488306286620) (lf 1564851) (lf 1564851)) (node (lf 48933972369477) (lf 15301640244) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180968632) (lf 1130494775867523092) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48930482233353) (lf 1008908580441292858) (lf 8781695095570539806740) (lf 48930482233353)) (node (lf 5033730115) (lf 14227767324) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 8412724209487914467392) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293453) (lf 1103490771497566246) (lf 3293453) (lf 3293453))) (node (node (lf 6644129827) (lf 868363) (lf 936849888703545382) (lf 6644129827)) (node (lf 44535120453641) (lf 116554273030184) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 1026937269984641108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211583) (lf 1130517869235929162) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 7674728314962298044424) (lf 4630683653)) (node (lf 1062952877763674252) (lf 13422362648) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465223) (lf 1035930175722176564) (lf 5436465223) (lf 5436465223)) (node (lf 139654017630382) (lf 138001058430984) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1433745) (lf 94560953106439) (lf 693635712381304852) (lf 1433745)) (node (lf 105015911276715) (lf 123151745187868) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098999269653250196) (lf 105565599039546) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105589) (lf 1130511268944838682) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897410068490) (lf 12885426187) (lf 7674611231267590848538) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 15301640220) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 9371864833728054919240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 1130512369530224682) (lf 3522841) (lf 3522841))) (node (node (lf 55528894275589) (lf 6040027160) (lf 891813892698193962) (lf 55528894275589)) (node (lf 128106595147973) (lf 1035953265466703912) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526567) (lf 1144030862041235540) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 134706147213400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3441021) (lf 6124985642184786214924) (lf 1122313)) (node (lf 16040452267) (lf 1026943867054456856) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1035937872303685684) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 1130531058946473992) (lf 2056437) (lf 2056437))) (node (node (lf 663569) (lf 900814492802809900) (lf 828752501322055700) (lf 663569)) (node (lf 69823350956091) (lf 1144016568389681180) (lf 69823350956091) (lf 69823350956091)) (node (lf 12691792317210304249880) (lf 1026922976333479994) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 1130514567882424352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612447) (lf 116554273030155) (lf 909828290536620064) (lf 6375612447)) (node (lf 112713432342661) (lf 1026915279751708712) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181475939) (lf 126457259802696) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 138004280049768) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 136347495235608) (lf 107764488273988) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 1116987273641361452) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738601) (lf 16643981402) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293521) (lf 5682263782215928414216) (lf 3293521) (lf 3293521)))) (node (node (node (lf 221195) (lf 109960491499544) (lf 7453178237092054122508) (lf 221195)) (node (lf 3959857203) (lf 1144050653250650136) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 116555346772020) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 1103490769752735756) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 126453166161972) (lf 1044936278552674324) (lf 29139004497941)) (node (lf 17114325167) (lf 13422362652) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 7822320312737077985344) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1103489671851704356) (lf 3195139) (lf 3195139))) (node (node (lf 87045020344130017658339344) (lf 139646433181703) (lf 765702102512386084) (lf 87045020344130017658339344)) (node (lf 98531217785703672605851654) (lf 1026922976333217832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 8412724216084984234060) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211569) (lf 1130517868833275972) (lf 3211569) (lf 3211569))) (node (node (lf 1400875) (lf 112155286732824) (lf 7674728344649111994430) (lf 1400875)) (node (lf 1679437) (lf 9371846803936382615596) (lf 1679437) (lf 1679437)) (node (lf 61030211084363) (lf 136354743648356) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 828750301493461000) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 7010501413119470108680) (lf 286725)) (node (lf 90067113590792198824411146) (lf 126450682724376) (lf 8191291221909447508030) (lf 90067113590792198824411146)) (node (lf 51132458688581) (lf 9150503889449974857772) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076801067) (lf 139653412798566) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1400971) (lf 125351036649483) (lf 720652912099065868) (lf 1400971)) (node (lf 12550824099) (lf 112155286634524) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 125351037190196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 1130517865075179532) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 139646432870411) (lf 882786896731209748) (lf 46732801122309)) (node (lf 106115691421857) (lf 1008918473160097820) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241820749) (lf 8265060184905422045248) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1130517866685792292) (lf 3514795) (lf 3514795))) (node (node (lf 12886220944) (lf 15033171979) (lf 8560145024297365651492) (lf 12886220944)) (node (lf 13893181639) (lf 1144016568389681192) (lf 13893181639) (lf 13893181639)) (node (lf 130307766132933) (lf 125358016593996) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391797) (lf 1103512763743715396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7010528434717234380808) (lf 1597603)) (node (lf 7315234853) (lf 1008911876090232856) (lf 1044949469739286608) (lf 7315234853)) (node (lf 121510062301325) (lf 125355869110316) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 1130484879457419272) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 116557561364508) (lf 101164465717260) (lf 253969)) (node (lf 16644571321) (lf 1026915279751708700) (lf 16644571321) (lf 16644571321)) (node (lf 102762974726248130400632900) (lf 868404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007675) (lf 134700107235348) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 12482723847) (lf 720660608680460314) (lf 1269787)) (node (lf 14161584323) (lf 7114276892) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 9371954901322555981888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 1130517866820010022) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 16644137080) (lf 855775194571587622) (lf 11476983971)) (node (lf 57729796874309) (lf 123151745499176) (lf 57729796874309) (lf 57729796874309)) (node (lf 65427854647335) (lf 8486511196778003169364) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 1071967769841221706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 8560181037701221892104) (lf 13221568645)) (node (lf 385063) (lf 1008922871206674456) (lf 385063) (lf 385063)) (node (lf 7449731147) (lf 918839882200645684) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 1103490769484300296) (lf 1007735) (lf 1007735))) (node (node (lf 113261375783050) (lf 109960491499560) (lf 6272613642368306118676) (lf 113261375783050)) (node (lf 9224227824150620029082) (lf 136347495333916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14899888326) (lf 8265060181606887161914) (lf 14899888326) (lf 14899888326)) (node (lf 2007261) (lf 1130525562596212762) (lf 2007261) (lf 2007261))) (node (node (lf 15944730714125) (lf 1008916277022687304) (lf 7453376403172240179226) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 868380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025113761) (lf 1008916274136957000) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 1130525563669954602) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565637) (lf 229400) (lf 8560226092389193351210) (lf 125905692565637)) (node (lf 128107132035269) (lf 136347495776296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1044962122311188646) (lf 123152416637018) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342663) (lf 1103512766159634536) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 7305577262904345001996) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 1144037459110920216) (lf 3154485289) (lf 3154485289)) (node (lf 44535523156041) (lf 112156226453556) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 666609718919331852) (lf 2056403) (lf 2056403))) (node (node (lf 14026940553) (lf 11543863340) (lf 7010510426915794632724) (lf 14026940553)) (node (lf 11732417495893935505438) (lf 1026926274868150300) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909905947) (lf 1144016568389943354) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153061709118554302) (lf 1103503965234642976) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 18144022470681) (lf 1144030862041055243) (lf 8191210140623480274976) (lf 18144022470681)) (node (lf 117111747289221) (lf 1144008871808172072) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 954875277229064268) (lf 15504007363) (lf 15504007363)) (node (lf 3309863) (lf 1130512370872401982) (lf 3309863) (lf 3309863))) (node (node (lf 126455515504802) (lf 918828887084204056) (lf 1071965575314260038) (lf 126455515504802)) (node (lf 58829979607107) (lf 837764094731173932) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835916005) (lf 1035951066711900256) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 7010429355525432049672) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 738665111585325064) (lf 548871)) (node (lf 102816082665643) (lf 139646432870424) (lf 891820484265033796) (lf 102816082665643)) (node (lf 59928820162629) (lf 954857686116761644) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261609002) (lf 139654620758136) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 80999653353768227677749252) (lf 9328459804) (lf 8560027917512914272268) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 7113867292) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 136347495645236) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1103512759985618956) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14228299908) (lf 864793392365174842) (lf 7674755343157132083220) (lf 14228299908)) (node (lf 869299194305118368) (lf 1117004865827602460) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101305037) (lf 8412670166292385923136) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 1130534359360454692) (lf 3227913) (lf 3227913))) (node (node (lf 123158188531856) (lf 1117018061242564708) (lf 828755801064947750) (lf 123158188531856)) (node (lf 1646665) (lf 12885426216) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 9371981929517390020684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 134703462678598) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 909828288926007304) (lf 1409359877)) (node (lf 103915460059301) (lf 1116998268757737496) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 11543593004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 1130491476527284232) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 647179) (lf 123151744991239) (lf 8560226075896518934540) (lf 647179)) (node (lf 32439015923739) (lf 1116987273641295900) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974726248130400518164) (lf 1144050653250650164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007709) (lf 1130534358286712852) (lf 1007709) (lf 1007709))) (node (node (lf 50029725442067) (lf 1144016568389681159) (lf 828753601236353050) (lf 50029725442067)) (node (lf 15235342531) (lf 1026943867054456860) (lf 15235342531) (lf 15235342531)) (node (lf 17114603743) (lf 12885770304) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 1103509463195516966) (lf 3195157) (lf 3195157))) (node (node (lf 15235113123) (lf 94560953008152) (lf 7453376409769309945894) (lf 15235113123)) (node (lf 57729259970569) (lf 737320) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777123) (lf 1026937270387376212) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 1103503968455868496) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 999873890375893000) (lf 11074183301)) (node (lf 4228243499) (lf 14227767320) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 1035933474257109044) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 1103496267042521096) (lf 1007715) (lf 1007715))) (node (node (lf 139277) (lf 126453166161960) (lf 7453205263087864905748) (lf 139277)) (node (lf 12953559227) (lf 918836583665713180) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865737) (lf 9371864826031473524794) (lf 66526426865737) (lf 66526426865737)) (node (lf 1810621) (lf 1103472079396962336) (lf 1810621) (lf 1810621))) (node (node (lf 10477894764999764770828) (lf 112159514902604) (lf 6125057710773940551712) (lf 10477894764999764770828)) (node (lf 117111478853827) (lf 1144050653250650140) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976714698912) (lf 1008916274808094792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 134703329247300) (lf 3490077) (lf 3490077))) (node (node (lf 125355399856260) (lf 3489988632) (lf 909831590682116158) (lf 125355399856260)) (node (lf 1044949476249747652) (lf 900814488306352172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755045) (lf 125351439925338) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244363) (lf 5903588682303826657288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9664798852) (lf 9328361496) (lf 8191020978444014092300) (lf 9664798852)) (node (lf 3020234769) (lf 126450951569432) (lf 3020234769) (lf 3020234769)) (node (lf 12396576851988690042896) (lf 13690830900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1103472078054785036) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 105562444922932) (lf 765693306419363860) (lf 5570256915)) (node (lf 106115691405487) (lf 1116998268757737500) (lf 106115691405487) (lf 106115691405487)) (node (lf 104576584825608357357961242) (lf 1035930175990972474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067257) (lf 1103473179177041956) (lf 17249067257) (lf 17249067257))) (node (node (lf 35736342732825) (lf 126453166162010) (lf 8191291205416773091360) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 123151745187880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930430971973) (lf 116561923440716) (lf 59930430971973) (lf 59930430971973)) (node (lf 3244331) (lf 1130525565012131902) (lf 3244331) (lf 3244331))) (node (node (lf 2751782921) (lf 1026915279751708696) (lf 114361558040656) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 9371783753541599313964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 1144037459111002208) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227993) (lf 8559955857719852957704) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 828753600028393480) (lf 548883)) (node (lf 837765199746654346) (lf 954865381221548056) (lf 1044942872669519940) (lf 837765199746654346)) (node (lf 114912724082885) (lf 1008900880974168108) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 138000118751274) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552868493) (lf 102258473926663) (lf 7453250294686092181516) (lf 112711552868493)) (node (lf 12819308711) (lf 94561490010140) (lf 12819308711) (lf 12819308711)) (node (lf 14295916739) (lf 15033172020) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410180968632) (lf 1130491477332590612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 18143619751945) (lf 102260621656075) (lf 8560226080294565445652) (lf 18143619751945)) (node (lf 1153027620096901280) (lf 1026937269984591900) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 53332690034767) (lf 1008911876090445888) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 1130507971215212582) (lf 3178765) (lf 3178765))) (node (node (lf 6644080675) (lf 1117019160754192486) (lf 882806693175001126) (lf 6644080675)) (node (lf 40136939708425) (lf 1008918473160097832) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 136353133035596) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1103509465343000646) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 1071957875511640072) (lf 2483134469)) (node (lf 846771849111306380) (lf 1008916274136809496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898083468) (lf 864793387331960884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452495) (lf 1130494775062216712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647215) (lf 1138716) (lf 6272586620770541846548) (lf 647215)) (node (lf 11585104749883086422042) (lf 112155286732828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1098999269653364884) (lf 864793389076840506) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056429) (lf 1130496975293464602) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 1008911878976176192) (lf 7231889373497756303386) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1117015860944044060) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 8265060189303468556360) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408153) (lf 1103489672254357546) (lf 3408153) (lf 3408153))) (node (node (lf 55528357437477) (lf 109955994845208) (lf 8560226090190170095654) (lf 55528357437477)) (node (lf 57730333745161) (lf 15033172008) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407277777063) (lf 9371981933915436531796) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 134705073340504) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3375485) (lf 5682263784414951669772) (lf 73735)) (node (lf 7449600047) (lf 737304) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 954873077803057204) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 1103503963624030216) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 136348770959400) (lf 8781370836397368541204) (lf 5435957257)) (node (lf 1564735) (lf 102261695397916) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 9150539925943575281722) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975096895) (lf 1130507970812559392) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10478164982626875768844) (lf 13690830859) (lf 828755800662294560) (lf 10478164982626875768844)) (node (lf 125908377182403) (lf 954857684640038952) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214430625952) (lf 8486529204579442917448) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244321) (lf 16443179096) (lf 3244321) (lf 3244321))) (node (node (lf 56627600613411) (lf 123151745089560) (lf 891820490707484740) (lf 56627600613411)) (node (lf 1044949476249747592) (lf 1008900880973856812) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500754985) (lf 868442) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 828739306377019400) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13422952585) (lf 3489857547) (lf 6272586616372495335436) (lf 13422952585)) (node (lf 1369129474180087824) (lf 139646433312792) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 114912858317001) (lf 1008922871206674484) (lf 114912858317001) (lf 114912858317001)) (node (lf 958549) (lf 1103475376589717516) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 9328869428) (lf 909828289731313684) (lf 29139004465171)) (node (lf 12819325103) (lf 1008916274136809500) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 136351925076026) (lf 1810525) (lf 1810525)) (node (lf 17249018049) (lf 134702523777060) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342700049) (lf 737291) (lf 8560036937906308562980) (lf 35736342700049)) (node (lf 8412670172896167501956) (lf 954865381221548072) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280644) (lf 112157300310092) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 1103490773510832196) (lf 3391789) (lf 3391789))) (node (node (lf 7046766629) (lf 1144008871808172056) (lf 1044957171689521246) (lf 7046766629)) (node (lf 113263389532298) (lf 7822320301741961707564) (lf 113263389532298) (lf 113263389532298)) (node (lf 136355080093896) (lf 126459138850916) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 6125012661583527231496) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 8191102041038283653128) (lf 1335429)) (node (lf 3020251173) (lf 12482723864) (lf 1044943972181147718) (lf 3020251173)) (node (lf 112713566560397) (lf 1116987273641672748) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 138003608412254) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 105557411463179) (lf 882806691430170636) (lf 7527046280383705464964)) (node (lf 1466535) (lf 918828887084204060) (lf 1466535) (lf 1466535)) (node (lf 48933972369429) (lf 1117018059967332404) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 134702523645972) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489527668744) (lf 1026922978950807610) (lf 6272613645666841002010) (lf 1261025489527668744)) (node (lf 5033746499) (lf 1117009263874179100) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 8486511185782886891584) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 1130512369261789222) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 1138794) (lf 101166210547750) (lf 11208532131)) (node (lf 57730333745223) (lf 116555346772008) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808365607) (lf 116555346821204) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244351) (lf 138002265997386) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 882780299661443080) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1117002666804314136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376005711) (lf 102261695397940) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 1103486371437723656) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 94567328481320) (lf 8559982885914686996500) (lf 1695889)) (node (lf 105015911276699) (lf 125351036878876) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005383) (lf 9150449853951027707962) (lf 14967005383) (lf 14967005383)) (node (lf 2105581) (lf 1130512368456482842) (lf 2105581) (lf 2105581))) (node (node (lf 1269898) (lf 1144019866924613639) (lf 765696604954247194) (lf 1269898)) (node (lf 55531042054213) (lf 1117018059967332380) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 8265096218100487585864) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 1130514568553513002) (lf 3162395) (lf 3162395))) (node (node (lf 88253503491431971867082756) (lf 123151744991256) (lf 101166478983210) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 15301640232) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 136353669906516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 138004682096728) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 6272559594774731063308) (lf 22541666230281)) (node (lf 12819226791) (lf 1035951066443415576) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 13422362676) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1103512759717183496) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 7010501419716539875348) (lf 9731940489)) (node (lf 69823350956079) (lf 900825483422728220) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691900403601361141784) (lf 1035930175722438714) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902398014) (lf 1103496268653133856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228112411) (lf 116557561413716) (lf 101165807894560) (lf 4228112411)) (node (lf 125908377215173) (lf 1035922479140667432) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 9371981927318366765128) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 134706147819630) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794660253702) (lf 139646432772120) (lf 1044942878038360132) (lf 10847144907794660253702)) (node (lf 58829174317131) (lf 1144008871808237612) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731139051561) (lf 17046683738) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342673) (lf 5903624711100845686792) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 116553869885451) (lf 693631314334793740) (lf 352267)) (node (lf 3557187619) (lf 94560953106460) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 14227767348) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 1130512367516958732) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 425991) (lf 1071957876316946452) (lf 46731190542357)) (node (lf 1144019871287689390) (lf 1117002666804314140) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6241869853) (lf 8265042170506912530496) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 1103490771363348516) (lf 3227907) (lf 3227907))) (node (node (lf 87046200935750735069642768) (lf 139646433181707) (lf 8560054952304818077732) (lf 87046200935750735069642768)) (node (lf 12027736542807803314182) (lf 1035930175722176552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307766132963) (lf 1008918473831350348) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244337) (lf 134703328460868) (lf 3244337) (lf 3244337))) (node (node (lf 58827831877675) (lf 116553870114840) (lf 882809986475393086) (lf 58827831877675)) (node (lf 44535388921925) (lf 7822338316140471222316) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030211084331) (lf 139653278580836) (lf 61030211084331) (lf 61030211084331)) (node (lf 3162463) (lf 7010483398720960593928) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p40162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba972c04125c94d9e2e59366a77f3cfc94d8f3ca67b0164125933ca66f021c12d86ab0436064499b53bd817a061a9ddc1990b4a07829dcc05925fe077c2d28f3ca76f210c3b153b581aa033c71153b383d207bc7194ef5844a088477a53b18eae4ebe421870ea75b393494d8e48a757182479153a9888e112c9d3cf2325363c7a9d2c0dd01714e8e14592bf05651e4643387909cff022494d83f71cfe10747c653a181b20354717539f8cf20a2c966868c9ce3087c738528b80864a2a9cecf230b4a3e2a9cdd35d01254e6642a8718a72f4bec13a52e19d6a3b042d2929b1d7d493632d86b3249a20f236fd2e10dbd4e5633992e1259d1c2638488650f114e4e7c684c51f614e4673f84c51d154c5e0719316a71702049c58059098a3d1c0b087018e0202e29c5c0c901ba03540678f411c724e2c73c47018e4a1c043b181dea71f1d849c6c8550ed94e2e02083c300e14e2602c936ca70f04cc67853859e4639349b680d5252d4e0e0ac8145017202449c0c72110a61c5a9a8c0cf044a09d29a5c08326954c2622793088e07111c2258f8a8df71d7c3b386fb0e061c2c3e29350a6ff1c049bec72501714dee9a6824b0d564d3c75b8f3d1c72112c6e98cf102664de605c87210e4a1bec380870b0f824d469a88066a6ef02e41be872526eb210c3e053738ece201c3e2537180b2016c78f536f80fe092c355936f088238046e98cf103fe09d43bd86fb0e421d7c05c936d02663ad29b7cf271f1a4db422587670e061f141c04f5985323d629b6c19903b94dae2d2936aa613020c984536b863e0e0a9b3c6a9185a4d9c617536994e229ec3158a74a6cf18ac61a5365a5363e529b1cebf25363b02938c04524e14d8606e844126a54d569aa84411ca14d7e047827326bb1c649adc8550ef94d66044844f018d4d5e3548d331a5e18ac695535584964d349a9c0b90e5209dc3c0c7030f014d46004837ca69f01f403f8eb6a69b037406a8e50a5eb020c97a534b8082026a9a4c1b917b54d1e03192f981724be43855345852e3cca9a1c8350e894bae35d86b50d561aa407092eaa6831aac35481ff170e18ac5bf533f86024a5299ec0b926771c9499cc7010ec64bfa99bc24700b24c1c05c5315a62a1d7a94ac273252a076a99ac8530ebd4cce42a8740a6631aec35b86ab047a0904997c08704b64caa996c2412657068410d532990a61ef2993c43d00b60584992c0b90e4a1c04991c7c106f54c863a0931f90aa1c8a98ec75302fd4c1e9838728a5db1aec35a86ab0d524bb298dc0b926334be43a953178096026a98ac8530e154c4e42a872ea6230f0c263530f87fa0fa2986c6ab03a7021c0e9530b828a2242984c41d07ed4a060449280a60f076c982c7030ecd4c0e42d8828a6031d9c05c87030e51074e12d82168397072c00f81d2816302cc05892ff8332076a97ec27325f702e43bd92f990a61c8297bc0dd04e61dec37d8721017210ec21e92f0a5eb012404d52f388921114978cf9b25363ea2977c19f03cd4bb605e92eb862e0bfa974c021004e0722973c04724ad4b9606f8072a5c71b74970c8650e12215e42b86b2a5bf1ae4333865d06be12d296ec6ab028302140a052398d0248e27b0c2991ec14b6e33f83590a2212d295fd2bf0f211a6633f8698835306a40d58670a5b319ec2f586948d1f12a43f3868f0e0f1c1c42752d78a0a05c429f52d5866e10da969c6830baa1a2a968c13102a14b3e3408788a55f4abc3c852cd908e1e1e42d8786a59719ec37b82a50d314b269418028a58f05e418252c58fc6216c40452c382ea0c123c4c6a10dbd1c163c483050e0a1eaa960c865257f219c3c252bd851a4a1635992850f114aee339868ea5731d343f2c84b0fc91fd63fa88670e911b9e35486e68e771c1c39d52b7809e073295ac7fb101e1e5a959c7e12563219c3fa52af90ce2112956c6ab058e0b241438214a5571d34954c84b0f114a9e0d7825d04294a9612d8212a547096410a480b8a7a1236424884b1015120e24180bf09191a5e3778696a5430b1c949929f810e068412d8214a53b0684117821287e70cac1f9529b8112115c19583faa5334a64825839b20894a66946904d073e410a94bc275252b1d7c429877a85971aac16882caa5271aac165479b90a61e6a948c6a90de64a3e16986d0a51b0ec41cc9046a517039403845b1871a16c43385289818600a2943c6b3102e4a16425885ca507068c0d28670a50311641fd527f85a233da93ec0e5030d49ee23080c6a4f3143c219469d8dee1a72238c43b08e149de0728188a4eb039403747ff90a61ffa939c50f086d49c61e68072a4df19ec34c526d8a8e114c245526b879601ca934c46d0f7a499e42987d487e7022422b83f28a97152c2a486d0a4cb39342748e58a4c7061c0c486f90a8a1b4292ac089064a4952930c4510776497e191838ca4a71144929525d8a8e496e2298530a4b311441e1838ca4af039c1e48070a4ab105c22783f2a4a70f0c245525189fa1a941f18619249f13b435987f5249b219c42b524b84ba085a924c6730d1a15e4923c847102b216c40a52458d661de441d885ea487199c33086272483143c368523f8d4a13f41f184f2a47b13e4277523b88f2120406352398d1a1b7491bc845246b219c43252338ce6178426a8690a463125c014522f8c362f12345c6730d15) (q (ReplayFast.packedGroup 6 0x4f5602b86a901ae10ec98080b90b2e1c8c322885508be1bf49ea8f94840351ac100946d04c6526238cc45b0c810806a3584e9026a04c4099807d00ae1124a49949b08ca11549b394551ed2032c016808907ee0fec1fe831901221c6c38c884310aa1bfc391801b040202e2a4dc4e928d61ae435b94890112116c1fb83fb06320c9421b808b2932090c131932728a952662749489292f116c9e754938d52524c22a94851e6a52561318640a9271ae435b94890112116c1fb948f07f63cd41928263053210dc97580c6a9133da414c8f54a8d713a4099807d0d521aac156948928d6021ca00825d043606440d0948f1f16522c2288640a923038c120548f8d565236043825d0436009c22d83faa917015c3548f8b1f3a3c8c781845f01ae10fc12981eb0c8a165c9805489855a13a4098813300fa015c2249383290211940748455290a3cfca3a808907ee032c01680c707fa02441219380a9031124274807d0d721adca3f808908b60fdc1fd8319064a10dc12480e1264e031c12e8f40a8ff015c3558f3f1f3a021ca00825d01ae51fa9c1c44909d201f402b86a92902119422a94851e7e3b4ca3a808907ee034c01683fd2706521e1218640a90b1154a41c6a904ba1902a40c44909d201f435c86b70d565204044845b07ee0fec0138319064a10dc0458249264e51d412e821aa64f01f406b839d264d520602b86ab1dba3cfc7ce80d3010e500412e947f84360e7479181a104a63c0ca3ec0b903d600c4a3dc725275e019aa3cce8b26123ec2a3bce9126123ed2a2acf6f1ed639ec2749454a8eb3d1c73c8f4109d24c2479f54739f363b6c3818441028a39faa38c72b0171517627f82ad0d3e1aa4355860909d213ac1f38cf5041608341f58e1f0daa5172a37d3bf088e3d32a34d43728d151b67b38f6f253613a47b4546ba77e13a47a354699e6a09447ba54678db214aaa32c3fd07ed3be67498ef91d990fbe30483eea8c71aa436c84e9165950de1279436a8c314e4a0d545fa75e1f62566c145159951760ce819b0c424932a1cc6a928710f9e12782ad002e006409e83e70419516e0fd83a326f3015c9bc53ff86320c949ff837a8f4302e439388350f420baaa2cc21f17dd1c0e3818f9b08863ea2a2bc721017151569848f6897c30c0c1568be0a8a709141248f34a8a302e49cb872110a61deca1a8f35043e3beaa27d34f1d6e06649805363888a11249b1544d888a11247b4929b1ecd512ea25825504ae3c5aa25cf3104a63dd29b2d3651f4151063859440a8931b64274852a9bab1aa479a8f3f0db213a46ea5447855a0baaa22c60919c14c0698081dca85f111c225942ea887182479a5441871a0e3c033483f90b620fc32d543f855a0b9aa1ec3ad1ed950ee2cb8644a8731704322543784ae3d32a1ac30304f150ce2cb81e6a86314e423952f3889a4bcaa17cedd25363b6aa16c8350f414c6605c9319030550ae22280b8a63f006c05c931f0df950a639482070ee7201c3b9532b810e4caaa12d4251d99509e062848aa84b0ab47a647b790861edaa11c1a104791f1e3d287c68e8f1e8c4038746a7034e0405c5421809608c4a0fc1a10391507639180b8a64302e49908136a83702e423992670e4150660439400a82f015c065808f00ca50569d7871aa8270ab4103541180fe081aa07d3f701714fce33993f2a81b09b4697540b8d761adc12054018d565002749d2dd15851e4e42d87928ee320d43b84ac395863ac435d86b514ea2d1c0b78d2f062e31f614c831295872b0c7498c7d1c5650260219274a80f1f7c3d2871ea80b013c086471d8ee6201c38e4c5190921eaa561cac301e21ae432e8667096e2932561cac30d521aac61f8ca918a23ae416e82991d752b0e75c8bc515863acc0f4829b1d692b0e63e8e2b1d720a64561540385363ae2a00c1a704b2086a561c6bb0d6a2b0c93a831298fb3ae45e2829b03de3ad2561c0f10d7219743338053097628265268a0918fa03fc5614a4d949a03f40808b1a949b293408289c4a7ff0e5c75e53fd8d1a4fee359884710b621629fcc667098d4c6e98d8180a7ef20d4393468f8ce6124426984fb0d1d1c1e38387e6a7eb07a477d53f38d021a329f8c5570a611fde42d87f69093212c42453ef8e5202e29f6d2dd1d751f8e42d87e2a7d719e413e828ca7d31aac67953e7841a1dbc421876327cb4db49f1c5970c754f8613e828aa7bf3da42238f74a7bb064410c53cd81c24bd29b3c6a904c63d7622a864090cb219c43292ce8e5f1cbc42a870c917b22f45b14ef99d6e182476048bd917a0a847b082991e2a07a40f781f11df238f47ae936725db03949765367808a199403983c526cd22f614c8263054222f478a81e903de3be471e8045279949969328e2a917b4c3435482630d560a8496e934f27b20bfc1808b6716a62d6445e86410872116c22a84610a464bf406e8fb11f3a13a476145238266148c76353db88aa031a9ecc245048e3c429ebc4610a614f5618f801aa74f112422293a6a7a7037c9a553d184c64f3e35486409d2f3a5c9e78e69028639aa9e7c14b028a3a4a74bce971d62051c73653a38cf24e8a9e6c6a900de4f2e05f8640a7931aa431e53c7887219029d1c27d27454f16769815925ba3ada9c2c5cb25364e129e1c2091deb02e498f876c8ed7214c3b54e719dea39c473c53c181be) (ReplayFast.packedGroup 6 0x7d400c831b1f863c2c1038f83033e1624029821d0399528e1fc83fd08dd51767e28f950896015c79685a507014e0e09a84631f8a148c94d8f950896022403e8f4728023cb412a85a501aa52847b7815f01125004796933d25363e540f79378a67b4a6c7ca8397073a3e0c92a8fb08a4703542914cef8b962f262d28cee8a4704d42318fc51f42111ca2e8f6f29423d1c3049383026a118c7e294a11e8e01f409386a90d5607bc5e4933d0a462e02a50c0570d521aac043940104b64c34796821b05fe087412a819103420c0478581eb2529517609a84631f8a111c03e805702be095c05c872310aa1d043b687cd294250647a38609055a51741068015026d528609a84631f8a111c03e815f00ae095c05c872310aa1db479694a11e8e18241568199041952862318f2d026a3f14223807d02be4fe602b81ef27f1527e302924ca917210c3e0936aa8db16941c153f9810e095c993c0b90e4a210c3b186ab272e4c1e10e82190322076a7aac2211ea93dd60448057073a11bc1fe837b06320fe27aad4650b3d333e14c8f148f433d847ba463385323cca231c46325364fe22d1c0571e623e6c7c481ef00660e5c033459f805a024a231c4e9026a4bcc0b0807d1f52167c2318f3f0c663da412f80d50b4518ce27484631e7e167c12181351f524bcc0b0807d00ae0ab436c80d50f41118e09a92f300fa05842cf824300ae13a406a80b90e42214c38580c128023c8c0f78fa904b63da436c84630c66165c9ce92611ef600cc03383ad1f3d18ce05c8729100e20dc31a459f88c604d42748fa925e6058403e80570b3e3cfc1288633199e3da406a80b90e4a210c3b182a128d9333e79f86a90d560ab436c89312916031a319c46308a24fe22cfc13509d23ea4979816100fa03546678f5488c704d42748fa909c6139c979816100fa3e7406b84630b3e3cfc9938f6904be168e79181ef2679167e979807d02c23e7406b8057048602e43948807106e03047d48e1d0d3e1aa4355825b28023da479186d903de18cc67c8635272e0aac2d1859f0c364932231c4e91f3a035c09a8fa925e6058403e805708c63d5479f825101721c94421876328da4c1c1508f68a8db0944a20d3e71e453d5602b86ab010e500410d8f23004e06440d082551e0602e40f580310e424c04429859728824e72231c4e91f3a035c09a8fa925e6058403e805708c60de46678f3f04a202e439288430ec64c9ca3693e71e460a5c7aa53e780ae07bc97f532789d24c1e7d482ad0db21aa43558cf8999f030c09a84e91f524bcc0b0807d00ae1aaca00821b1e4606440d082551e0602e40f59306826b01f402b8135199e4c9c044929b08b6523c1fd8f951e8e0c947c18033072e4f9c7d893091d16032ca4b824304c23cb4110819903de081c0339489a75e1dba9f3c07d00ae035c21e93cf048609841318f2d1ede07bc0af947aa64f333c09a807d00ae1aa47d0932708aa527c121826104c609747968f6f1e8e03540cc81ef02be52241f293e6a913115402b86a92911527e9ea9327999e3e8403e80570d523ec406b843b264e0314121826104c609747968f6f1e8e07bc0cc815f29114c9e35493270c81526621d8057063e5262a4ec05729330e741be5327999e3e847d893271eb151d697f937f0df54e0e1508f2ca64f333c22f8f95073a0c7c061843b01ae01f402b86a902be4c9c7a3824f01721c9442187c106fa4dfe2cb863ca64f015c355940104363cb40d0825328fa3c2a667d32708ca333c12e82610486031406084e902c204d403e949925360fdc20b83fb063251d406a80570d5218ec2cb937f27063c7a9bfc05708924dfc02b87c10ec60df41cb8f1b033207bc0ee547589d2058403e805728ea4efc7888f39019600b422481ef2939526612e82610486031402b8f3f1e4603549c1c1ef2705524606a84490b3a516a9c1c1990d521aac31d85972602148467c5327999e098c12180c5018213a49c1946d1ed23dac1fd8319264d4e0e66782610486031406084e902c201f4354938329224a6c1fd8319064a4f8ca4c549d872e51eea3d80b8a9371f54237549982c201f4a4c8f271f1a3df40f780d508920e5c9bc549982c201f402b80d7087e4c9c78f8199292707bc980549180ae1aa47ce8f2301ae10fc0cc81ef29134f8c9805383999e097427481612705333e3548641199e13a422d9488999f1aa47ae8ccea9173cfc16b86bb0d6a1adc35580e901c63b7418994819d0608f4a35c22117c1515635d86b70d56021c10b821b018e0684a484ccf826a1aa4a2a824f0e3213a40b0807d00ae1aa47ce80d7087e02e439288430f821d8c66786450b2e51ac7c594390b6a3c8c7d281f326d951ae21f943380ae0e741c04ccf80fa13a47ce80d702c2015c21f80b90e4a210c3e0872310aa1db43a0872110a61f5406180bf08be3e2c1ce9433040e333c09b801706f550ce02b8191003206641be94331e45333e35c86b7043a333c04d80a1009a10b2667cf9d087e1ae435486b70d5610cc741808d199e1464236545589d2058403e9455291e4e0e9df9481270551563558f9d1e7e10fc0439401043651fc0c881a129154f5622a93ce8403087c45e4135826a04cc10093d51eb33d647b753d580fa1aa435582ad1e8e021ca00825d291e086c7968fa1032206841298f0b03d600c49ea8f5d1f61))) (q (ReplayFast.packedGroup 6 0x2f0a2d0c19d026a11843d084590872145403e80570d3e1aa4355839d19de09449b782a11ed23864272860919e6382c09980b90e421c9442988430faa1f0423794990806168436f536f826a1184229819d0f4233bc128839d08b2117421c807d024e015c33286ab0b964dbc3049477017204cc679536f80ae3c8c9ce81ef26dd51de39288430f820e7402b937aa76302e439288430f820e749bdc31f06f533be0ce8cef026a1184229839d033a1e8422c845d0872031406181270cca1aac2e58f1b042e08747c081331f864d163558cf09f03092c03e8057295a3c8c0f793969e37015c02e8f1103de16949bd4cefa8324d1479a48298d5620a2566c4c51db52a66229845d1f19067606a819c88eb3e747da860908e9066e3a0876d0f9a066a23ac3790cca1aac6778f26833b04d435d86a90d6e1aac78d81fd055a06741ed929b08b23e0456684750e1e39fc70e93b101160884978862d047a2fba387c6a908824e0c9784475811204d422c83fb064a4a6c7bc86a90a6214cc1fb83fd03fa1aec35b86ab1e3e11d473f8f8d0116088492e823d1db6051454c447583de00cc02b83a900ce1c3c42187d908e92b367c081350d52067422c8f1b055a112c21e8acd27063df6044845907f60c94354853107ee0ab43558f7d08f638546614f7d849e015c7938f7d03de00cc1cb80670e16214c3af92fe959b022409a845907f60c94354853107ee1aac7c494771f6a0e5c92e847b159a3bb27c0c1350d52067422c85310a6602241fd832506320fdc1fe929b1e36093c0af807d00ae02e4390872510a6210c38b87d50f823e047bc8033286e39fc1108092a86f0ea42364f8180ae0dec70ac3a1072e3e020cec135033a493ca1b8e14a8730984a1c54379e36067415686ab07ca33ca9d8c2d70d761aa435a86ab1f1a497476d831327370c0c65d524f8d5210e4298853302be015c1bc8443087a1c0c1908f9d24ba4f5476e8f9f04c2047479181ef060601ac2d3d3b10305067678d824f02be04d403e805701721c8c42a87410eda1f340ce85a7033638562628f8a8b4f067409a85a728fe385470ec6a92705385609a86a90b4e3c6c127807d02be52d40cc947f1c2718ec67ac0570b2e524a2d3c45d08c23e6a0cecf1b049e01f40af805701721c9442187c10e4621543e6876d0e820ab409a85150d3e169c0cd8e1d064206741bd432187423e7a0cec76d0e8201f400b8019064204dc10684ff0bfe493a0cdc2ad049e057c03e869f0d521aac27584e507ce18241f5820d124a082c67a83fd0c4200540ca819d0336087436a8137011a49347098e150096028a414d39d19e1169e09a86a90b4e20a47d48461270520a678d824f00fa057c02b80b90e4a210c3e0872310aa1db43a083e7294a0984a4b45a79e36093c03e815f00ae02e439288430ec61c8c42a876d055a04d428a869f0d521aac9cd8f23033207bc106820726da186c2af860d0b4e20a442d88690db62e1a9cdcf1b049e01f40af805701721c9442187c10e4621543b6874103fa0b5c09a86a907ce4e6c9fc943704ca4f8c1c154a59e36093c03e815f00ae02e439288430f821c8c42a876d0e8204d41f3939b286d525ea3c837aa86f015c35493f906f60e0c1d085970c8a3efa9fcc45308c23ed29cdc05729513c6e0af813500fa1aac9fc83db01124a6c22c83f707f60ff401383251e364c1ca00948f04320874a1b92f11e3e3de422081ef006639fc9cd94b2a86f4a6c225843d1f1251dc2d18033282a024a983c08908b20fec19286a90a620fdc1ed82d70d761ad49df8f39087a0e5c7a0930924ba11ec73c8ed3062605141818ade9e37116404483fb064a0c6494d82d700ae50dca00948f289602e4390872510a6210c38587c10b463c6c9838f1e9e37015c1bd8383072e169478d543788b202241fd831907b6015c9df94b10f82210c39280b90486525ca1b53f9826a148ca5394a504ae057c09a807d00ae02e439288430f824fe4a0c8f3f2956506418f94b180ae0dec1d08f44a9530e741bd53f9a94a04d4a5494b1026a057c03e93f9296b131478f5307810e1c9442187630e42214c3bd825700ae1aac0f793072967095c13a54b184ae01f40af805701721c9442187630f820de4a568f23273a07bc0ee8019070552b603e805701721c9442187c1063e51b4a56837aa95f021c39088530e16015c355821b03423bc401881f500ce52b61d08f2aa8db0c7c02b80b90e4a210c3e0946ca953095c03e815f00ae02e439288430f823cfc78894a92957131479e54a980ae4daaa52c1350a463ea4a5294a7898a1c0aa52cf4d010e500416b944b02be01f402b80b90e4a210c3e0945d28ff13147cd545d863e5174a3cc3a11f7d517602b837a8a471aa423085232707098432045238492148c26293791f163cf421d94851f194de6221843d1e7e52147ce452388c2057c03e80570d5202e439288430f821d8c29184c51e7a3d6499ec25d28753d6602b86ab1e3e3cf4043825d043607bc0c881dc8a471aa4230805708c60c7c1c1837b0b2e0e84322825d1e89118e79f948528fd04d609a84630a464e0c7ac8f0ba67a01f40af82ad1e154cf606580d728f13c2e7e28251267a4a6c7ca844b00ae02e439288430f8251747858fc38d521aac67c862b19e53c2e02b80b90e4a210c3e0872310aa1db49bc837d28b6) (q (ReplayFast.packedGroup 6 0x1aa49bd815f1b8e1e842988f1b0a6633ba9bdcb7f26f65064a34813510520e7403e805701721c84391885310aa1f543e693bb0f423cd4a5e897908de51947b453bb96fe4deca0c946900fa015c05c872110a61f5409a8829073a4eec9f1c2ad28814eee3548f4d1bbe11cc36c85330a623d1a9bdcb7f10520de409a807d00ae1994a2585cb26f64eec05c537b8e4a210c3e094ac96ff20a43549495105238745bf815f29252dfe1ce807d00ae4dec12280b90e421c9442988430e161f04a2082ad1e2e07bc5bf8066a6f74dec12482471e2d4dee414839d00fa015c35480b91c32523c12e943b2939386603e86a91e2207bc9f194a4905304d441494191c320a849bd815f1b8e1e8479a845928bb3da43048dd6a6f704d441494191c320a84a34839d00fa015c35480b90e4a210c3e0937b28820ab43d08ddf1bae18ac1c05441826a4f263558ce2a6f71aa479a8f4d1bbe375c36c862b1e8e526422c8f3e9c3320a42308e190542371a70cc8290542116c03e80572792091405c872510861f041ce80571c324dec7b453c988b620a4a0c839d298d20a61bc81350cca4f242e588292777057c3d08f1b8d52377c6eb862b1ba520a69e48f8100fa015c05c8f1b0e4a210c3b188291ec24eec6674829a7923e0478d81fd00fa015c05c83790cca172c1ce945d28823cb478b8f3108b20ab4a3b8828a8bb07f47c0813528823c5ca648f30a88301f402b80b90e4621543a0872110a61c2c09a812703de529403385a5000a1e84a12813c9f03512c1258f609e37031406186ab024e11941ce93c91e36085c10d821d004e01f402b80b90e421c9442988430faa1f04a208f8128ba3ea2a20c39d29453c6e1bc86650b963c6c7a653c9818a0e7402b86a90d5611849e480b302c2371c79682ff03de0c049ec94751e8d4f6606280c30d56086c10b8191043a4a529e4d3c903fa4f649e4845b00fa015c05c872510861d8ca20807d00ae4ec29e4c6ab018a1aa4a3e845b01860e7403e8057298a086c0d093c9048e3c8c778803103ea019c38588530f7a525aa66c0670e16214c3de837aa793031406186ab073a1aa417f8301298a085c10e845b00ae02e439288430f824f2497e859703de526479154c58d523c4412381ef26fe5292a50c2ad16f151f622d80c501860e7403e80570d565284a66821b0342531478b8efb048e51f2a62c39d00fa015ca6254a188b6031403e80570d520914a5080b8a99b116ca63c07d00ae3cd4a62c2491c3202e254cca9929865314a6394cb29925112a65cf6b08a23d9aa64c6a90d560ab436c8ce6a98f530c7da84511f3553167a084511e79530e22a845f1f19530605c94b30e4552fe23084551f6151163558f951e8e3f1494d82ad288a3e82785c13500fa3f147a38f0b297a3e82171c51505c651827a9c45f1ea552f618f83ee9b8f057c0b08f6e85c7119435c86b502ca14e42a986a90d56336c6e68dc704060b8c79a54a1a6fe527639288430f821c8c42a8741293252741f88f68a8ff14e46e45479a9423d1aa39c24d25fd510e043944312e53e462628f7988721aa429881350e063e3404483f724aa497423d8f7928e63e441d68af4a73b015ca3f9479273952ee0a29462a97316946e9413b99ce04ec09e83e90c06182c36b850b01de03b492654b78f7e52ce42a87cca96302241fb54ad80ae0e749ce54a9887e10ec9b254a78db2377aa52c05701721c84429870b00ce001c9804401880249329cec37906f60e0418c831f26de4e747d45497a6fe526270cc0570e461c9442a88430e821f041bd83f182be04d403e8017063e04f41568462826b035409a419d88a6031a09ac3f1026a067426282991ea52a769e887a0833b0fc409a819d0b4313147b343f1826a16840ce807d00ae0fc454e8e1d0f420a842258f6d0e56092c1d08159023a02e4390872510a6210c38587c100ca2dfe004837a953b0fc41bc85a1033a04d403e80570cca1aa43558a9d0f42172c225832104961f044218725017205640998e1924ba3b442d281ef16fd38661bc86650b963c9c2d293448e571aa43954a9d8d5216840ce94970b420fc4a438e19088604d43548531033a1aec35b93cf0182098c12e8f6b1ed23cd4984925d07ee39ec11e8ed708f605141108a9ca90f1aa4a434e198d5216840ce8e19292f0e84a4a8f6c9c330fc42d0807d00ae386405c87210e4a214c421870b0f820dec18c8009063e4dbc03381ef1e4538660ce81350d5205649e782630e573dac92e8ed687e304d435485a10a6214cc0ce807d00ae10f41ce83f1283238743d082a11e6a094423987d90fbe210c3d287c10e560e0405c81331f850fc61ce843d026a1aa42d085310a66067403e805729261e841258e19026602e4a3b83f09c333f0c70c5493873a10f402b93cf0486098c12e8f351e2e06640f78f2b06f60c6418f936f1ed13cae35487c5100e1d9c9f181dc99df165c677432188960de402b8f2b06320c7c9b7939d06420e029b7c08907f53cae225805706f60e0c1d085a51e5538662258cef99de0e021f8c44b06f21c84392885310861f543e0846d06f60e041fe831907e24e72677c7bd10a61f5423945a1833a04d433286a908ba11843d085a11ece0a8478f85cb03de1b7e5e18bc50c562f322d0c19d026a11843d0845d08a619942d08f6b05423c9c2e585a503de) (ReplayFast.packedGroup 6 0x584a3c46338d520c8435580c505fe0c0407683ef08a20fc41508f810c66118c5bf8f1e88c7015c0f793d887df3d0412d83ee87e31aa4190826301da0fc47ae82a11e4d0fc61f882450d520c8413180ed00fa015c0f792ff0ece201c39480b902c252fc32043f181da0c84131936707df1aa435582ff0602015c7a0808728024c3410d8f27043a06440f7824725290c86076813500fa015c20083212832514c05c872310aa1db43e683f108c61c3c36b8f6b0f423d9c94d8f69288618241f783ed00320ff4104821d044239ec07180a08e1f118c1f880ed080201f402b83212832514c05c872310aa1f3439088530e2e04d43878f6b0f4252f47b480892612113c7aa8e7a8e1f4f8c23146d7855a4f222d1c62b0705118e19094191e660a6c19043f181da100403e805706425064a2980b90e4621543b687410d5209841f884631ed6115432294390b2e16dc7b3945b1ee5118e13080ed026a01f435582ad123204f400a80eb040e0874110821f27aa3a947438f071c3a013c05f809a87e30984a0c86a91e82115432294390b2e16dc79e945b1e950c860768401026a01f402b83f1289602e4391872510aa210c3a0876d0f9a1d8c19084630b463dac7b38f170f424a6c0f78f6926da0fbc2cb831d24c23d8a2d1c13501da07f454c944b080201f435582ad19c204f400a8207044239fc9f393ab1e61118e19080ed080201f402b83f1289602e439088530e1604d42d18f6b1ece532c78b8f35253651540f78f69017a118c9308f63006650f4033446381721c8c42a87cd0cca165c2e293010782118a2d1c32101da100403e805707e2512c05c8727106a200c09a85a31e6252d466745a3864203b4200807d00ae0fc4a2580b90e42214c3bd81350d5207bc2d187010b2e1b5c5d986ab0c56338416e82788daf07bc03e805701721c84429870b1f36386c93080671f120eb47df45a39f6a1c042cb8f1a864303b4200807d00ae0fc4a2580b90e4a210c3b1872310aa1db43a0872110a61c2c09a83790e1e0c842d182ad1e2e1e840f785a526d9168e33285cb026a01f435486ab19c2339c48c813d19be0054075862b040e3abc2d1821d0442014474880e301350c861f8944b01da100403e80570d560c8478b8f350f4207bc04385a51eb10c8607683f1080201f402b944b01721c9442187c10dae3cc47888b7f0641333ea338f2c96ff0314a5746d7826a03b41f8870f080201f402b944b01721c94421876303de1b5c5bf9455017a19941bc85cb026a3c6c09a80ed0e1e0de403e805701721c9442187c10e4621543e6872110a61c2c9ce85a31f8a4954a488fa91f920c7c1e38cce96ff0de49dc8f4c8daf04d407683f10e1e19941bc85cb080201f402b944b01721c8c42a87cd0d56030c0628453089e2dfc36b821a96ff3d3478585a51ba91c3e33283790b963c9ca5c8fb487e303b4200807d0d520fc4a61870f048a33d46778b7f1e2d33be03e805701721c8c42a876d0e8203b4a6181350d560ab448c813d002a081c10e8221043e33bc3548e1299eb03b4200807d0e1e09141f894c30d522dfc793470f81da10041f894c30e1e520c79a470f8e1e03b420083f129860924a4193bf1e2238641c7807d00ae02e439188550f9a03b4a6181350d52190431d80bd19ea118e2438019261d10060af81590e56371a1f8c3f10802091409a807d00ae1aac05c872310aa1d043b684631e2e0ab448c813d002a081c10e8221043e33be73a93171de1118e39288430ec6115402b86a903de4f92200c0ed026a1aac79384011ed50fc609a807d00ae1aa43878455290a521c79a815f01723864391838f072e215479c87410f9a49541f8864108c602f4667c3e910530ff4243470f81da1aac7938f411ed6094c043825d0436057c36bc1910dad182e12d945481db03b421c843d088210eca5492f10e1e4f442628441087a10ec97894a9026a1aac78f8f671f1607bca4794a1260d10060f794a081db04d407682a1175e03be0f78cce81db03b441481350d5603bca0c8cef0c1610046719445055a52aa305c0ed01de506409a882919de049c30540ef81da20a409a80ef1ea613146e34f5381da512c414813500fa015c3558f530f423c5c6778f1b03de021c2cb8f59a72e4c0410e93dc9ea703b4a25807d00ae02e439088530ef620a409a86a90d563d4c2008ddf19c60b7413c81ef296a3cb27a9c0ed289601f402b80b90e42214c3858f3103de386c03383b31f7d386e00386d699df1e847b38f352536517236bc07d00ae02e439288430ec607bc0ed460ba84a5102200c6a9294d03be3328cef1f3503b641480ed01de387414b8f5281df4f4403e805708c2117c78f8f9503de091c0b0933701724cec79e40ed905204d403e80570d3e1aa43558f5928323874a29846108b6117c6e38e1b1f163e547b38f3d01720ab43918ce119ce2154301860b0dae1d043b687cd07ce04f41f480ef01da10027acc8291eb2057c2d08dc69eb320a49bd807d0d523d6478b9483048e2dfc79a4f5984924f8c354882926f618ec2cb864104ba01f402b80b90e4a210c3b18f591c3216d41da8f4aa6f701f402b86a9018a118422f8dc71e3e3d9c12981ef01721c94421876326fe3c7c02b936d1eb12dfe0cc8e12905304d4332837916fe20a41508f6119df172c78d482996fe20a41ce813500ae)))) (q (q (ReplayFast.packedGroup 6 0x1ae42a98ed31e8e3d045aac30309d214e468b4a998d6a1aec18986b90d521adc2198b530d761adc11e86b90d6a1aac2a98b55055a2a642748ad3198a336c65b8be7011a05d47364b558d6a1ae42a98e791da63d1c7a08405060614e468348cd8492057c03e80b11c6e394471c805901ba10ec156819901721c8c42a876d040e0874110821f1c4638cc041804b119a038404d48cd855a1ae435486b5119a2d4e23093f0953b52ec711471989d2532438c4a998d563a2c7748fb1028a101456748cd8d6a1ae42a980b10d56499472c8e511c5e14e466d446388c63d1a3dec01f00dd1cce9c080928c0b010403944e5855613ac27286d50c0a17f492647199f8a1ae435a85530e323ed2394c60919e51c6635582ad2992336c29c8eec8c6702c433286ab1c6e39047268e61055a18246709265098a172c5e48e4882771f343b6874109d202c434f86a90d5638dc7208e1103320ab41f3813b04190fee0588e2f01b639421f8cf3f1e9a111c78880590e4a1c9c42188350f82200c1f883fb1e8d0fc679f8f4d088e0fc475b44639e9a199479e85cb0c6637521fdc4c51e7a0c7c319838287e3512479a42e580824f02076c207002a066409e8f2309d23cb205ac4e9016714e429240b185ca0a8496e80b101120fc405380b305ca03b435486ab1d6a02d475b825b05fe086c180802708c60fea05ac0ed1d6a07bc058929b1d7e0f6c1f880b5014e02cc1728e9300ae199438c8f610b964b849a08b5f26da4cc437d9309073a3b0a38cc2e50d52098c38c40b1a5ba02c2305c8350e6502c61f880a701660b9407680570d521aac75a81ef0162021c986825b0436087417f8191267d02c60f780ed1d820fc417286a90e523adc13180b10ece190431e880708aa117c2cb87c51d86526475f43f1a5ba0b9406a87bd25ba182c94d82e501da015c3328eb51d7e07bc12383f11ec2172c22585a5289e233499b460ba5ba0b9430587bd852e03b475c460b81aa182c96e80ed048e3ad2305d2dd05ca0b5c0768ec11d6a182c21c84471539182e0f780ed1d820204172805701724cdc39293391d6d148e2308e1c87ef10e422194391ecd0b9607693ed01da015c35482e501124a6c305941928a61d7c29180a7016a056c09a84590a624dbc1fb8319064a0ff496e8ebf1d6238542a3837b1d861ef49338b528a474a6c0768a990a452d4e1ce846e953303b402b92dd269e3b3406a844b01721c84392885310861f543e08a9927fe4dba54cc0ed1d9a112c06a844f1eea3b0a3afc45b1c39182e172929b01da015c30580a7016a04d422c936f06320c9496e8ebd1d7e3ad470a803303de5332305c2e5253603b429182e525ba09241f883db01da015c7668eb525c2112c06a81ef0c164dbc1928ebd072e529437d801103b9182e076844f08b2182c76143f1a53603b402b86a908b6523c9b7832525ba3af475f8eb51d6e00cc1cb80d503de019c38588530ebe4f92172c3f115320b941f8944b25ba03b476687291d823afc75a8081088e2d4c262813496a707bc06a808700ae4c9a172c3f105ca2a66a0c92dd0e511c0e181817c85cb0fc4a2592dd06f219942e5870301da1aa47668ec11d6a169454c934505ca381a54cc08101aa51b21f8c3f11c3a2a62566cb5516a60b745b34a9987e22a6496e824901da3b0475f8eb5098a03b4a418eb70332020406a86a9026a3b1c9b18e1295334b741f880ed1d82387418f844301da092475a81ef279e097475b81991d8a015c1d089999e560dea1f8d2dd01da118409a845507e2117c21c80571d823b0c75f824901024ec2394c0ed1df118ce7a685a51e21182e0768ecd1d6a16941bc86650b96095c06b843900ae1aa409a8ec70db2266405c872510861f04a194523a5ba3afa1f8c0ed01ae4b7476143efa6521c2a09ac16325ba3b1a076c0d501d903be13193da81db04d40778439016e03b41f78f6105420fc422593a90c1651bc0f7863287df03b4077843927a103b607781350d761aa435a86ab07de148c97983f101da0ab46708ce70c5a3f1492e83131dda1c3e1818cb681db03bc29192f301da4f7c3d08f6f2536112c7bc452381de148c13086a9278d148e077870f0a4651342d08f6e8a471c3c29183ef026a1aec35486b50d560ab4394925d062632dc1818acc8e531ca4355813507de0ab479681ef16f11ca607793a703de0fbc15686ab026a2de2387c52307de03bc21c80ed026a1aa422184490e1e3dbc7b485310e560224984925507ee11ec73d8e15028a2bd2387c0ef0892110c0768135055a1c3c7be924e8e1f07f435d86b70d563e84984823d1d161b5e1108be68a470fbc07780ed1ed6148c7c6929b1f3a11149c9452381de10e470e80ed088611247ce8f7d1f610fbe07780ed026a0fbc97983f10a46112c2238f9126c9148e35d86a90d6a1e847a68fc5010e500492e8f3106263bb40f7830317150fc607792f301da3ed47d8844b088e3de494d8f9c87df03bc1908f3507de4efc1ed84450a463d1a1f7c44926f24c1c7a343218872520a077c13506420fc47b082a11f020fbc077863380ae017433286a90d562de45d98bad0c5607fc304938517550fbe19083f105423e047b080ed026a199435483ef0c66182c78881ef17662eb43158bab0b960de49c593be8c6703b419083ef07e20a847c08f6100fa015c22986330172) (q (ReplayFast.packedGroup 6 0x1f405886b90d521ad473084750dab14c42ab84eb81be010404e847b00e111d602c80870d5603149fc8217043a08c497b81e91e1d0aae28a824902be01f4354819b018a14c429982ab1da23bb4a178e6d00b2033c05c8725108613143e0936b1db50aae0af807d060603641558e75028a227470842ab82be01f402c8e11028a3a4422380b90e4a522c9c8413d8d6a1aec189813b027a0b9405886a91cc238bc9328e59060609c636c8d1a827b1ad435d83130d52066c05e8271060604f41558059127e1b64796427184e23bb477494631d2e119e021806e827b1a7c35486ab06060aac223813d1c3e3a2c1eec14515c62b2c57884e515d50aae7e28e9109d205145714271816239847178a9d1cb1066e04386bb0d6e1aac9968216827b09240af807d0d5213a436c8d1b14b605e40bb852701724fdc40140158d6a1aec189813b0492057c03e866504ca337c19082710106037c063843908a611749b885cb05560ab42338b7f0e4621543a0876d07ba00540cc813d03363cc21eec6ab041a1824776830319790aae7a68ed306064d5a138c13b0d6a1aec18986b70d5608f4155827119be1ad435d831304921aa41ee84530a6214cc70a43dd82761ad435d83130d720aac15686b7047a2d4c66f86a927e2066402c82ad0492057c03e843908ba0f7442a872316fe119e23a8f8c87bb0ab403e876d0336081c1108e9085571aec35b823d04921a7c35486ab1e9a385c7888ed31cf2016418181451c262b8c54d8acb15e22bac27c84eb0c360aac36a949e864302c43558e611c7238bc30482ad273504ee35b86bb0276021c12e86ab042e086c0d0824107ba038400f824902be01f419080c708aa117c9b893c10d560974043821b034202c43548e37269a4ecc9bf870087bb04ec355825d010e086c0d08217043a09240af807d07ba3c8c7818edd00b207a418180d906424bf21eec13b0d6e1aec043825d0d56085c10d81a10482064410e824902be01f4190846708c2031c06f83dc88cf1ad435d83130492057c03e86b907ba037c063845508be154c9b884671e4e3b445aa8f2c88cf01f40af824917161c9442187630d524dfc0f043dd816238dc71793a12766016418192fc84e33b44a358e74827709240af807d016204ec7268f231e7e01640cc82ad04e2371c79f80b11c9a1aec35c86a90d6e1aac11e8e830442033c5f3820717de1db442a8723017214847d0925d1f3a10cc21e8be51f16119c2088be3077e3dea138cf3f055a02c472686bb0d721aa435a83131dba0c0c13880df00820f7423085310aae01cc1f2c6650d520f0c1e68cf487bb1aac65b86a919821ae435a8fa10a32154465c42719e7e1aec35b86ab290104ee35488cd1216497465886d705ca04ea076c2ad01d21aa492e824902be01f42748f2d00b203b442a87230ec21e741ee80b904e2057ca1f43dd8d5249747dc86b90cba1aac333844307ca0f747ca8cc9078610949458f8309763aa42528cd281db01f43a0876d175603b209dc2ad0d524974124815f00fa02c43558e3724ca396402c84450276215439187610f3a02e446d8cb704e309c497f48db82be0c04a1f46d7855a09240af807d0d761adc355823d0dae2f2411080cf17ce236c5f484e907ca3cb405c819928511b5e05886ab24ca1b5c7114cb18d524974124815f016238e47888f4700b211142748dc70d5249747a380e900fa39e406780b90e4e20d440181890a661492485c8cd08aa09240af807d01621aec35486b50d560c4c6588e371e223b4407382ad060603644858cbb196e0f8c1f284e9196602e479687210a62214c299847b0ea606040a181451d3a39d4024807099631ad435d8313119a115412486a919be14c42998e151c320ab417280b10d5638bc72a8303197632dc1f18cb3084a11ec7228cb1098a0e4c7244e1981620b9471c4e1580b2057c03e86bb0d6e1aac11e8e13055a06645a98e151cda08840678be9040e0f9477a4e159c2a0ab45a986b90d6e1aac1818be1197639c41f180451966495c21a4e1581621aac717946b1c45384e0af807d1cf23b4c0a280cf060638460c08aeb15c61d641f2940e99df1c9c05c4cdf8d6a1aec189870f05ca2a6635d86b70d5608f454c82ad16a613a4774946b1d152d4e3558cb717ce0c0c1108e6c953339e47698f47028a0c0c2748ae28e1f02c43558e391c5e4994156870e919b233454c8f11055a2d4c6e38f111e4e1aec35c86b70d5608f42198cdf1ce92d4e54c8f11055a1aec35c86a90d6a1aac1898ed1060632dc2748b531e592a664668a99199e33bc6e3c04124e933d62e3863a99df145402c82490d761ae435b86ab047a10cc6e382ad19de3a1c1108be917ce0f8c5f24cef80b2057c03e843b19de3a2406e80b90e4a210c67a939099df0ab46774dd5871e01c26e3c24902be01f473c8f411e8a033c21d80b9098a1c9479e884319eb0c7c1cc9322999f0b9435d86b90d6e1aac11e8433199e0ab45e48cef1f6208842748be697931aec35b823d0d563a2c2748bc917cd33be3558cdf880a08845f24ccf8d761adc11e8e791e8e3d04274840518022f267388bad808a49d254cc8cd04921aec35c86a90d6a0c4c54c8b5301be01640af807d16be0ab40cc8b8b0e4621543b68207175708749a54b8b96fe3b8c7d880d928552dfe21d93a496f30efc2634b5f8d6a) (ReplayFast.packedGroup 6 0xc0c05980ed1d9a19949ab84c50b9503b675d8eb501da110c2628ebe81db020406c815b00b20c0c3559353043a03b475b8207810e492a076cac30d5607fc65e40b3802a3aec35a86bb06263ad41248eb101b23b04040815b00b23b1c9b180b90e42214c3bd8303016650d40588e2b01ce07a40f88eb324e23b2a059cec71d6202c47158ec115861ae435a86b71d86154c29c8d1707c6341c1728432802b01f400a8f691e2e02cc0b2820727be03b439580dd04ca1e8478b8665098a172c7b38f1b0b4a04cc9a24265816239045d68efb03d2091c02c9397043e0fc479a420782ca3c5c0588e4101da1cac7b68207175a3bea103c4610876091c02c819303d213147b3813b863e0e644cc40ed9e2e3dbc27480b11c822eb477d81e907e23bec35d86b71e6a08e410f8b58816700547b4807d1dae056405993df02760f9476b80d91e2e016412380b90e4621543b687a10162390407680e7079a081c0398f35003a09921f2c7a101b2056478b824700b201f47b981f10b361c02103c247016239040cc860904120874110934b1cf503b676b80d91e2e016412387a10d6a1aec18986ab040e021c0768217043608740d093f5272d03b606280ec840f036402c824701721c8c42a876d1e6a06643048209281a2f1209dc7a11ed202c47208f6f09d2510c09d820704ca1e8433285c51e35099607386bb0d6e1aac1e6927100e6007c02082410431081e0588e411ed23dbc274813b01ce11943d094431dae056403e80d91e2e016412393df01721c8c42a87cd1e6a0994a5e94cb018d04ee7b78ed70d721ad47b5855328fd02ce76b8f1701623904059813b07ca081c22185a0840f02c472080e708c63bec0c9820708c203640ac824700b201f43549301267a02c472080e702b201f423a43e588c20f9223ac0d9048e01640588e41040e5144231c04500e5081e0588e4103d201cc0228efa82771184076c6b90d521ad49f840b39dae056403e8f6f088a13a4059948501b2016412380b90e4a210c3b18f35016239040738455048e016435d86a90d6e1aac31d8ce31bae165c0ff936d183a08e40f892711ee502ce76b815900fa036402c82471ede111405c8727106a200c27480b31ed5005603e80b10d52057c124813b002a03b492e82071c9a3c8c7d48f9d00b2110406e80b90e42214c3bd927d016239341808279175a07a478142078276005407684630162081c93e8e36840f01f40af82490276005435480ed24ba118c103927d00b2111c354925d269a02e439288430f8202c4354925d1ca2016422384c51c920c7c2d2837d07323952103c24902be01f47988fb500b210ec06e80b90e4621543b6820701620fc4730420781623984072807d1e9a50940cc8207043a08849a58e9088c71aa492e824902be01f41808463088e11d41f8808701621aac71b934d00b202e49aa8721043a214c10c877b03424ecc13c447580fa057c12486bb08c61adc3558475175a08e42938f111de20ab410f8bea8a4f1aa492e8475175a111c180815f00fa0b9402c8e7126c23a1c78381e90da911d605886ab1c720ab4394446386021aa492e80b11cc23ed40728bad08760374231847517563a42076c015027602c40768e4d1f523e8436c83f1016239345d6863281db18b400a813b01621b5c07685271cb20fc607280870d562eb41f8806e8a4f111c124815f09d21b6493e807d0a4e1d9e07081868a4f1aa44be819b276a02f405c818f0e4e14cc41a88030a4d1b5e124815f016239847988fc501ca016497984e9175a3c3c0c981e9031e076c2998767100e2014292462d802a04ec124815f00fa02c4180862d1c9a3c8c7d08bad00b24bcc78181e90daa0b9474146339e061aec35486b70d563cfc11c82ad28b118b600a813b01621aa4076862d0dae38dc79684e90db225f417286328daf18b402c86331b8e02c49328e590db21aa45d99421276518ce22380870492057c03e86bb0d6e1aac0cd80bd0c662eb412087bd04311b5611280cf25f918ce05892651cb24ed405c8727106a200ca33462d860209240af807d016239847e28bad25e6118c1728e9088c73c3c067822508e90fc600f804128160862076c015027602c431683f11c6e3c447968ccf0dae03b4a6443f1827600543168015088e0fc407080830276099435580c708c618cc1568609199e03b46704463816238e42318451199d0fc602c8015027609240af807d0dae39e406783f1017118b605886bb0d6e1aac7308f4d284a3f145d684e904723c3c10f8be688eb3cc4787805903d24bf2155c6ab196e32ec27486091f89005635a86bb062604ec124815f00fa02c435c86a9002a39347918fa91dba016418180d90556021c23a8fa10c5a1b5421c88cc8c5b3b7406c807d0d523a0c0cd8145018a2bc457585310c5a14cc98d44759dba3ea40af807d0d521aac97986d90172346c66087210262214c3a981810a6e3e7a155cedd06061ad435d83130d563cfc09ec2ad1979005635a86bb062604ec00a813d055611d405882e51c5d11d6043824901621ae435486b5060611d471b86d51e62199422e85cb26ad11d606c8303010e057c03e86b90d521ad423a8447113a1b54466c059010e1aac0628453042e0874118936125fa07a4783489d82be01f406c8059088e02e439288430f8202c4262936b1c9111d6181808702be))) (q (ReplayFast.packedGroup 6 0x4c02380c0590e011bee02d86fa861f093c187427180b209c2425c07f2825210e06b9436908310fca18483d849250d241dc6a1272920e603d9416906f1a8491c48358b9a4a62416c6ab2541167e03d859e904f1a9c9d14825809e0722411c0bd25d520861d9928c80cf015c033406380ae018a034c05700d1019602b806480d7015c03546138d46184a308c6a30c21183e351860e8c1b1a8c30644f58d4a13d2278c6a509e113b635284ec8af719d42bd457d8cea15f209bc07d026d076e02c81da812701ec049420980fe082209cc07d02710dfe02d837e86fb016c1be408f80f6023a1f5c08107d50dee02d837a8707016c1c1438180b60e020f0c05903c1077602c81dc83bf01640ef43e981020fa21f6c08107d9024603d8090812b01ec04a428f8cf20a3a146c67905190a4633c8290895719dc25544af8cee12ba256c677095912a633b84a8851719e4145420d80fe0832346c6730d191b6e35086da85631a9c15844f38d4a13ca277c6a509dd205e352923c856f1a9c15b42b58d4e0ad2159c6a705651a463398690894f19dc25346dd8d421b72370c6a10dc1082e03f820a8aef19d42bb45798cea15e239cc84b0e71203e42588168f43216c3d0477790b61dda3a5c85b0e95006e421801a8fdf210c3f7475d90861d72398c8430e611f2e42994568f63214c3e547af8f621eba3ccc7b10f311e3e3d8878e8ea31ec43a8473d8f621cf2406c80f10191fee40787fa8fcf203c3f3474f901e1d3a40cc83b1059201e41d8820900b20ec40c46ff90ce1bfa401c867104d1e963d288388fe71e9441247f18f4a1fca3efc7a50fbd1eee3d287ba8fa7201c41b47cd900e208a3e0c83510051ef641a87f08eb320d43ac46fd90aa1bf23dac8550f691d6e42a875a8d67218c35947a390c21aca3d0c8590d651e7e42f86b28ef32174359465b9082196a37fc83d0cb5006e37f801a8dfb1bf400d4771855a057c12782e68edb0164a3947638cf24f823a2c087254d1d0604392a28e7f021c95246978cf61a5a395c08725391a7633d869c8e53039c929472781d249b2051c0830145027e041809e8b1f19f42c743f581120fd21fcc08907f1086e043821a8427021c1094215810e085210bc087042d086604382188ddb1aa437646eb8d521baa163c6ab058d1b9635486e48dd31aa437446958cf61a5225bc67f096d0276041809c8137020c04d40a1810602822c6c67d0b19165633e85948b2319f42c845938cfa164a25ec67f097912e633f84b8896b19fc25a44bb8cfe12ea34dc67b0d350b3635582cc85931aac16442c58d560b1209fc085027d02c605893ac8e4b039c938472381623982390c0b11cb11c660588e548e1f02c472846d78162393236ac0b11c9119760588e448c6702c471c462d816238da302c0b11c65168e0588e2e8b4302c471345278162388a291c0b11c5513ae0588e4089cb02c472e44758de21b421fbc83b0ef10fc6313823887cf092406c830304e50c3e03f815f055a0c3c09b43e5a6b61db21eec62708590c56024810c861f08343b8874485c703a424342ab900e1e8a138c25302be0ab497f82eb0ec6210c3cf4265862a1b0c18740b595863c6c05a93e8827b1e943e9413b90a61cfa076c07b019e089401b808e802b4b7400a40b3816238f200ac015280602cc076927d002a1ad435d829b062103b600a80b1053638f205cc02706e902ce0768f69002a506479a934f01661e8430486ab19e6375c05ac131168d02ce35482611eba0fdc76b815901b25064a2980b31ece016c05c8727106a200c7b58e1d08c202d47b740ed8d6a1aec189801528321aac0768edd1e7e0c0c09e40ed802a1ad435d831304ca03b41558271055a04ec1718265055a04ec07394190d76197433286b724ae01cc1e6858d064208e49a54321833e073a171c6bb28321adc11e82ad01ce197433286ab24ae01cc1e6858d05c61ca435d86b7047a1aac7768e7117c10b8e0cf81cc84e3039c35a86bb06265064a298f4d1da60c0c13883c30c0a3b4c70b869f0d521aac1ee8e7884e35064769830304e23d1c22986a91e7a0b8c04184eb0a610b8e223934f02be3b4c06c805b01721c9442187c1063e0c0c3548e79028a2bac2d18af084e31aa427482708557005435a86bb06260994a0c80ed05c60ab409d82ab00de1ae435486b5017e4fc2171c69f0d521aac7a68e171da60c0c6998d2f1a32139465e42ab96be1c641568ee906060aaa076c0150d5209847ae80ec82771ae435b86ab008601040238e97086a2b4c56b83e3159d03b600a80b304c21ad435d831304ca057ca0c9453269e1aa470e80bf08c22a645af80ed00822e2c391872510aa210c3a0876d0f820f9c31e9419016603b40af85971baa04ec1be8f951f1a3b6c27480dd05c50996a0c870f0a460c8209dc44308763e3209ac0b90e4e20d4401852481db1ad435c85530d56016c79e8f951f1a3b6c1568539123502ce22f9438802b005476080b301da04d477c80b107e238aa09aceb51d76092435484611d8a4974761843b016238ac02c8bad1d66064c0f484c502763afa076c0b3002a3b040408ebb1d6a092407680b11c561aec35486b70d562eb41f88eb31d6e08e40f4821f159903b675d813500b23b1c9b180b11c560c045d68eb303d21b541728e6a816700547608ebb04921aec35a83131d62) (q (ReplayFast.packedGroup 6 0x1fd40a9538b8d560b3c3685385892a19c2947c6f9251d4e060218074a6ff17cc34a537b8aba15da9bcc64b0c9a4c029b6c2f325e54dae340868aa6a715849a9536586a20d8c0145363809a028a942c67925094d868c7919b0c1246929afc6f70d294d6e2b083890b8d4d5e3bc92a90515396672c8066a6ab470411090a8a6a717a42c6534f85ae1b9a9a5c22521294d1637b8698a6830c7c98f533f86764a6299ec47b0aad196e32d933b8fce129a99cc13105654cde86490b9028a4182996c8470f0e4faa993c28d26471e3c42892baa63b020c043823d046e1894975531b900a1e2a98bc7d327dd4a16942876291f7211c3c38762919723ec0da81bb119523ee46081b711f542de2ae8578a103021c85b9081028a051c8635081a16e020c043905f02864202987c3e30c19229e2668881892212a243cc8a7261e21e40828880a61f03fc07e88f2914f21bc44a8101114d4c1e1f18610a60312a497fc28d25fb1e3c3f452f7805a018a979c6f30dd116be2d78670a23f1e7c4028576a16f020c043808520ee447c0a590b6a5e3158433852eb803a008c0e752e18d4e1e8294ac99f0c36239a842c6a724f541ee842907aa24744040a390aaa10b4a548658147210941ee83d9122a1771e3c85d52a78a5e1542952c48b08654a8e13e92bca5431464277529d805a0194a0a859e8e0f1c1c2544f0f9e1e1de294ccf59094d42ee428868ca0f742ec0a5907aa52b050c0a29062a10f051c843528d84b2069c0f3528b809a027a93dc61b03fe215c3c882b0835f06b40d78670a4e301fc12293ee9c9b0c8c726526d888e0c7c2d28382a4d707ec8d1526785820502932c6850db9497e2288486a4af068410942af8d4e0abc41f52538bb63572927c5d50b9e3562432c8651089493624884eea48f491c346524b8aba15f291ec40507fe419273dc31f08860e8473d837aa47303a4070906a9f9313a41f44fc5809e044a7dfc60907d5003e223860904a2034420280910e2e1dac3d883eb07da003c00c8eaf026608327dcd415011d3ed640687a2975700f45d54fb1810e096c0634fa9875a129426e472f875a1294032872f02113e8637e870c9f3f014c2c481ce9f3b014c0144f9b832a088ca084f958ace19c27c8c2d30c4e025c11e43e5848a09cc1f294109f1b09140ca821f04113e2e225859906f93e2606280bf03ce007c0394f6388ae3d8a7c1c2c10e7d3e0630782d703fa0b127bed2a90f553dee176828305893de66558f7596e6177464e4f738ab615e27b7c11720713db628684b49ed717b434a4f69896a19ac2c64f6781c612227b1c32b07190dde407882a86db0db401083769eb31f9c3d14f558a3213e429f4f538c2e3b427a6c7e3102a15dc32a84a69e970b7415a4f4786ca12ea7a2c35f1e83125425c4f3f86be12f279ec79f1032184279cc66b0b1e1634029832706dd3cd62868f33892a12da798c3650b253cb63ca8f2ba5524faa793c2d7058d3c8e3a787a29e3f15940144f178a3213c2788c7f91e1f1f942544f0b8d024aea783c25b05fd3be677c828c9e07159477dc56300513b0e2828ec29df3193495d4ef582ca1542778c2d10da13ace27d8eb29ddb31441824ee9820a0552771c8190f3d3b76359864725753b6e9fd868a9daf09f415b4ed383420852768c08100fe3ae2765c6e90dce0b1412e84610c7d3b1e424882a9d8b4fec95d4ec380fa01ec75ec17502a53aee42492ba9d7315743084eb3892213ca758c0590f8a4dd4982937d00220772757c081088e1f2a754c08301c2031a752c04d01393a76a58936f064a49ca74bc04f039d38de0748e369d274e643df4e9183f60c7c1d18e8b86fa0fbc0334e8981d20672173c24906060b9a743c67d039d3a0e01980d503f60ebc0334e7f80660e5c1be8e7b87de019273cc041013939d631384348aab1664318454f8aaa1b042a74755811e1d540bf4e71808e49aa736c0d10072104404945bb8b7619c2735c56b0ce13986297854c865b0cbc19686709cbb1f1c1bd4e59a62a077272ac85f06dd394624a84b49c9b0ef41c64e49887e1f2a722c6f10a5e1ba2720d415012138f627c87789c7309449be4e378a8e0632719c6f30dcd38be28886d09c570ab40af81369c4f0a0c9494e23892a4b6a70fc53b08d9387618d837a9c37165c1c64755a7321d5270cc85f06e5385e0ee801906f937562308dd49c2b091c2cd86309c27098c93d4e118e621c6a6eac6e317911c7606c814b006a1c72683c27d056133d6208809099bf144425b471d84421c72667d3350ed932e62288484884f038c213809c996f009c1b84cb38f9651c438587c700ce32c6004837a97df091c2cd929703b92f9e0ee8be58ed21f1c1bf4be38f964c725f0c7cb29352f261318642975712940844b8ba60a076a5bfc2af24992d7e154813696b34a0c0e84b55a62a1db25a9d3af00cd2b3622f925e958701140374a9d90b21dba54cc31b06f92666131823b88be031a11bc23b0d9a08da4bec3c308c524fe19183bd06e5246e943857c9217098c06348dba56213b2466c0e3084a027a44ec32306e51c76047871d0411219ea44806690c71acc430c7af0609217e19483270ce121760b087ca90b71bc429786e4861f051c1874855819e00dc112885490b34edc3b6479da71a1e72187c0eb061d215603d935e8e6701ec399485380b2) (ReplayFast.packedGroup 6 0x32c2cf4eb580fa0204760929b1d7e01fc75b94191d6a523c76686651da1524637994908573096c15c54a98dde1a52937c6f524dd109e0248426a94f1bbc37354a38096028aa50c5a50df5527e03e807f1dad0fde4ce83f712015276230949b84ba031a806c1e903de4032768c5a50b96264a1fbc6791da21a8c30a88e50f3e01ec03f83f7045a06d44694ed18d461854312898d1dc63b42a4bc8490d19524e14182a2a9230bcc373548b8ba606dc30f8f7282171294085548980260deaa43c66d0b8d521618d837ea907038c050548188b63a2e12e863e8df73a2c37d45538332154aa3fc6f10dd1448e27d9122a87347b48fc8609238145168a28df90c3a36428a2c6190c2e361a891c5090a0e2c12843d123228941fe83f9087224d505e28684b6a49f0e74a2a4c5b8ac2170a41ad24f10692086927904d1042414257ccc5b1a82041457c524fa872505a6abcd5b249e355a7dcc02d1f7151f606f8e12a8f30ecc29d84729cf3037c73c54778086043a0e6c1a103994b4627f92d0a8eb19c442f94738ad200a21f4c31d07fe0fa2a37c5b527291d060d387409f73032c7dc8062a8db1b9417f4aa7a8da51bc54b81b9154d51be0da81b7157d51b653f8a8d03762a0231ec021021918ee31d80c50c79506e12480dd283551ae1d284110072034421e831b274e1efc9ba87b50fb20d1c266846ca8d34dd41bd546783124a3c0c354658c3a15daa31c71b0eba0702a2ec5110975516e24784a6a8b313ec24884a6a8af1b6c91b92baa85f064ca174fb581e23cd2395cfb50a850ae615c872aa4e350443b99270a0ff052c0a1907ea8ab51541d483af2439515690683b52421514e0a580cd0121514639887429c2300d40668e10a89f19ac25d544d8a2212f2a09c39b282551261128092a88b15842c644ab8fc612aaa21c78f0521510679a848aa87f1a34966828ca87b0e748f7543b87664782a1cc3a1073a0e8c91354378332214a9c4c24d271150d643293f2a8671d6c3be5431844a4e5aa17c1e9276550ae24a8f6c84030804319488189f62202991d32327d550a62888e50a84b19341465417a82e0ecc1da921ea82f486c1db921ca8270e5481e540f8aba185c2bc540d8ac2163a810c1e92041502e2fc85f70ac2164aa01c787052150062888f32a7ff0e5c8ed4e11829638427a3c4950a223d1a9fcc6810db54fde16e92cea7eb0c7c1f453f1908e4fb63c3828a9fe706e43b14fcfa65a1a427e6cfcd1f9e051c7f94fcd8296050c7e64e118122384408453e9a3ae40b29f3c70527d54f96280853e9d1700640038e8aa7c700cc03293e186924f7e3da870ca3af0e741d491d6a7bb1c2c994837a9d273a4c04853d98c4a1b429eac1011fd939fe18d8e7ea7a34c6c14553cf8f6a0d1a9e4c6410b914f1e3d7886ca7830b3c18953bfa5fa4faa9ddc6250b294ee62b085c6a76b1c443e1839d06f6002403242e782b60b9a9d9c24710a51bee37d81dca763086c10a93ab85064ea616882c6a74f0c6c1c9837aa74b064c12a81dc816f0df405b81dc96a711b45a987d8a74700840128027246212e29d0c7b70f9d4e76944838ca72b117c1c6533f883e4ce619283f4a62f092c067937ca4f7126419986709deb007c0864553849a0782137c0810c12066413781dd0aa61da2137c26f04121dd42a9c7a50c6109be13793170c6111fe1b5804f0b250f7e0bc83439dda1a42081c6830c9619cc3788e4510b614bc16b826302064db41a185bb07c233c44958cbd19aa18dc0638cf3040a330c2678ef5199611fc2a9816515b2287c28483de9deb192c32385070c324cfa4bad39d0ce10f8617c8e4487bf03fc18284a90fca1eaa1a1c4f70a1e0be43148ccb19c64e546794205a4761532081c683040a040c70042059c8a216c08193a104c60b5c297864d0c96191c33986371bae267c5a3813105661e543cb87990fca1d3c3fd86b309e60814286850f1b723644206840902a6129c0b284cf0a9e48ec6b0420587b61854722885b04c6267c063852f0de208146c8847f0aa63aa493c4205881a3bd40a94203830a11fc2a94103a742391442d82630c520b5c29786830c9a192c32386490ce64ce4286850f27524e949d1863724f625d44bc89771af2031c30c80c90d66215c3d1879910061f9c15882b30c1a08141018129025a0f841ef937d00360d0c08184aca4f7143c9d2864d0c8e49ec9d586cf0d960aa49ca813112b20acc06387970f321d3c35986171b0e4e9c2a780e3047a09040e2821aa74f143c9d2850d275205940a880ff274d4e8e6e993951b194ce642d852f0de24ce422a854ca67316ec722864d0ce6191c16b93a124f6216c13186290a5e1bc4354864b0c7e4e8c9d8808311ce25e44b2939512b2153473a847b066e252426784a70fc222dc3c89338a7631bc4297854d1c8a216c13180c70a5e1bc49d6c0e90aa14eae60e939518094ea66d093951add4e9e52b939514854e96594939516194e8e044936f2962159c24c80c7053a11fc33885530d8a3aa474e53a189ee16ec9cd539d88b60ccc1fa45bb8a5e216c72286f10d52153414e84950cfe131c25a85bb24c14e6e9cd84fb09fe2c729cdcda10a122ca29cac6470c920f8c30c879f103218327bdc2cf1ef531e663c93951382040458b539581fa04145244c79940a2afc07f8c78a727079c01180c6a723))))) (q (q (q (ReplayFast.packedGroup 6 0x186430d8c04ac13135c39554ada95a13bab03c46b1ac13e062af862b1f024992b02cdd70c363072b01ce090c3630caa8ec48f0cb25472b00c27b051557fe0da828aabfb15942b0939cabf7186c61255f984c2171aa87c6232a1d5476a8e84baabef4a0c0e455f58ac256aa6edc6a10d4a376aaf9c1272be30a0c17c82c6abdf0a0c17c82c4ab071a94ac155ed82ea57240ab55eb8316435aaf4c2250521579e6c88621185d579628285031615578e1b284b4abc30c941fc55df8dde1b92aeec495098d576e6fc861f185d576636584b4a9ab53543238653264d575e1b29428abab4fccae9d249108e195c9f655d18c9a4f42ae7c8350d2157360788f32ab9705c40a855c98cf21d343a892a90d66194c14655c7a6363dcaa62c505298956ae35595aaab5b06d4ad655c5837606e45ad55858a325612ae1c5690ce157060dd81b916c956feadf8dcb09fe2cdaadfc4f90a0a2caaadec741058956c633595b0ab774a4c163825b042956e6adc8abd09fe3212adcc4f90a0a2aeaa6ac67329a956de3398ec4ab6b186c60c55b395c613e457255b183c6172a76dc6731db556be1d883ab073e4832ad6c6812a5556ae1418f16aa7701441b854d5aa761de432694d4ab534aec0d988349b1f1a043418d8e9d6f0cdc0788eb6ab4f06d45da4eb7aada3adaad2d5a5161e140c59b55a58a1614146c155a1ab42140c2828b08ab47142c54555a19afa142c597559fab3e36142858b38ab3f140c2828b10ab3b5674634850b157956762818505156d566e635850b157d5666029804f09753c9e96781271e4d565e33d86ab050619c2a70d4e104295656aca84f909fe2c52acacd9b0a0a2c4aac9c2830599491e30b924726f5564630f87a0a6774cec40d55898a125622ac7d28726f556363e987c4ab17040425454e18aca5382abfc78f2afd562627d85011645561e341953aab0b18ac34286daab07124494c558186823d32abfc64d051555f6080950caaf704fc949557981fe283aabbc65f0b854d5e33c9356aaeb211c07e9402aae74bfc2575547aa8e206a763cec70c193c7e2ca858f06d23c7aab8c1b916ad55be0db8b6caadb4c6c148556b8d421a04a9d472b82f21caaab4c7ab0e72049294cc6772531559e7be8290aacb542c14755638116055aab0c7e90e7a0482aafc389098d55760ba816f1405510ea2186b2aab31e7c40c9558aab706ec14855598abe18ac3064bd18c3618645e85557859e0a0c17682c6a48b491411655558996554e082950caaa35544aa98b030a062c52aa9c5050a1635a2aa8c5070a021424583554f80960272aa6c17510c5552640d881d0f1e1f9caa4828eaa97132ca86d3792a19552632c84acaa8f1f9c25752cda59a1a2a860d0c121ae0514839554583723dcaaa1c08b048155063c6878f0fce1acc32884acaa7f0be4374553da95a12b2a9dc6791d8954e635582831f2954de9029203072247faa9ac3cf008e0f5a430c86110d9389e09f8e26aa671a8c2ae86172a634a1c2bc54c79202531c4c64ef18d563bc2a97c6a90ce12ef62f085d5177954b60ba816f14b954ae41a92baaa53176c57e5527a6de113c21b4a2994522b9a51cca391a9a136c52e4a3989aa136451c4ebb82ea271251dcd4f09b228ea3cac7950d023aeaa92c6730cea327aa91c6ef0dd15486a058594aa3f0084089551d81e20a3223ec47d018d546e33d86f50da11a3e080868e9d73185c75c551986664dbaa83c6a30abe1a0c41f9506aa2f1a9c951c67925454abe16e93f3255e341aa8ac7e7103553669f592cd27e521aea6c886aaa27132c2678d50aa2319ac263550f86b64d4aa86d2bb295f211c3c387e3295d542e32c84a8aa1303a424553f1a7e21a42979c2f125e5534635094d0aa0f211c34654258f421de442392a9284a1a32a82c45b2a0749ec9b7550185ae049c9d454ff82ea055aa22c5e728893d667ac84aca9fb18ac6ae54fb80de0f42a7cc62b1bd153de3158db4a9eb041408089caa9e718ac6514835a806211a410c835104153c60828b26a9df041408089b4a9db014c0e754eb81ba2f82a74c0ff0d1d539e01081cea9cb1234348486590ca4aeaa71c55f0c56184aa70c1a10b25537e1ad8592a9bb0da4a6dc1c70b25536642493f2a9af2d2c0828dbea9ab4aa414654d38ce619dc64054d18f42211c9f9482785ba209aa67c6a10f42211c9b554cd908e1a2a514c1711451532e25794c9a5fa0a4279ec6751e79531e33c8f3ca98b05d40a854c3899252eaa5fc179136152f60d38259043552ee082817521a152e60ba8d30a8fb185c6f14ee7a8fa14d429d8ee6a96b185c6d84f3d8d46185c79e54af895252b632c828c9e7b157479e54ab8d421a04762548fa7f61a4261fc6a70d4630faa3ecee50a723edaa3cc4c909963182a29c6a119531a8c6545449899613345065447993a185c6534b5381ae2d4a1efc4d907bd3a462218e908eab03343aa410b807a042aa0cc0d728f14ed606b93b4a62f01ec98b541381ba09e29c2c24f288d1556225855497df07c45f7471d848a1c72927c465249d4a9e041947ca4a700dca24524b8746504a453c4fb114d3c5e33f93849da3173c9294cf581a233d2766c6f1254d3b0627c8f169097093c425484181b6210241ec0d9107920e60168838906f19cc41b43e988760fa275fc03528a53ade30b924a8b3f) (q (ReplayFast.packedGroup 6 0x1894a278592a76b10f49da54138496504a9c2c15f2709585e28796168c1b185c30655958c2e596aac4d5892b29537631394dca6f7185c9bd4f318c463cc2929c0cf24a55b0631296d0aa4b1a84b6044318cf25492217c4310d9610ba9b9c03b073e0c6c2b984a5069549b62d2926d26e6077ab7bc3a9006601923b2c7650e22018c00381dcadeb011496455e984521de495495e8ab2319d4ac856f389fa1de22ddc50d0b755bc60b792b8addf010c03856ed8c721b9ab75c10527d55ba6028836ea7b703a49ed56e7a5a25b9695593ea9ddb3bb434652b989fe124407f84a925724b42b71c2f5018d3df67be96b2adc305d4282853eadbf382430c8d96adbb011c03a53cb817a4f2ab6dc083011210d2b6cc2ad09d2246204fc0df013d560e2b183570b19251e27d8507129d221627d958290fb221426a84d910f9221644284db128d5b5e999870cadab124425656d38a2a154276ecedd0a02141c69b56d18aca07142c756cf817a063a45ec8bd0a4d5b3613e96caad831a943538ce6a6970d5c24b84ba998f4d2c66d84fd198d3326310861b19914d2e27c850319891e263268788a2fb07f46835179810a021c94948dda69645e2439c873117e018446e509981125b02846d08d043e089484c508da11a08848be56cb85ba0aca100c01504021812b64c5010a855b1e15382a2ad8b07fc158530d80a6163245ed30d117a08843194cf5807233d2b61c1a104315b061928028a99f19cca6756bf87f2158c1928592ad7b096c10d420183a60802b5dd36f00295ae619883f48e0b1c14145483fa06607bc8cf44e78f2620fc27382b2a9a719e4a6956b784be079a715cf632c82131a3a3c0eb1c561d1c9c256b588ba0e32b59c2dd06095ac6b548670ad4700bc03256098a065822802d6a3200a07bc8b9508584fa4212b57c1b50ec55ab605e82fea37f460410f91bead570e6c1da902cad530a1401448cd809a2332b53c0bd017e1912a83c6732a0d407e0f881fb203d5a9613081e69a7f5a9451984d91a7d5a9626984cb146d48de3409236ac97472490582ad229909be12a826ea8af1a04a2b4d538a0611ac2a14a659aa62994b258daaad4707d40f49016ad4340d40f791a2ad3f09f49f8569d898e5a6e33782a2ad33474c181915ead2f0b74158569582024342089c05102255a4e05f818e866b126419a569191f64fca64cc68d27e63262b47c1f103f6405ab46cc6f08d6317a435c86b27f10afe09382bf17fe13c2b45d68b099e134c4f2568b97ee136c4f455d583765752b44c2251f7118362ae860cacbb116cb2e45d18ba23812b43c5db0bba2e4ab42c38907a95a0e3408dde9b7b1a843518dbcad03368427e8d6e9a770d0469d5571837655c2730c6f11cc154fe297953eaadf55bc5e95647ac8e215ab3fd3c70db959f637a92d8ac2f1bd499e4d3b867e34ea17dc2fb2c2e0b12b3dc4cb1b61585635184fd2c295746ae88578acf319c4a39c56728e559de1a984baaceb1964277567181e259c2793c847108a1fdc91a8f2709dd59ce2658c7e90cb1a044325671866e12f2adec2f92b792d660298b58acdf0e241e7566d81ba11bab35d2b1102d59a626c8a4eaccf0664938c24524e1599606e824b272d183e0fe86290c1d598eb238784acc30d0419f8d3891b7236c40955bd850656f4a49565fab462e5ab2ec089018d53e6a7c8df29d6f394475b8f32aa1713340808779257a1f94a8555dbabb6186c30b8c26acb71574307565989f21e82ac7c6a32b1d4f460db89cea16f4f4485b56578d4a1a8c6e74dd78d4a1a8c6eb4f7d9efa0a32b2ac6ef294e594e23086e888fb11dc23e56518b9a52a2b27c0e500ed54ce33a95328e8b1aac3a2564d8bda52a291bd2bb246e1b72b25c4d71a89577e31485152bbd38ce12e8e328e5719dc266872aa95719cca555649893219c2b23d2b109dd4bfe35286a31aed229e08092ff114d58262359608ac8b4d942c6564386c61642956c2f12559383635086a31c19590622c83f4ac7f1584b1b563d8202229ab1dc38907ad1dbe0ca801b0ede5042abec4d32af958e62b08590ac6f0e242e14c6d89de2ffe28a86e89017202c95d4bd997b2188430c8c0e97b335b430d8bfe97a32f446368bd8902f124440b563585da524ab19c491247d58c600f802706dd58be2608670ac5b192c94c52f18cfa4bc276ecd350a0634fa6edc6a31bb53b1676e878f0516194c3268ec4a5431244950562bac0a1e826a9cd5314c958a66dc861b1821367e35286a31b3d589e94d84c6ac4b2edc2f08d50a8f351646464d53899a13446a94c998d06329262ccdcb092236aa62bcc5718c232642648c8098af3164a3c84d518ad316662c84cf18ed29965328a3f09922942952c083011202ec06192a4a457489c8b8853924555876b0e82c499171a943518c8aac472dcc2f08c5eac43175c65152258ce6523a903c5190c560f8c9124c6d8c4231b28b3c4952a5d458e8b192070a76459a8b1c5370a6a458ab0fd165240a14e4904561d850e00a2b0dc56503614ab6164808725594af633c92bcac330b5c3744dd98d4a1a8c6ec4edd90a23b72a93d52708694ab637982f1255a0b24b0bc25d0dcd1d1616287450ce1585642b92b1247d584e1b29338ac23584430c861b1811584661886211b29583e705861b1869583632584f2ac17388c24555e7abce) (ReplayFast.packedGroup 6 0x186428587a0a36317748d857818a0a140458b4cdb99b613fc27d8ad099b72b4c2848cd088eb1aa423a4ad595aa336c2828ad295ab13fc27c8ad49b9b2cb42828dccab6756cc28284ff1a2d5876168802904225872a6dc62506d6536abb9c565038a3cc2b3fc2dd2cfe5acabb6c28101ee0a32b99c5050f41571616e96fb2d65569e1a0937aaadf396c7d9839d1f2d4fb69f686570af554d626283d097af2dbc64981b717ad3086ae295a718414f6e32b828a9e4f19f433d85f09e0b0f042fc4ed5ae660192714c67d0cf617e2251d3290fd5120636486bd0cf6128c08c84811daa31f415344818946120479384d30cfa1b2433f86c51c520b945d68f0518f2090433e867f154e03f4ab74f0581ca01dc78293da9c531204251811b1c763c9c26984d90cf60a9c33f9535157231d409f95571c5204c461c55358cfe19f463c867b054e54d436380fd15122c54bc18b21027e5d6caab8ad0a7b701bc5d680471df93c161728bad1cde3c341e683c51e0a51ac77f4f27af025db2251c4a30cf629e2251ca0b0cfe293c2678a3d0996298c08284a3093e1294bc395350902198c36493db2ee614544d689cb137a5d6c9f98f2713655e1e33e867f18f15dce36386bd0cc2131cbb9854caf0b0fbcb8555f98c3e57e29edc6c71d9b391442d8e619cc23b3413193da840b081406357839c8a216c7308ecd05ea4f6abc0c67b09a6040407f8ac6aeff064cbbec24703b93ebe9cc8ebe9dbf3b9c7d78edeaef74ca43d95779887a49a6934970a9f5f14dc29d8faeaeef107c1ba4af987aa0f5c57c9775884a3a92bb9c3bb07823e12749c0d12e16101474956f781ae5bdaac7c6172b1d5dc6023889c840b14b41024da79b4e1364525576d8cf619fc6408a5101fa2c7a52fc4cb09a6297aaf1cb1f02022b1aa9ac67f10f1327e26584d314c52cfe4e48b1f099a2cda240c4812ed619f433d8a91020a3de2240d76b0cfa19ec24085dd1ef2040453c4481aed619f433d8481099e37f2240d76b0cfa19ec2408c9f020a2cfa57cc0e301be0f5a240d76b0996120457c83892edd2be633e867f15f1120633e8d590cc2131c2e6867d0cbe54d424084532eda578cbb7c67d0cf6173a240c4811bc55db633f8879018d54d6363867d0d7a0f5ca9a92750aae378abb5c67d0cfe5dac6d8867b0cfe17746df576b8cfe2e82b84c03d2e114bee06e92faaeb706e4b48433186624dba9a7c629269d57e60dd95d09e9b3d34a6655e3abf2170a65bc01f196d50ce02480a2a3675d6c79951b1837257428bbc62525d1424e312858ea0431444af15011a1264084808509383de07d48bb400fa36246cc007909284ff09fc14641bf81aa09140ca8031043e07d41399433037d060629c8180aed3091467748558606092442a55d58d02187caea53f98a324fe2bb3c6cb0d9e08f29d0c31d07d64e841a4409f8082027ab5dd6bb064a0052bb2c4951e665d8eb9f84b491b713ec248855d068251941f188daaec33cd4286975b80a212d2890c461292941e6bad912120f14a5e11280cf252d5d7e3118594aebb021c12e93daaeb7052c83c54a1889652829f0c033063a102c9f097598196019ababc15b01b651c2b29c63b2ca618fabaac25d04355d4eba9918303d2468aba9c1f703e245ca9d6c6f32dc61ba290cd3ad0a9946d633b85090f4146be90c91af0b3246d290cc59d0b364862ba8c02100e55d2e83690bd028a434283cd083028641e2890c1472241173e2e7974b17955d3e5e08b7503762d92ba6c1b5036e327a2e7d74d177e173c5e1574d8bae17746fb574b9bfa174c70257498bbe37f2a31c037044a518c929574783f601aaba2c03100c95d0e016808eae8313f4594573f80a20432b9ec29900295cee0d78212ae73069c2db81e6ae6f1a1c2fc531984924c62b9ad2830b1d148e96e8522ae671c443de84dcae630c7c221837cae5f00b4032572d8a1a155a999c05300520d5c99952fb84964beca0943e5832a087c1f2572ba5ce155ab94c7bb0e3d5c9e02281cf039218942c6561f8dea155a8b1d1632c3d5c96021810cae47166c9d287690fe6178a533c0130032214a518ca671a4e28c40b88af094cf5c8c59c816f14cd5c8e0bc81751395387e1cc8e1eae43186c318571f864a5902ac6d58d0c615c7626985092b6d574e95592d0aba3574c32495d0aba7574c346571b820a5c66284950c8173014c05c81d0ae2f10ec237533380a60742606c5670716171a400c80113da132c4f4480189b2134c60645258a4a04e49998800ae2b19cc28594d0a91f19cc285948eac4f4a04b13509980a642627b3c41d1ecd4c8637a8694a56b4ad4277400580fa00040029320ae2716942cd91e48f632f143b5c6191731082e7448451098d003e304824b088e101400782210012001c1f582090ee61f42007c4050442182412580dd088e003c04987170ed61ec4105813107d951ee02b947aae23021c0418237117d5c3e22493a6ae1b10f49d3419d81ce0672b85c443063e0dea397c0eb02b204e2185c02f0e5d0c1e18583070da15c2618d83932e0f12941a356fbadf61ea2b82c2d717fd5c0e06a8066ae031edc1a456ff8a02552ab7ed2ab02a14b0696093eaa78f4f1cb5956fb8f265be613e82b2ada30e5c90a5287a50e5192a8ec7870d4e09f437f87a109ee54727d0cfa100cd1c1e383868aacb7))) (q (ReplayFast.packedGroup 6 0x409c13a8599073610f402d801307021f149ba87cd0fa61f649be85e50c6a5c84b36847305c2147c281883aa04f16641cd843d0efe408e9ba8380a03f3f2c80cc3a120d9405679696f8a02317a4312940aa0170ef4a374397872e40fc1ce9212872f0e441cb904a9fd71a8c7f54a6594ca34fe69f9513200f136c26a8a46a00726ec4df84cb1391400626984d91b493fde83c93369feb2e9416e8b769fe307ec0fa918a989b12fc0d44bd389963134265810515c92a5e4b28a5293d327a45e98aa102022a5a5e9c0fd01fe2f4a4f4c9e9135e04144f04feb8d4a1a9c6704fdba47a44127eccfd9221e102c8354fd988220ffc8344fd586363e2a4d5c46713563d5a190c67d06413f4e21e853b073211ca7e8c02107193f3602983749efb032c94e4f11809a19f433f8f109e7f0ffc71386090fae52cc1f54f11864a5dda713c3ff2e2d2c6612a81f32949275e0dc89ac93a7035c1d9847328be01924d5c4811d3d266e2408fba932f197cb1b4995a80e11ba4c8c24f17c1263e20e83f29317270c58c810115812626b4796a092cb53d4abc8ac892a325544a8495f89223c44276495592aa05e40b88a8292ab2e340b78a8a92a3275c4e981751359251e4a38fef03de43aa4a3c1fb03e23f8a498d011128e07ec498494f81ce5bba4a5c4a5072628ca4a3c1f7202124ae1ce839120812496023807292330e9c90d49138c325852475c17525a1003e00789028457188c11548e782de1e8c3a7815091b307fc46c48e3922607fc4aa48d98112020c0438085011a425c83b83e30262249246ad07f2e9522fe07e94d4845714441b296da801f003c00e888b11b208ac26c8989116f043479a422b91aa08ac4bc84ff116d08ae00789790d4a08ac3c2878d0f1e1e443a788511e1626ac34b892b04fa25e444588b702624b44159817105ae39144c4422b803a021c04293eb05220a3449581b304f6193416588e72b6e043411588be91b3222c4b284d302025c6445b48d5911603f445b48a18a1a3cfa439c6a50d4e2462438c87112a213e44a7487189fa140c4b5484b928e257c27e894a8f3b0d7c728400f934e235400780c3004a007401185cd10964e74a54853110e2388c3ce48718182173400e80231096030ca5486950dee021c36188d51c4e0bfc05d818d0c8614c40878879114221cc518887103ce01bc0fd901f1fe21b647f3484b8b9a212c465c6950d825d92439c089010a432c86990b52db2433a425c84b11aa007408788791142236405d818d0046173443981c911d64c72439c01d017601c40418087046e232c4398221117d228605d818d010e4204863886f114205e445848cb810e020c11b80851fba3f7c465930b1f9523661c4800e91ab173499089a6918b0bcc72248c38a0a5532460c27d1ef922462e683a328a9003e00781fb11a9223e0b780fd218521c604280872b26230c00e88c1021a21c4462888f0176021c042816f01fa061c85a90c7055a432a425c5cd26bd07462219340825b4dd4b854129825204b498f400f91b207442e689a726421734425935f0186030431f802303ce02ec041801d010e003c48f97670a2206340e4811511962244471491f8c46262a007c0230182079c06180bb09122654007891f2045262e952835b2db525ce48c81ff12e524e61419178801f021c49c8089235e020c042859b0b32003c89849399272166c2cc9190927347142ce9192923f167482448e1810e021414182ca91b307442e68c5b134e1734bc448918106021c04288d911c21674814900b11223faa470c083010e021480a90011fc622461118fcd112123667ed859d1fa5232e04180871faa088410f8fd0917f020c043905f043e416a43dd05b0ae641923cec63b0f3907460e8884b81760074037479d932a256404489ab1312267c90389788d2f021c04282f92b2507460e8887b2f1a22fcbc5859d0da60304041801d010e008c04285cd0d2e079c0e79001202a3fdc7e9819504460a6480c93850f3a212a45fc0c1003a008c4c581e7119e073c47e81b91261074643d80c10b9a074445f8997133624849af82ff12760b74060801d0046079c46781cf203207b480348bf83a221ecbc685cd0b3a22fc2e988d70182008c9af82ff03ce23644618ff5203122fe0608023131e264448f935f05fe24e416e81e72031074643d978d018200740438023010a0a0c16581d11fb2167445f88e11196079c80048bfaf1a167400e802303a221ec2e980c10046079c46088bf037640027ecc01d0046021c042828305960744060898b11fa238c0dd81e7119e24c60f89000923b05140bf487b8b9a5e3c43d80c301820a849e4487baf1e21ec4d34911a6ea0df2487c7c72ead23ae361869490f7021404395930b9a4d7c05d801d0046073c7ec89311fea247c461887b11d6243c2ef81b9122259f448e818f02f23fe27fac01d0046073c043808505ba24e44778ff5118924c600e8023039e021c0428991126223644848ff583723fd27ecc01d0046073c04380831fb2409c80382232e2207dc8034ff59fea0ab480142c9810e021416882c8af1f59444d34fd59faa0894801578d810600740438023039e402c11b80831fb6021c814822303ee22fabc5c98f0ba6235abc4c0c3018252a43204f1f8c463c7a41ac5dd037220d49f957878c461632a27c51106ca513c79857838d46) (q (ReplayFast.packedGroup 6 0x41841e2807700ea02fc2618295004216c2173c2e720ca179602383cb00e9178e1cf90590a7641b2173c31b072210f45c587a520c2016c1cf90590532418c1bd87c326ea50b49be82e700fa409a21cc43d07222a62009c39f20b210f4230906f163214e45f74007a0ce02fc82e800720b6178c83981d500263f2c8388e5900ed001e123805b0f4a10e42f2907308b61184834906f01020c7c58c932502ba41641cf8fcb2e161f143e393050e2a001a533c3ad20d9275601880c903ea019a463c247275e4edc9a04643933211ca317c3a1075a419c83284511c99115e22b906d20e2165c31780e71f9611548308ccf053641740f7824720b2266408e93851f3a01aa22bc62f01ce3f2c838845520c2333c14d905d03de02f482c89990c861b4c463906d023a01ac389878113aa0f041e3906720ca20f48318dd520de299c0ae853708ad231e9c2906c8c5f1154838935f20da41c48308e191cce3f2c1238059199e41644cc8455023a4e1403587110e261d643c088c7078e41940198eb1107a418c063862f010a056482b462f88aa031c3178023268d3ac61319336918f266422a848b118e14cc063826320c6056c7584e1988aa386482e81ef238a3f2a667c455073e03a47e58ccf03de4d7e82e8e1984c216dc9c94ccfa0da266422a975d1c32417c3858ccf20ba09849af4e19873e3f2c07484551cd239949c28067005600cc018906520b60a541e38589288238629c2c3ad0742419483385b51c994d7e2db863ea0170c8c80551918282415a758c3030305299e224906707824642011c023003a0094044800f20d241c422190670b6a0f049ce43839d62299c1c14007800e019a9a0c1ef247a001e00381daa66f20f48315131a94a51ec8988597006641c47269064a63f4ea43a082cca62b116c9b7530b8532418a952d45f17dd4a7629a843f13a541e60ae9078a4b30a14ad895c2a47b07bcb81520787fa0fca8e2c1e903e2416c3929070a35f034c08e8064a3271f7c42047a581ae036c3d24e1d872238728c8c44920ce1134222907320d20caca37513183e609543e6510f835e086a70ac417090d266606c80d50f4b41641cf8fca84f3092c13c4457ae1e14a43e087c2814f003c0638fb10486097c82f905d00fe06644cc81dd01aa4ecc3b480a70f4a0ed470a906b0c12115c834510581ae51ea869c43b063a0faa84bc26108be18fa72cc39f20b2036c1e5906d20ca3f4c5f3c43d0fb24dd49d3439f92fa0e7a43dc3c32ea24962237c7690f8e52121cfd05d17ce41cc1cf906708de41c40f880e500ee2eb41c783bf20b621ecb914be7a0ba11bc83881f1073e419c84b905f175a416c11b821f16c50e7e237907103e241b472c906b25ce419418d839f0b3a091c5d6905b03262f9a237d0d308de419a869c3c52c9d425e22f80e52103021ca4d4999801e16742cd9067133241ca137c44704dd147e0ad851ea0ff091413ac21f04e941e621f9460a0930f142dc8f89071940a60ad82490f95409e82b82a90281408e03f824f26f93e7698a81de989b217c7ce4b8b84860914123824b20be4174b9c90728bc707a40c9824708b641a458c85e32e152d760d581a720be06cc05f80e501ce08dc10f8b8b078a0efc838859110f607dc5ae4b8b834e417c10f906d20d6416429d80271cd239941c68c4d0b72153c83881f716b511be237905d048e0394738906d20ca2eb403b905b079a064c0f4906b2e1a178e5c587c488df11bc83982610b6e079c00f927488df039403780e51ce24194225802100ee41b41c783cd274e41ac9ba80dd0fb211bc23983fd1fb214d42f14e67879a01da731c0d700cd39662e680e506f2119472c83cf00ed3966023927497df03742394b19873241b24bec29b20c10e062258380866311641984853852e41823f9c3bf12491cfe03f94368c5f01fc040905f20d2113c7d845e58b4a112c06e81d51f962eb483690591fa60e6415cd0230fb1075606e825503de0e74a50419d81b2057415c40a7814e166c0f893890ed21e940ce8609253641a20cec2d70b3607c400782471c2a18bc21c844b08821134223906720d641bc83481d50332417c12d8e89033a41647e5873f03bd0756195859b0c5207c42e6824703aa07742f28fcb24b254642e245e58ed21fcc2f292cf10da1ebc9db877f04f20c1439fc769266a1fcc38585e52e8e047443242b98b3607c415c807f00fa004482f905717de0b0412d821d042d0ae6123805910a650bc9cb81910332416c10e905f05723e0c39f82bd2b751f362cd87cd1631115e22b859b03e23ec482f819927122fbc99a821f0e16416c1f9841720ca3a0c4be8fca907720ec8314be1898a41ba41dc29920c11f3600180111cb115560ac813f20ad147e15090628027092c06e843d00b60e6c813851f282607ec0f881f71f96418482e905b175a0a5c82c906302b615547c5831900260c7ca0d8be120d214e41fe85e3ac8241ba2aad0270a3e504c0fb905b03f63f2c8308bad20b207c482e829720c6056c06e824b04ee087421e805b26ea4df403f874120bd147e28f81fb03e207dc7e5906120ba416c5d6829720b20c0c831451fa04e16641cd824b01ba10f402d8e631cce09d441d837d0f8a4dd43e687d30fb2178c2f285550c6a5c84b3684730a06564442b886910063d4c9be82e10a3e4b3a41dc24b01ba) (ReplayFast.packedGroup 6 0x4ca415c897d20ba091c0098fcb03de4cd4835843d06f600640ed402380263f2c4be905d03de001c06480bb1cd23994011906f098241b41d089d500ce416c01982e7250631348324023848e004c7e581ef000e1124011815d20b248e458c82752682002472e87688047001c06480131f96015c1c1851f20d60e74659800304e9001e053906b0046001c833897d20ba004c7e584c520da41bc1d98535118e1f6432141d580660ea473140a78046001c833897d20ba091c0098fcb03de266402b8451014e115c00780c704ba417c03f81d526fa1cfc9d785971d06498483241d5814e001c833845108ae003c06382630c69029e003906708a2004c7e5897d20ba07bc05386351f62417c0ea88590f9d075613c800720ce11441068597071a0c640ea906920e6029c31a8fb120be1824011882907d508360ea906920e6001c833845104f2029c31a8fb120be18244be905d0332008c12380131f9607bc9c48761271a52cc10682a9090e0ff41f681332321029e0ea906901021bec4be905d048e26640ea90690102004c7e5802320e6001c833845103de44c405390710b2e18bc83646fb804625f482e824700263f2c0f789990e01029e0ea9069010241cc003906708a2008c4be905d048e004c7e581ef1332166c05387010c6b1dec831427983aa41a40409073000e419c228802312fa417412380131f9607bc4cc838f0782231c89890710efe20cc2cd80a704f218d4170906283ab41cc011800720ce25f482e824700263f2c0f7899903aa418c37d8f63071e0f0483887cd0ef713140b1906e8df7001c833838912fa001c833907303aa418c011905d048e004c7e581ef13321314836906f02c61bec83883b70f991bee003906709860cac2288e691cca16c4173c29520c10756003906708a2008c0098fcb12fa41740f78fb1014e417c83883c11ec6165c173938920ca4cd4019870b14ce48f2011c00720ce004c7e5897d20ba07bc7348e6509861314836906f087e1134222906b20e641a422b802306564d641db825d20be1db499a870b247a3a0c01590652d5251d4930400783aa25f482e800720d6147c12380131f9607bc4cc90190df5178e22782e68a3f169428f41d588860754834451f8b3a115c83941d5800e41ac0098fcb26b24064003906b12fa417412380131f9607bc4cc94a120e6115c12e859d20be4e243b493350f8e1c2c1bf80092479001e1bc897d20ba004c7e581ef03aa001c839851f2102417a28fc97d20ba066421e80131f960e744be905d048e07bc0ed8769266a1c2c91e80091cb90e7e01881f500ce1c4c3c0907e85cf0f1c70a42b98026407a13ac39d1cc50676bc2806680270ae428f859704ea419c0ce907305ce41c4007801320d6115497380c720ca098412e83950636417482f81f117ca4e22009c2b90a3e165c13a9067033a41cc1739071001e10f41cd839f04c2031c22d801320d21f6418f89108573147c173907101ce41ac13a9067073610f42cb85e305722fba28fc27520ce0b9c838851f20ba1dec07381f120d6178c5c5477b8a3e0e7e82e8275033a41cc1739071001e07c41cf80c708aa001c835439f85ce41c40f8827520ce16740ce9073073e416412e826320be418c3bd93888f07011c037451f833a41cc1cf905904c24a34b5292ef0a3e417c00f905b00de01fc13a906700b60b9c83880c901ce41ac122821f03ee10f49cb4275833a41cc13a87831076416c3d2905d16ba5a923d2c2e70f4a41c241dc78305ce41c413a80bd25de41743d2c1f10f4a1f743c0883a8f4b1e0c1739071033a41cc13a80e720d6266422f839f20b220f41c6838f10822f823c1c2e720e20674839827501ce41ac4cc800f0b2e170482e824703e21e943bf8783276e1f7c0ee81910326416c0228029107b0c8c195906520d20e9c71347a5833a41cc17390710b8241740f8883a84eb0674839845f05ce41c40078275018d1dee9db877f107909d61cf9059033a41cc131906304ba417c173907104c241740f8883d10b21dfa0cec2e720e2003c0ce85970b36166482e9067251a417c3bd906b0f4a110413a905b008a067c9778029017a0c64191832b0f8a4194834838f1e7d09d61739071033a1664833859b20ba165c13a80bd16ba079a13ac2e720e206742cb859920ce1dec83584410f4a166c82e928d20be09441cf90590f8a0e3c836853b08e61f743c081f704e91f160398f891fa11dee073887a833b1dec835819d20ce112c173907125ce41941ca831b06fa1f1498288d120ba0954173907103e2077a468c8d113260674833844b05ce41c43bd906b25ce41941ca831b06fa1f1c02d839f20b24a3482f82510a3e2664a3848d18c520b9c0ce897d0b91214e125937c8ef741b40ce906705ce41c41cd87a508960e7c82c82b91fa506761739071001e06740f881f720ba416c022819f00520c8c1979726833b067482e839f20b2214c831815b0606234483584410ef5234607383c300ed1dee83588d311a24bea0cec24b073e4164262906f02ba067483189990ef620f20cec44d05ce41c41cf819d20b11dee02c82e720e2003c3bf877b276e3abc0ee93a520d2064482d832b008a00a241dc39f20b220f441d4b8b848e10f41cd859d17de1f649ba93b71c2d0b9e173906b15330f342aac0e700ed0b9e1cf90590aaa39a473282e720ce)))) (q (q (ReplayFast.packedGroup 6 0x1a0495d88470f0e369c3008cdb26822b42300c6812576211c3c9878704fa0b749f587951f7e4bec158923702021f3c09981770a42138c12581951146139cab586011cd151569f5816f2ba53be618287a90f561e1c4248ef8a8833244b788a0ea77f4efc4405437aa1a50c608089c6a85f1b3c36486bb0d861b3490c94670aa1506e28481052b923e72a09d3eb02de5bf29fed3fd2bc603fc07e8c80a7fb29444e4810514194fde07e8a968f131e24b6553f58a06142c59a53e9819a024a9efc1752d654f6686a81fb1fbd42de13e81b9216d4a8e284810525454f0e0b788c0a7671334a5d53a5a6ca4d4a9cecdf1099a36fa9cbc0cf0e6536166c28b1120de35ca3cac7952d99209e0dc88269f7f3efc785538badca3e729c2c10514494d7e08289b499f72b7466c906f19f54d06a86933da67a2b4408089b2a67b041407e8a16a66f3354992cad9020a3102690ca6b0c2e29d2530c253049e463a515ca2b1a422ccc0b78a60a62b298c5168175138d4c2e6f894b916952b7e4db8adf02f22bda960d2c127ed4c160a196b2a5fb4bf414752fb85ba2192687cae7020a343a96dcb3d193a36c4aa98dfca55b198c334866f221d4a86a948b3ca52f19b4334866f035e52f4baa85c4a4db2bdc96d8b06923b056448e501f8c3a407a628c17918a10cce19993149fa7036c7e9495f89f6257a495c39b125549ae2ee975aa4931104b364ee98a123ba275ec5051d7949160f7926aa473110c9fa50d387fe434a731c3b51cc5387621e8e1ca12f14cc41e45c18b82425a90dc5112ced22f699888bca41b032cb9751c5805a5d627b3c44f1ecd1cbe0a1872e8407143c1015191892a5d828bfc6a90cca18ec2e3845f2536525400a514f81c65dd2273c6a709cd196e33b865aa2630b4c12050b78c2e42da762c6791d8944862209664a13719dcaa0425584aa49b23a3c15f0e8d38ce17a8e3284df01641374e9181aa3a42100c6ab0401423e287933ca1030b3c956507f8ac657f2839c4fb254141c614295c2a0df1424aaa42038df2080a836c1cb039e0684bb3506b81c23a92834c6730cf2323a65cc3bb1971419e02792c8923b033448e506584425d0a831c0cf2861398e01881f91cc53f5612e8ed28df70e547ea43978df60e5c1d08399072640f237dc6fb20c60eb41d29042a0c748341d9903a8df71bec9075061a7d2478275dc50f0c4611ec1ad842c945728ac0b8817915d528ae75d8a2a9e9b140c1a084cb1e99392626c94e525ad3146b598c511c912756280962d13a9417e2b685f0a0bb19ccb99505b8f8e10e20d8c1e3036141662878474a0af13fc0989646a09f1584798502782de5aca80fc5072b01210633b8840a0330e24aee4ffb81fe1c1a7fcc67329a13f2e3138ef09f9319f49ec4fbf98a25aca37dc6fb24353a5e0d285831d2d3e76082850902a115e62bc931b1cc93e266ef813116993d8e702862b1c113c3e22a848a9da307a494b4eb19a2a04145784d418cea19dc6a04eaf8ad2086a741c511096939a603f93c29ccb09f41474e5d8cee3c3a194c4951e6612d4028837106520c9414c8295002a3c5a667c67327f90bc61788cce9c9b06e472647098d0209f43b188fb0e0a1e1429b87089cb300e41a397290121393633c879f0d6620143c793db0af1048e02b81229c93136478548fb91f63c2a713c5010cf2542a70cc4d51e15385eb308d43067a35ba371c6e32241385608c8baa9bab03f40808ae09b4f1d8c14880fd02022b426abc35b2ebd333e379831094974b3c43487930fee59d415940a7888e029a4c5c98b149603fc0828a069497292c07e8c7a996703840504be58df24e2a251c4490a6e0dec25184dc81531efc386837b015201921a5c1f90ae601a49ef834a97c3113c1fa430b81d60c2a5dec4451f91074604081d08c9f1de43278576971716342b1952696bb187430c8dfa96333c8c9684a6781c2297e024809c8ba328c40c5915e8047008c2e885db177917462e88dfc90b306e442c829093ab132c76d4999933207d40f48ffa93333fe40f7914e92fb011403a491186660fe2469c34128c90d9e1b3945c91a3193c92448c78ac217a4b21487b8c96191c2848f0e90b34c6c2bd45678ace0e2c2e1483d907a5a0a42ac627046e090436782d1291a10ca420c5091081214e05f852f26da061c2a7484181fe3c3a41ec1031b9120ee07f8101157920ce41980ff02022b12419cb1d01fa31fa3e7c7cf162603f463a47cf81fe040455d47cd94be369a3d2c08908b2031a106c20d211e087c84d477b8d7e1b34188476588f649ca39fcd790c3a3742380d04f20a61b6481c46fb872e0ea482244af8a1204149df84ae8c871884046850b248918d61ac944c8c5f18942c9451f81c6026a22bc66d05450fb621f81630f950b9e20f95e085730364429427982962152106c225044245fa0eec0db1c91029e18e8fbe8047355c7688d628027067c6264007a0da25f482e824700263f2c0f780070192008c1d983b720d648e483880a720b218bc3ac811d0b2e1d92011c02320ce1314837906d00263f2c4be905d000e032446387570fb2029c835843f0a6a11ca053c02320ce1314837906d00263f2c00380c901d2416408e815d0a6e060c83083032615008e4be905d048e004c7e581ef00461c2c99493350572029c28f81dd00320dfa053c0230e16) (q (ReplayFast.packedGroup 6 0x31fc6d08b1d026221020a4c12f158a05bcb5987a90e9603fc0b792d1191904be16e86cf0d8604044608165023a155c54c82991fcd017e1688ad905a21b0c36782d3243214bc67c82d1188204d435082d10d8604bc367800526425d940a482d3243214b466d85cd0d9a017c1178233034a094c2198b83143e332c11a8f6b19da187472642538d861b3cbb2814902224c843008a991706287c0b7888f03ea3f7a0d2c12f034a49ba11accd509a2330a02fc6c3025e49bc16986cf00be486429681a58d921aec14a950282d706940e7405f826a04bc99086c324de0b4416986cf043a05ac11a86010aa20b7c54c84c52eca0a6c0888a1f02de433c86290cd1fbe431c86b90cb088e0164129819904aa017c30482e11cd1180671b9218846b1b3433c86a10d860b4416986cf0aae061c070823724f206cc148878f280a3cd466d86b302e733cc30c8cca82d71b4c0b5854d0aae14b49de864082d71b4c22a8641017a090c9de82611cce180450f816f1fbe431c86281ef03321db49c79410825f0b4c153945d0d861b3c1698005243214b429782d1028204d436486bb0d9a087408888ad029242e44518fe500ae04bc2ab90f928ce035cb5680e121e6001c0af8249005a05ac74e90f6825f015c03e82d1115a05240888547219205cc0b78145142e288450c8007099e04bc9848233046a453c87b90ed21ba43d418e8195007e07d47d048a382220b440a081492172228c4978041000e0514864492f8d9e1b0c2ab80e700dd22b64d98ad109a62b6a451c6cf0d921aec36680e528cd226e3679764826b1b3cbb28134912f20f4a1f4135826a50ba43cc131020a4e2a432d6c12c8904d600282d105a6145429781411a320444a9286c3026a32d46248ae1144a04c413e84ff01fa210468984db02ee0a3495e8cfd02ca1e143c6908f25621d3c68284f1081a0552420c0fd0d9e1b0c990817702ca04742ab8a991fb904d65768cbd092213ec09a41d18262074209acc53026204d23fcc4ff026212440e8d66327d5059e0988a4a826b13bc0828f2b0ff104ae098817682530b4499b40f980a6162449f40f79a36315468a8eb1277d03ce03e84e9088a04d201dc0cb25ed0016a2e812b0da6001416886cf0d860874088942f0a5a0504262803b217a442c03e805b01e6155c46a90d1261208cc11a914f02b2444487790e1220e110c18f8245032a00fc06c812924e103ce02d82d1028242f416986cf0d921aec366821d277a151ca33927d1d520bfc88a80c91fda421c003843d005a057c124816b0e662104888403b85a2050408886d305a605243e78131229200ec0b293bd1d52219417f90868077016c16881490f9e04c443c814102220b4c36786c30aae23549848233046a038c0638243224e452c89f912b01b200ec0ca80f702ce03cc0e840f780b603dc4fd89ff02d203e40e840f780b6041407b8a2502d207423e7c7cf148a0414500486582920b7443280fd2709219662589fb257231220a4c149267a27e2420c3fd08224ce4883416b880a21920a4c0fd01fe30e2095c2d30d9e1b0c90c816b000a0b4416986cf0d8614bc0a0812b0aae0524420889714b604c444d942b02224fdc85e489ba29e5cfc46a489782de03f468d81310e0a42f2420c1490d9e04ac16881410a5e05ac00291270262296c07e860121a1052609582d10a5e05ac00282d31982288c0b780fd0e0a4342095c2d10a5e54940a0851502d6001416986cf0d921aec366821d02ca4ef42a3946705fe032407280e1029224bc5118ce701fa05dc09587051e6a44547f69087000e33640168249092221044af841310cb10ec3994705822212be8c8810c82ef13fc0a8874d0e924aa495894ac829314bc2a39525028209f40b2945d02224fdc88a8007217a5b9c0a48da3257a12bc209833724e635ea0b5c00505a20b4ca17852f18aa32445078c4502de4ae4a2e8c82800b0b4416986cf0d86001444a816b1cc22b220b5c6c315662ad436786cd02ee2b1c0b58601aeca04420b5cab3156a0b743698abb0d4a3cd455c867709f605ac2a685570a5a05949de8ea905fe5acc43190ab240a1ea420987e3156e4b54a2c41778d9e1b0c595416b95662ad416e86d313624c8493782992202486492e9165022e4d02002c2d105a61b3c361889b285e145400282d702d6219416f8ada82d71b3c361942f05a60b4444d80050a2a05ac97d81771e6a228c16fc29924dd05de36786c305a60b4444d86d3000a5ab40c385571e0e044424a8f6d229e501411b416b85a6271ca2e88ac800b0b44a1786c30d9e0b4c44d89c7043a1c142ab945d028214540888add0c022b4c565889719b62b4499e816b02ee12442549101217a257c26287e905be442c3c78443051a09fc002828103a118060888679115a0b7430091011146045c9909341953240e256ed16521a22b7416e8dd48e0b0b44a1785150d861aec36486cf05a6226c4e386cd043a05942a3946701ca517456e88ad04fa5acc16e95c511821e9c3829205207201f43e7923503ea015c09991210dc12b765698cdb15a24cf42489561095122b65718ae11baa4efa44dc8ad2682226c7308adc915b22b47308b2ca68348642979341164251768c888b6a43348640c38550a68325949df4e618a5e1b946d3ce610dd12cae7df92fb02ca5b4a451cb2b27fa2c7c9df8ada8c03) (ReplayFast.packedGroup 6 0xb4444d81070246001456a8235001a132c66a400d85a254340068ad0846b226c168800515aa048c08382d32a9632d20d2c1710241059e7119144801b05d477c82d705a21b0c0b3800d2a560a44340878d101a5b8428a86e919f10036a6a81751df209242b881f7034a4aec326828d0f1a1d3c406815102ae3b0cb70854302be10fc2099063001a518a0d2c847109e1d2c3c3880d02ae09fc2a1841328c5059e0ba8ef904925354168821d0d22573c423884f0e9620340a881572dc2150c0af8037019e10fc20989270e6504e630e8cca825f1ba440685152dc1048e56280052b720b4c083867305a21b0c09189f910ea21dc5008a0313f61a9c0988175298a2c643a487510e9e4ac440887ad27be0c1450782d705b60b6437485152dc213c42a084d5080610eca754123834a001464b8ac5000a56e40838c8d02e21364353867302624b4458c874d0e921d44424873925621e4440892bb0d22048c09292d70a86192c32683b501ae146c28b84f305660adc0408403132104a60728462820f04bc00281072b720b4c09486a70d9e1b3409c800f11f223bc47b88f3112a05d4265813105be0ac209cc12f000a041c094868705a20b4c09c8c570282062c199823502ce449c0b8817513f508d634382d3156a26c40bc82348563489434888470e961f8c3fb94591d6641cc19b840907b631546398ebd011610d209cc12f020e0ac409c87cf15750ac60028107025e0cccadc812905a631244ff817918a2136464182df025e041c7ba82b116d904e60028107025e0cccadc81290d0e0b4ca24813913f626c4170817528820b7c4e78f750bae05b45034139820e1a1c002812f06665124adc812905a603fc55a817905c22b2409c82de866731dc41d8a028563175c0b68c7a8273041c5408f750bae05b4560410781e21b3c79982d3020e34441698107020a2b8c248800517a60ac4ad9812904fa1a9c366813903660ccc2e68691108e1f8ca2c83370c5e1584575950715d10cce2ca940d0b1e0cdc57485590d06196a09cc2d3020e0414571800517a60ac42b695b302521a1c3b1878d0f1e1f9c42894590d224aec19b86010d0604e457442b1820e04a400282d30562126c5e981051a1e2a0c2ee81b92d3d0ac609782d3020e344212ac6830bae1a320cbc5e92819041e08380fd020a03c43678f33149d05ee6dc86191add041e36780f11e662c740028107166905b62f4817a829320243d4817904aa4b1a083c10709961a1c00282d705a6062c1539698820f2a4459484cb0a02126c0a4812904fa1a1c083876327e21e342ee85d70fce516419b8b4302731b349a992da820f041c09c8149071e04a413e81b902da07dc24884cb0a021a9c3489225108e213c3c987e30fee2034158945909da14f4207860308764e820b6c6c30a2a1b940d984cb09361a1c00282d105a605040c58c79054e45048af84e90a7247ac8f7833324aa18ba09cc0f1000a1b3c09c8f3302da2ce42658b2082db03c43678f3302520b740b684cb0e122a240cb85191625065e16e81f7286905b6340812905ba001407886cf1e6656240a4827d0ce622c4545926b165e05b49f985cd0bae05ec598416d8d4e211c42287930f4248d415886dd0bfe2cca09cc12904fa1a9c3398005043a04e40b688af16720b743408fbf25f63c2c91b852111f61e540ac884709c61e4c3d084e70562065c2fd824501b239a20bdc6cd2d824e920b6c129000a04e41708b4c827309f445488ab16462cb416e8fbf25f63c2c28e879502da05ec42380eb02721e4c9a19769056119062b0862e8c032bf42f08a9085c3146497d42df8d22213c40686c306860956b82853e84a717845454233adf60c120a4c0f10d0e001436781491e6629920a4c149046605e4129414984aa08cc094827d0d4e03c436786bb137a26dc27c82df138205244dd82e1131615844d692330bc2211c9f887e30366516419b862e85c312442ea950713890526437849509764d2c7a3836b13725aa497889c30292271216fc9b70bb6275c9f84255846605d4129c2d3000a062c3438235854e457a119c00514c6001407e8b3482531b3c0788f33025106961688c4082931864ac3413581e22b2c61b81051e6632d2097c6cf2b9904ae041823680bf1864637400580be04d400282d30d9e1b0c097945d0292069490c85150a5e04ac4e58b2109a62d3a095c12b14b6294c3fc8a0e825705bc09584d31bc221e4657412b990604ac6d141a5a85e14bc0a6c965152e2c8407e8c828293001409a805f025e51740a493fd285e145416e92cf10da1ebcb598119138e1f3c0a1814d1495059e09887ce8293017c09a82d3000a04bca2e86cf0d86052428a921882930b741198149034a27fc4d88a010a12059a0d2c4d3034a2ae20a4cc8f158e28340b7814884674b041198a5113922964284813109224ad4b664233a58223040b78b4a834b0b740b78149191e4f1c967414985ba04c49688749246a1e443c4412f8d9e5d9416886c30d9e0b4c0029219028214bc28a805f022204bc53d8f89169a32b44208dde825f0b44169800524de4c8402f8135029206940888833025e08be63f84d118bd04be09788c102de2c720d2ca4f1416295c4e3827d02625bac95f96ca82931b0c7b581491416295c4ed89c714d604c441341498d86044436792190282145493793210292))) (q (ReplayFast.packedGroup 6 0x88484541078ab606e408344158cfe38ba209d1f92e26468a207c833138e0414505440d888253aa204c221000d100e01780d3022e018a199c07f048a4df2170cf631c1d0ace91c94b72e15094ea6285051e4508ce28383412a8e234a0d2c1a51b12188461441a58c3e187460341778c3e1874602416d83723fcc2e995c68247145492841078ba615ea07bd0210cd63cc2002c00d02462d2c002800d024603dc17082d102ee33acadf86cf034a041c078816c834b372c09886c309360414b7587850f1a4ac43c8874f04a505de00681231bba05dc098800d024649fa0bbc2e102ee041424d80f702ea001400681232b7e19e416886c31f3a1d343a487510e9e4aa43f292b10f221eb418282d7034a1a9440b90730d66145411986e919f508ce73282b31dad0696b758ce482ef03dc0ba8005001a048c17082d105a61b3c0d281770316288415380fd219204340288e5082ef048c0068ddd05c203dc15b813102ea003409186cf0d8608ccae282d714fa1ba428a95cd02ed06960068dbf02471b0c16982d1000a0b8407b86cf2eca048c1998403043a56240d286cd149e05d443c8105092206940ba86a50cf210243c6878f0e9e1f9c3598157110212b404584c9066e105434a8f7d0316044450a8fdf153210da204c1050522062c08889d10372286c7b594c31425069607e82b719aa58f426687e90e7a069215bc0fd056d100e17080f70d9e5d94091800505a6062c08889c702f22c74266969486672ca436797651b42048c07b800505c20b4c08281750d9e5d940c5811121a2133452b4123800a1b3c16897652b1203dc170821d1b921b3cbb28ce9166a04c4091833301fa291a199d413148d048e0988491020a21e4b7581690f0a1e3495887910e9e1f9c75984ef2d9a3ba42568445081600e49f485290ffe1c5a07bc00505a6348c07b82d31a3103de36782d302460b4c17082d101ee32f45768135826221e4b7585372cd61e1207bc2d305a2001417080f70d9e04d40988aec826b04d444087e90e7a0cca07bd5b30d9e1b0c07b873706670ccc3f4878f29de4fac56581a514210cceb1e935f110103de248849b0f261f8c3fb888109de41cc09a851501ee5864b7c42e185a60b8462942df82e20b7a170c6cf05a25d940028ac51882325c6468c7f02ea282c16fc4cd25710b6e6258ab5026230da16cc6752b1d0adeb7288ea820f041c6e542b38922220440b8eb3095a132428b8603081215d401f93a084a75be4b6694c505ae37d46e58c5918d905b67998daa82475d946884107a7d61e343a792d102de298a006c00505a6041c091800d02da094c1598ae505b22a0a159c25302da048c00681070566135415b8fce85b34cb491942b78bc20b4c5c742b384a605b40068123020e00141698d1702620acc2f08b8c8567345cad982b70566136c51342b384fa1b0c9f582d90f0a192c958879109de5c1415942d9a59a4faa15bd4d91a4d094e0b68123001a09f43538107000a1b0c9f5878525621e4412982b705b25364a1f864b107a13fc09892bd05663b5c27784f305ae145430186e91bdd0b663618107024600340b68253056e00142f08bb6856f4fac3c387a90f1e21443c6880d0e9e135470c94c525865b8416b85150dd23e22129c123020e00349f5878f10a205b400282b72b12094c919954b1511094e1298b15099e1a4215bc123020e00349f5878f10a205b400282b704a61a4426d89be856f12540918107001a4fac3c788510f0e05b41c786c309aa386434892d3056e0b645a2814913850b6600785cd25421b2435d86cd2b0650342b081c72d610ade27c8b2882db048c0068107000a0b4c36786c302da0b6416d82df056e4fac3c387a915ea13e417092c7136d0b869f5878d101a0b5c16e8b010dd214541708adf0a7d0b8626c89b685bf4fac3c387a90f1a20343a7827d0d4e1b0c282817525864f7c47592bd05ae0b7c6a586e90a2a14fc26c8a3485bf1b3c3ce8e230e7d0b6e083812302da0b6400295892a9600349f5878d0e9e2c744758da085b305b40918107000a0b4cad9954b1a02344436782b79ca20d84158c10d1e6505b600282d305620adc67f82d3000a003449b8123020e05b468f868304fa0b4ca1f85d717190ade15880050246003408393eb0f1e214415b82d90262351c4b5816d1b8a09545d342d98246041c00693eb0f1e2144158800515ee22c40b68b3104aa2a2a15bc123020e00349f587850f224ac4158827d000a1b3c36182b32d9a0b5c16c82b715ee2ce43ce86e92b122c5428a924c85b300146e442b78246041c00693eb0f0a1e4413e82b305ae5b3476b878d0e9e4ac415886a7000a1b3c36184ff257a055404582d90f3a0adc2068eb309e22ffc6d642d99aaa1ba428a84f10c06353a15bc123020e00349f587850f2209f415982d72d9a4ac400286cf0d861e7415b8d691b0a124463642b78d9e1b341ad8b8b1cea17341ed960d287d0ac6091800d04fa1a9c083800505a61b0c1588d1d165e35346e184ff02624fac95e87850f1a4ac43c8874f05665b340aa82d71bca1ba428a84ef09e212442068da51c4635f2158c2b10c2e00146f642b18246003413e86a7020e001415895172b121254a1f883d09fe13f493642b18bba4af4ac482b115ee13fc6a342b19c46597a13fd25326ba4d4211ac67328490036168800519d2) (q (ReplayFast.packedGroup 6 0x316a4dbc5cd0906188ca0685612f0e014c0e489b727963c3a45ec8bd00292ffe00785cd26ca3c0c2c64bf7839222c49ad4bd78c32329a5d3c10d009e2e9a5e9d54f04792f3eb548f16975312545804ba7801e17342ca858f06d63c0a5c5d03321f6045c8af4b7f92fa5b742ca456786de3ce42b3838b27ae131a5b6c61907c655625a7c86d07a9292652e84cb14912cb62858d6a96575abc5d44b238a02141c5cb4b19817e14c2580c67f0ce21ae425b49138262244a57ad1b300512bae02184ba95d319fc91896b089db13b41e94ae585ee031a571c005047d2b8607e816f21912b7e11c85fb04792b76bc1893f16252a5e33f84b723664e0405996b0917f1b2c2ab487ba3220dc4a15474da0ce12ea2eec5092af9059e34381670b9d12ae07f887a82cf059c2ee8687001e17343a6887709562e84bb58495232250ac1a796a9005259e4a3981e310c345fc4db44ab82ce17742e6874d0d0e21dc54b8bcd0d02276c26984ab1ef11d360b385dd0d0e21dc5db89db09b21d345d08e230a3a2e64548861d117e3de23a6c1670bba1a1c4ed8bb70e9a3de236ec8610db912ae08092bb2a564c9c42385730cb212aa230d36d08c25242568c6a72b21059e34385cf0d0e21dc0b3800f0b9a0e2454b8a6b1bfe37443408b3d29d236c42868e5123220d3c014947314b52b2e8bf85c4952f0e24722852f2a220a842e341d189fe074253ec50909f62c9252dc1e30b8d296631c8637018d1d36280957c82cf059c6f141f982ea53143a6873903f604920b3cbbf167a14140b38c9d14b2296caab812714d6136407e817102a21d34954873903f1296e34382a694b3059c5038b3d193a2efc694817514d6062c07e90c9280a07dc8a84a518d421a8c6fd41679bc62cf4343887719da1a9c5288c9d04fa059c28292bd01fa29aa529d6a90b7d2946bc08b3d1b62555464e49e5893259e2347c681179e27945fb868f17f1292e2698ffa948f143c2ab49b189a626c2522c1af043128d633a911e944f0cdc0788f4089e74e442794a2183fe56524ffd6530dcd27e640988032b2915e62bc8a2315f915e651094a90b9a15e437789ff0d52270c6ac8c5f172627e47264a2389fe3522510cc5f1ac635644fd91b11725283624a967893ff270c5068cc31ab2354451e8afd18be141413e80fd13f64af24fcc61513f227fc16884148e8b1d143734a1b9436142c2828d3694372bdc2818af28dd751b43754a19817e061a50bca17143210141ff909e9433476420890a2942f42948f4840b23b528563d081489427354426c8a3c9423081c0e986ec941f4a0ca764a0d8b7615e2503c13f2aad15e66a185791ab2354462f8a3d138627ec7134a038a1e3b322bcc57914061bbca9f4a039ac6280c1f0857894072bf46a8906f18bd27fe30e8d3893f7185c6b049f98c3e2fea4ebc16f01fa4f9a4e8c627252124de2838341126e1924325933b28c9272e80f94cc91533fcc98d948a8d1313ec248810125fa562a12dc21b2eaa096c37345799a86272c45486891ab2352466189d117f6187c3778a3d18be04040dd86950b9a15e42ae8d6093a319ec169862720b22bf46a882df1479272e6a18cc31a92340462f8afd147a236e0b788789153350c6a488771ac6356427d89c31ac2185c66792250206544a344cd391a9235643448d611a8659441a083e311b6577c45446898d1234e24e4c4cb24491a266a191451a82270c6618d591a9235846b1855d07c612441a085072532563c4898f3d0d122dfa301c60310b527163418cce93871a8c6b049bd9a8a34ec6ad49b986a63a0a4dbc1e30b8926ce18d83468e0f191c32887069363040499149ad8c324c3a4c8c1e91c6908ce26980ff046525ae33f850d08e925962f6932092bf10f41bd472b8a021caa49fc6a52de524de30e8f4c925f18742ad928692571874667454d8a1a1532493c1f52039246633882c32e750bc616782f091f323e482696d1243923ee12d92ac91f3493c495904691ef330c2358cca91e7426c14686530cb23d62477c5ed06be1a5435f86c11ed107e609281f90521234e33f84b120cd22c62b2819f0b1d22b6202859e91534dec1bb860c914730845eb43dd9cf24f4c28783dc9137021406348958d7a1b1c2a6488f9eb621de43b96871ab217845df48779ac65d245e5486f90de3ccca0086cb281a0dc243ac005048121be1b9836f0c465032436c4ed12f921761ca89189083485c90f8391244d209e03d808120f920468b5841121111ffe29481408ff330d41368d328fd30b4416247c584da30ca3d6c43b080a11b4a038092897b143425e460fa46212ea2dec31b0b7916feb2480288b7b016c22593768a2f132c5d044ed808a01bc05e92ef0c1e067c27685b70b7a5c9a276c51709da16fa28bc04500de02f4977819f0a2e073a2dfc04500de02f4977860f033e16fcb9347958c4e1d923c4cb470c322c3239ec29b23e11c26192835b07e9196e22084728c1f01140cf806f01764d940e746038de2369a300c6cd0d7e185417c95ef0c1e1b9a2fdc04b039d15ee28195a28ae337cc7078cad20de3702104c199049a0822201c72f2dae100a2a0c6790a120414a214529827e0b32290d4f91bd914769fa8b0d0a3314146c045178bd2316a277c45b07e913b61e290490b72009c3e280bd03cd139e043949c89c701f442e4463a2f6) (ReplayFast.packedGroup 6 0x125c90d4d6b8cf254726b4c6792bd1359e1238ed09ab71a9c82b49d589962752327c6750c9d355602b93469a9f10ec79f434b80620d2a206c24b0819082e061820a8a4b058429248d18d5a2342185c11b0615353606c902883bb05740ee4d4b887a387a0c0c15d0301351e353928485930b24b0e4ae795ce27040bc8b2e957b52fc55e4d4589fe319a383c00d244a1c1c6cf4d41943a489269dc05106e934de7f592249a4f21c49124b499b6246d459e4a77899e136c5274a4b8ca21a8c6de8b49149629da68fcdcd09f213fc59c4a1d801a1a9c32386510d462b5c6698a4b1439346e68d8b2709fa2c2a68dc4ff0a1635da647d5e5191e142c6bf42cb83fa0b2a68bc35f285512ae33984ab2e3934564ce8f531319344e28a90189a1f52d46dc4c21a576211c3a5956304812fde610850b17ed33fe27f8d6699fb13e45834cfb99f62ae42838ab699f714242858c64963733ec58d8507161533ee284850b1ad933e6891968099d758fc9ad82611eb9339e2858b3c99b71b044ff4b81ace6325a596c6a70d462e02584cb09165933661f9925507a9332e6db84d314e52cb65968b16972f37ac26c8a72951f2a1c30c8a8e949340045244b21972e2c842838b10972f14242858d728af715ec5cb8505150d2c2628485071611330605e8188995f013c0144c9f8c3637ea58ac4d31629323eaf28b3298ef32bc2848c8e97a72f4c11c4c6d8a120414ab94bf99a72142c57e4bf597ea13f45fc4b0d98b65d045864c5b8a1613fc6bc4c51827e42022f0c5610bc130de26d84d514c5283633f8a0c91232244925903b074e410a1d1d6ab20620e8c8f04c21964a13f45844bf789fe35d25d3c67d0c464162101ce450a5e080cb714b4fa5021b924dbc3552f0d214e94682388e9b2d3c9dc45458a8a0c4a28bc18505a60c4a02fc05f194d059e0148f032c91003600681672c422dca0b3c74d02cd0e2e260928282cf588c006c167001a2e9c5fb800d0716003c28b8e4510b60bf491d88530c7d175e722885b05fa18fa28bcbf70a2e26dc2eb8c5097ef00343a6c167001e17342b083892772078c9b296392e4e0f52347ce010c323632006c68f07161aa40b3867d001e003424a90710e9a26c61ab8c208e9b15842e696390b1a45dc3a645e186ca5e1a006c38b02ce17845fb810109a65bfca8696250a0e3914462810305f226c40068cca8bc32e842f08d4297ef276c2f08a3c801b19f43119059001a0b5245fc6bf117d2b2e1418f80952f1894947486594ea186c4f946df8d46382a2b3cc9f2cd236a2276cc6f194e0f8c646438b871613b428681670cfa003c2e6879d092a464434790211eda15841ab96b12bc2005454b8297159513b62b385d709da36d42eb8ca314e2134c61b44ed8ace17841c581670dbe189443285e10716059c2768d43147a35945fd84d3020256b236fc56702ce17841c586df10cb13b462f46df82ce17342b085670bc20e2c36f84ed8b9a0e242768c5b277211e49c146df9a8628f46b284d302021a0443245678ace2dcc5d089db09a6040431d86df0222446a432d5a90b1d159e0b385cd0ac231b463b88650b16159cb42486598ee31b40b38561001e1734432935300a62fda65ac1e30b7d31de63b962317425c6c5484c6d82ce003c2e6940d2c721adc63688c706a25aa42b0867d001e17341c485bf03c64ee2657cb950a162a22647c507150d31b66368c779726133c5d04c6d82ce1734a0686230c2a588c5cc8bcd1742141cab54bff804e2ffa62cc5910b2a19acaec451798b2145c5db4c598bae1f3262bc62510c92c8ea028f448717059c1c5868f16462e9e1af8e511e8a1b2c5d34c519b6a30deb8d8b4296470e2c4db85d71bd22d0c651906f1b6926de59189b697ff0084974862517fd301605e8ea496ff1a0c70349b7936e2e82591cb230bae36d42808de896472edc2808ba094a748bc5b149b7976e2dccaaa8a9090c302f406284888d1f1a3c5c985d71ab91a3e2f085d517850e2e0b389b709da0e2a2b3c04500de21b49e585c489db158400785cd07124ee40f1936509da16421c5c38b02ce17342b09093038e1894b60800f0ace560c01445678716059c2e685612126071c312858d2d8219f4343800f16fe29942b3871906aa294a1c5c1670ac219f400785cd07164ba434784950e9a162c02993332d6222c4430474d8cfa003c2e6858d0d6e1b2c3a6468f871606ccb1181670ac21a1c2e68a650d1e4ee40f181c900a61634bc3861516463b12347c38b12fa1a1c532871925d2059c2b0867d001e1a3c02984c32d611a3e1c581670ac217342c686cd0d1e0a0c09f882c8d1f0e2c0b385610b9a5e1c591858d0c2a25f43438a650e32588c33995250ef24aa426181b32c024bc21c5c1670ac2003c2e6858f2c721adc1c583571e2e0a14610438b82ce1734b1c96dd0ac2163c31189b70d0e29941c58c5b277220849e58741251642343478bfc8717059c2b085cd0b1e188c59196390d0e29941c5836f009a059c2b0867d0b9a163c35b9639066e1854a558c0525e2123c6ed92991b81301614192972a4a56dc3258c0496473b742f08b23174130862b0836b15d13016a55908d253230524dbc1670ac2003c2e689b70c4a21942e685612126071c312858d2d82003c2418355005126de2e68167180a26dca878489279658fa602c45108aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300a832c35f2081418ea3c8c7ea0c3041482bd379295e1a2a825c651244941260828234a08f132c68650438a3a4892820c5e92c7140ce8c081f5206540ee31282409b2b35149124b879ff248943538b8698db31fc4408c8c98bb0b4c83583090c5e04fc33682c6942730dc509484b909640ea5b5cc9709aa317a543cc5d09aa325228cd2ff0a321e8253fc6730f42533c3518d949437270c50d9224894f1ac482084a70cb22dac6368a870c4229fa5b5cb6b0c422d42820cb570c422e5281ecd3909aa360281dc4f71d9940de323949697b3129c5ec94cf1b8140c6b9e8670a05f084411c50298472297c05e821a980b44c4602821a9b9729ec2698dc094ef372c53b84d31a8533ae2f48ceb2c753f662c08fd91e053b46af38d4096372c6c7688bd928b2300430c8c1a8957134c2554ff59fea2e224e5d59f14e508ce11984d30c92272a664ccc917d52ee644883d30af11f163e28bca93bb2ee44ee84cd1745216e42d92249fb3021c05d80c101864e4c03790289e573cac5e24c25978e30947ec967a835706ac78180c103cd40ae0439029801e020c81449c585ca2a64217485b938a1f32375c52f10b61baa7efcfdf2d3504ae043812aa053083449897109a8300346a046eb8de21bac2a74b5ba11a249c5ad501f808e49d4b954a9395262e6c0468b64a0072a344ec8e4917691f163e28d3093f327e4a075001827e56ea735c13f275103d69418e6a803703d400d4fe39fc62efa12dc6a9035e096a17ac6f305ea5bb258ad00309b22c527fdc0f11e8d3fce91d8556925f0d044974fe38c3a2e627f0d1b903d2462a768cbd90c42186ca2c8d7697c311ec5f04c25984a378a6c4ce090c2e37f24dec5cd1ec51bae50c93bd0c7e1baa4bdc0bb00e1256e6c489bc923719d448d48d99da2365a45cc9a1117224b4474895b11b225ea65bccb710be15aa0e9c20703a61b9a7efc4c105321ba27eecde30c3a36026f5d5270092147c04d842d017e546258dc6731db61a2c3b7cb1b2246211c424876e9abf2a7c9124275806209d2696c24f049a469a204c40921b529ce33994cf1db61a0c6c78a731a5a357cb048dea9fb70f2c25a4ccb938a3fe46654aef82f22bba605c6491ec52a8e551850909fe302a7eccc250c3e132c6084fbf986e4892551caa109f62a8a692c16f02a12bbe0b78aa4945f28bc6928aee978f2f1c6194c258c3e30927d0c1870aad3e76a9b8f9d23fa0e648fd4f9d87260e949004f899b8236cea7b8db890bb19249714841908256bc6d9921507324842420c84110ba484c1cd920e9b670e941c9921c9b133e246d9833b067e36227c4c33d067e35c27bac8e903fe24b2692c17102de34927b4ca430c3a29aa7b1c6752a61339635286a719c93d766e084cb1be53b5e9ce8a789da30d046df417782ee309c3108d86978f187c6fe49438112020c50b894297772f1c76e4acd959a2082296c52d0a9d2a5635c86b7002a5aec76b49df8bf23b4216fcba5170e2eec4ef8bb305be2a526fdcdfb26c13d6631d8de123f13ce60ac85229da321dc2724bc79da20dca47cd22311f247225d8cbb1178d3b7679c8edd076e0eac1d8903c90b7216c22a85d693cb27940144f4d9fb23f6c8814f3f9fc207a47f14f399dba3ce41d683a520993ce682083b3242927d6b458c1309a227d2795c617177d3be625a86cb0b252d6e53f8b5b1a1a2d9276ecedd1df20e9c1d490509df3412c1d792269d8b3b1477c439d873a405a791c05306e137866f08d609e3f14349474f0ba20a51ec06590a49e0f3c1c2cd859d23cd3c1e8cc859923493be68f1943d20650e768cc839d23393b7690b9213076a40fa493c92703d207bc8074927924e45d26fdc1ef1bf53b5e21b94b09da30c8c41048f98c1248b2448c89111f13ac6387865d07221b521d1c3a31d6133fe8308cff27fe40c2762cec520620e648164ec5874250ea75cc36509053ac681a91f1073a47925d8cb9b07c62ec274ec62728cd3786a7e8d648dc71b8c7ae854e88d711ac6cb4cffa3ae0e448154bcfa3ce46942ce91f8882b185420a95e693d73c0c5e7476f8ede33fc58149e793d613f44f34d459bc2142c6a24a9f953e142c27e8aa2953f2a7c27f8c009ccf399c28584fd15a5399e66284ff159d36766ce8abb09f62ae26cec50909fe31d253eca7d1b3a13fc58b4b0789fe13f45834e658af2318a730d6cd260a4faa246c4d51aa612349194e3782620baa327c68d108e212440a864e9c5f021c713c0830479195632a84ac9c3f0cec4e1460fa89e0d94bb981c70c1d08fe0438083047d2b7697290168edf186456e460d9ea6183475c82510edd3866baa88fb0dcd37ee81790370c1240926fad2e50481378655b84fd1575375656284ff19190a1e1688287042255ea6e6c62328165d7a6e5ca77147937161368c2e97e305c45f84dc38ac23c5a6d6c9871d8622d26d5c40f21f5369e0b78ae69a3b103c8644a25a9de37545124d0d8a0a4892682cd0507c63432207c40f1066293a3adc61b17e507063ad81c0957b557455e4cfd824e5312582ccfd16092b9e5768179166928a6573952d14523472105c0c50415369633c9782926f132c49b465b81ba196a6d1c0cb20c9234632388d09a97036c6a5418181b606026c2c9b71e3d35f62f4963e9aeb17a49ad49b78ac626da413c07d104d23ee15e88fa9ae7) (q (ReplayFast.packedGroup 6 0x579c34780050d061a3442385ad06be4b7c7a28ef90256158c4f585d1809209022d6c6730f1230dc81e978314750c9e2d68055064e14640508687001a1a44423863b0f3a13dc53f868f03160a9c2e891f50bfa457a345c6a3208516b602a83270a3202840068f450f3a03c436586cf09ee376c91295e70d1e1864341878914563082193c519001a0c9c34888470b5a147453f45ad8d22211491a868f1b3236443158d8127f235e2193c51901420034348884f101a161c50d85ad14620c9c4e545ad8d42147453945878c3235846f68a2b1aa51466a2e8054894f08d463143278d46354c6f743118a322c1216dcc4705b658cc62541878d4e1a8c6694055894e159c0508587094e0284006805506220c9a02ac00d0142129c2d68a770222189414188e10d16164c2ca8e6b05ae0bdc91d8f031b9650d428a95110a9e0f140c380e100a91a2e2d688e1094e29dc0028625047208449b244a78142003425383268bfb18ac51544a78d62129a2d6c0a1001a579c193c3272aa2216c32386530d46329c526943e864f0c9c2c3c3e10dd5151638392250a5b1a943518c8b29e2367a1bcc2dd19e10c9e6ed82ff0d021a0c5908b45194a41246db42ff8ce61a343b78cce84e34894323868b108e3b6c53f8e1f1b79088e50c852c830b031417f40a1830a0c9c1798823030a088c1af832705da0bcc0509525001a1514af38271108e3d1472880f109ee08d464c4223864e0bcc17680a1001a0de411186910d021a0c6c78847168a380c6d28ca48447554411145458c4a0b4c522823887cb1a349f98b7e864f0614193835f208202841f286f313fe330472886cf06250f96193818506be151482080a1001a0f94423854b8d1a4fcc3418b968a8b0614193835f208202842a286f313fe330418986cf0f3915160068691108e0f965038185064e0d7c050800d0cfa09c431282d3048208e4317866b0cca443c05e8cc114be0c4c360965a84e3549433982712b3a567c663857b18062a7a193c3270142159a193c0a12aa2061419381970c2a281c6a0432781420c9c379949108c2554431f8cc104ba0c4c7bd82d31da10c9e050800d064e55440bd805f2e3650da193ca1d0c8e0c9a138d5e70f4102860c28d17030a09c4179882304e20bb417980a1001a0de6a92831119f2332a138c1851a2e09c4462882303090c460bd805f09a6103c0b994d914f509c6462818501421be4006867d04e218941698241062639e483596bf1b96164c67c801527e615642a5884d07a2201c1bc8ff90d0205ec34784d30b5a16a44ed8a750bfa4032138c0a12bce003467c8ff91b9502860c28d170141088ea9284a71db5081e082878881431be40c2800d0cfa0c44179936d01421894169854525210286a4880a1208217a46289363040e088a050c2f30222524436986f9140e27fc0e98141017a0984050908d13d243bc8709101217a43a40f4827086231be400683e50c4a0b4c1888239048252f473c8719124e3f2427b8586948b18bc2b296bc8b0f5494193817b00be2a3c0828586943b33e419394cf14950f9600683e4904735f467588c7279601ba1f2cddb2bce0c9a13bc36b06ae27aa0c2c8230d0e061431282d30472090413b940d010e158480894db06ae3a94b5480bf29620f920c2c823030a1a1c50e887d140e12545228b5b8ac2065477c4a45aeca17dc3658c590b1e0dac7ec4a1da8ba208e53b818486231be431282d304820bb41888c5d06251dfe0d889b08b0f05ec82b805e894f05ec02f90612afa271a111c1112392462c8589119044627a2193ccf92449070eb18836f064e0c8ca9c94bd2eaa172a0cad6dd0ac219f4af0820113621df40d841858386158433e81850c4a0b4c11c82410c5e4c74752804d017e06541ab96132d520f9678b80150532208a0dfc6ab04222ba20cad63106de30141939538830b06fc0e18561032a1bcc50381d303621aa40c295e7001a1a1c34888470f0e0f944d895210d963fac24a8f17097609ec078828d1b290f964398d26837f06542dd8184832b00345039525032a579c82141958cfa070c5039525030a579c0ca86b70efa50ac00693630b0e08346af41958ac2164c1b588b6830b070c50395e70602003434381850de60bcca4881d3118a554450e81bf0d9a0c4c6598194837f1584a0685930b6e4d8cb6e8b5a830b281caf381852aa235020c2c67d0386281c1f286b70d96129cb1c877d030a1be408883010aae520c54c81be830b070c33e8a0707ca1adc3be8111060232cc0c28077037d06c614281b08efb08641038a4509864962253c111001a0cdcb1893630b0e5b742538219041a27a487181f51fdd0f960e18561140e5494af3800d0b260cdc1f28b211a81070e34381c304ef1894169823916ce09da0e1c00d0d0e17dc0e186f305e652444ff80bd04c209740508077041a24c45b141c3801a070c50395e72a4a410a0e1d45d03851d7617696bc84ef17dca9096c11809070e0068687022217dc2079118832b0444006856d211a27a400390e121de00dc0ca8245019e09dc3bf877d0eba4e340e18fcf28212d9e1768b1b850639aa1f2c68126d6211c3f18b1a837f003484689e91fda438487780d503ea06fc1f294d916cd300e0da9690970f188461a44a798ee1a445c388470fc6129a600d6071bd924fe49f850309f2300249fcc17127e) (ReplayFast.packedGroup 6 0x3405081d3095745148d88235020a2e520e9cb0b0c2e074c16c4407956e319465386a30c2e12ac4fe42db8246003416d86b10a8a33ea16dd3f3108e1f8c3c38ff90c2e329c6b681871615074e5678ab716061a9c11a84a52449061e08282910aea54f2091c123030e0be430e81d30a06142c16d959d23622a2a16dc4fd0a06187400686f1212e1b9c68d82db0d1a18a42ae84071d8d074e0c3861d001a192419b81d302460cf617c82831cd619fc17c8283092a394436086cf0e89074e32781d3001a1874afc91b10246061c17c828309b619cc324834116ae4ea43f4812703fa0cf41f08b9f0d463cf4359840b0ea2054c68283e302ea366a19ed1b11511074e67d861d001a074c3244187830e13f42858b28830f00340508187102618747fc86730c920cf47328ca9199e192c3418ca52032324428a9251194d061e006852f001a18747fc91b10c920d045d241238c3a048c0c388eb09fa399c9fa800d212e346c34692470aba161a475c1870246204e30e893e830f061c327c50b09fa141c58941878246003430e91b10ce619241a0818716ee333c3258b9f1512244c5ce42db9a3620f49234123801a02846538c3f02460b6c3278d450c3a003433982d9199e1acc9128337067a192c34187510af223ac2dd89431026321426c8a0091d730ec61e88139a264942327c61d0ce633ec16c8ccf0682192c61c8ab9122631d216dc61d0c9e14bc6a288ea8247329c61f861d001a136c0508ab52e2a142c62a82db1892187433982d9199e0cf432586830af2313c80c812318950b6e653800d2b4e204c95882da927f003449f48eb8d4e19cc7fc86490d662b2419b875128563d0464888eb1935250e3418ac1192a32247a088eb81e223aa49fc649144e08d2297c61d19f63fe429786488c9f2accb8a8c448c9319cc32786490c8e447a48cc5bb18e5243e5eb8c6a9213281426c8c928f5b1eb464e48e397ee08d611a86470ca650fa119cc9d18fe2b146378233141523460d68e18836315a40d8487d89f22c1a24bc497137102d696e80b490471a8c5b6474d8bd21d32279c4ff09e51c1e96e891881e70584079468f81b641e22bbc31d1a9d0d2e1d7834a873f03541cf44db801a136c05086730e0e208c7f1868f0af621f446888dd165a1e7c6679225046a201432480f10aee0cdc2528f41174123761798b1a91a34db428a8b6f150239244e7487da6da145480148238142208c8a291b109b61a3c9b68515192e2b147248a0a9047136c05088c52b42281c411887d0c8e48946f184d914d521f666786a719d9208e7ee936d0a2a2cf47248f688f5b1874637476f899e4182383c0a10e0e1a3c0bb876f23621dfeafc8b628edf56745b9817717b606dc138470781421a3c5038bbf014205dcad08c9d19da351c375c1b5184d1a3e46284db801a136a345cd8b14a237945a08b5d1a1a13645364587908e211419b8d6a89b71a2c2c384db0d1e46c45e6468f8c3a3662345c587014237fa2fec0a12289161e26d80a1228a161c2fe91b1173117f68d88ff90a162a422c3cd8719ce161a2d6cf692afa36c22c3c6810d4245146674545a36231dc7fc452f8682320a26dccad01421a1c7bc8ca727e6211c3398c6f2f062b12138c8d11816333a0e9c34118fd070e487837a832b098c18940a180aa065409585610c5e19f40e194db06ae5aa48b380a100aa06540e981c2837f1584317835729b61aac0df877e83a71584a6d862f06ae189409596bf2d5256ac6e180152d5a3a9499841c380aa15840ca862f0c4a065c33e8005048201340e18238832b01540e990650ac20654ad5827109b612545ad44db8b7621f2138c05503a641940ca800d0ac256acaf38feb04e10c9e67f894284e31a444238787109216ec19341958142003402a81d30d0e0a9caf381952bea376c24a8b5b010e020c43e8f3501e209c426d88dd12e613f447144db97ea136c4f342719ff208d4484419581421a1c02a800d0d22211c3c3884903a60a9caf385612b565494193942b032a5b74819808701064234b8841d380aa15140cb86cd0d961afc2f482710142003434382a7230656f40e991c1043e161c400852f2431161e34380a1054e003402a85870a8b29dc0068cf92bce1512138c055104609c22c3c5e923e509c60068a7719f209c228cc29f290d09c6af382710d22211c3f1904b17b1129e5c38c08864f19cc9128cc72b3a24fcb57857a862303443d64055864e01540068311094e14643ce8f450d9e13dc078813f2be23fac11a8ccf0d06328a28cc6a90b76003443e976504ee1b3c27b8f4101e204fcaf88feb046a333c3418a86894f0c4402a83270b760034af3805f0d1e0014341868d108e1e1c2d685191e890c4602a83270b760034253831100aa129c19385bb001a4fd42c3879d0d9e04fcaf88d368b0f0c9c00680550142129c2dd868b0316120c6478a2b244a30047704311a5fe19cc34892250622211a253c055064e003434888470f0e129c3ce8f4500be1b3c28cc0f127d604fcaf88172894f0034348884f101a1ac430a8055064e16ec05095e700be1a3c2c380050d061e246c08d09148605d407e8c20864f14641938055001a19cc2fe84a70f3a3d1427b80f11bb608d43d088471931129e006887d2eca1ae427b82771bb63d040788ff91f7e129a2fec055092a1464193800d0c2a))) (q (ReplayFast.packedGroup 6 0x4440c590c8965b0a0c34c86c3164304fc1634a89854a49ba46dc2a524de09f41528d5111b6350c4538d4891b7236c9a28d0091b706fc59042a598be28f41528b2d19850a9646d8561147a0a946808c5f151235440bc89ce95132d0446dc2a51a022e4c5448d5d037e317c33c8d65000a2d146a886f511b6330c6a486ab14e634e44118d60968b06fc6b28d5d0d0a0a946808a3d02f23784b3f8cc3166b0a0c14c8e6a939f06fc6b295ab1a8635240808973899a273a178c563160906fe62f8b3519860bc468083e1037d0bc615282f0837f28f46a881bf01fa2bf20dfc6ef166a330c5c981491a8606fc148878d0e9e2a244b98cfd15f906fe14182f90af225240d981b517f60b440df8eca8293140408084cd02922c2e3c387e316152d062f39320966b28f462f8b2d91b6354457e817101fa5b9c6a448dba4de236c1528d0091b728f462f88db0b762c865908d6491b7317c51e8d431a92236c57e4b2185ba275c57e41878fc61e1c8da8509030d2c4e07e81712dcd2c2e14686592b152c2600695d4936319f435589b105063952525ca4b1a512c1e60e826d175d25ee00e897a960b071c0e2802883e745a47ff81f322a92bee941909895e7034c03545bd80fe09442de4a8587221c6c3db9375063610e41a4859720bd26ce42f906683db07b4549401b85ca006c54280e723a60464879938113661a6a542c01b00de010c879811923a526ce1e285e523a642748e891cb28d6473200dc01b13660114436897d00de02f405f8a850bd60efca5493c8950b011403780e712fa17acb3749b39366173434a86f50dee2b9a4d9c01b0b2e0b944d985eb27020a6c5428af3023242ac0ec918495e7001c0ec90de950b469c08c90e69367006c2cb82e5215a461c0ec829b235107660c98d6703d25df200dc2e502ca076437a801b008a25f403780bb017a3fcc7b5906c8037076499081d90dea0b940b28a990bca153c52389b3270201dc03a80bf004204fc262829b07ea41ec7ce8a8515f62bcc00d8f4c936717b40b286f51532155c28682e528ee04fc83d8717154e461408c90de8e2f1b3c365824083b30a94573401b823242ac8d3805903b2075c01a814b00f6046490291ff082233d438d871703ba482426287b723fe3e7490189b30636006a581cb031ede4402581c119023a3f9a573cae702e2369c6914aff83e24552575c5e721252b86029804d048110ce041808908652b3e0068681199d208e27e88229593188ca6f4ac18df229ce33e8a72957f19e4a214ab7897e4a0a559c11121912a7e21d83ff10852a2e54589e304da27ca547cc1104da3442545c26d14592a261368bfa950f01dc54c80e52c3d2a06172824094ff5a4ca844a778d7e1a4c2ca4a738c46490251fcd0315fe28fc5708c6094bb015c02d902c80ab513c02a4a55801a20da518c0591461294e0388e7115d526867ba89a0949b24144d088e90cf242124cfc00f0112021ca1c89a092b3256430c899e94972efc1368c26948b294c3bc4a3b82ea5b224f3c9eb13ce3db20d8c211036128c60cc824d1cd1079e312928d03ce02f45e94a1da51a5adc1624a1b936e5b0401481c71b09280631281c7013244c24fec625038e0daca9049eb8c4a15940e2859293cf19aca6d923093c318f49d1442fa5ca10ba4e7cf55258a2202132c6f304c91536082854d256622024e6c3651b991d6e3ad8d2e939716342c780530b7d270633b867918fd0da61aa83692d5126e626183d092e70b44af8494398260414557493f837254ca497c26d17b5246665381b9123106de0db934916c506de0db81bb16e5246665381bb16c1244e11280068f2b1e544e681b913c1099617989ff19820992487d27b07f10c5e35f86cd062d242633a8507125d23ae66f83710971238e14182d110270bec17c89fe88d737c42358d628f5706bc11c479583764f423b9d4f3194d1d16bbd89b28d173abca5e85c686e7039c21b435d81320d743ca4025803a00941b996da8c9f50548e2464991f248ac6f6460d8b5a419a2fec5f91f7516b601394e68b0f072c26d454d826241ca104c77304110cc623d850f06b215347b684bd0aae0cc49e6842e8af70b4c37c92431ed915d62ba84f909fe2cd22bacdc90a0a2ca22aec6a10d4a2eca138c7ad04e1048e09182330142361a2a2c84710a21e1c3c987af1cc108ce09180a12cae151411985750bfa15ec050800d024656847fc868b0aba101c11a80fd14ba4b0c16b80f10ce6333c3258f330d821ba428a8a6924a229522aec123014256842ae457b801a048c0508f3501e2238a2bac00d0466048c0508abf2b36243c2ba8ca70d460034484948e8aeb16ec7fc8ca08abb00345978b250d4a489426c89c0846700340508123161231e42ae8235046515760508123161216b464e454589b602840918d288a5f001416a44ab87b6183216dd0290481074e1a084ac8247074c16d85fd024646c42bd893e8247048c63744078ce61ea43d590370f410b6e16d81d3024602848a289190b7614340068b11080e13fc6bd44078c9259c411a42db801a02848a28b0d1ff1074e091800d03a6554420382db0d46185c16c9225236208d42528b9485b70b6c5854407956e31946538c690d46185c82342db9ada41bc6bf41d385b6074c4258b2083a70b6c091800d0142101c0e984ab07c22c420e9c123080e) (q (ReplayFast.packedGroup 6 0x465c02985bc87d30fa42749267225d16f605d8323005116c68c7803b233a037c80b85b12346398c8b98231253d16c68d283fb007646742e6900b232e00cc1ff81d5063a434c1a481f513f1103601d919d234210fc206909101be03842d1901722a600ec8ce83fb01920e2c02b87d90faa4ebc0ee800300c9168e1fd803b17de4672206c07b007646748d0843f07f60324206915301ca405c02b802d0a4e466c19585b109c60fb489791950b464a9403345a3a02e00b41fd803b233a032405d9245200a16f4906870d0e2a4e643ef839b0cb6168a2decf131e2a130c8cf9067023643922d8c02d07f600ec8ce80c90e161f54033846d0cb649142d1c411234a402c8cb4527a02e00b402b807b0076467421f83fb019202f4202831108da2d4c10e82210faa40148c784e307da495c89782c1232910368d0815d00f600ec8ce843f07f6032420687cb0faa11b40b4c3fd080a05a2206c16507f600ec05d8f131e2a015c80b840d078a01b42a788c92ea60e1426192c8881b153c4a243fb8076467405f8f131e2a0e3c8cf83a507320ec48cb919923460c8c1fd84c30b610fee01d919d233e0e948cb83b3202e011c1cc9199064602ecb54416987e6466a01dc0c901c6039c8489017005a05a48d283fb081a019401d883f0a470eb41db83a1232e468c805919889d713148cc440d8e1a4e640b491a501ce405c0719091005a03a48a980c906aa023c0768da3043a103222dcf7d24a60874110840da2e610067ea918e87f7039c80b80e922a60e2e08e919e82d3467c06480e701c64244074915302d2465c80b802d075a46bc1c5870d273202f409f912f028a368c047918f043a3b4a1cdc0930442499c8c7438b8e1a4e648b9835501d905a612580e7202e015c0719091005a01ec074915301923c4c78a839b2332112c8cf83a1235e1c2c38687131a9a1f2c9cc8781232a05748d0838b22e603b41128169200a09ca1c5c0bb053a0e2c626439b898a039c80b80e922a6467c08e824b00ae038c848807b0192468429b844d02ba2f8c1aac145055b04fc89742098faa50620cdcead1d561b42099c9eb2d8217b4b1840b595ce4c52058c66529ba189405a89b70b1a0d6c058842525ca1c3c27281bf07621c62058c6bb016201cc05e819b047902c633286a909ca22f41ed929b082e4dbc058870f08b60e6c2e18de10e4502d635c86ab07fa189410e80b5297a04cc0e2858904625af4baa8e75086e512c1ed929b08ca1c9405893710cba148c2938723089600e42009396826702d496e8eb50d7619a433286670c4a2b341ad83551bea148c30282410d5652f43168059010e0ff410e82e7012e109400a86d70e1e10ec06e81e9048e04cc391946f1c261b54390831f177a0584a604133a2422ebc0998b82816b1aec1f886bb0c4a08f42c486a907fa087405a82ad26121c9492e80150cba148c31986d70e424d9c150831d177a3d8431687d10c120822156c0970c4a1ae42c496db0cca537410e842d07f61a7c037929b26e20f6c29186330e1e02c49a6862d0e4610f40cc845b121613ac156815f24e10fee35c85890c4a10b494d83db016a0fec150886d0cba148c31984eb1d6202c49a682ad02be16f21fdc6b90b121894216929b07b60ff46e386290cca172c9b892dd1d6a1aac29180b10c5a28d478d85a5270d02d604b866529ba02d403785a2816b189433294dd012e087451880b50d721624216929b07b6103434f937100de148c31984eb0e1e0fec058862d055a10f4b33469f8ebe21b4391440d8d721624216929b07b61034436865d0a4618cc2758eb107f602c415685bd9f8616f205ac6b90b1210b459682a11ec21ae42c4842d25361734332869f0d52199c2e5840d016a4f142ff85a325ca3f6c2f6908f2b123e2417089c929f1168e79c85a2965b098cb2e440d8d721624216929b26e24b7475a86650d52199c1fe86290b9602d451a92e51fb60e3c2f6908f1f12103417094f909963eb251aceb1081a1c3a518d3090e4a005429186330b461b5c9b3815901b21c8c1508609088e28c431648f38ea2550ca7f46778cee23ca42ec85d146925ce0b88972851f0a3caa4878d0afa19563f3865495fb034c5f14acd8cfa164c35b867095135a9c03b4a3d959a3b72511c5b704c24bba489c2a721f51026489840893f701fc71c49cf9e065e1a292c4e90a49250e4a18bdc937b26f4ba749c392622f2a4dec9bd2e9a57045ee49bd97825d346144949993e30aa3d3c4db176106fe0df8afc82cf19f40b342a583fa184a0dfcc5f137a06fc6b182a5024606cc5fc867313861e9c46dc6b32afe333a3d3c2a51a7218646b042a5837e358c4a482a51ab2236c6a18509020a41bc6a8850f137a3b346b293f3108e1e1c3f1953d05220cdc3d349bd837e00346b148db854a575c6ac47a783663732152c9fb037e358c2b685791aca00344e186811446333a0dfc7a715fa06fc1528d59147a317c07e816f17260c140dc9566837f0a946ac89c3037e330c62f8b930372236c6a189fb0a822bf246dc2a51ab2317c5c981b92b5615641528d59138635844fd8eb70d8213dc4de8694837f06fc6b282dd0f4f4b2c68042a5947a317c0df8d6511b6330c5448d51259634040bc82a505ae4b1c3d39235139e15846ae8de124c90a965448d5111b6330c9658d0102f20a945968d430202) (ReplayFast.packedGroup 6 0x46684884110072046402291730302468c2b9975324a6518c38d80192e0106060008077078a467ca35919882c31cdc0924119800201ba06fc4111cb1025e1c590170002467c08c846721c900ee03b800182c2454c000909101be405c01d8117012b0c54872403b8002424406f9017038646840b09153007646741fd8097231e0254118900515e6464c38a409780ae01fc122868e812b000484880df202e015c0e191a102c2454c0ae803b233a14e421f80970cda19bc06480bd1e2606b41098707057a44bc8ca807d06064c62000c1c3234205848a9803b233a14e421f83fb019201ec1f4846d0fae1f543ed93990eb2068c0c08091000207741348094834705841aa915282c3070c8d08097017e02f475490910346439418c87430656087411081d5231e44bc0b081ad0426051c0758b5e86570c6438d80bd017e3aa484880e5202e00b401d919d019239b44568093232e466c1fe93388633068c87280bd017e3aa484880e5202e0fec9d7920d0623046c8cf41a3817a02fc754909101ca405c01681c32342025c33783fb0076467405d8f131e2a04fc897816106220cac0d1906706320e6c4c481cf039215b42c4821d232e1044736972906910e6e04b80bd017e3aa4848807b01ca405c016803b233a070c8d0843f07f63c2c1248245232a23ec8c7432b817a02fc754909100f6039480b802d007646740e191a1087e0fec064900522e6471478582250e1a092c9cc91a5115a024c1cd919a862302f405f8ea92122039480b83fb007646740278051200a45cc8cb91c5044a505473642c3880a0c948cd41d5812e19b433780bd1e26087411082c2838700ec8ce81c3232e075418890172dee1c2c9948e1d09d50c4627581c3232e037c8488039007646742088e1d0f7e4e6418841d58386465c04b803b233a13148cc843d233e0a74a35919503aa42420e1c03b233a070c21e84ea85871c1c8c74209801a13820e1c1c3053a025a0e1c097232a075484881c322a60394124820902be44bc13ac2830281082680b802d00f6025c1fd80c928f6491480281a31f3d070e8ca8209202e011c12481d5212201ec04b83fb0076467405d84c523325aa402d8319038508260ad81d5212201ec04b83fb007646740648057005a467c29d811d235e1c2c38887cb0eb2298448e912f058605020eac3fb0076467406480df01c2405c8a9830302b6467c0ea80030411075629d811d0b4e46ba04bc03b233a025c13a909103aa465c1958f131e2a110421e843b234a46648cd84bf083e25d2195c2752122467c195901701c2454c08e803b233a14ec4e981d5232e0cac80b809701763c4c78a802f006243948b984c11365082602b8d4d041107568cf832b202e09d484880e122a6047404b84c503a909d68cf80970076467413a9197081a51ac275440d87d202f4195901707f6103213ac3e9017a0cac80b83fb04ea10367be821d044a08848b98ed3231d0fb621d919a84eb0fa405d80970656405c8cf803b233a3c4c78a811b21ca1314260885f20ce09d48cc43e9812e00ec8ce83fd080a10448cd971f232d0cae1959199098a025a195c0df2122467c04b803b233a0fa48cb83ed07fa101419543ed8076467421e80e522a6467c1fd8d4b0fb21f5c9ba939919620c4606f909101ca0c448a943e981ca454c06f9091007646742088be71a950cce38d93751c3909d68b98275282a494a195d71f23350c4606483550121075606f901723320fec064803300ca1c2c01d919d2652387204bc03b233a46840ea809684cf46840eac535233d025e01d919d234210fc1fd81d52332025c84883e922a6039480b802d0656466c20285270622099c5a9432b81ca405c016832b0076467421f83fb01920ccc2368b530fae40149cc859f043a088420043338076467405f83fd08220cca1f4c07b00b600ec8ce83fb0d1e0cac01d919d087e0fec1248245232a463c2d187d90fae4dd49cc83e92e16466a1f4c03b233a032405e839b24a645cc0d08ed32eaa087416085b101290e6e1fe841109de0c948cb4333a672465a195d1a500f6016c01d919d087e0fec06480bf1e263c54125865b0d1e1f643eb87d522a64ebc9cc83ed09c6039413a9195225e405c293802d23360e6c1fe8411232e5ae457d409783aa46648d080972342466c18f80e122a6057402d803b233a10fc1fd80c90656463ca3483328657466c06f803b233a02f4195827504623b4a13ad017200a09d48b9432b863e00ec8ce843f07f64f7204bc03b233a10fc1fd80c9012e1c2c38a93290fbe0cac236865b06320ff427791a4812f00ec8ce843f07f6025c5f7432b87f600ec8ce843f06f5025e070915300b600ec8ce843f07f61f643ea9375012e52240ee4097817e52c4122918f0496469406f90170076025c8ce41d5807646748d0843f081a0fa48cd832b0b7a424406f9017049609142d191a5231e1f6427793af012f025c20f8fd5232e40140ea45bda34200ec8ce843f0b7a1c7c3ef85a28b7b468420683e923360cac05d85bd202e03948a9824b048a46948c784ef07fa494c75f917321ca068465745bd87d2466c01d919d087e0cac1fd824b0b4646943ec84ef275e0ff48e282670b3d16c60a2912e87d300ec8ce843f0b461f643eb93af0f6e52cc9cc803b233a09241258245232a463c2d89091080a494c8b981a107d2)))) (q (q (ReplayFast.packedGroup 6 0x1f643f782088347126c8cf80010a6614ec0d1915287d346748cc843d01be467c1ec820b0012439401a809084170e64105919887b3467c06f919d0012439401a80950002466c20283d9202e0fa41c7892487d3037c04a800921ca00d48ce919f233610141ec901700023a4c3f9919887b30ecc04b40dfa33a465c06f83a5233d037e8ce9197012a002487280df233d0cce1998cf481bf33d438d873101a212945d5801701bd0ef6903809682ff10f400490e5006a0e64048840523360ff406880950a763f4c3ed875902fe0574b2091a08427405c8b98095200a5a22105c3f3071e000420b892504d1077600490e5028603ac04a919f175604b20c7c15900024d640ee91a5012a03640bf919f24aa465c00490e501d602545d585370e5a468499484c5031e46620eec09504c646540b4c0d90e0504b692a919680735bdca2f8a9e8013002401c942b022101ae01991ae801301ac8ce80092332467c9739017074201ac8ce92e7202e453c8488051012a483438887bd025a126c08a412da33e00e4299809509b901ae0049199233e0254000839900d61f649d7812d233605a4848920d08ce405a0b4c41f14bd01ae004919900d6547c8cf8399087a119402880390a660254105901701ae0ef4236909107fa4834b7483750e220f5c3de858902461382096d19f073204b2035d199233e0e6421e80390a6600040358325092e466c752909101a20772035c4b1093646648cf8399087a00e4299809509ba1fac3f793290fb25c2c8cd84c708b2590499f83fd21220344236400980a2000400483d9202d002601c8009233a0eec9378113096201ac810821280d70eec2288001090d0026004909102d202548cf83b3241a1c543ef870d2732032c01c853308da110422d91a48013467c04a800125ea297c8a7841f07fa46748cd843b07d2405c06b83b3077a1f643eb93af29665d14032806b22e6002411883eb1312402c6fd43e980a200041ecc3bf00e50ef68a7919d0002297c8cf80390a66035c1d98354876302541c783bf077a405c8d180d706aa1f649d7968f00d50e6e1d6919e87174b9c80b435587fa107c1f6846c86570eec92f4269a33a405c1d9919e812f48340658e408073025c13480010072107452f40398072405c105c00108cd063e22593a6807309a404b844f031e00e47e2838f21220254906870d273200048b98489021f0ff49294097812e043c8484097812e468c00084670416063c80b919723360c741c780950196102c7be93e3043a15b42b99173009e07360e68221231d025e0008467202e466c134818f071e02541e09199021e025a18cc243018d043e024810e8623405c04a898900d10af68a79090812f025c848426984d2082c8cb4269a33e467404a8001057a468429a843f08ce405cb7b87150fbe09a442142bd866e063c00084672a6909a600083fd0822297c84842138bf221dc8d1418f8416063c8cb919f202e0eb40df410f8072043a105c0390225063e00096ee807300e48cf818f233a000410583a507620ecc8cb91a3202e12c42598a528417467c0c7919d0416466401c8095098a468429a8a368417467c0c7919d000209a48cf818f233a0e6401c8095146d00e60c7821304164664711838f233e467424d80950002297c8488039232e0f2c80b93b50f7a1374134c53b0312454a01cce1d007210443a2420b9c460e3c8ce849b012a00041e283bd202e465c01996f707e6297c386919b142e1ed41054213831e388c134835f042658ec34d85cf2345084e0c78e23042609a68cf919d012a465c1ec83cf07e6466c1ff8a410a7609a213ad6f707fe0c749e7870c831f063c2418275057a466c1c79197063a126c04a8e51084e424401c840b068e1ecc3dd93290e2a5c2c90691990786405a15ec18f00020af213ac18f000209d415ec44f091109d613a83c9202e0e3c0c78001197246648cf849b23360af48d0845309110af618f8095094604648a98a67212109d6241818f8002063c8cc84512c15082e18e8346831f50a48cf8095084a105c848919b25ce405c08cc3a1012f0c7c22193dd24190256000809722a604648ce919f012a09d40c792cb14ca1254105950884eb0af480b919f02361c14872409582324674000831108f209d404a808505472b940a04095812e454c15e9017023246741888479000209d47d8918f048a151c8d08533233e046c87280952122032c02b912f01e6466c31e8be084eb04648ce809722a60c442a391a108f614cc15e9017012a42440658057232a0a8cb4e824904ea0fcc89780f323350c4604b91530002062215ec119233a025c8a982bd0a8e46848cf92e7232e00ec1e683c323464664b8787bf0f6a50245d690e526e645ca15ec09704d349dc8a9409585ca02520eace791d3a4f4a08cc11905ca09a204ac1d5012909a608c809722a6075487293cd0092299c80b826900021d9c087857b031109a608c809722a600047898f1504d20c44872426994ce4f34214842b28cd084e000878283bb101493441d58622405a0e1d2eb0c1904660008119232e1e0c80b919f02365cfc87241ad80c206fa0d1c18f0ace1a7476b41818ace3b5a048c0d1132a024208cc00102320e3c1d48077202d046608c901721220604208871b0fb2167c9299249043a08848b984012349060680b93af238a4014188940521c9) (q (ReplayFast.packedGroup 6 0x467a020d01701a600248728057006a00ec8cd800b088a0574040809509d2100c3979343027633bc3a9826b02f900d600490e502960af2005d1a10076466c005844309d5002e8cf800b234a00d429190170082005c08590908083002c8d2919f006a148c80b804125ce465a020d19f006a46841c984ea806b002c8d28063232a056c8cf91a10076466c040800921ca000401a9017005e034c0398108806b002c8d28063232a468400080d9008200d4039c4e714c101068d0805b09d500d6031919502b6467c01d919b01020024872809500024df43e587b70ea600d48488041013a0ff418181830a6614ec039919d0e520f248cc9709232d00d60ad800921ca02540a581688017018c8ca815b233e00ec8cd80810012439412b800b232e02e48488035019a005c06f838b0213015c08440dfa33e468409680df202d04b61c7800b232e000449240b98016465c8cf80b9025a042c80b412d80020ecc1d0919d233210941954109a5f246ba05cc00b232e018c8ca8257233e4684262919900b602e48a7919c817300ec8cd80810002036c29d97570fbe029e1aa8ea48017018c8ca825702b6467c01d919b010200248728095094a029c80b80b9001604b4848810b02120ff473c41098076466c18e800921ca00f404a83470f72182c0848143055904b62058e10817300ec8cd8081233e018c8ca815b04ae029c80b800921ca02e40859091019a102c7d7941c8173467c031919501b200ec8cd808102b6095c0539017063a002487284a5007a4df43db834707fa102c73c9090814f015c1d680d325f201aa031d19f234200ec8cd800921ca000403184531f62463c05c9197007a129418e80a7202e015c1d680d300d61c349d787b5068e102c84880831c2646944fd8159054644ba053c00921ca467c05c9197094a468401d919b012a000405391a5254e384c848808508163844075912e814f02e48d0800100c6114c7d8803b2336463c3049197000204b41e6872522e63e343ba813d1052029a096d18f04a200ec8cd8609233e465c8d183ab025a46641e181be825b1bec2cc958c8173018c1c591a1233e02e406fc3a109d502e600490e5005e4684000806308a63ec48c7919f235e1c349cc914f2122052c6d14063a33e00248728095233a14ec0319017005e274a031c0172122467c8ce853b01b6468401d919b0012439408580b92332018c8cb83ff01be063a031d19f233a00048d080172122020c70991a50216036c29d80b9233200ec8cd831f025a468c1e58062831f0ffcb84412d825a3e2a031c01700c504b69ba87d91fa502e600080831c26469401d919b08ba02e40638fb10486463c32d87dd0aee1f4c8cb863106460efc70d410b871e4b9205cc03b00024a9c7d8936080c74b948484017801243940a58016807700ec8488063008202e48d0813f225e467c00490e5012a000404e841d083e46748cb83a50a6a129426e800921ca03ac04a87ed26262eac0a1810a80c702e48d083db202e0354031410b9b8e454a05cc12d00764244085800921ca108c210813f225e00047898f150172050ca339152817300ec848812d0012439405c919e82170024872803b212204b420f9197083a4674a2683fd027e44bc075800101360024872919f094a00f41d280950082012c80b91732dee1c343da9313069a55c4085412d825a0084b20412d80764244000809c81bf1edc3ec8d4a8173107c8cb944d094a2c7201dc2ad0076454c00490e50296005c05c873103b902e63ab818e8077467c00490e50076405c065813f225e051c185812d002d00ee06f80b9078600ea0d1c0010fe5037e8cc80df031b467c00490e5012a00040388047232e3d044a540dfa332467c00490e5012a0e3c05c9255079a465c8d184a501be4684b8787c30f7a05fe00684de81bf151c93b40b98012439400b8097828e0ab2031d19f233600248729017005e0254031929d2339018e8cf90170002113c0318489089e0024872802f012a00047898f1507fa107420c8417083642448cb83ad00ca025c385870d0296051c3cd939922a644bc44d818d04860c041838141232a0aa422d816305d21b648d240638a66467c00490e5202e00bc04a80b900c61c443de92551f52465a05cd017000202e42f18988817314cc8cf800921ca00bc04a9197075a129476a4091801243940178095089e11448cd8e7b2331023ebc28064802f025406f801700a6023c80b809113123ee410e82088123023c80b80df002e014c04a858904d220e410e81cc811f467406f8001002e014c00490e500e60efc8cc843d233e49d48a9838f006a05fc1618090802f45cc112919d01a200248728035011e1c6c9ba81a32346037c1098047017203ac8978085002e0254000807324ea0e3c1df9153233e466429d8755087a0df40ad815d1e0e465470991a08347084c06f80011ce102e606f919d0012439401a8095233e0f64192820b0346405c04b920d10720ff4386821d2626042424d83bd0426014c05c836f0b120f5a1dec00921ca00d404a919d01be467c1ec820b03460ef480b42098442507c8c741a381be00043f9919d01be467c1ec820b0012439401a809507d20ff40d181090e6a1fc4b8f91a10a6a13720d1d19d07b2037c19283e907fa011c24d836f0796068c8d1919d233210f406f919f07b2082c068809508e6) (ReplayFast.packedGroup 6 0xefc1f98a16803721b46ba80450cfa01bc05d80bd017e039c7818c570082163431f86b70d7e006c37281c9156e0f3a00dc04500de02ec78180410b1a1b2c3ce86bf0d6e315c05e8ed3139e21b46ba80bf0c7e039c5d682e5001219f41e78557070a0fcc0148ab7003600342b3803480370b84031801b2451018e1708d971be22d2c408817114f10106022806f01763c0c62b80bf017a2eb44368d7500120d6c1af93650342044c02080632d4e1c240328e05001a262c889813f1316447487890d521d642fc0ac826e80cb579c03796a705ca3dec0a0952500ca1a0c00682fe80cb0b849fe90c11695018e31f949080830d7c022806f02260efc05f80bd10da35d400482a7008218fc2eb803b00af38144c587cd21f50106004804500de02ec153835f02264d940d08191077e02fc5d682e510da35d4b53870900763814006916121fa42a4a1c871d238100ee01e8039ae262f3a01ac54f0c91006e31d800d05c2006c54989dd2165006e0f88ed72375002634d829b0011002e2c783630355002699094a911de1a5435f800900160174ac486c30dee005c022806f0176039c78183cf00760d6c6ed89c12bce1de439c801b005f2a2c4ed401b816a20cc08f40178b2a163c1b1878301763c0a005c0090d2a1ad435f88ef2642006ca88858f1f8a00241eb94a926420f541ad86950d7e1ad400d84c70dee1b0ca88803b0b1e06cc337846511de005c09f882d2bce376cac489c1001600bc4a882df10c60b747fa872b16f5006e1ea836306b60f5c33e8453091202ec9b28f0309825cd200bc8ef002d002626186950d861ad435f869b0cfa0a6c14a86710aca0024043801d0176389c03781c9205500262b2869b00360024a5486950d7e376c94d8385264223bc36086b50dee19f4781936514ee06ccb7a8b051f8a012c21a95e7001600bc16f82dd1705006e34a86c30d360a0c14c8b20801300e434a86f7006a131499088ef0d36062c088829b0012298c8b183c300150026020801b0011010658181f2807738bc62b40358d2a1bdc99088ef006a00e614c869a806b25440c58111081e432a017ca8316d215045c4401793b6002e207894680132bfc8b440018016454c00483fd0002465c01c80350776467401d80172335002604a803d202e00d41c7800921ca00bc01c8001232e0eec8ce80d700ca1c543ef803b2e2e466a000d19f006a0e3c00490e5007a405c01780390076466c04a84a504ea46741e080010e1a0c42000c00921ca467c2528095007a405c01d919b063a00e401a802f071e09d48ce83c123460d2c8b980010f6a0d1c1fe840b2a9e424201ac03d202e00d48cb839b012a002401a8f4121ca465c8cf84a5146500d602b919d0076466c01c804120164694223803d202e467c1d98063234214d401a4063898a00e202bc0010072018c84884510076466c020900b234a111c00490e5098a46842458533055a03ac0a385248083010402b919c80c7109492f4057807211448d1800f0012439401e9017005e00ec8cd8081012a00042628063018e4684121844500ae46540b1898901aa355202bc03908a2468c007803d007600040778fb126c226245c84041a3460024872803d202e00bc01c803b2336025421d80d7076a019438a87df098a099c239403d8072068c8cf8041233a00e401d919b0012439404a9197007a0c741d283ff094a0d1c3dc87bd00ae0f140bf91a280af002487291970076466c020919d07fe467c25283a500ae10bc69a405780123d02020d2e7233e00e41e1800b22a600248728095232e129493b92e5097a424404b89ba8073466400591530076466c00490e5012a00e48ce804124ee405c1ce802f01ae023a020c039233a002c8a991990076466c0008f131e2a14cc0208057212203442029779071e063202bce7903aa10a41ee40418072467401d919b2332110c80b839d006900e60059153007200242a490e51e66103a01cc00b22a600ec8cd9199063e00248728095000249dc80b802f233e04641d090912e1602a48a787c30f6a465c3de9709094a0ff426f954f046500d600591530076466c00490e5012a00bc06b803900ca465c38a87df08da0ff400bc40520d64242005c001006a005c8488073232e002c1fe8ea4801700d400b90910082002c02b8adc8017002c01a919d0a72036c01d919b088a0574040800921ca0254048937d283a2f8c9c68143225e029c03991970646000401a8017212201cc8cb804d01360874041814100520b2415482c1032250448c74091806a005c84880830002090c04880a70476092c8d240a7806a46748cc80a70732467a053c03b23360c7c9ba803512be4672048c0350016467429c80db0076466c3ec847080e7010401a80172122002c8ce85390076466c04a803915b901060058035233a14e406d803b2336111400490e5071e01048cb803d063a0ffc23687d90f6e5c1c8cf40418082466401a80172122002c8ce853900020ec47524041871e00d400b90910016467429c80db0076466c000831f0082465c4af93750fb2029a020c03b23360c7c0058035233a14e406d844507fe11b43ec937512bd00d601d919b006a465c005800921ca467c15680eb028613a470a94510e5d00d601a92e7202e01048978085233e034c02b803b2336002c222815d01020254000853701220c6457e4063876e))) (q (ReplayFast.packedGroup 6 0x2edc28284d90d2208d47e795cf10a218541138b8303662d8c16888f2829f2f2c0a7884727e61a340818bcc829f2e3c5488b7317961d2c3c38291051a4fac0d9827b0c9a2e0c0918eed07fa0b5c124827f029e049c16393a90d8600d419889cc832f2f2c5488b7301fa06445d0800d032e2f340c194d9108e2e0c3a59557024e068ca2e8bb6834703f428295ca832f2f2c5488191174200349b685151c9216ec5db419195222dcc2ee8bca831f1aac2b0867d0c4a5b0406f828313c9063633988da81631ad40584183801a4fca0bfd5890ede36a20bec55f1359057630c930682b31bbc471414b94424d3cb6241438ff22f32068c0d1178504f697280772dba0dca09dc5110c1d04be70782dd1a6104b65128ab4823f3cc4050411995aa4892085c6ef2b2e0be47ef40098bda0022084c50f1f9503ee1688aca81e7501445040ef820a19da06fd30d0b1d036e4b788fd12a6248427e8d4681b30304061864481af142c069c6210ef103467838412819b26f477b40398f2a00e2065c49715e902e62849060814f00343464091811e31fc053800d011e1a4442387e3012102a633e8a96814f134c505409f85ba3102048ca0b106631b2047c08f18de024464b8503024606cc006809f04e2327204fc08f0246027c59181be813f024464b808f18de2b145b9848d02e2282a048c091193a50ac19b85bb195a1a046538097801a491a048c08f12060284a158f3506ae1624469800d09da57847d2408fabae3274288867f001a329ca238091195a023c62989d1140e52445ed8c410c5207fc0db89f88127049c16b93aa812337540068ff8811f023c2dd8c96811f2b1404980911c46317c04785db0baa173464e85e11945024e33983fd11fe240436986f10de6325c6298097012200343488847109e1d2c4068ac50a0a05d4b7083430a86058c124843f01ba4fbc677941d05561f049cc82eb25c205d429592d10262282c07d8ebd0452024a04bc6d30d7e1b0437986f1192e56245c08c53158a05d463f88ff1202323400686910686211c427874b0fc620348318a3b2dc20cdc232843f01ba146c124843727de022c1558e3702a502564978b72812314cc7118b6a811f05d41a1869105ae04bc42740738cd6161425d406981aa3e34018886680cb0cb426340638a1e546a02cc97d1501010e2ff804185ba295201ec04d113900e64f78a05036a276201aca4b006a1f140e581b7007200f42fc82a7230500f65ed95d102ee00f4423940301e218d46088105155900f60bb93f30d1a1a4461a81031c46309201cc7c5006a00e401e892f18a500f63e280352bf100ee287812280731dfc5b94035801a1f1200cd5fb1bd9001e01a8d750016005c004867d071e02cc000803b007200640068bff1c0a167402c804116ea00f484a8fd721421db4021933500521c2c015804f00d23d1400381011745016601a800b007600645ff8b050342086494f9492807b002c01d801700322ffc582800d00122d9401e8221204900f600c8035000200246ba800d1c0a16742cd800b00762ffc582838f007a470c8de83870c76175c13287c48087130c9414019807200d40008017071e40d40208019215200f48e04039802e02cc005803b0cfa012c7818c5703924a0c26183d7119a0f5200cc041002e40d401a8d75001600ec000856d071e0684a1093652152477c01691c527c21c2c38691ed266a1ed412381df03b600641a483fd07e6520401c4041806a005c4c4403d96aa471201dc017006a35d401d8001010e003c8e0824d206a020c85480cb010a450c04491ed00b2002401e8039133e50e4262888923e647dc26c80f2807b030c06080351aea18fa01dc989119d00d600b838f006a165c1c48a5d0076021404380830112003c8549035238247b48f2914301965cc42219375054247540af9022807700d4005819f07124d943a640358016005c05992ef0182067c9b2867d006a0a7c33884c307a900d600592ef0182067c94680091df6012c02781c71e8a00d40068dbf195629e46198101000e08848764035a1fa4d544f4400b9aae02840048bcb001635d40cb86b7118e19f42b080091aae028401a904106a25ac43378cb4801700246ab80a1007a0b84314803b002e24c400586e705e61f12005c6bf0016165201ec03b0012355c05080171262010431d803d0f890106020905503ea4632020c1fb03ee404a01ec6f304c20bccb29403b8012355c0508017000a424c312856110a6270a00dc2f90dcd005e004801b1aae028400b8035810e020c01a862515c500d60078083010e08344744017806a00ec1b192750036002415380170d7e1b3463e403b806a0024153801b0b2a1b2c3ce8d572776027c00480a120821b3435f85910aca19b401a803b08ce00f4184804327fa0102021d001043101060b2866d058a10245ee8c13155e2fb443c8c1e807b4ff4189875d05da0bcc20481410c760b848608aae807715942b180a1017a02fc073821507ea027c08893fd1e9a102460340358036355c0508009006a00ec2c8859520824eec2b296b70ef61f1201dc03505ca006c6ab80a100120d8c3c180e5007600f418b87c4807b163c4588efa8077001481d403585ca006c6ab80a1001235d401e803500de1e0c2ca93bb0d961e7402193fd000e43740f690fc806b381405e80bf01ce18fcba9803b1736) (q (ReplayFast.packedGroup 6 0x1b2c31186e91ca20284b17958919ca076c13d93fd2579015e009801720825934153802703da002c2e6866b0aca115cb5286e70d8239447f5827f02220bac02b80d910b61a0c432962929d258120f6c0050c5e18944298456804f004c00b90412c9a0b5c17c81ed0c4a27acb5e802683db002c2e682711c4656243e281ed1fd6216a0f6c86500320f7c3ad4027800a08e200bc01705f2009c33e801f02820bcc00989eb0d524a0c591964d0532130c7e2818b01b23fdc172851f07a1036616f8b151b55012e06c8c96804f59340098b23002e0bcc0f6802705fa1aa433e847d053a54bc2df80451371009e00b82f91fd61aa4b268b2305e6009c0a0804b053a059a025c18b2b12071c02582a72bce001c7fb87c50b9a2c54912402796463f1200bc6a90cfa009c3358563002e419c7a24017804e160c009964d03da4db4262801707a907b60d982f103b6534cac4818b022207b4b0193fd05221e3c35986a314563a520f6c00d034606342968234834758a4abe8864804f004c013801f008a013c7a081a30de652449b685152c9a06cc33e81ab2d4a3f7ca97827b03da076c0c08a791b7e1a246ee41ed84f6562400685670d22211c4278787101a0a2c5058c970a7e059414a8b8a8347013c7a081c7003e19f40d9964d03561f1400681ed0ace068a0f6c6a92d8e58bcb5286ec83471a44423878704f60ba2013c6a90cfa59340f69649053e59340f68013070a0cd424c80271aea0b140d184c685d7062c9fe90c921e60c0c51742e9851602420d1cd750d5219f40098385066a4ba462b84992c920a0cb268515028218f41538f4104fe062c02b82e905ca3fdc16f8b1503450ba61e884651ece3fdc16f8b150d062e2c40589be85bf4ff459f90fa858b5244a4081c905834db437986a90cfa0b4c312823d0626038493141ed8d5219f4b5480290ce2067cb6384c126d9004eb2682c500260d8c1a896a90d5219f417485be802759341ad835f06c60d44b54801305be0284b6f8dd92b12534c359878f0f461f9c35481ed066e19f42b28671091e0c1c18482eb05810c26b2680050c4a214cb6342c18cfa1aa41b183512d52159433882c109822842160c35b01420d7c16f964d03020a9c160430786c60d44b54801305be0c1c294964d0e825b1a183c0050c4a40ba0f6c36306a25aa433e83890bd207b44f242eb81e212b464093eb19ad0b7eb26836306a25aa400982c50d5219f400585e90b020b7c338401385f21aa433e82eb06c60d44b5485bf05ae59341af94d32b120d6c7f58013000a18940e28239014207f4b6f88570f2232ac6838cf680270d6c179964d002609c605087c480270bcc17c867d06c60d447f586a92d5259340d980131aea1f141af958906b60cdc0068271001a562464b8bd113aa333c3418c7a85d71614174c58100150b7e379949108c23f7c164c2610c7d0b161b183512d521aa433e858b0b1216144e58671033e001c15386f305e63f7a0d5c389035617a4a87835106c607b400b928926ca58ec05d848885873a7c75086d0858343ec8df8942857b067c2fd4039914600e40b88aa6813b02f4a13409b8136027400283f0856f0c3493142ad876606fa155c07700ea02fc7e8428f8a0e06e430e8341051d0a8e1728ac304810a360dc956c84ff13dc25a958884eb0404a644271abce0632137d3eb19d109ae24b8dea83333cfc0fa81ef21b1051e0a389af13c605d44f6414795de2fc454d41378bca4e047a040eb8d66246c3c793da81b31d8c67440899f4e3b8a042d1f3010a021c0418089229a4724858829b053246e4905964b0332057c135911901d6051c18781370e8e23e43a186d3276e03642cb855284d747cc04391c905360a6469680852c96020c85894052372462c7f08a9d1f3509a632680a684cf27cc28786f50c4e49bc00280632486189c2b6814f027a06e430285ad2c4e5cf2131c509020a095e0dc829110b219543c64135826a1532128c2471415093633c8d470d6606cc3cc917d0471092e2f3818e848f06e40a742438c2e2b3a07bc0f7014108ee40a81b927d908ce26b84d11b51089e79986c10d3101a60fa806882d3056c0b4421381fe25ca106c35f13cd074e28381d2841717944e242098cfe3c7a0f9c6f90a2d01ae1d6806a83db15a452d41df8ac22baa0eec4fb2da904ee115813a83b7024465541d584c61b8a0e6c38f13e906ae3a69040830f0414248813103a25c1480a414f93b62dcc548814f171e03f40c341a385ca2a641e583c5214e47bc8ee833323c5053e4ed92cb029d064619d81be830f06440c3945d1741061e548816f030e2e0c43c8bae830f2a440b78191030e1ea418282d70a12068c148878d1c8a1d3c2ae815102ae0a0c0d54187952214240a787870fc60a343298659030e12a49908bbf09a217b40df41a3952214240c8816f029e0c1416b8e450aba0a0c0d195c92836055c0d5c1271ad24ea45b141a38d5618541138b6305a2018c3d8419195220c045db818b03222e840cbc111276506465488bb70a0a05bc0d18b8305060644148878d0f0e1d3c3d494c529fe4b1c09382d727522d8c6b486a5175d06460d98191032e2d8a0d1ca91056e2eba0cbc5050cf20a0c5e286a3032e218ca808252832f3cac07b876a8323141411282272bd9053e5488bcb16e603f40c88ba1001a065c5c7816f029e) (ReplayFast.packedGroup 6 0x1fc49a896d1e963cf448b84f70a163f2c4a6422b92ee18944d286f503d620bc3fd88310f3219ec041807d01023acc4b1850d1de207620f6c07d010225c4759801312c107ae68a899d134a020403f94e31682264a0d4c8b5010601f4040807b035225fc4a0817509e612440098966835301f404081a91d861d2495881e79d8225da0f1cee9120d076603e807f12523d2c49e41c38c32255a0d4c083127903d6b9684bd229e495409f882681b708cc0df40d9a39e0c0c8ae40d180fa01fc14c913481972434a4f88ec81874b7475a40b39d661fd477440999e5a527a041d2cb134901ce343803480e31a1c00695f903b501961778cc12781013650593eb143d00a61378c96804f508c120401d8522076a009c4950106004c00e8665280a2c0200ec0130cfe001c00e8495141d0076a028f408027004c00e84952ec6004c00e8e23000e020c00284950cfe1b2c35c850d09663c5c039833d050e009c2b58021065e019492d8b1929f5009e1c4901924b65c941e8401d800e020c00284950cfe3ccc06d8f4117521b2c35c8361047e28340654013800e026404184950cfe009c79a8013016600a4a2684bb0d961ae4091801d121e048c00280590536120c43b846b244224c43d340298166004c0138f35000e0264026802909b621dc23584830e7900a6038804d03c6001401384950c4e0d9c6b9823f00510136038801301665b742cb80070132020c0138f35092a19fc606804d06ce0014313823f13be51d2026c4db06e20134241887708d646dc8c481d9215d02ce0138f41002601c404180271e6a026424a867f01661ae42888f950316048c437930b008e0a9c8af8a3f22c20edc7fe40b3892a009c25b401b8036096a038c007013217d4013849519be009c79a80070132008c24180b300e215e46f0863b2452048c23540b3800a1adc6fa84e480e3009c0038083000a125433f8f17196e12ec03886cb065a032a038c027000a125425d88910d9637d2013c0070132020c24a867f00e21adc3138f170166030c0d480d10bde15ac42f942b004d034606180b3010601c435b8f170c4e001c24a867f1f2a16cca9d887b004f4e042418026818702cc03886270d6e001c04184950cfe030c7ca953b10f6120c06880130b924f2cb77802681a301c43138007092a020c35b867f1f2a21ec241953b016602649c085f91771030e05980710c4e001c04c85ef018616ec2bc848327022082061c00700e2026431380b30bde1b2c9c08931065218ec06840b38cfe1254041800700e21adc31386cb065a54ec25a40738f560b6a038c0050ba2043200ec48301b1004e00380990bf1001e038800700261894002823f04ee0264a904013810601c478b85852856160c0e380070ac615944be94051e8e2c14944907f0176121401340079e8a50147a28e23000e020c0388f170aca189404c800505b62c6c17682a6800f020c0388f170aca125497886250132001400e8e231e8a0d7c7b6800712225c94086858303ce012416d96350025007604180711e2e158c2b28099000a01cc2868511003a27f4014401d8c4a007405d80c312f608fc83f84850b0a0c9a039c083092a01c478b8625000a02cc25d8073038502ce04c89fd021901c635c879d0cca536c0588083092a12d4af08015092a19fc07a80b325da01c207ac6652061026604184950cfe026407a836503d61ad433286992bc240c20f5c0f50c4a026404180051e2e16140e1c23f04ed03d6bb280990106001424a867f0d961b0435c84b31e2e217c06592d915c223aa065c56b01ea1eaa04cc083000a12547288e831e821b2c36086b90d321a5478b8ef51d2e2cd416d40838132020c33694db021a3d0204cc083050a0a0c3348005092a19fca148f41096a070c36582da81070a1433480990196020c014827706a60c8c1a792e528ba07ac965829503d907ae065822b062a07aa115c099050a032c04180290cd209dca2e834f06464b941a982a703db120c2fc83a30af2146412640cb813222dc04c8285045600a4191829501960d3c241807503d908ae11582850132001411a422b8cd200143128e2f04ed032e00284950a22189c065822b25d6090204cc2850506099400284950c4e02641b3804f04810996002849523661b2c5708f41280a0b6a126c0230bde3d6206cc87701b108d615886cb039e08fa0f6cec5037d07ae14a822681b70d3c7a040d988d647c2013c891037d005e64b8a0b157a05c455a40138246062c153930b0002456c8a88ffd22ba420c0f5840b1735002eb26800b0d2e005c16b82f310e6009c4388959002624144968a4d000a18941264027aa1e188c115891f0d9e269c0138e2f2529009eac4800f080e333c341898512764b0c45940178016030400b950f19b6247a00bd64d00161a5c4d3801392b206ac4388873001e02840d98ccf0d06036a005c0270026005c17990410de627fc05e936d0d5219f4132800b0d961b3c15b83128017009c17986f30026005c82089ff1c660b04005964d1ca2534cac482f30de627fc7198f7b1fd61734a48826108c2330418986cd0b26546406c80a10ace082c34889271092291206cd4d32b12580c9fe81db00af1acc95e878f04fa0a445c281b517d9009e009801720825934153802700ae0a0ca49928d0ffe4c7a02bc013002e593401386a90cfa015c2c986150d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0df40d985221ac43c5880500f102be0578c8d2cfa374cb268dd1175e25e41f08ce302da280c39f40afa596372406c8da11a321bbc0578c8c81b334640098b06815f052452b407d815e01f2059d06f1b4102be9b6800d0a2a23146e48b291c92295a03ec0d900fa323467181bf0166425c057813b1ba203d4646413b814206cc0aa40afa12e25e46bc873f0c42028460e81b3041a003405740b399c6323409d873f014206cc05981558ec61e3c42880a6827735e46e485031a8e06cc0508dd101eb46c40a7407d81b201f46468ce301ea09f400680131b422ca48378105112d01f606c8c8d19c606fca878dd3001a1a0c34688470f0e1d8c0d9807d0015036606c811785f22c6a06cc0d901eb003407a40d981b206fca878dd30d06003434688470ce62ca4b028dd72e661e846e4939b0de20cc206cc0d9160e346207acc8d183a57e46e840d9837e03641f0800d1ba237246bc89370026368206cc3e10015034634688470f0e02bc1488ffb019502be34688470f0e1d8c56980af19a1032e006868d108e1e1c3b18ad319c23694662407d8de219f4354807d014219b42b18ebb2a0a2d3a061c855024502ce84b800a815f04148378291107a42ea056c101161502ae11282211de502961cc81be81070e4c0df4081872206fa03fc5f1159217da03ecac9014101ee26881be80f3174caa2403b98e22b1c0468bdc80373304744401184d20a2a001c99d0022000c00d800d010606cc09140118006006c006899d1ea620ac424880f03061a449bd83372852004401d896709a62232008c08100fe562479e4003933a000c00d8011105621240c189a88023006c09d8301000600444c9807d010226344d48183108e1e4c3fb81d90d560a0c4bb8eb31b86258a008c08100fe538c4d4400380fa01fc00188470f26004416b82f9056a24a2008c0111326000c42393030f261d2c09d807b018601e431486e70de236b203dc0111326000c42393030eee1d2c09d899d120202cc0f1855f11ca1804168896b1b5901e6040807f035100460018847131a1e4c00880790d520a0c978848f0fee01f4040807b0a2a13d44bb407b8e9651fc6d6813a80f31aa400d813b06021a1c065807b25e20a9cb4d94bd00f101ee2b0801b02760c043438081050a01eca5e88d1255a5d5437896cf0b960a9c94d80d880f7006c09d83010d0e0a9c03cc13b060201ec03f90950ece0c548ab90ed05ca045c812401185fa0be42b080f5003604ec180868700fa01fc08f8141265601e2001c01b001a029c3488683132600ec00182830d52006c008800b02a9004669f8dc31471000e03e807f000600440a0829b2269004600d80a70d06050400880ad00fa020403d807f20ee44ec89682e725364c240f09137227244f482d876880070504a5e80d10036029c3418993014a085c7578003253652342e54003843a004400180ad00fa0204894913303c21d840f481c0814b006c05386831326029405780ab015a01f404080c505fa18e437681c3225244cc0f48383098a451a068c01b014e1a0c4c980d1034252f4b61932b2eaa08c40628141104e070e94d95190b9503460a0801b02760c04343807d00fe01e615391348077006c03c8e451d9a0f840a0803b265e03420aac88709b2260209dc13b131a2404123801b027626340068083133904ee0aa813b0036060c0538103135105560a7813b0036261c9198255037e06ac4c9413b927a211c981813b1a2903d63fb879300fa020407a81c3293e05520e1c7f70f262454a4f80f4827707ac42393030fee1e1c3bb874b1202267405988e503ce06cc45a807d010201ec03f8ee905160a444b1865701e2184409d81c283cf0b3c355801b00fa02040508ac111ba261c0f389a8816701ec03f861b016608b20f5c929108e1e4ca4f8091003506a62af861282ab3acc48b40f580fa02044788eb311e9032e505949f143d030e653949f1245020ea0783771ea5006e041893d0132006c47240b3836a053a04cc26d029d006e0098099010601f4040807b003623d44768893192e23c4248817509e5006e04c9589134a06a4377867b0186020c03e808100f601fc065818b022202cc4ae8da9126621fc761817501fa2c4c3a484f3216a431c86789152562123c15f9505003502ce0598969126a052444140b380fa020403d80b281970264041807d0102227c45588a51d661ff43a88dac8133032c07a809902aa22ac27d88a482ab13fc284895c81eb23d427f8892813301e44d281a9019613dc30185150dde19ec04c80f51f962c3207ac89909fe245a04cc07d0102527c04c879701e21feca0b848f09ea22ac07e8882819726940d486ef0cf601e403e808100f60fdc0f6850d1de2180c28a80cb0ffa13c445588f5122e527c04c879701e21d3c0a9816501e9032e0d483f703da2694377867b0a1a3bc4041807d00f61d443cc80cb02aa527c449815302de282a0aac07d00f622640a9815502ca07aa0f6c9a5035201f404081e30e924ac43c881ed1d6613c44788515293e548c17c891483db06a447a949f07c2245a0f1c8b512c601f403d81ec835301f4040807b035225fc45d801312ce3acc3fe875103c507ae07880f4835306a40f5898683db3ba448041eb934a1bd445a808100fe07ac418882f0f321fec0f6822b046613fca634233934a19ec041807d0102) (q (ReplayFast.packedGroup 6 0x6a126c3a11f75006e00d867d0cf6173c00d824d071217341ea401b849a1b1c36486bd0cfe1b1400d83c104aa3f140cd4255849a006c1e0899a8037093400d83d480672b7c0e5401b8cf619f401985f125d6093436486bd0cc20a9c14c83132abe151c00d424f9ca619fc2408fc51c49093671481bf046a396c1108216846b19f433d8876846719f433f8325082e0dd2019c03303fe3d3a118c67d0cfe0eec44e41ff80a619f4364867f0d8a072c2d68e8706ea109401340338cfa19ec71d803304563d6c2fc85f107820e3c2cb8f511eae07fc000923d045b1c2c994948483ff035436386c90d7a1b1451181ff1ebe0b0c225811b1cfd08ae0fd814e84430edc1d68f84842f3dfc1d78fba840700cc0188efc83ff013c19041ed8b8e173a0efc67b1b2d033633e867b039603320e9c67d0cfe2924038880083830a6c7ad41a39bf218ac6ff4195937a3a620c4d68d192d05fe2dd808481df1424077416d992e05fc597415f85ae5b1a042c687010a00e4094c111054e062c05a8d1c8233133c80340a7814e2faa081c68703b63484abe8d0e81c33facb1540c995463674afc8a7c810b00e4042868701920f8416a8ba70069032604883e1109600340428123036603243c78851020503260ef81c0810b004442387870ce60f847f58085024606cc02f884b0f41017e02f876302e50216002850f0c4e2e9c76680258a1e009423d843280ff1a1c050807f212500e604282d300721bcc17980c905060bec0f389fe81930bcc3798039010a19f4160825b297a3f7a042c039010a281c7f588c50016575cac4800d0d0e34fc91280c38346076a00cc019099658a202ac623209e047c288805506ca09aa05dc4cf017102164628a072bce3fac28e867327f6004201cc011108e1e1c04286f305e627fc4628a070da600e41c7807d0d4a19cc660831305a602ecaed96588177228c025408585e61bcc37382f5140e00e404282d3263a29640f9831302da039407080130712030c99585ad1f223f341e84085810a1b3c36695db0da600e41c7807d0d4a19cc2c380c92db610cc008835908f602ea064c5872bb61bcc37386370da600e41c7807d0d4a19cc1018e232b121e844238102810b576c37986e70c6e02142c38a070da600e41c7807d0d4a080c71180910022211c2b3840f0f0e4fac08c40bbab124fea042c6f301760c4c4628188807352440649737010a00e4091815f025216b49ca8f231771057e22a82e2807300e4313808505a638bc0af872708aa03a49d6415f810a0324b9b85792c9e28f2042c0c900720b4c379819508c218fa01cd737001a4db4462808502be05b4367801b00725d9469f4039839645c401c918a82db4db417986f300360c4a0afd7370b0e057c0108579092e01d45dd415f8af25cdc0648461071a057cb6e884082bf15e4b9b846101920e344104085918a0034b9b857903a6135404240c9918a5cdc06485788233003408c40c98022213c406936d0a2a5244179800d05ea0c0409f84c52aae1a2c61b920b229a592c8e48085243e057c3b88ce915aa093c52c805b285a14f4064846902d9077e5e887631991071eac48abe82bb1a9471e41338266071c0508d9f05a21aac31281ed02f6077ca8d84f702b907b66b88dbb29a607fa0efd58902bb27043d0413391c23c0c14188e10d5619f409980a1038a16fa099c1df26061fdc141815d0cf2085c14188e10d5619f409985be82bb19f43558671091e319463d8ca70abe31d491f815d024e0b2a0efc8e103ce077c1258c8083bf079c33c81ed038e077c10bcd711b7607febc18b1e83db1aac14180d311c219f44f241e781a6158414188e10d5619f40f385be83d719e450a41e3a57a196472e416982b609240b4875902d9078635495f68363579c0e040d3838a06c2053c61b19e5023e28780b1015101ce0088847001a19cc3d08ff90dbd00460f180730b76004c00693f3186a00440f180730b7600349f9808f2bf237fa008c1e300e616ec00693f32bae03dc0d98ddf03c601cc2dd8013001a4fcc0f0801117be129c0e0401183c601cc2dd808f014e191c00693f30ce6004406941e189fe13f458840d381a63662039c00d27e601cc6f9807303c6004c006869127e6135426c81e113ee01c453641e183d601cc0f18013001a029c32393f30ce6575c07b81ab1a7a06cc5fe8c632b3e07820f5c073001a152c348407383d601cc0f18013140e33a40068691014e19cc325883d186e4db428a86a9092a00646ad81ed038615e4711812283db002c57b41eb80e6078c009800d0d2213540df800b1c46161a039c00d0d2201cc0058a1280e7078c009807283c70034348856703d6078a0f3c1c729ba02820f1c00d27e6078a081c103001a4fcc0f38ddf09f637020f3c103001a4fccb078091014e191c33987792552040c00680a70c9a4fcc61a95ff029d040e053810303ce003434886871a7e002c01a41eb8206029a0f3c1e7001a159c34841e7801a4fcc46281e39b961a420f0c01101a50766b568a9483a7237c0388982838719fc9418b59256e12e2008d2a9109200420e0c18d0c8e194c9cf400380060ae20d4c00328f5060e00186fc82db000c677415591ee33a20a4cd93180e07fc666413b868206e430e828f0cae19642be951503a503d654386cf00b102be93782991c8901f66ef807d1bba) (ReplayFast.packedGroup 6 0x1b1400d85f10b9e4a3472d8025005a3c3411c81f516c500b633e86c90d8a067c01940258cfa08740e58f0d043e3d2200dc67d0cf6006c01281cb005a38c4018c1db029e06dc375402d8036009433e81cb0059006e00d85b903810096012829b1c750096012829b1ea1009600d859700061b2436280510b6e3eccab781bf07a600941208f0d1e2200c407680371f450146001867d0cbe19ec2e185f907a20094016403787de5262016c14f03ea0302012c0530641006e11580031c9e1b1c33e86c5029e07dc7188321057a014c21b8e211c86104400681de8007014400d80030b9a0f541c480368037006c00185cd00a20eec57c401b80d201ac033801b000601441dd8025010e0e3c1fe8477084a03540fd80ab1dfe39bc016819c815700c4076870d2732494c73e8e910b2e166431f8e8e80d7019c028838f003602ac1fe8417084a3c040358e808157000c02883bb0b9a2be4034c0670036048c36286c9048219f433d8069137a39ba034c00303f6006c091867b1525019e00d80671c963c4420b8068810f173432f82610b865dba033c00300a20eec2e68af900ce006c034ce311c42089436286c9048219fc33d81130246250c712406780a20eec723831f0326006c7188025071e000c1fe84251c42494c38d93751f165cc472f85970591014611a8002807f02ac737821f1ced00debb78002804b000c2e6867d0cbe19ec0f640038cc2000c2288162800700dc00d867d0cf6000c7dd8f09078202dc2f8400382b600dc1c78003003601440348087078e00fc03380e3019e0094385810f247a3bba012d329266a00947778ef303de4e22071c38f01d21c2c994933501c60e3c012c1f52efe0094a428f1880cf006c01b800302b601440348087078e00fc1c78067052e033c074870b26523d44a428f4e81d346bc0768ece819f03a47d84067871e019c38580cf021f0e3c076c1f52e05019e36486c504720f1c1c7932901c6019c79b94851e75038e1c78eff290a3bf2033c38f0cfa19ec0fa80d5048a087c03387130f0209cc1808034810f0e3c78683d51f2e07d406a803100ce1c2c994973124aa3e8a034c05102b600dc1c7800300360f041dd8f0d007e07d406a80670e161c3499a93992efe3cbc0438f4900d217040878fc70c123e8a043c25f1e1a1b2436281a7010e03a40718eeb04823a347c180ed028a3b22043c087018d043e1e08cd9131e0ff49298e8c80a300dc1c7801b00a20eec01f815b07823c340fa80d500ce1c349cc86c70d921af4362848103360c54786867d0d9219ec36282411d1a00d44de810f0b0d01460ad8037071e006c36386c90d7a1b140d48f0d07aa3e5c0fa80d5006212040ce819b1f46014411941a98b2e3c9a0c9c66102c7114c263415b80060a6471d4037803619f433d85f91cb63c347dd821703990096bbf8f1c800700942cb801b044200dc1c780031c623c3477f83c7007e3bf411680cfa47a3bbc060c29b1ded000e01b838f044200942cb86bd0cc2030472d8e3f1c8e0f1c02d8e430636033c0f480031c69033e06080371cb60f1c72180250442391c1c78597019e38d4237977e819f391c1e38e430636016c71f838f0b2e1af433080038b6e1b9c72f844b06fa4dd42638453019e000c98b8e2d1c42079475440cf82b6497471640c1806e0e3c11080250b2e19f436486bd0cf600c40678f971eca07d406a824900ce1c2c38993350f025dfc78e85b71f320e7c0608f3b1f26021c12c8e890626080c76c40cf806200941108037016e0e3c2cb865f019e0f1c7b885c72aee07d406a824903fe0984033816301d21c2c7e093290f4a5cc47d140cf806200941108037071e165c1ea80cf03ea0354033870b26524cd4bbf8f190b6e0e047c3416382c606a2067c31b00620e3c2cb81f501aa019c385932906fd02de1c785971f76394c7c783c7006207d406a8f7f00ce0c6c3859329266a0df42258fbd0b6e3ca40c980b6806f088400d867d0cf606fc11885fd037e006c33e867f039a38fc723824900b60e4c721836d082e10941fe8e4b1c42110c01b80cf044a1ccc0ad81631c5a1c9c72b41cd837e19f4364867b0cfe1b141d683a11eee0db421282411cfa08940e642319c623bfc1d08f0884430094110867d0cf63c12110ce5b1f760e2410bc6c70d921af436281bf044208c4028812b8902066a012c02500361af43748f271f823dc40b18e5b1e1a00c40fa824901aa3eec0d48f9724c2088431d812a83530e8422481a88257396c7868f711f823f1c06a81f500620924060c163089a06a2035c1f50c9e494a012c01b0cfa198c36486bd0cf619fc362845300d60304095917913fe14c40128123117101ae229801b049a00fc7938f851cb63c3406a81f500d603a4393854709120e3c1fe80670e1a4e643da92531d1a3d9c7d1831d068e1b1c36486bd0d8a3eec2528315033501ae7938e5b00363c340fa80d51ee209347c2803f0cfa1b2435e867b1dd60c4c03587130f02080e1f3821d006901ae033806b042d00fe1018e43007e38c2126c67d0cf6498412683c70bdd093600d8e5b1e1a3dc47cb80d503ea00c40ff87271d12151c1c7886100ce0ff4212870d1d1a4e6492941ff9cb600c40fa82490d8e19f436486bd0cfe1b14775815b03fe110c7d18f11064a105c7468d3b04f2066a0ffce5b01aa09340d4401b83fe))) (q (ReplayFast.packedGroup 6 0x416205bc0030b7d02ce0018be48157000c2d74099800611d204bc00320e1021e001947480fb000c947406b800606ba034c0032505019e00186d080c3000c3384055803e00842b5405180060a543384047837e133c0428dc0806f126c08081c6806717a40c7402d867e06fa015ca57005a00dc0df802b0066011c7118123036603cc5928c872aea0042023cb29191a00ac2ee8da080670144015803700fa06fc008884710a21d2c3d78033157605bc8138c3b00aa388c3e78d9d18ea34940ab84d3024e011a02ac0330056003401b807d005a14cc41e86a11a8a24ac6334033965200ac01b807d0022211c3c381bf0bba03f414888350366048c7118b9c805700cc6ee8b29191a00b401b81bf12ca374401686f500aa000c2b680fd006e01f4016802b1a321cfc0b7850f1f962304671405581fa00b437a803700fa1a840158d1902de2304671803f2642053c62d85cd1c99014e0b788630126239a028c02b1a31011e0158c4b005a14cc41e92bb10a21ebc18282d7295608a49d58bd4808b02b439b8120806f2ca40168037095e00b479a8037829e044464680fd071e018401b84d11b4100de7f692e52c9e04fc46a402d805a00ce60e802b01323462016cb29191a37240158d190316295c00981971b4100ae0158dc900a2323401b92cb1bba00444239069006600b49cd80e0806701440228c8d006e4b2c6ee80391bbe1a04006803300e60324a158337012e011c60c405180a21be464680372596377401c8ddf0d560b3c539805280a3323401b92cb1bba004442387870072377c340812303660a2c065827b059e3dec0d09000808b011401b92cb1bba00e46ef86a1002221248348c1b164e035c6bb4045991a00dc9658ddd0022211c3c380391bbe014402240478022211c3c38b09008d014e60e8b091ba10146001850f0c4630740a78be52d5e338a023cb2b19b9011660d8b091b9d00fe0018108806f004c9658ddd191a4e6c6d0957d14ad00ae9658ddd012214cc9658ddd007200ac2ba807280574b2c6ee80391bbe004442386b1140e00ac009802d0066338460d8ad11b9d00ce35886a1048656d2016d2cb1bba00e46ef8681001a03440d98055024500ae9658ddd01662ca2011c0ad1011003e92194168007000c32f800f004600b41e2867b0cfa1b141e685f10b9621b401586c70d920b9421b8241006a161c14d80cc805b1b1c364867f02221b1435e867d0cf600b42e7840f033500b60078997004500ae01680030d8e1af433d867f203e0602011c67d0cf638a443b80030046253c01686c70d921af4362812a804706fc016867d0cf6008c0158e2910ee3e141d28fb28047003c0df802d0cfa19ec714957700463e5c1cc8fb2805b19f433d802d0bf200b400780030cfa197c33d83c50be2172c14d8f56805b19ec7dd867d0b9e003c7dd80030cbe17144368f0903ee053a007c0030d8a1b24007867d0396011474382e5004d003e0168481001e000c33e86c90cf61b147848a81137900b633f81110d8a1b240168241001e19f433d8194805b0b94001400f801e000c01680e50d8e19f4364867b0d8a00cc01b800d05460b943c182a70b0e10dc1e68fba806f000cb27802c806700cc001803f112a00dc2aa403f8066000c0168bad0d921b1433081d3098e090411c845f04ba3aa201bc0030cc24c4444a40338c521454019800d10d500ce36486c5000600b45d680e509ce08e433f8033006e371c01f4037810a27dc2698c14806700cc001802d28123a9a019c003005a2eb407284e70a2a00cc314848128ad00ce36486c5047219fc04284811e123d0c10f89f7182a04045ef402d8cfe0214314802d0a2a00cc006886b029900ce01980030d8e1b144be813d024500ce01685150cfe021431480030d8e1b2435e86c500a23a9c006819b10d60f342ab8f5c805b000c330802d2622014401680330cfe02143148037008e014c7728fb71f56037421f8ee71b52325c41d8105115e2ce40b4923680a719fc2528edf1b51011e02880030d8e1b2435e86c50cc2131c00683c5033500de01b804709023a8a028c67f0221011e001866116f100de0018f7f079600347dd402d806619fc001867d0cc206fc08c802d006e3dfc023889d098d00de33f81190cfa3eac77383a71b520cfc0b6402d805a000a019c6c70d7a1542007c00f1eae19ec33f8180805b039c787402b800619f433f9770801f003c36386bd0aae000c07289aa801f000c33e865f0cf600ac1e683c31eb607b4001802b079a3d6c0078261247500ae33e867b0bf219ec33e888e80370e940df4003829e00ac016801b000600cc12786c50d9219f40e58adf003e08f433d867f01aa07ec0f78f251e5e17e401b8fc51d36046c7944037871e3cbc2cb80371e325bdc385932908720e2478e40378cfe03e47888f1d1e42526408a87c71d361c54b51402b829e00dc0d08e87009e014c015867d03960874a10802d0036000c33d805103f607bc7928e731e323a6c7978e6d08220ea438f8a851efa1f7c78e811b249216d47de4051800600dca10814f03423a1c029802b0cfa072c10e802d003619ec7278e351c42390c0f88e6d0822396c38f8a850bf21f7c723838f249216d472f40378036053c019c0331c6207bc777403383ea2642016c01b0cfa19ec2f885cf1cb63cbc012c1ef029d006e33e86c90cf6) (q (ReplayFast.packedGroup 6 0xe60018b1e8053000c6df401d80065b7a00cc1012a2d00460018e08801f068c6fb400d8d560a0c0304007985a09b4695400380060104014800f003a158408f81b30032281ca9280070022211c3c3800d0ce6012c01584f9009a02447fc8763014d007600e80030082347c03880392c2201ca01cc0b30051007603f80390006376c00888470f0e00a4020800f001a1a1c07b81b30096021402f8ffb003900e60158011108a48d40208003029e01c401c807f0022211c3c388490ce6010c30d815d009606d464b407f940e0062038c029000e003a014c019140e010400888470f0e003c006809100fe01c408c84cb037e012c674802903560a24b75849f1662541c599407f8022211c048878719aa103c9f54071829e000c0078041003200444238091001a02e4a9287872b1201c43118ad90ec65abc0d98aad05a6280411f80871e0601fa043c0b10022211c3f18641066e0da4a2d808680e319cc3c487a0809b583c3d0403995562ac45529585155100660018041001e006401c8073000e562201cc0190022211c3c386870006010400781db00e2013465e80f30072344202fc0a10366017a038c003001e010400c804d0d0e076c00888510f5e211c3c987870072023c0388e6101e63702038c003001e010400c804d021d00e6001800f00820064026868703b6126c05f8039264a5bfc674404d8d0e076c03881e701be126c02680bb017f15c45a640bb8d6255f40088845246a298c8378b432b0a00aa026cded20de2d1a00cc687008201340ed80bb003258a4b8d8aad0c362d1a05dc04d0166579a026c00d009a01047fc851d00825624059d5d7001d01360018142808f02fc35581d8808302cc00795d700060104007804d2c1e02cc0a786730176011c42387870f42194c3518c312bfe514a023c00d07ca1a44a878046817702ec423801081771abcb078b4d236a3702026c0b3001e00444238787000e000c3438041001a2d340ed8dc10172041426980bb009902ce0018011108e01046cc8e0b195a36945a64041801a1a8434080410166579c5868cce81670104007802b0d0e575c05984fb018603a2059c00d2c524e6c7fc408f82060242020c00d27e6211c3c3800f0c4a010404780a10366039c35580b3041213dc08480f91ff10426006817b1ff1039e0078041011e02840d9800d27e6211c3c386a100be02840d98091161a0632020c0e70122010435881092afa287c01cc00d27e6211c3c987872dd609f45a3803915d904260078091001a4fcc42887af108e1e4c3c381030212003c0b995d719a90106007809101ce00349f988510f5e211c3c987870082040c084810f800e3352084c0f31cc23442081cad901e62c72020c6810d42003466793f3108e1e4c33991b5168e2bb456c94d92d9a010495784a10c0e0aba073c00f00e2032c048828305a200340f380e701ae287434380bb168e2d0c315815f106d02ee00781e701ae0a0c47086ab001a02ec0df835d02cd039e470800d27e6211c3c386810d4202840d980e7037e083409982ff01f31a1c00e820703b5039e00680710122001c0658cf901761e247fc40439556329cb578ad6801f003c0388b3c801f039c06e800f0006010a073c00f001a0374aed8ff881bb13fc0154043802221240388a510ce625243bc400f801e004c03880e6801f003c0098071167601c46d78ca70a1201c4abe8a68801f000c0388a51001e01c459e800d27e6211c00980df16921424081400f80e233b4021800500e200349f988470f0e1a1c3398b3d03b60374bc196eb27d61be46c38db101e2003a06ec0710d0e2cf40ed85451a5102169f9905d108d010e02180710d0e2cf4042906f03b5021603880dc808701c46f1403980865a5a001c08500061a1c01c80130069000e04280130006021407b81b301f200ac0bf800d192e21f40d84003810a03dc7a3804f0026125400140f9810a004c0088849010a19cc015815d2bb6575caf340f38ec606cc07b40ed85021bfa038c0710026103c0488011108e091ca01407180e200444238815001a06dca078c2e81d3126c04284fb00e5039e0428dfe81c3041480a40df819603760098db0819703741688283000e032c1c780df1b5203846da855f01ce36fc0068011010a1a0c423884d108a37047c49303100e48d441b8f810b524fe416b861905660a943f440e7800e038406f8da92596039a070c62511c2034c9d240df800e25946df81e7000e36d416882831b7e00340088085108e21146e08f89260648d441b8f8105ae05ec3f48ebb03fa0f6ca7140cb81ba001c31282d105061aac4e080df1a2203840658db501d236fc0068011010a211c4228dc11f121d2c9819235106e3e0416b86b1163a4eac0938a4f081e3492074c0af00c637046b788230055032e31288e105a21aac0f38dbf00c6032a070c0dd000e037c47080e1049636a4073cd1102b218ec7c48a4f02f2038e088840f2bd503866d48dbf0022079c04288451b823e2491a93f90055037e00388e105a20a0c9658dbf0022079c01c8847108a36d42fb8dc1260648d47c08a1b02f5035e31282d10506035a06ecdf9000e36e206bc1c50422214cb0d407d8c4e143c03e40d5a81e3dcc70040d1872e0f440df40cf83061efa066c26713dd032e31285610bce5114b6080df1361000e00181e08193000c3be40c18006) (ReplayFast.packedGroup 6 0x74407081150a2a0b5ca3f812e802b03e400580030001002e07c81db000601cc058807d00fe076c0508029140e017c09a802a8007002c462800b0de2000c00a803f00250056087800b0056051400a815900561a9433c80030032012c06f8e450a5e05bc16b80b9174e046c431401982b2000c28780190c2a14bc04c4015809a3444a2a8038801700a400580a7002a33a40108187005500863798128802b281c094400b828a00a408084cd0016005416792f30a2a00acb1e87e1256257cc40b40158222062c08a90d0801700a40a284cd00be05140148101277e00aa001c02b004214cc0ed801502860074353827d26ae02ec0068029011a002c123800280170084299800a804303a403f800d03063b3200ac0150026017a00ac11700bd004638c86650bd61b54052870f24aa005414b93670b95000600080f702060044001867502b2087415480a101ce030c3cf877910324aa43f281db2eda0034095802902b62afca9e807f037a0cdc01681210672189c23d850f095610b2000c1db001a19e40ac8011020600a400087a110ae21a440180a100e6150407780fb03660cdc320813c800300a400e80c30142034c168893905061aac01085610c7604240a2816f01c6143c0004021a9ba02da000c00d0042043c0888145000201ec489400180260034010810f0222001449c83e100620bdc91d8223018e0a9c000806d05ca039445f81d510ea009c87f81cf00660422000c1111fca0a84012800080632c6c00940218d56004c05481810df201f4002800d022224e47bd82ed041e07cc102836d023e21dc2fc91088027281c08c400d8062003447780210bce004c96595d7092a04dc020942b1ca227847a0827f0906062ca198ef50d961b0401580f1021a0344412869907e611fcb5a838d0cda579c0628299027e538416680490076051c00b804312a101260aa95170311010e0da846280830034010803111de04dc2f380132bae12541b583570b021624715820100a204341134021919600360188013092a0514010804106be5b7400680412e7e3cd2006c36506ae0d7c0bd81230e1e010c0068561012e032457481c901e602140998087036a45ea021c123027a17dc0b98071209901067a0810d004346440188021002605640208e230f3a06ac00586c10d721b3c015813d020610541fc8011021218ec05d817d07c60222020c043232200c41b5801f0082004c24a80610d7e1b04acc9520808700c41b58043009e37348c88159002603e4078804900221a8c241812302ba015c0ed40438026007c10c919100620dac01084951e8e12ec24186cb0d7200ac1fc80430ac2370c2c980bb29460a5450b40438bee05fc0a440418026046201dd16f22da13a4892403180261254bb286c10d7213dc015851100621a6434a85cd007605dc0db86a51ec61564028403b80624b2c0098a4a806b062c5148999029500c600980350076007c24a97650d72004c28880a300d201ac08980031ef60504018403baeca004c35c849503865d942888013022610c4001802b0d4a143427b8043024e1e8c020874f00ca051408a815302a203f401d40658d820504030cf7b00ca0852021d7650a22004c021936328663d02020c0130081010ebb285110026044c0018031806201060208061012100c60098031008501860dd802b0d4a13dc0474043aeca14440098113000600ac352850d09ee1b3c0308043011f2afc51380ea80c3044c21880030d4a06340308283058e555c94982d703fa190c0594061811e33a40a2817101fa0184955955a831b044c09890751a8e00ea065c56d0195060e014810f03b6028405d801d09ee1b3c36086cb01de545c19b83410322017c001935300221a8c95e827b102502360c8808c829300440918483238e48841f18148811b035c4424071835a053a030d2d102ae0184046807083033ed4965810e82ff05cc6518de914e22d0c5898cf081d719d4075417b86be3ae20b9c167029d05b61c7837a82d30ee40df41678bb206fa0b1c5df037d057e1ca81be81af13240df40d381a6035a023c6a9008d00362b0800c82bb19e401d8e8482b7094c04988c282b300ac27f80a0829b04440c58a2918f243420a5ca8d16e227645da8b1316f902fe05f8919029e56240a6814b17d209b465d414b84fa1d8c3c588050296303c45389f08297187ca45814b14dd05366748de71152308a05fd589029e06e40a68ce91b5209f405f868913d9053630b86a502964a1450f414b8d4a07ac68882752c79030664b8ce91146351a05fc1bb0ec61e2c3c288190f2209f40a540b98c4e0302059c0bf0172230c0594003800637f20a4c003029100ee001803a828b000c53c40578006015a097c003025d050e00195a4827b000c702413380062682095c00329ad048e001846a8243000c46c411f8006256a08dc003178d046600187c4822b000c985411380060692087c00327f9042600182e08207000c70640f98006580a07bc0031b1103ce001890481d3000c4d340e78006268a06fc003197d030e0018d30817f000c68540bb8006365a05cc0031b0502ce0018b0e814f000c59b40a180062d2a048c003155d023e0018c42810f000c46b4085800623a203fc0031be101ce0018e0e80e3000c666406180062fb202fc00319ed01360018cd68097000c56d404380062f72020c003158d)))) (q (q (ReplayFast.packedGroup 6 0x64030801f0c56053c0d6806700364a343f4808505ba33ca00fc01100ea01dc1728a9912fa007c05e8047046e1c5c9d8821b05763f24053406780d61694033901c80d7018431585970c52019c38090452d6a0034a8f8a091fd9019e006807b0b2e36ca030c0610c5600640a782d7194e00442e685970da61a840428a7519e6019c038800f037209b4617800d1b720404484940301ea1ea401f80cb0609019e0068a75035a329c0428db91b8a040403d80110b2e029c168862500b204447f640618c560b5c653808514ea275c5a34051801a001a00cc051001a18ac2cb8773029e29d40d68db90202059c2cb80190556019a00ccdb914ea01ec0a781ad0202059c030801900cf04447f7405180120142011c06702f2133401193e480a300340a780510c56165c369800f1b721dcc0248a7503720404290940302f213343d4880927ca019e36c92c680a3053c043806700a2165c155800d0122014403d81ad02ce4142033c00d012201440b38041010e04040d6807b00c2414400cd6dd2702155400c910880c341149c0910c80a30104006804900d6021c04884cd0202002404685d3037200f68c580339f8a4462017c00900f5009653a8db9035a00ca009c2970025006e14980128023028c0094001801a0004033806100fa593c03f836d01a216e4008801b004a46ac156901a804b0044030807d2c9e01fc000836d004a053c0f4900900c201f403f800106da593c0088fc5081e3fa200dc01100c201f4b27806700fe00041b680d10b7240fc01291ac8023018403f807d00de0006033806100fa593c03f800d00021c64387801100364a6c32e803d11790006000800d00c201f4b278111000e00bc5058b5113d20142000c14f00720034030807d2c9e01fc0888007005e27a40288000805f00e4287802f0c4e03740584043994e010c64e405580622a82017c01300c201f4006964f014600e40888007007e27a402a802e80df385c6c381911b61019e009806100fa01bc241854900cd0046009807d0e32004432e80830da901be009806100fa038c28780678e4e028c062406180c2026401c4055829e01460d68fed00f6038200bc013002e02a43548299052a029405684c1015500d67f681ef21d1005e0098299016a02947458017002602b435484c100a1005e05680b5011602a405780a10d52003426280dd002e029c2c0857f0ac6019c4ff936f0a26027410580d0802f022c0398141001a005c00380af2b1200ac03280a90b9a028405989ff00aa02f4037816b01ee026c01a840f046e02fc0cc8b572bb613340604017815e00e403286d31416325c01d8017099a4564868912722ca03fc3a3408b80e602a4354828305f2039c05a80a50cd602ac745813f2b2501ce00980a9052e02942db80a104c227fa029d0d527b221b40f890c48053014c05d89c10062024c0b780af006214240a780290c2a511c0dc82910f1a1d3c3f3802b02ae4b440458073027100a60a7816f006214248da80290f5232b4b598c4080a727040188509016e014c05dc0af1bb5024e0578a5101ca05bc0578509193a37fc9e18ced016e218c049941a816f026401f914480e722040ee807b066e1d92003c14f04da021c207821d022201040038073036a0a443c6873b016e06b406d80c9024902de01c8009039603248614073800e00e4088840f012202ec03984cd21a1001e0a7840f008208740da82910f16201407c80b701e2001ca4580e481f30a443c687e7012201ec440802a81ef04440a78a0b143e066463c90b7141103be0778bc8803b001c0a74013803a003400940f59b2236643158d8c819b02642a84015802a04b2000c0cd000103ce00a814c806b005401a40bf802a02fa008c0110001011e00a8046815f02bc0004007802a001a078c965000103be00a818481d703d400040e9a5b2000200bc015002d00be00a802e81cf042c000406380c60002072c0151495038e00a8a7e81c3005454740df802a2a2a06ec0150a5d034e00a8fa08197005451540c9802a2b9a063c0151431031600a9218818700549de40bb802a255205cd617000102deb3e8000816b595400040b3ac9a0002058d51b000102b6a918000815352a400040a7a6fe0002052d4a70001028e349800081431bbc00040998dea000204bc01515e1024600a8d10811f0054576408d802a34a2044c0151369021e00a8a2c810b00546974081802a34aa03fc5e7000101f62f5800080e700545c640718bda0002036c01517e501ae00a8d2280d300546994065801a0442030c6950001017e00a80b480130024000405780622c5a027c031137501360188b1c809701ec016816880934c840004043805a0b62020c01518a500ee0188ab8807300540c5403380f640e2018c0dd006236c40a78015149e34440b7840f18fe00acb738cd5002a3444065826d182100c60188da918fe053c00093210b9a24fc6dc4031802a14cc68881750ada31fc0a781b9031604442078e951a1e2afa009c015081e004a014c1b9081e2afa013c105286100860168256803b49bc000401982be020488b4015a5960002009c18b016a2aca005c101015a0582001c11121a10006006800100e6000c0ed40018da6002c00080128017076c02f802901421a9c951800b003900065038000801703dc0ed800b014200a4095802b0922005402f813110f2) (q (ReplayFast.packedGroup 5 0x660a78019000600fc03f8ca2803300f400c8009193900660118c97015e00640078cac803300340118c97015e165c021803d0006327463f80190c4a282c07581ad0052414c07780252071008e01b80450a66165c02086d30d0a003c50581792cfe31040068a0b008600ec08880390052008c8684045808a165c024c5f300050116004803e8087000c01f800d00e208bc505403f993a00f60208095001a00dc01f800f007a328a01fc00d18fe00dc36986a1000600442e686750ada00fc0128045000203a401680430f5a31bc283885c8087003463f802d000617342b68043192e143c06685150dc221a440a937b194d010e0068c7f000617342808042808b003401b803f188231fc02086a1000617342b685f319461a14484967f18de059405c8abc807f003463f86a1000600442e6804519462424637803f00562b1464b821314150116006803d98fe000c00885cd01d200b46538d9d05b100de00b8cac806701f4001402985a2000c0388625035a01ec02c863b20a5007e006804c800701240068003003e001c4f9401f801a000c44580a914f600a400f8a0b022200e402f840f21aa230450f8009031e05cc53840298006021a00fc0031416007c014810514d600340018111029e0944024803900be014c86140298006271a012ccad013e0102001c00d1066000a011c00d000e27a2001c00d004602a40a78cad18fe01040018c41004a06b403d80292ad25aca012c00d015232b402082dd0d4227040249589192e05e44318009288d000e0068023008231fc0128049192e05e42668002805305e40248c96804b00940118041015232b40b2800119461a1400786dc804b00340128023008231fc0a782d72756049c0248c9702f213340888ac5007207e486a4025804602540204023809200340148091004a1334ac48023029e00cc04681b9299615bc01e4033829e017c0048032801714240b7800a805300340249589005201340bc84cd008900ce00680db2b1206b4005804c80530124012c0250d4200a4006814f1b525624011803701b606e40048de280530034024814f1b52562401480db035a017c005402182c60082014c049001251f46f64025801a009402495890152053c6e08df3099a05e40058ff103f600ca012c0a900d1008e0f186510ca64c0200fc00d009d00664978040801f006400f862b0b9a329c0a780850da629d42cb8071001e09b461781b9004a500c14887a90f16201406a86b1228a388c6dc8b47004600a429040258c56329c3698a750b2e04040068f88803f18ac00f80851b8a053a00fc5970da64da42cb801900c2007c033862b029e003401240678b2e) (ReplayFast.packedGroup 4 0x31c0618ea9008e034a003c00f0046001c046400f802e00540068019000e024408280090b2e044400f802f001e01a200fc00d012201ec0434015801a053c00480070122165c00b8089002a044404b81ad00f6003c7f68a892235001e003802900462cf2003c029138e001c006800900f60132003c00d029e000c0038625001200a400c89c7035a009c07581111fda040400f4027801a0024088801f081e009a014c00d002e0444018814f000e008c00c802914d600dc6f184cd01e500de00680230032001c0a78111002e00a45358031020a19e40494029801a00c40828009005229ec012c07b004900a600486250006009c07585a10b2e003c014802f8c76446a014c0110cf201ec002802b14e6290c4118a74804f00e402f90d101ae01ec5314007829e0034003806d155a003401380550032002406f802f0049009e01180e4804b06b400540238046007a008c0110005008e00c80270032053c01b85d30372500c2ad8679002e008c012803b00f2041ca0786ad06720d1424e82910f0a382c34280ed005100ee00c828d029d00de0dc80d8804b008c2e981b92806156c0128107281e0ce41a2937905221e343f384a90926382c014c869103e003c36d85a90b56112402d81d7019e05b2012c81b103a1f9c3c795648047174c2ad802d10b1))) (q (ReplayFast.packedGroup 3 0xcc266800c803f000c00a40118002053c0198019000e00440dc800d201e29c4a0293d48023000400180331bed00261bc8e0680070024000c001000601fc0038a710002000c03f8019029e001c040800d004a2d0a006c00d1b69000600680110002053c67c801e80232cf4006805700320054008814e800300340008057002a00640a78b3d002300945354001809200440068021003200040a78a4708ca013400185cd005a098c11d87c9138e06b40254021801a56240a7801f801a01340068019081e008200ac019011a053c00a8003001a02442e6807d005a098c0474015800e0202007c0110c4e02e423d80630a1e) (q (ReplayFast.packedGroup 2 0x640a7805100121ea43c381f50521002618282d700122c6c616401380320404032802b277e053c0038035003a4a3400d80130fd233c2008c007002e381a007c011000b00040018021002a0064003803314e2000c000814f006637a40068df7020209b409d8c2d000a003c6c640218002001c0198a710002) (ReplayFast.packedGroup 1 0x7c0008033000e0014001801914e200340058b42800701740008033000e0034538800700221b4c00780190202004c08e8003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40162 : (runProg 6 (evenMask 217) (s40162,get4 s40162 0) p40162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h56 h64 h75 h78 h84 h90 h91 h107 h108 h109 h117 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s40162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,Z6793,(R u1 Z3 1)⟩,⟨Z1034,(R (R (R Z4791 u76 76) u90 90) u109 109),Z7777,Z1034⟩,⟨Z1926,(R Z5260 u109 109),Z1926,Z1926⟩,⟨Z2726,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2726,Z2726⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),Z6934,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2074,(R Z5380 u90 90),Z2074,Z2074⟩,⟨(R u57 Z3019 57),Z6078,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z456,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7141 u108 108),Z456⟩,⟨Z1606,(R Z5001 u78 78),Z1606,Z1606⟩,⟨(R u62 Z2360 62),(R (R Z5595 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,Z6378,Z3322,Z3322⟩⟩,⟨⟨Z782,Z4651,(R (R Z7527 u28 28) u108 108),Z782⟩,⟨(R Z1790 u43 43),(R (R Z5111 u84 84) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2589,(R (R Z5735 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3550,(R Z6616 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,Z6816,(R u65 Z23 65)⟩,⟨(R u24 Z1079 24),(R Z4824 u76 76),Z7835,(R u24 Z1079 24)⟩,⟨Z1959,Z5292,Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z5954,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4072 u78 78),(R Z6994 u28 28),(R Z297 u78 78)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R Z4927 u78 78),(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨Z2143,(R Z5407 u90 90),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6132 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),Z4404,(R Z7297 u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R u1 Z1674 1),(R Z5020 u78 78),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2415,(R Z5634 u117 117),Z2415,Z2415⟩,⟨Z3382,Z6426,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4716 u117 117),(R Z7594 u28 28),(R u65 Z843 65)⟩,⟨Z1827,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1827,Z1827⟩,⟨Z2630,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2630,Z2630⟩,⟨Z3610,Z6664,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,Z6861,(R u65 Z62 65)⟩,⟨(R Z1128 u88 88),(R Z4852 u76 76),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u7 Z1987 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2875 u117 117) u120 120),Z5996,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4128 u84 84) u90 90),Z7067,(R u71 Z325 71)⟩,⟨Z1487,(R (R Z4947 u78 78) u90 90),Z1487,Z1487⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5520,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3202 126),Z6272,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),Z4467,(R (R Z7358 u28 28) u108 108),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨Z1729,(R Z5046 u78 78),Z1729,Z1729⟩,⟨(R Z2478 u64 64),Z5666,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,Z6476,Z3443,Z3443⟩⟩,⟨⟨Z887,(R (R Z4745 u76 76) u78 78),(R Z7650 u28 28),Z887⟩,⟨Z1850,(R Z5181 u84 84),Z1850,Z1850⟩,⟨Z2658,(R (R Z5787 u56 56) u120 120),Z2658,Z2658⟩,⟨Z3645,Z6702,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R Z6891 u28 28),Z161⟩,⟨(R u71 Z1174 71),(R (R Z4885 u76 76) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5361 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6028,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,(R Z7091 u108 108),(R u71 Z362 71)⟩,⟨Z1563,(R Z4981 u78 78),Z1563,Z1563⟩,⟨(R Z2267 u43 43),(R (R Z5562 u109 109) u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R Z3235 u64 64),Z6331,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4575 u117 117),(R Z7451 u28 28),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5069 u84 84) u117 117),Z1753,Z1753⟩,⟨(R u121 Z2535 121),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3500,(R Z6568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4768 u76 76) u90 90),(R Z7749 u28 28),(R Z943 u27 27)⟩,⟨Z1877,Z5222,Z1877,Z1877⟩,⟨Z2686,(R Z5837 u109 109),Z2686,Z2686⟩,⟨Z3707,Z6734,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z6798,(R u1 Z7 1)⟩,⟨Z1046,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7791 u108 108),Z1046⟩,⟨Z1930,Z5267,Z1930,Z1930⟩,⟨Z2735,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4036 u76 76) u117 117),Z6945,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1296,(R (R Z4911 u78 78) u84 84),Z1296,Z1296⟩,⟨(R Z2080 u120 120),(R (R Z5392 u90 90) u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3079,(R Z6088 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z462,(R Z4312 u90 90),Z7150,Z462⟩,⟨Z1638,(R Z5006 u78 78),Z1638,Z1638⟩,⟨(R u62 Z2367 62),(R (R Z5605 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3341,(R Z6386 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R (R Z4664 u56 56) u120 120),Z7559,(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1799 107),(R Z5117 u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2602,Z5741,Z2602,Z2602⟩,⟨Z3566,Z6628,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3803,Z6822,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u24 Z1092 24),(R Z4832 u76 76),Z7848,(R u24 Z1092 24)⟩,⟨Z1968,Z5301,Z1968,Z1968⟩,⟨Z2825,Z5966,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4089 u78 78) u109 109),(R Z6999 u28 28),(R u7 Z306 7)⟩,⟨Z1447,(R Z4932 u78 78),Z1447,Z1447⟩,⟨Z2159,(R (R Z5414 u90 90) u117 117),Z2159,Z2159⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6160,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4411 u56 56) u120 120),Z7314,Z602⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5033 u56 56) u78 78) u109 109) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u43 43),(R (R Z5640 u56 56) u120 120),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3388,(R Z6434 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4727 u56 56) u120 120),Z7603,(R u65 Z851 65)⟩,⟨Z1831,(R (R Z5166 u84 84) u109 109),Z1831,Z1831⟩,⟨Z2634,(R (R Z5771 u56 56) u120 120),Z2634,Z2634⟩,⟨Z3615,Z6672,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z6868,(R u65 Z66 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z4862 u76 76),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u7 Z1995 7),(R Z5342 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6004,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R Z4161 u84 84),(R Z7072 u28 28),Z334⟩,⟨Z1497,(R (R Z4951 u78 78) u90 90),Z1497,Z1497⟩,⟨Z2253,(R Z5538 u117 117),Z2253,Z2253⟩,⟨(R u126 Z3206 126),Z6286,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z661,(R (R Z4504 u56 56) u120 120),(R Z7379 u108 108),Z661⟩,⟨Z1735,(R (R Z5053 u78 78) u117 117),Z1735,Z1735⟩,⟨Z2495,(R (R (R Z5684 u56 56) u109 109) u120 120),Z2495,Z2495⟩,⟨Z3451,Z6486,Z3451,Z3451⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4749 u76 76) u78 78),(R Z7683 u108 108),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,(R (R Z5189 u84 84) u117 117),Z1857,Z1857⟩,⟨(R Z2664 u123 123),(R (R (R Z5820 u56 56) u109 109) u120 120),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3653,Z6712,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z165,Z3882,Z6895,Z165⟩,⟨(R u24 Z1184 24),(R (R Z4890 u76 76) u117 117),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2035,(R Z5366 u90 90),Z2035,Z2035⟩,⟨(R u121 Z2960 121),Z6032,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4248,(R Z7103 u108 108),(R u71 Z369 71)⟩,⟨Z1577,(R Z4986 u78 78),Z1577,Z1577⟩,⟨Z2310,(R (R Z5569 u56 56) u120 120),Z2310,Z2310⟩,⟨(R Z3260 u123 123),Z6340,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z761,(R Z4623 u109 109),Z7459,Z761⟩,⟨Z1757,(R (R Z5075 u84 84) u90 90),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z5710,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3506,Z6580,Z3506,Z3506⟩⟩,⟨⟨(R u24 Z971 24),(R Z4774 u76 76),(R Z7754 u28 28),(R u24 Z971 24)⟩,⟨Z1893,(R Z5231 u117 117),Z1893,Z1893⟩,⟨Z2695,(R (R Z5844 u56 56) u120 120),Z2695,Z2695⟩,⟨Z3715,Z6740,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,Z6804,(R u1 Z13 1)⟩,⟨Z1054,(R Z4813 u76 76),Z7801,Z1054⟩,⟨Z1937,(R (R Z5274 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2744,Z5874,Z2744,Z2744⟩⟩,⟨⟨Z269,(R Z4056 u78 78),(R Z6961 u28 28),Z269⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5396 u90 90) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6100,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90),Z4376,(R Z7159 u108 108),(R (R (R (R Z489 u73 73) u76 76) u78 78) u90 90)⟩,⟨(R Z1654 u88 88),(R Z5011 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u126 Z2391 126),(R (R Z5614 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3355,Z6404,Z3355,Z3355⟩⟩,⟨⟨Z811,Z4692,Z7571,Z811⟩,⟨Z1819,(R (R Z5134 u84 84) u117 117),Z1819,Z1819⟩,⟨Z2610,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2610,Z2610⟩,⟨Z3589,(R Z6640 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R Z6843 u28 28),(R u1 Z38 1)⟩,⟨Z1108,(R Z4837 u76 76),Z1108,Z1108⟩,⟨Z1973,(R Z5309 u117 117),Z1973,Z1973⟩,⟨(R Z2848 u56 56),Z5974,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4096 u78 78),(R Z7032 u108 108),(R u7 Z311 7)⟩,⟨(R Z1469 u30 30),(R Z4936 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2171,Z5509,Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z6236,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z609,Z4420,Z7325,Z609⟩,⟨(R u65 Z1703 65),(R Z5037 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5650 u56 56) u120 120),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3415,Z6448,Z3415,Z3415⟩⟩,⟨⟨Z859,(R (R (R Z4735 u76 76) u78 78) u90 90),Z7613,Z859⟩,⟨Z1835,(R (R Z5170 u84 84) u109 109),Z1835,Z1835⟩,⟨Z2642,(R (R Z5776 u56 56) u120 120),Z2642,Z2642⟩,⟨Z3620,Z6680,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z6879 u108 108),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z4866 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R (R Z5348 u90 90) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z6012,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7078 u108 108),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),(R Z4969 u78 78),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2257,(R Z5543 u109 109),Z2257,Z2257⟩,⟨(R u126 Z3210 126),Z6300,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z675 u30 30),Z4528,(R Z7401 u28 28),(R Z675 u30 30)⟩,⟨Z1741,(R (R Z5057 u84 84) u90 90),Z1741,Z1741⟩,⟨(R Z2503 u108 108),(R (R Z5690 u56 56) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3458,(R Z6542 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4754 u76 76) u84 84),(R Z7736 u28 28),(R Z915 u90 90)⟩,⟨(R Z1866 u108 108),(R Z5197 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2669,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2669,Z2669⟩,⟨Z3668,Z6717,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z3980 u76 76) u84 84),Z6899,(R (R Z189 u67 67) u76 76)⟩,⟨(R u24 Z1199 24),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2054 u56 56),(R Z5371 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u121 Z2964 121) u123 123),Z6048,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z440,(R Z4275 u90 90),Z7116,Z440⟩,⟨Z1583,(R Z4990 u78 78),Z1583,Z1583⟩,⟨Z2319,(R (R Z5578 u56 56) u120 120),Z2319,Z2319⟩,⟨(R u126 Z3293 126),Z6352,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z771,(R (R Z4635 u109 109) u117 117),(R Z7484 u108 108),Z771⟩,⟨Z1761,(R (R Z5082 u84 84) u90 90),Z1761,Z1761⟩,⟨Z2573,Z5715,Z2573,Z2573⟩,⟨Z3522,Z6594,Z3522,Z3522⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4780 u76 76) u117 117),(R Z7761 u28 28),(R u24 Z977 24)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5240,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5850 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3729,Z6747,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z6809,(R u1 Z17 1)⟩,⟨(R Z1074 u117 117),(R (R Z4818 u76 76) u109 109),Z7822,(R Z1074 u117 117)⟩,⟨Z1952,(R Z5286 u109 109),Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z5918,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R Z4067 u78 78),(R Z6978 u108 108),Z292⟩,⟨(R u91 (R u75 Z1373 75) 91),(R Z4923 u78 78),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5401 u90 90),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6114,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z559,(R Z4392 u109 109),(R Z7168 u108 108),Z559⟩,⟨Z1659,(R Z5016 u78 78),Z1659,Z1659⟩,⟨Z2404,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2404,Z2404⟩,⟨Z3373,Z6418,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z4707,(R Z7590 u28 28),(R u1 Z823 1)⟩,⟨Z1823,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1823,Z1823⟩,⟨Z2619,(R (R Z5751 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3596,Z6650,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z6852 u108 108),(R u1 Z42 1)⟩,⟨(R Z1124 u88 88),(R Z4843 u76 76),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1977,(R Z5330 u90 90),Z1977,Z1977⟩,⟨Z2869,Z5984,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z317 7),(R Z4116 u78 78),(R Z7058 u28 28),(R u7 Z317 7)⟩,⟨Z1475,(R (R Z4942 u78 78) u90 90),Z1475,Z1475⟩,⟨(R Z2186 u108 108),Z5514,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3198 126),(R Z6256 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,Z4448,Z7336,Z621⟩,⟨Z1720,(R Z5041 u78 78),Z1720,Z1720⟩,⟨Z2463,(R (R Z5660 u56 56) u120 120),Z2463,Z2463⟩,⟨Z3434,Z6464,Z3434,Z3434⟩⟩,⟨⟨Z879,(R (R Z4740 u76 76) u78 78),(R Z7628 u108 108),Z879⟩,⟨Z1844,(R Z5176 u84 84),Z1844,Z1844⟩,⟨Z2649,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2649,Z2649⟩,⟨Z3637,(R Z6692 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,Z6886,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4881 u76 76) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5356 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6020,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4188 u84 84),Z7082,(R u24 (R u7 Z342 7) 24)⟩,⟨Z1555,(R (R (R Z4976 u56 56) u78 78) u120 120),Z1555,Z1555⟩,⟨Z2261,Z5550,Z2261,Z2261⟩,⟨Z3231,Z6322,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4544 u56 56) u120 120),(R Z7430 u108 108),(R u7 Z707 7)⟩,⟨Z1749,(R (R Z5065 u84 84) u109 109),Z1749,Z1749⟩,⟨Z2507,(R (R Z5695 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3472,(R Z6560 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z924,(R (R Z4762 u76 76) u84 84),(R Z7742 u28 28),Z924⟩,⟨(R Z1870 u108 108),(R (R Z5204 u90 90) u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2676,(R (R Z5833 u109 109) u117 117),Z2676,Z2676⟩,⟨Z3691,Z6722,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3988 u76 76) u90 90),(R Z6922 u28 28),Z194⟩,⟨(R (R u24 Z1207 24) u56 56),(R (R (R Z4901 u56 56) u76 76) u120 120),(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨Z2061,(R Z5376 u90 90),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6056,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z447,(R Z4288 u90 90),(R Z7132 u28 28),Z447⟩,⟨(R u91 Z1592 91),(R Z4996 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u62 Z2351 62),(R (R Z5585 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3306 126),(R Z6364 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z777,(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7502 u28 28),Z777⟩,⟨Z1765,(R (R Z5107 u84 84) u109 109),Z1765,Z1765⟩,⟨Z2582,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2582,Z2582⟩,⟨Z3531,Z6604,Z3531,Z3531⟩⟩,⟨⟨Z986,(R (R Z4785 u76 76) u90 90),(R Z7768 u28 28),Z986⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5250 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3737,Z6779,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z6794,(R u1 Z4 1)⟩,⟨Z1038,(R (R Z4792 u76 76) u90 90),(R Z7778 u108 108),Z1038⟩,⟨Z1927,Z5261,Z1927,Z1927⟩,⟨Z2729,(R Z5865 u117 117),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4019 u76 76) u109 109),(R Z6936 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4908 u78 78) u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2077 u120 120),(R Z5381 u90 90),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z6080,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z458,(R (R (R Z4304 u56 56) u90 90) u120 120),Z7146,Z458⟩,⟨(R u24 Z1614 24),(R Z5002 u78 78),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u62 Z2362 62),Z5596,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z6380,Z3326,Z3326⟩⟩,⟨⟨Z783,Z4652,(R Z7529 u28 28),Z783⟩,⟨(R Z1791 u43 43),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2590,Z5736,Z2590,Z2590⟩,⟨Z3551,Z6620,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z6817,(R u65 Z29 65)⟩,⟨Z1082,(R Z4825 u76 76),(R Z7838 u108 108),Z1082⟩,⟨Z1960,(R Z5294 u117 117),Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z5956,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4081 u78 78),(R Z6995 u28 28),(R Z298 u78 78)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4929 u78 78) u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2149,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6138,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R Z4407 u117 117),Z7298,(R (R Z571 u11 11) u28 28)⟩,⟨(R u65 Z1689 65),(R (R Z5029 u78 78) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,(R (R Z5635 u56 56) u120 120),Z2417,Z2417⟩,⟨Z3384,Z6428,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4721 u56 56) u120 120),(R Z7595 u28 28),(R u65 Z845 65)⟩,⟨Z1828,(R Z5155 u84 84),Z1828,Z1828⟩,⟨Z2631,(R Z5767 u109 109),Z2631,Z2631⟩,⟨Z3611,Z6666,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z6864,(R u65 Z63 65)⟩,⟨Z1129,(R (R (R Z4856 u56 56) u76 76) u120 120),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z5338 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u120 120),Z5998,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4136 u84 84),Z7068,(R u71 Z326 71)⟩,⟨Z1490,(R (R (R Z4948 u78 78) u90 90) u117 117),Z1490,Z1490⟩,⟨(R u107 (R u75 Z2230 75) 107),(R (R Z5529 u56 56) u120 120),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 Z3203 126),Z6276,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z653,Z4472,(R Z7360 u28 28),Z653⟩,⟨Z1730,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1730,Z1730⟩,⟨(R Z2480 u64 64),(R (R Z5669 u56 56) u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3445,(R Z6478 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z889,(R (R Z4746 u76 76) u78 78),(R Z7651 u28 28),Z889⟩,⟨Z1851,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1851,Z1851⟩,⟨(R Z2660 u123 123),(R Z5817 u109 109),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3647,Z6704,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,Z3879,Z6892,Z162⟩,⟨(R u71 Z1175 71),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z5362 u90 90),Z2024,Z2024⟩,⟨(R u121 Z2953 121),Z6029,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4236,Z7093,(R u71 Z364 71)⟩,⟨Z1568,(R (R Z4983 u78 78) u109 109),Z1568,Z1568⟩,⟨Z2299,(R (R (R Z5563 u56 56) u109 109) u120 120),Z2299,Z2299⟩,⟨Z3257,Z6332,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4579 u56 56) u120 120),Z7456,(R u7 Z725 7)⟩,⟨Z1754,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R (R Z5705 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3501,Z6572,Z3501,Z3501⟩⟩,⟨⟨(R u91 Z958 91),(R Z4771 u76 76),(R (R Z7750 u28 28) u108 108),(R u91 Z958 91)⟩,⟨Z1879,Z5223,Z1879,Z1879⟩,⟨(R Z2689 u56 56),(R (R Z5840 u56 56) u120 120),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3708,Z6735,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3760,Z6799,(R u1 Z9 1)⟩,⟨Z1047,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R Z7792 u108 108),Z1047⟩,⟨Z1931,(R Z5269 u109 109),Z1931,Z1931⟩,⟨Z2738,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2738,Z2738⟩⟩,⟨⟨Z247,(R (R (R Z4040 u56 56) u76 76) u120 120),Z6954,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4914 u78 78) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),(R (R (R Z5393 u90 90) u109 109) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3092 u64 64),Z6092,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z464,Z4369,(R Z7154 u108 108),Z464⟩,⟨Z1642,(R (R Z5008 u78 78) u117 117),Z1642,Z1642⟩,⟨(R u62 Z2368 62),Z5606,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,Z6392,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z4676,(R Z7562 u108 108),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1805 107),(R (R Z5119 u84 84) u109 109),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2605,Z5742,Z2605,Z2605⟩,⟨Z3568,Z6632,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R Z6840 u28 28),Z35⟩,⟨Z1095,(R (R Z4834 u76 76) u117 117),(R Z7849 u108 108),Z1095⟩,⟨Z1969,Z5302,Z1969,Z1969⟩,⟨Z2836,Z5968,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4091 u78 78) u109 109),(R Z7005 u108 108),(R u7 Z308 7)⟩,⟨Z1459,(R (R Z4933 u78 78) u117 117),Z1459,Z1459⟩,⟨Z2160,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2160,Z2160⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6162,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z603,(R (R Z4412 u56 56) u120 120),(R Z7316 u108 108),Z603⟩,⟨(R u65 Z1698 65),(R (R Z5034 u78 78) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u43 43),(R (R Z5644 u56 56) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3390,(R Z6436 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4728 u56 56) u120 120),Z7607,(R u65 Z853 65)⟩,⟨Z1832,(R (R Z5167 u84 84) u109 109),Z1832,Z1832⟩,⟨Z2635,Z5772,Z2635,Z2635⟩,⟨Z3616,(R Z6674 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z6874 u108 108),(R u65 Z67 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z4863 u76 76),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u7 Z1996 7),(R (R Z5344 u90 90) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6006,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4168 u84 84),Z7073,(R u7 Z335 7)⟩,⟨Z1498,(R Z4966 u78 78),Z1498,Z1498⟩,⟨Z2254,(R (R Z5539 u56 56) u120 120),Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z6288,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z663,Z4516,(R Z7384 u108 108),Z663⟩,⟨Z1736,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1736,Z1736⟩,⟨Z2500,(R Z5686 u109 109),Z2500,Z2500⟩,⟨Z3452,Z6488,Z3452,Z3452⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4750 u76 76) u78 78),(R Z7733 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1860,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1860,Z1860⟩,⟨(R Z2665 u123 123),(R Z5821 u109 109),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3661,Z6713,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z166,Z3883,Z6896,Z166⟩,⟨(R u24 Z1187 24),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2041,(R Z5367 u90 90),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4260 u90 90),Z7105,(R u1 Z392 1)⟩,⟨(R Z1579 u27 27),(R (R Z4987 u78 78) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2313,Z5570,Z2313,Z2313⟩,⟨Z3261,Z6342,Z3261,Z3261⟩⟩,⟨⟨Z764,(R Z4624 u109 109),Z7467,Z764⟩,⟨Z1758,(R (R Z5077 u84 84) u90 90),Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z5711,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3517,Z6584,Z3517,Z3517⟩⟩,⟨⟨Z973,(R (R Z4776 u76 76) u109 109),(R (R Z7755 u28 28) u108 108),Z973⟩,⟨Z1894,(R (R Z5232 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2700,Z5846,Z2700,Z2700⟩,⟨Z3725,Z6741,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z6805,(R u1 Z14 1)⟩,⟨Z1070,(R Z4814 u76 76),(R Z7808 u108 108),Z1070⟩,⟨Z1940,Z5275,Z1940,Z1940⟩,⟨Z2745,Z5878,Z2745,Z2745⟩⟩,⟨⟨Z270,(R (R Z4059 u78 78) u90 90),Z6964,Z270⟩,⟨(R u91 Z1369 91),(R (R Z4919 u78 78) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2093 57),(R Z5397 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3115,Z6108,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z4380,Z7161,(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R Z1656 u88 88),(R (R Z5013 u78 78) u109 109),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5615,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3357,(R Z6410 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4699 u56 56) u120 120),Z7577,(R u1 Z814 1)⟩,⟨Z1820,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1820,Z1820⟩,⟨Z2611,(R Z5748 u117 117),Z2611,Z2611⟩,⟨Z3591,Z6642,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R (R Z6844 u28 28) u108 108),(R u1 Z39 1)⟩,⟨Z1110,(R Z4839 u76 76),Z1110,Z1110⟩,⟨Z1974,(R (R Z5310 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2849 u56 56),Z5976,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4104 u78 78),(R Z7033 u108 108),(R u7 Z314 7)⟩,⟨(R Z1470 u30 30),(R (R Z4938 u78 78) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2180,Z5510,Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6240,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z615,Z4431,Z7326,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5038 u78 78) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R (R Z5651 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3417,(R Z6456 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R Z4737 u76 76) u78 78),Z7617,Z864⟩,⟨Z1836,(R (R Z5171 u84 84) u109 109),Z1836,Z1836⟩,⟨Z2643,Z5777,Z2643,Z2643⟩,⟨Z3632,Z6682,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R Z6880 u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z4867 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),(R Z6014 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7079,(R u7 Z339 7)⟩,⟨(R u126 Z1541 126),(R (R Z4971 u78 78) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2258,(R Z5547 u117 117),Z2258,Z2258⟩,⟨Z3211,Z6304,Z3211,Z3211⟩⟩,⟨⟨(R Z676 u30 30),Z4536,(R Z7413 u28 28),(R Z676 u30 30)⟩,⟨Z1743,(R Z5059 u84 84),Z1743,Z1743⟩,⟨Z2504,Z5691,Z2504,Z2504⟩,⟨Z3469,(R Z6544 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4755 u76 76) u84 84),(R (R Z7737 u28 28) u108 108),(R (R Z916 u84 84) u90 90)⟩,⟨Z1867,(R Z5198 u90 90),Z1867,Z1867⟩,⟨Z2670,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2670,Z2670⟩,⟨Z3670,Z6718,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z3984 u76 76),Z6900,(R (R Z190 u67 67) u84 84)⟩,⟨(R u24 Z1203 24),(R Z4897 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2055 u56 56),(R Z5372 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6050,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z441,(R Z4276 u90 90),(R Z7128 u28 28),Z441⟩,⟨(R u91 Z1586 91),(R Z4991 u78 78),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2320,(R (R (R Z5581 u56 56) u117 117) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3294 126),Z6354,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z772,(R (R Z4636 u109 109) u117 117),(R Z7491 u28 28),Z772⟩,⟨Z1762,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1762,Z1762⟩,⟨Z2576,Z5716,Z2576,Z2576⟩,⟨Z3524,Z6596,Z3524,Z3524⟩⟩,⟨⟨Z980,(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z7764 u28 28) u108 108),Z980⟩,⟨(R Z1919 u109 109),(R (R Z5244 u56 56) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z5851 u56 56) u120 120),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3732,Z6764,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z6810,(R u1 Z18 1)⟩,⟨(R Z1075 u117 117),(R Z4820 u76 76),(R Z7823 u108 108),(R Z1075 u117 117)⟩,⟨Z1953,(R (R Z5288 u109 109) u117 117),Z1953,Z1953⟩,⟨(R u62 Z2781 62),Z5926,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4068 u78 78),Z6980,(R Z294 u78 78)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R Z4924 u78 78),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨Z2136,(R Z5402 u90 90),Z2136,Z2136⟩,⟨(R (R Z3121 u108 108) u123 123),Z6118,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z561,Z4393,(R Z7169 u108 108),Z561⟩,⟨(R u1 Z1663 1),(R (R Z5017 u78 78) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,(R Z5631 u109 109),Z2405,Z2405⟩,⟨Z3375,Z6420,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z828 1),Z4708,(R Z7591 u28 28),(R u1 Z828 1)⟩,⟨Z1824,(R Z5146 u84 84),Z1824,Z1824⟩,⟨Z2620,(R Z5761 u109 109),Z2620,Z2620⟩,⟨Z3606,Z6652,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z6856,(R u1 Z43 1)⟩,⟨(R Z1125 u88 88),(R (R Z4845 u76 76) u117 117),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u7 Z1981 7),(R (R Z5332 u90 90) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z5990 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4119 u78 78),Z7059,(R u71 Z318 71)⟩,⟨Z1481,(R (R (R Z4944 u78 78) u90 90) u109 109),Z1481,Z1481⟩,⟨Z2187,(R Z5517 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3199 126),Z6260,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z623,Z4452,Z7337,Z623⟩,⟨Z1723,(R (R Z5043 u78 78) u117 117),Z1723,Z1723⟩,⟨Z2472,Z5661,Z2472,Z2472⟩,⟨Z3437,Z6466,Z3437,Z3437⟩⟩,⟨⟨Z882,(R (R Z4741 u76 76) u78 78),(R Z7629 u108 108),Z882⟩,⟨Z1845,(R Z5177 u84 84),Z1845,Z1845⟩,⟨Z2651,(R Z5784 u117 117),Z2651,Z2651⟩,⟨Z3641,(R Z6694 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,Z6887,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4882 u76 76) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5357 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2948 57),Z6022,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4197,Z7083,(R u7 Z343 7)⟩,⟨Z1556,(R Z4977 u78 78),Z1556,Z1556⟩,⟨Z2262,(R Z5559 u109 109),Z2262,Z2262⟩,⟨(R Z3232 u64 64),Z6324,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4548,(R Z7445 u28 28),(R u7 Z713 7)⟩,⟨Z1750,(R Z5066 u84 84),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z5696,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,(R Z6562 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7743 u28 28),(R Z938 u27 27)⟩,⟨Z1871,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1871,Z1871⟩,⟨Z2680,(R (R Z5834 u109 109) u117 117),Z2680,Z2680⟩,⟨Z3692,Z6724,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3996 u76 76),Z6923,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1235,Z1235⟩,⟨Z2067,(R Z5377 u90 90),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6068,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z451,(R Z4292 u90 90),(R (R Z7133 u28 28) u108 108),Z451⟩,⟨Z1594,(R Z4997 u78 78),Z1594,Z1594⟩,⟨(R u62 Z2354 62),Z5586,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,Z6368,Z3318,Z3318⟩⟩,⟨⟨Z778,(R Z4644 u109 109),Z7507,Z778⟩,⟨(R Z1787 u43 43),(R Z5108 u84 84),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2584,(R Z5731 u109 109),Z2584,Z2584⟩,⟨Z3545,Z6608,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z989 24),(R (R Z4786 u76 76) u90 90),Z7769,(R u24 Z989 24)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5255 u56 56) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2720,(R Z5859 u117 117),Z2720,Z2720⟩,⟨Z3739,Z6780,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R Z6796 u28 28),(R u1 Z5 1)⟩,⟨Z1041,(R (R Z4793 u76 76) u90 90),(R Z7787 u108 108),Z1041⟩,⟨Z1928,(R (R Z5265 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2731,(R (R Z5866 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4024 u76 76),Z6937,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4909 u78 78) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2078,(R (R Z5390 u90 90) u109 109),Z2078,Z2078⟩,⟨(R u57 Z3029 57),Z6081,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z4308 u90 90),Z7147,Z459⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5004 u78 78) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2364 62),Z5598,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z6382,Z3333,Z3333⟩⟩,⟨⟨Z804,Z4656,(R Z7535 u108 108),Z804⟩,⟨(R u107 Z1793 107),(R Z5113 u84 84),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,Z5737,Z2596,Z2596⟩,⟨Z3563,Z6622,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R Z6819 u28 28),(R u65 Z30 65)⟩,⟨(R u24 Z1088 24),(R Z4828 u76 76),Z7841,(R u24 Z1088 24)⟩,⟨Z1963,(R (R Z5295 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z5958,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4083 u78 78),(R Z6996 u28 28),(R u7 Z302 7)⟩,⟨(R u91 Z1427 91),(R Z4930 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2151,(R Z5411 u90 90),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6152,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4408 u117 117),Z7302,(R Z572 u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5030 u78 78) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z5636,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3385,Z6430,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4723 u56 56) u120 120),(R Z7596 u28 28),(R u65 Z847 65)⟩,⟨Z1829,(R Z5156 u84 84),Z1829,Z1829⟩,⟨Z2632,Z5768,Z2632,Z2632⟩,⟨Z3613,Z6668,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z6865 u108 108),(R u65 Z64 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R Z4860 u76 76) u109 109),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u7 Z1992 7),(R Z5339 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u117 117),Z6000,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4140 u84 84),Z7069,(R u71 Z332 71)⟩,⟨Z1495,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z1495,Z1495⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5534 u109 109),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3204 126),(R Z6280 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z654,Z4485,(R Z7366 u108 108),Z654⟩,⟨Z1732,(R Z5050 u78 78),Z1732,Z1732⟩,⟨Z2484,Z5670,Z2484,Z2484⟩,⟨Z3446,(R Z6480 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z897,(R (R (R Z4747 u76 76) u78 78) u117 117),Z7672,Z897⟩,⟨Z1854,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1854,Z1854⟩,⟨(R Z2661 u123 123),(R Z5818 u109 109),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3649,Z6708,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z163,Z3880,Z6893,Z163⟩,⟨(R Z1177 u88 88),(R Z4887 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2030,(R Z5363 u90 90),Z2030,Z2030⟩,⟨(R u121 Z2958 121),Z6030,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4243 u56 56) u120 120),(R Z7097 u28 28),(R u71 Z365 71)⟩,⟨Z1569,(R Z4984 u78 78),Z1569,Z1569⟩,⟨Z2304,(R Z5564 u109 109),Z2304,Z2304⟩,⟨(R Z3258 u123 123),(R Z6334 u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z758,(R (R Z4580 u56 56) u120 120),(R Z7457 u108 108),Z758⟩,⟨Z1755,(R Z5071 u84 84),Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R (R Z5706 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3503,Z6574,Z3503,Z3503⟩⟩,⟨⟨(R u91 Z961 91),(R Z4772 u76 76),(R Z7752 u28 28),(R u91 Z961 91)⟩,⟨Z1885,Z5224,Z1885,Z1885⟩,⟨(R Z2691 u56 56),Z5842,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3710,(R Z6738 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,Z6800,(R u1 Z10 1)⟩,⟨Z1049,(R (R Z4797 u76 76) u90 90),Z7798,Z1049⟩,⟨Z1934,Z5270,Z1934,Z1934⟩,⟨Z2740,(R Z5871 u117 117),Z2740,Z2740⟩⟩,⟨⟨Z267,(R Z4047 u76 76),(R Z6955 u108 108),Z267⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4915 u78 78) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6094,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90),Z4371,Z7156,(R (R (R (R Z487 u73 73) u76 76) u78 78) u90 90)⟩,⟨Z1644,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1644,Z1644⟩,⟨(R u126 Z2386 126),(R Z5609 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,Z6394,Z3352,Z3352⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4683 u56 56) u120 120),Z7566,(R (R Z808 u78 78) u79 79)⟩,⟨(R Z1814 u67 67),(R Z5120 u84 84),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2607,(R (R Z5744 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3569,Z6636,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R Z6841 u28 28),(R u1 Z36 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7851 u108 108),(R Z1101 u30 30)⟩,⟨Z1971,(R (R Z5304 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2839,Z5970,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4092 u78 78) u109 109),Z7007,(R u7 Z309 7)⟩,⟨Z1461,(R (R (R Z4934 u56 56) u78 78) u120 120),Z1461,Z1461⟩,⟨Z2161,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2161,Z2161⟩,⟨(R u62 Z3181 62),Z6164,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z605,Z4416,Z7320,Z605⟩,⟨(R u65 Z1700 65),(R (R Z5035 u78 78) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2432 107),Z5646,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3412,Z6440,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4733 u76 76) u78 78) u84 84),(R Z7608 u108 108),(R u65 Z854 65)⟩,⟨Z1833,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1833,Z1833⟩,⟨Z2637,Z5773,Z2637,Z2637⟩,⟨Z3618,(R Z6676 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,Z6876,(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z5345 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z6008,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4171 u84 84),Z7075,(R u7 Z336 7)⟩,⟨Z1499,(R Z4967 u78 78),Z1499,Z1499⟩,⟨Z2255,Z5540,Z2255,Z2255⟩,⟨(R u126 Z3208 126),Z6292,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z665,(R Z4523 u109 109),(R Z7393 u108 108),Z665⟩,⟨Z1738,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1738,Z1738⟩,⟨(R Z2501 u108 108),Z5687,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3454,Z6492,Z3454,Z3454⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4751 u76 76) u84 84),(R Z7734 u28 28),(R Z913 u84 84)⟩,⟨Z1863,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1863,Z1863⟩,⟨Z2666,(R Z5822 u109 109),Z2666,Z2666⟩,⟨Z3663,Z6715,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z180,Z3886,(R Z6897 u108 108),Z180⟩,⟨(R u24 Z1193 24),(R Z4893 u76 76),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2052,(R (R Z5369 u90 90) u117 117),Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4263 u90 90),(R Z7108 u28 28),(R u1 Z404 1)⟩,⟨(R u91 Z1580 91),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2316,(R (R Z5574 u56 56) u120 120),Z2316,Z2316⟩,⟨(R Z3263 u123 123),Z6348,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z768,(R Z4627 u109 109),Z7474,Z768⟩,⟨Z1759,(R (R Z5078 u84 84) u90 90),Z1759,Z1759⟩,⟨Z2560,(R Z5713 u117 117),Z2560,Z2560⟩,⟨Z3519,(R Z6588 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z974,(R Z4777 u76 76),(R Z7757 u28 28),Z974⟩,⟨Z1895,Z5233,Z1895,Z1895⟩,⟨Z2706,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2706,Z2706⟩,⟨Z3726,(R Z6744 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z6806,(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R Z4815 u76 76),Z7810,(R Z1072 u117 117)⟩,⟨Z1943,Z5276,Z1943,Z1943⟩,⟨Z2772,Z5898,Z2772,Z2772⟩⟩,⟨⟨Z271,(R (R Z4060 u78 78) u90 90),(R Z6972 u28 28),Z271⟩,⟨(R u91 (R u75 Z1370 75) 91),(R (R Z4920 u78 78) u84 84),(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5398 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6111,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u90 90),Z4383,(R Z7163 u108 108),(R (R (R Z491 u73 73) u78 78) u90 90)⟩,⟨(R Z1657 u88 88),(R Z5014 u78 78),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2401,Z5616,Z2401,Z2401⟩,⟨Z3359,(R Z6412 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4700 u56 56) u120 120),(R Z7588 u28 28),(R u1 Z817 1)⟩,⟨Z1821,(R Z5138 u84 84),Z1821,Z1821⟩,⟨Z2612,(R Z5749 u117 117),Z2612,Z2612⟩,⟨Z3593,Z6644,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z6846 u28 28),(R u1 Z40 1)⟩,⟨Z1119,(R (R Z4841 u76 76) u109 109),Z1119,Z1119⟩,⟨Z1975,(R (R Z5311 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2850 u56 56),Z5978,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4111 u56 56) u78 78) u120 120),Z7053,(R u7 Z315 7)⟩,⟨(R Z1471 u30 30),(R (R Z4939 u78 78) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2183 u108 108),Z5511,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3195 126),Z6244,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z618,(R Z4439 u109 109),(R Z7333 u28 28),Z618⟩,⟨Z1706,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1706,Z1706⟩,⟨Z2459,Z5653,Z2459,Z2459⟩,⟨Z3420,Z6460,Z3420,Z3420⟩⟩,⟨⟨Z875,(R (R Z4738 u76 76) u78 78),Z7622,Z875⟩,⟨Z1837,(R Z5172 u84 84),Z1837,Z1837⟩,⟨Z2645,(R (R Z5780 u56 56) u120 120),Z2645,Z2645⟩,⟨Z3633,Z6688,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z6883,Z87⟩,⟨(R u7 Z1148 7),(R (R Z4877 u76 76) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z5351 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z6016 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7080,(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z4972 u78 78),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2259,(R (R Z5548 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3229,(R Z6310 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z677 u30 30),(R Z4540 u117 117),Z7414,(R Z677 u30 30)⟩,⟨Z1744,(R Z5060 u84 84),Z1744,Z1744⟩,⟨(R Z2505 u108 108),Z5692,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3470,(R Z6548 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z917,(R (R Z4756 u76 76) u84 84),(R Z7739 u28 28),Z917⟩,⟨(R Z1868 u108 108),(R (R Z5200 u90 90) u109 109),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2674,(R Z5831 u109 109),Z2674,Z2674⟩,⟨Z3689,Z6719,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z3985 u76 76) u90 90),Z6918,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R u24 Z1205 24) u56 56),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨(R Z2056 u56 56),(R (R Z5374 u90 90) u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6052,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z444,(R (R Z4283 u90 90) u109 109),(R Z7129 u28 28),Z444⟩,⟨Z1588,(R (R Z4994 u78 78) u109 109),Z1588,Z1588⟩,⟨Z2321,(R Z5583 u117 117),Z2321,Z2321⟩,⟨(R u126 Z3302 126),Z6356,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z774,(R (R (R Z4637 u56 56) u109 109) u120 120),(R Z7497 u108 108),Z774⟩,⟨Z1763,(R (R Z5086 u84 84) u90 90),Z1763,Z1763⟩,⟨Z2579,(R Z5726 u109 109),Z2579,Z2579⟩,⟨Z3525,Z6600,Z3525,Z3525⟩⟩,⟨⟨(R u24 Z982 24),(R Z4782 u76 76),(R (R Z7765 u28 28) u108 108),(R u24 Z982 24)⟩,⟨(R Z1920 u117 117),Z5247,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2716 u84 84),Z5852,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3733,Z6765,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z6814 u108 108),(R u65 Z20 65)⟩,⟨Z1076,(R (R Z4822 u76 76) u117 117),Z7825,Z1076⟩,⟨Z1954,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2789 62),Z5930,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4069 u78 78),(R Z6992 u28 28),(R Z295 u78 78)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R Z4925 u78 78),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2138,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2138,Z2138⟩,⟨(R Z3123 u108 108),Z6120,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z564,Z4396,Z7172,Z564⟩,⟨(R u1 Z1666 1),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z5632,Z2409,Z2409⟩,⟨Z3378,Z6422,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7592 u28 28),(R u1 Z830 1)⟩,⟨Z1825,(R (R Z5149 u84 84) u109 109),Z1825,Z1825⟩,⟨Z2623,(R Z5762 u109 109),Z2623,Z2623⟩,⟨Z3608,Z6656,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z6858,(R u1 Z44 1)⟩,⟨(R Z1126 u88 88),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u7 Z1984 7),(R Z5335 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z5992 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4121 u84 84),(R Z7064 u108 108),(R u71 Z321 71)⟩,⟨Z1484,(R (R Z4945 u78 78) u90 90),Z1484,Z1484⟩,⟨(R Z2188 u108 108),(R (R Z5518 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3200 126),Z6264,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z625,(R (R Z4459 u56 56) u120 120),Z7338,Z625⟩,⟨Z1724,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1724,Z1724⟩,⟨(R Z2475 u64 64),Z5662,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3439,Z6468,Z3439,Z3439⟩⟩,⟨⟨Z884,(R (R (R Z4743 u76 76) u78 78) u109 109),(R Z7645 u28 28),Z884⟩,⟨Z1847,(R Z5178 u84 84),Z1847,Z1847⟩,⟨Z2652,(R Z5785 u117 117),Z2652,Z2652⟩,⟨Z3642,(R Z6698 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z6888,Z141⟩,⟨(R u71 Z1171 71),(R Z4883 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5358 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2950 121),Z6024,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4208,(R Z7085 u28 28),(R u24 (R u7 Z344 7) 24)⟩,⟨Z1557,(R Z4978 u78 78),Z1557,Z1557⟩,⟨(R Z2264 u43 43),(R Z5560 u109 109),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R Z3233 u64 64),Z6328,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4559 u109 109),(R Z7447 u28 28),(R u7 Z714 7)⟩,⟨Z1751,(R Z5067 u84 84),Z1751,Z1751⟩,⟨(R u57 Z2512 57),(R (R Z5699 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z6564 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z940,(R (R Z4766 u76 76) u84 84),(R (R Z7744 u28 28) u108 108),Z940⟩,⟨Z1873,(R Z5206 u90 90),Z1873,Z1873⟩,⟨Z2681,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2681,Z2681⟩,⟨Z3694,Z6732,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4004 u76 76),Z6926,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z4903 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,(R (R Z5378 u90 90) u117 117),Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6074,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,(R Z4296 u90 90),(R Z7135 u28 28),Z452⟩,⟨(R u91 Z1597 91),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 Z2356 62),Z5588,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,Z6370,Z3319,Z3319⟩⟩,⟨⟨Z779,(R Z4645 u109 109),(R Z7508 u108 108),Z779⟩,⟨Z1788,(R Z5109 u84 84),Z1788,Z1788⟩,⟨Z2585,Z5732,Z2585,Z2585⟩,⟨Z3546,Z6612,Z3546,Z3546⟩⟩,⟨⟨Z1023,(R (R Z4788 u76 76) u90 90),Z7771,Z1023⟩,⟨Z1924,Z5257,Z1924,Z1924⟩,⟨Z2722,(R (R Z5860 u56 56) u120 120),Z2722,Z2722⟩,⟨Z3741,(R Z6783 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z6797,(R u1 Z6 1)⟩,⟨Z1044,(R (R Z4794 u76 76) u90 90),Z7788,Z1044⟩,⟨Z1929,Z5266,Z1929,Z1929⟩,⟨Z2732,(R (R Z5867 u56 56) u120 120),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4027 u76 76),(R Z6942 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z4910 u78 78) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R (R Z5391 u90 90) u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z6084,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4311 u90 90),(R Z7148 u108 108),Z460⟩,⟨Z1635,(R Z5005 u78 78),Z1635,Z1635⟩,⟨(R u62 Z2365 62),Z5601,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3337,Z6384,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z4663 u56 56) u120 120),Z7537,(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u107 Z1796 107),(R Z5114 u84 84),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2598,(R (R Z5740 u56 56) u120 120),Z2598,Z2598⟩,⟨Z3564,Z6626,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z6820,(R u65 Z33 65)⟩,⟨(R u24 Z1089 24),(R Z4831 u76 76),(R Z7844 u108 108),(R u24 Z1089 24)⟩,⟨Z1965,(R (R Z5300 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z5960,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4084 u78 78),(R (R Z6997 u28 28) u108 108),(R u7 Z304 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4931 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2157,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6154 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4409 u56 56) u120 120),(R Z7303 u108 108),Z599⟩,⟨(R u65 Z1694 65),(R (R (R Z5032 u78 78) u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,Z5637,Z2425,Z2425⟩,⟨Z3386,Z6432,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4724 u56 56) u120 120),(R Z7601 u108 108),(R u65 Z849 65)⟩,⟨Z1830,(R (R Z5165 u84 84) u109 109),Z1830,Z1830⟩,⟨Z2633,Z5769,Z2633,Z2633⟩,⟨Z3614,Z6669,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z6867,(R u65 Z65 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z4861 u76 76),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u7 Z1993 7),(R Z5341 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z6002,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4144 u84 84),Z7070,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1496,(R (R Z4950 u78 78) u90 90),Z1496,Z1496⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5535,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R u126 Z3205 126),Z6284,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z657,Z4488,Z7377,Z657⟩,⟨Z1734,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z1734,Z1734⟩,⟨Z2489,(R Z5680 u109 109),Z2489,Z2489⟩,⟨Z3447,Z6484,Z3447,Z3447⟩⟩,⟨⟨Z909,(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),Z7680,Z909⟩,⟨Z1856,(R (R Z5188 u84 84) u117 117),Z1856,Z1856⟩,⟨(R Z2663 u123 123),(R (R Z5819 u109 109) u117 117),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3651,Z6710,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z6894,Z164⟩,⟨(R u24 Z1183 24),(R Z4888 u76 76),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2031,(R (R Z5365 u90 90) u109 109),Z2031,Z2031⟩,⟨(R u121 Z2959 121),Z6031,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4244 u56 56) u120 120),Z7098,(R u71 Z367 71)⟩,⟨(R Z1574 u27 27),(R Z4985 u78 78),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2308,(R Z5565 u109 109),Z2308,Z2308⟩,⟨(R Z3259 u123 123),Z6338,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z759,Z4587,Z7458,Z759⟩,⟨Z1756,(R Z5072 u84 84),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R Z5709 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3505,Z6576,Z3505,Z3505⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4773 u76 76),(R Z7753 u28 28),(R (R Z966 u67 67) u84 84)⟩,⟨Z1888,(R Z5227 u109 109),Z1888,Z1888⟩,⟨Z2694,(R Z5843 u117 117),Z2694,Z2694⟩,⟨Z3713,Z6739,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R Z6802 u108 108),(R u1 Z11 1)⟩,⟨Z1051,(R (R Z4798 u76 76) u90 90),(R Z7799 u108 108),Z1051⟩,⟨Z1936,(R Z5273 u117 117),Z1936,Z1936⟩,⟨Z2741,(R (R Z5872 u56 56) u120 120),Z2741,Z2741⟩⟩,⟨⟨Z268,(R (R Z4052 u78 78) u84 84),Z6957,Z268⟩,⟨(R Z1312 u28 28),(R (R (R Z4917 u78 78) u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2083,(R (R Z5395 u90 90) u109 109),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z6098,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z488 u73 73) u76 76) u78 78),Z4372,Z7158,(R (R (R Z488 u73 73) u76 76) u78 78)⟩,⟨(R Z1653 u88 88),(R Z5010 u78 78),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u126 Z2388 126),Z5611,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z6400,Z3353,Z3353⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4688,(R Z7568 u28 28),(R (R Z809 u76 76) u79 79)⟩,⟨Z1818,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1818,Z1818⟩,⟨Z2608,Z5746,Z2608,Z2608⟩,⟨Z3570,(R Z6638 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R Z6842 u28 28),(R u1 Z37 1)⟩,⟨Z1107,(R Z4836 u76 76),Z1107,Z1107⟩,⟨Z1972,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1972,Z1972⟩,⟨(R Z2847 u56 56),Z5972,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4093 u78 78),Z7029,(R u7 Z310 7)⟩,⟨Z1464,(R Z4935 u78 78),Z1464,Z1464⟩,⟨Z2162,(R Z5417 u90 90),Z2162,Z2162⟩,⟨(R u62 Z3182 62),Z6168,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z606,Z4417,(R Z7322 u28 28),Z606⟩,⟨(R u65 Z1701 65),(R Z5036 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2433 107),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3413,Z6442,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4734 u76 76) u78 78),Z7612,(R u65 Z856 65)⟩,⟨Z1834,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1834,Z1834⟩,⟨Z2640,(R Z5775 u117 117),Z2640,Z2640⟩,⟨Z3619,Z6678,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z6878 u108 108),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z5347 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z6010,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4172 u84 84),Z7076,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u126 Z1530 126),(R Z4968 u78 78),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2256,Z5541,Z2256,Z2256⟩,⟨(R u126 Z3209 126),Z6294,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4524 u109 109),Z7398,(R Z673 u30 30)⟩,⟨Z1740,(R Z5056 u78 78),Z1740,Z1740⟩,⟨(R Z2502 u108 108),(R Z5689 u117 117),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3456,(R Z6538 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7735 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1865 u108 108),(R Z5196 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2668,(R (R Z5824 u109 109) u117 117),Z2668,Z2668⟩,⟨Z3665,Z6716,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z3976 u76 76) u78 78),Z6898,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u24 Z1194 24),(R (R Z4894 u76 76) u117 117),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2053 u56 56),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6046,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4264 u90 90),(R Z7114 u108 108),(R u1 Z405 1)⟩,⟨Z1581,(R Z4989 u78 78),Z1581,Z1581⟩,⟨Z2318,(R Z5577 u117 117),Z2318,Z2318⟩,⟨(R u126 Z3291 126),Z6350,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z770,(R Z4632 u109 109),Z7480,Z770⟩,⟨Z1760,(R (R Z5081 u84 84) u90 90),Z1760,Z1760⟩,⟨Z2572,(R (R Z5714 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3521,Z6592,Z3521,Z3521⟩⟩,⟨⟨(R u24 Z976 24),(R Z4778 u76 76),(R (R Z7759 u28 28) u108 108),(R u24 Z976 24)⟩,⟨Z1897,Z5234,Z1897,Z1897⟩,⟨(R Z2713 u120 120),(R Z5849 u117 117),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3727,Z6746,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R Z6808 u28 28),(R u1 Z16 1)⟩,⟨(R Z1073 u117 117),(R Z4816 u76 76),(R Z7813 u108 108),(R Z1073 u117 117)⟩,⟨Z1951,(R Z5285 u109 109),Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z5906,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z289,(R Z4065 u78 78),Z6976,Z289⟩,⟨(R u91 Z1372 91),(R (R Z4921 u78 78) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2117 121),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u123 123),Z6112,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z557,(R Z4391 u109 109),Z7165,Z557⟩,⟨(R Z1658 u88 88),(R Z5015 u78 78),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2403,(R Z5625 u109 109),Z2403,Z2403⟩,⟨Z3372,Z6416,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z821 1),Z4704,(R Z7589 u28 28),(R u1 Z821 1)⟩,⟨Z1822,(R Z5141 u84 84),Z1822,Z1822⟩,⟨Z2613,(R (R Z5750 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3595,Z6646,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z6847 u28 28),(R u1 Z41 1)⟩,⟨(R Z1123 u88 88),(R Z4842 u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1976,(R Z5327 u90 90),Z1976,Z1976⟩,⟨Z2868,Z5980,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4112 u56 56) u78 78) u120 120),Z7056,(R u7 Z316 7)⟩,⟨(R Z1472 u30 30),(R (R Z4941 u78 78) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2185 u108 108),(R Z5513 u109 109),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3197 126),Z6248,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,Z4444,Z7335,Z620⟩,⟨Z1712,(R Z5040 u78 78),Z1712,Z1712⟩,⟨Z2461,Z5656,Z2461,Z2461⟩,⟨Z3433,Z6462,Z3433,Z3433⟩⟩,⟨⟨Z877,(R (R Z4739 u76 76) u78 78),Z7625,Z877⟩,⟨Z1838,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1838,Z1838⟩,⟨Z2646,Z5782,Z2646,Z2646⟩,⟨Z3635,(R Z6690 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,Z6885,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R Z5353 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6018,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),Z7081,(R u7 Z341 7)⟩,⟨Z1553,(R (R Z4975 u78 78) u117 117),Z1553,Z1553⟩,⟨Z2260,Z5549,Z2260,Z2260⟩,⟨Z3230,Z6316,Z3230,Z3230⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4543 u56 56) u120 120),(R Z7424 u28 28),(R Z678 u30 30)⟩,⟨Z1746,(R Z5063 u84 84),Z1746,Z1746⟩,⟨(R Z2506 u108 108),Z5693,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3471,(R (R Z6554 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z921,(R (R Z4761 u76 76) u84 84),(R Z7741 u28 28),Z921⟩,⟨(R Z1869 u108 108),(R Z5201 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2675,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2675,Z2675⟩,⟨Z3690,(R Z6721 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z3987 u76 76) u90 90),Z6920,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R u24 Z1206 24) u56 56),(R (R Z4900 u76 76) u117 117),(R (R u24 Z1206 24) u56 56),(R (R u24 Z1206 24) u56 56)⟩,⟨Z2057,(R Z5375 u90 90),Z2057,Z2057⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6054,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4284 u90 90) u109 109),(R Z7131 u28 28),Z446⟩,⟨(R u91 Z1590 91),(R Z4995 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2348,(R (R Z5584 u56 56) u120 120),Z2348,Z2348⟩,⟨(R u126 Z3303 126),(R Z6362 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z775,(R (R (R Z4639 u56 56) u109 109) u120 120),Z7499,Z775⟩,⟨Z1764,(R Z5105 u84 84),Z1764,Z1764⟩,⟨Z2581,(R (R Z5728 u109 109) u117 117),Z2581,Z2581⟩,⟨Z3528,Z6602,Z3528,Z3528⟩⟩,⟨⟨(R u24 Z983 24),(R Z4783 u76 76),(R Z7766 u28 28),(R u24 Z983 24)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5248,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5854 u56 56) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,Z6766,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z6815,(R u65 Z22 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z4823 u56 56) u76 76) u120 120),(R Z7828 u108 108),(R u24 Z1077 24)⟩,⟨Z1957,(R Z5290 u109 109),Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z5942,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R Z4071 u78 78),(R Z6993 u28 28),Z296⟩,⟨(R u91 (R u75 Z1381 75) 91),(R Z4926 u78 78),(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨Z2140,(R Z5406 u90 90),Z2140,Z2140⟩,⟨Z3124,(R Z6130 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4400,Z7295,(R (R Z567 u11 11) u28 28)⟩,⟨(R u1 Z1672 1),(R Z5019 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,Z5633,Z2411,Z2411⟩,⟨Z3380,Z6424,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7593 u28 28) u108 108),(R u65 Z840 65)⟩,⟨Z1826,(R (R Z5153 u84 84) u117 117),Z1826,Z1826⟩,⟨Z2626,(R (R Z5764 u109 109) u117 117),Z2626,Z2626⟩,⟨Z3609,(R Z6660 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R Z6859 u108 108),(R u1 Z45 1)⟩,⟨Z1127,(R Z4847 u76 76),Z1127,Z1127⟩,⟨(R u7 Z1986 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z5994,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4124 u84 84),Z7066,(R u71 Z322 71)⟩,⟨Z1485,(R (R Z4946 u78 78) u90 90),Z1485,Z1485⟩,⟨(R u107 Z2226 107),Z5519,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3201 126),Z6268,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109),Z4465,(R Z7339 u108 108),(R (R (R (R Z647 u73 73) u78 78) u79 79) u109 109)⟩,⟨Z1726,(R Z5045 u78 78),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z5665,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,Z6472,Z3441,Z3441⟩⟩,⟨⟨Z885,(R (R Z4744 u76 76) u78 78),(R (R Z7648 u28 28) u108 108),Z885⟩,⟨Z1848,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1848,Z1848⟩,⟨Z2655,(R (R Z5786 u56 56) u120 120),Z2655,Z2655⟩,⟨Z3644,(R Z6700 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z3877,Z6889,Z158⟩,⟨(R u71 Z1172 71),(R Z4884 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),Z6026,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4228,Z7086,(R u71 Z361 71)⟩,⟨Z1562,(R Z4979 u78 78),Z1562,Z1562⟩,⟨(R Z2266 u43 43),(R Z5561 u109 109),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3234 u64 64),Z6330,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4560 u109 109),(R (R Z7449 u28 28) u108 108),(R u7 Z719 7)⟩,⟨Z1752,(R Z5068 u84 84),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z5701,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R Z6566 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4767 u76 76) u84 84),(R Z7746 u28 28),(R Z942 u27 27)⟩,⟨Z1874,(R Z5207 u90 90),Z1874,Z1874⟩,⟨Z2682,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2682,Z2682⟩,⟨Z3696,Z6733,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),(R Z6928 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z4904 u78 78) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,(R (R (R Z5379 u56 56) u90 90) u120 120),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6076,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z7136 u28 28),Z453⟩,⟨(R Z1603 u79 79),(R Z5000 u78 78),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u62 Z2358 62),Z5591,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3321,Z6374,Z3321,Z3321⟩⟩,⟨⟨Z780,(R Z4647 u109 109),Z7510,Z780⟩,⟨(R Z1789 u43 43),(R Z5110 u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2587,(R Z5734 u117 117),Z2587,Z2587⟩,⟨Z3547,(R Z6614 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z1032,(R (R Z4789 u76 76) u90 90),(R Z7772 u108 108),Z1032⟩,⟨Z1925,Z5258,Z1925,Z1925⟩,⟨Z2723,(R (R Z5861 u56 56) u120 120),Z2723,Z2723⟩,⟨Z3750,Z6784,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40162 ok40162)
