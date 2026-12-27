import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s43234 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 972886383511928902) (lf 155653)) (node (lf 90673421238059478307602444) (lf 7822284280641524072506) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 1130512370872401982) (lf 1663051) (lf 1663051)) (node (lf 8121032805) (lf 114361557975060) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695903) (lf 125356808634426) (lf 999917878491414608) (lf 1695903)) (node (lf 105015777091735) (lf 9150611991234194735176) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781650092566125297862) (lf 999887087333539848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 8560199059796312801302) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 7084387479601361141788) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356260913) (lf 1130512367248523272) (lf 35738356260913) (lf 35738356260913)) (node (lf 23220420682) (lf 8781623031379431981064) (lf 23220420682) (lf 23220420682)) (node (lf 3211529) (lf 7674755349754201849888) (lf 3211529) (lf 3211529))) (node (node (lf 15235063971) (lf 7527172396562072010796) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 1130494776672829472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 936849886958714892) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 8560226090190170095654) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 7674728344649111994430) (lf 1409359877)) (node (lf 3288719399) (lf 116560715481146) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 1130517869235929162) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 1071965570347876372) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14026940557) (lf 125357748158536) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 125358016593996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265082710607389065360) (lf 7674593206973476683784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 6494019610548032061466) (lf 2039929) (lf 2039929))) (node (node (lf 120956816408716) (lf 7527172387765978988572) (lf 120956816408716) (lf 120956816408716)) (node (lf 141300197630113) (lf 1130507969470382092) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 936825693675880460) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 7010528450110397169700) (lf 3178773) (lf 3178773))) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663250626) (lf 1130511269615927332) (lf 126457663250626) (lf 126457663250626)) (node (lf 125909316706469) (lf 8781541968785162420236) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 999903582289903658) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188989885118226436) (lf 112160655638556) (lf 999917877283455038) (lf 1188989885118226436)) (node (lf 105564995944592) (lf 8265060184905422045248) (lf 105564995944592) (lf 105564995944592)) (node (lf 121509793849485) (lf 1130534363923857512) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444022773874507946) (lf 7010483406417541988374) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 128657893703776) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510599237829) (lf 882806691161735176) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056379) (lf 828753601639006240) (lf 2056379) (lf 2056379))) (node (node (lf 12819095703) (lf 8412724189696705167388) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 16846143508) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401323098144) (lf 7305604284502109274124) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3178785) (lf 8560226089090658467876) (lf 3178785) (lf 3178785))) (node (node (lf 3288637449) (lf 8264979114614571089974) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 1130534359494672422) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208364209916567371846) (lf 720660604922314772) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3490133) (lf 8781505959779352690736) (lf 3490133) (lf 3490133)))) (node (node (node (lf 112711552868493) (lf 126455380754476) (lf 8781695121958818873412) (lf 112711552868493)) (node (lf 12282388627) (lf 7822338331533634011208) (lf 12282388627) (lf 12282388627)) (node (lf 5436465227) (lf 122054917652488) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 936849887629803542) (lf 7449960551) (lf 7449960551))) (node (node (lf 1946378259) (lf 7822194192156302082076) (lf 1946378259) (lf 1946378259)) (node (lf 4362592311) (lf 138002266234954) (lf 4362592311) (lf 4362592311)) (node (lf 53332287332425) (lf 7674728314962298044424) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018049) (lf 1044936279357980704) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454621) (lf 7527109346167288709164) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 1130534358420930582) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 828753600296828940) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325))) (node (node (lf 129205167038635) (lf 8486421108292781178934) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 909823889604427824) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143297191) (lf 936836688792256532) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 1044957171152650288) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 122059348181066) (lf 548883)) (node (lf 95119232770189) (lf 8633941019886220738618) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181295691) (lf 138003609010238) (lf 7181295691) (lf 7181295691)) (node (lf 128108608659657) (lf 882809985133166612) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731789) (lf 109964048269376) (lf 1044957173837004888) (lf 2214731789)) (node (lf 135802102669463) (lf 9150639012831959007304) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396576851988690042896) (lf 828752500516749320) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 8560262110191096102934) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047702560) (lf 138003608567816) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 23220273178) (lf 675616911396077580) (lf 23220273178) (lf 23220273178)) (node (lf 3178765) (lf 8781587015776552484896) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1130507970812559392) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 7231979437793722482700) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 8781695105466144456742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 8781532989073698357310) (lf 2483134469)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 1130531063375659082) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 1044949469739221012) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 136352864600136) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 9150639015030982262860) (lf 16711688377) (lf 16711688377)) (node (lf 1008921229187940496) (lf 8781397851398063046664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956299961) (lf 1044936278955327514) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214846487) (lf 7822338307344378200092) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 138003608600588) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832803997) (lf 1071933684510261260) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 7305703376888051138596) (lf 3326229) (lf 3326229))) (node (node (lf 10847144912193109418018) (lf 123156845821996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 138003608797220) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497435301) (lf 8560226075896518934540) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 855785096081817648) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13422895236) (lf 126454307012636) (lf 1071978769856446526) (lf 13422895236)) (node (lf 12886352016) (lf 9150503900445091135552) (lf 12886352016) (lf 12886352016)) (node (lf 114912724033677) (lf 6124949611188743929864) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 999887088273063958) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981046450943836164) (lf 136354475212896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998013082) (lf 128658162139236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 120960574963908) (lf 122058139828232) (lf 120960574963908) (lf 120960574963908)) (node (lf 1711431637323710524) (lf 7674611234566125731872) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1318945) (lf 9150611967044938924060) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1130493676490096662) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 6125039685380314759180) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 7010528451209908797478) (lf 3326241) (lf 3326241))) (node (node (lf 1333122667527847972) (lf 102266795671606) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729796874249) (lf 1130507971483648042) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643239) (lf 855768595756695572) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277145) (lf 8560172052492199690288) (lf 3277145) (lf 3277145)))) (node (node (node (lf 774704907479523460) (lf 105565330604086) (lf 7969930297422576746566) (lf 774704907479523460)) (node (lf 12349489316) (lf 8265096218100487585864) (lf 12349489316) (lf 12349489316)) (node (lf 7449731147) (lf 6051207670890045292552) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 999903580947726358) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404224882845128286226) (lf 94568469331996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 12691900407449987481672) (lf 7969885227341442498568) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 8560145022098342395936) (lf 3187075) (lf 3187075))) (node (node (lf 1008911880453079196) (lf 8486340038001930223660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747322053) (lf 1130496975293464602) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 6494019602851450667020) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424567) (lf 1044936279760633894) (lf 3424567) (lf 3424567))) (node (node (lf 128655344107691) (lf 116560447045686) (lf 128655344107691) (lf 128655344107691)) (node (lf 119310502109321) (lf 138003608895536) (lf 119310502109321) (lf 119310502109321)) (node (lf 8781695141208057757862) (lf 792724797103849492) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 909831590682116158) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1044949475108126800) (lf 1335429)) (node (lf 130304007577741) (lf 7822338323837052616762) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 1130522266879852612) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093924) (lf 1071961172301299732) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473609) (lf 125357211287616) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 8634031101774372962380) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858317001) (lf 7969732104954111623176) (lf 114912858317001) (lf 114912858317001)) (node (lf 1126035161941164210) (lf 6125039693076896153626) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 51129505521677) (lf 9150422815860589019164) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691389089) (lf 1130485979237498892) (lf 106115691389089) (lf 106115691389089)) (node (lf 761933) (lf 747674506507747340) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 1044957170078908448) (lf 3293453) (lf 3293453))) (node (node (lf 6778363941) (lf 8265060173910305767468) (lf 6778363941) (lf 6778363941)) (node (lf 113812943986883) (lf 1130517866417356832) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731139018789) (lf 999903580276637708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 7969786166841337839658) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 8560181067388035842110) (lf 9463472261)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 100344827939107644646129676) (lf 1130531063778312272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407546245291) (lf 1071975465952673812) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1204243) (lf 128656551526476) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 9150593983432754987092) (lf 33539064422427) (lf 33539064422427)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 999917874867535898) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228112407) (lf 112160655638556) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 137999446966292) (lf 5033730115) (lf 5033730115)) (node (lf 123160269275294) (lf 7969669056758351577100) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 126456052375714) (lf 126455380754476) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120453641) (lf 101166210785318) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 1044957168736731148) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 936849889374634032) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 3959840803) (lf 8412724209487914467392) (lf 3959840803) (lf 3959840803)) (node (lf 130305886822541) (lf 7674476113383164837896) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726117) (lf 6494001593950499291158) (lf 15906726117) (lf 15906726117))) (node (node (lf 2080563219) (lf 1884262) (lf 2080563219) (lf 2080563219)) (node (lf 4094124061) (lf 136354877866086) (lf 4094124061) (lf 4094124061)) (node (lf 22951952406) (lf 7305766411889671651336) (lf 22951952406) (lf 22951952406)) (node (lf 2105581) (lf 7674638256163890004000) (lf 2105581) (lf 2105581))) (node (node (lf 87046201075363972919820304) (lf 9150638988642703196188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 138001058545686) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 7010555472807673069606) (lf 3309863) (lf 3309863))) (node (node (lf 58827831877675) (lf 7822284278442500816950) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147973) (lf 1130517867088445482) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 972862187813158932) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473755) (lf 999907980739133488) (lf 3473755) (lf 3473755)))) (node (node (node (lf 918828892453707908) (lf 123157516910646) (lf 999917877820325958) (lf 918828892453707908)) (node (lf 1499191) (lf 116561655005256) (lf 1499191) (lf 1499191)) (node (lf 14966989007) (lf 999881589775319048) (lf 14966989007) (lf 14966989007)) (node (lf 131407344877774) (lf 7674728322658879438870) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 102815008776339) (lf 7527091322972686172188) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 1130491476527284232) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904298930377) (lf 7674755336560062316552) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 999906880153747488) (lf 3252619) (lf 3252619))) (node (node (lf 2617548835) (lf 7379562415175108132908) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 1130511268944838682) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 7010555458514021908492) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 8560145025396877279270) (lf 3440955) (lf 3440955))) (node (node (lf 26941055131685) (lf 125356540198966) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 138002266783818) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 792726996127137812) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 1044939579503476798) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 127558248497256) (lf 1597603)) (node (lf 1062946280693907596) (lf 8633995063081749282874) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1053955576194228418) (lf 1130522267014070342) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136355080077512) (lf 909835981346619412) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5436219409) (lf 136352327729216) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 8634085144969901506636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912724066449) (lf 828753600028393480) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 8265006121918684200988) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 1130494775330652172) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321693) (lf 855760899175251980) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 113263121064130) (lf 1130496975964553252) (lf 113263121064130) (lf 113263121064130)) (node (lf 107598678076771388835266596) (lf 8560172032700990390284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 122058140106794) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 100066027552796) (lf 7969930293024530235454) (lf 13221601413)) (node (lf 4362477613) (lf 8633977051981774651456) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323595) (lf 1130531064315183192) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234498250) (lf 7010456384819777716246) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051482) (lf 9150639019429028773972) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12544308438262711230484) (lf 7969786148149640167432) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1153058410315055288) (lf 6493992592248802672672) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966595743) (lf 8486457122796149047324) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 138000520839188) (lf 14161584323) (lf 14161584323)) (node (lf 14966964382) (lf 6125012663782550487052) (lf 14966964382) (lf 14966964382)) (node (lf 3195163) (lf 8560145024297365651492) (lf 3195163) (lf 3195163))) (node (node (lf 7046750245) (lf 7084387493895012302902) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852101) (lf 1130514568285077542) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616103) (lf 720658405899026452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 7674701315354766327856) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887797121271134814221) (lf 112161729380396) (lf 8560226106682844512324) (lf 9887797121271134814221)) (node (lf 1466531) (lf 126456722931776) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 720650709317615624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 8560054944608236683286) (lf 15906676909) (lf 15906676909))) (node (node (lf 12215050386) (lf 6862963500321660567580) (lf 12215050386) (lf 12215050386)) (node (lf 1564735) (lf 137999716098084) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 8560145008904202862600) (lf 8120901717) (lf 8120901717)) (node (lf 3129454) (lf 882806692772347936) (lf 3129454) (lf 3129454))) (node (node (lf 123705863954589) (lf 7822239236948668891180) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115941660810297348) (lf 1130514567211335702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 8560009903114404757516) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 8560081975002093977638) (lf 3195179) (lf 3195179))) (node (node (lf 10994736881380318609451) (lf 8633941017687197483062) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 114912455614601) (lf 1130534359763107882) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526567) (lf 855771894291628052) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408225) (lf 999913478297354288) (lf 3408225) (lf 3408225)))) (node (node (node (lf 647215) (lf 1490998) (lf 999917878088761418) (lf 647215)) (node (lf 105015777091763) (lf 9150593976835685220424) (lf 105015777091763) (lf 105015777091763)) (node (lf 16040714443) (lf 6125039683181291503624) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059))) (node (node (lf 102265051635858) (lf 8486322014807327686684) (lf 102265051635858) (lf 102265051635858)) (node (lf 105565935583390) (lf 1130500272620437512) (lf 105565935583390) (lf 105565935583390)) (node (lf 136354006204616) (lf 8560226073697495678984) (lf 136354006204616) (lf 136354006204616)) (node (lf 3514795) (lf 7969885240535582031904) (lf 3514795) (lf 3514795))) (node (node (lf 6644129827) (lf 8412580083304722071596) (lf 6644129827) (lf 6644129827)) (node (lf 125907840311429) (lf 138003608715290) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 7674638245168773726220) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))) (node (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 16846143672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500755017) (lf 936845484885409812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 972885284000301124) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 122059079745606) (lf 286725)) (node (lf 97318390292645) (lf 8265006138411358617658) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 1130514569895690302) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 118759604551700) (lf 7047258185) (lf 7047258185))) (node (node (lf 13825720464) (lf 128655343566906) (lf 8560262142076933308496) (lf 13825720464)) (node (lf 135802505339063) (lf 126457259802696) (lf 135802505339063) (lf 135802505339063)) (node (lf 1712209) (lf 8560009900915381501960) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969930271034297679894) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 7379535384781250838556) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738356260897) (lf 1130514566271811592) (lf 35738356260897) (lf 35738356260897)) (node (lf 23220420634) (lf 1044957168468295688) (lf 23220420634) (lf 23220420634)) (node (lf 3227913) (lf 7969903254934091546656) (lf 3227913) (lf 3227913))) (node (node (lf 11476983971) (lf 7822320301741961707564) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 1130496975696117792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 972878683977744396) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 999917875672842278) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 7969876249829001691198) (lf 2483101701)) (node (lf 4228259887) (lf 9150539925943575281722) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1130522267282505802) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801099) (lf 936859778536783892) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (node (lf 12953526455) (lf 9150611993433217990732) (lf 12953526455) (lf 12953526455)) (node (lf 941365585509941392) (lf 7969741112153366380552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 936849887898239002) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120957017759884) (lf 7822320292945868685340) (lf 120957017759884) (lf 120957017759884)) (node (lf 869299194036617376) (lf 1130512367516958732) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305037) (lf 972854491231715340) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7969759141945038684196) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130512369127571492) (lf 1646665) (lf 1646665)) (node (lf 130307766132933) (lf 8560199054298754662412) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195211) (lf 7453376411968333201450) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9664798852) (lf 116558702215196) (lf 8560262132181328658494) (lf 9664798852)) (node (lf 12886352044) (lf 8412634137495366893632) (lf 12886352044) (lf 12886352044)) (node (lf 130305886871693) (lf 630578715964833800) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 7305631311597431685142) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 9150639026026098540640) (lf 105015911211163) (lf 105015911211163)) (node (lf 990910679573217476) (lf 891813890416492552) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 7010510433512864399392) (lf 893021) (lf 893021))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 138004682096660) (lf 14161633475) (lf 14161633475)) (node (lf 12986944727638820388896) (lf 7674539165976971395084) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211553) (lf 8560262117887677497380) (lf 3211553) (lf 3211553))) (node (node (lf 7046832165) (lf 8412553067204515938358) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 792727000757698602) (lf 57729259970569) (lf 57729259970569)) (node (lf 13208364209916567371814) (lf 738675003700232212) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3359063) (lf 7305793455477668479024) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95118293049477) (lf 128654404042796) (lf 7969903275824812474438) (lf 95118293049477)) (node (lf 12550824099) (lf 8265060189303468556360) (lf 12550824099) (lf 12550824099)) (node (lf 5436465223) (lf 1044909887320129544) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833871) (lf 122058139942934) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3959660571) (lf 8264916049926136627228) (lf 3959660571) (lf 3959660571)) (node (lf 34638576148527) (lf 138002668888144) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769429) (lf 7969876220142187741192) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 7453340377673756033056) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454609) (lf 7822257251347178405932) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 1130491477735243802) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005191888) (lf 7674593209172499939340) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309873) (lf 936849888703545382) (lf 3309873) (lf 3309873))) (node (node (lf 129205167022243) (lf 8633995060882726027318) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107132035269) (lf 1130514568956166192) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805189808295) (lf 972865486348091412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 8781695110963702595632) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 1044946176573243466) (lf 548899)) (node (lf 130303739125925) (lf 105565599039546) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181262915) (lf 1130531062570352702) (lf 7181262915) (lf 7181262915)) (node (lf 136904835915977) (lf 936853181466918932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473613) (lf 112163071557696) (lf 1071978771601277016) (lf 3288473613)) (node (lf 105015642841255) (lf 136352864600136) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396644407632502292496) (lf 7010501413119470108680) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 1044957169407819798) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 8412553052910864777244) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441187619047604256) (lf 1130531058946473992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810525) (lf 693631310173995020) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 999917875270189088) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 5302198343) (lf 1130511269347491872) (lf 5302198343) (lf 5302198343)) (node (lf 15772442787) (lf 7453340366678639755276) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 828759099868315690) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7674737351848366751806) (lf 4630618117)) (node (lf 7449468971) (lf 8634112156672061128762) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 1130534361910591562) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475786) (lf 1071971067906097172) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14027071633) (lf 116561923440716) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261814) (lf 136353133035596) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295916739) (lf 7969759126551875895304) (lf 14295916739) (lf 14295916739)) (node (lf 136905775456441) (lf 7969849208440028119066) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228128799) (lf 8265060165114212745244) (lf 4228128799) (lf 4228128799)) (node (lf 1153027619828400288) (lf 1130534357749841932) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832738461) (lf 7231799293808627335180) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 127005875298467) (lf 8634103141776224976940) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 1130534359360454692) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040516) (lf 999917873928011788) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490125) (lf 882806693846089776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13422952585) (lf 128653330300956) (lf 8781695118660283990078) (lf 13422952585)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 121510062301325) (lf 6493884492663606050824) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 8560009908611962896406) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243039678052057092) (lf 126459138850916) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1126002723126591642) (lf 136354743648356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 120960776315076) (lf 1044936277747367944) (lf 120960776315076) (lf 120960776315076)) (node (lf 2105595) (lf 7010555469509138186272) (lf 2105595) (lf 2105595))) (node (node (lf 53330676293661) (lf 8634112140179386712092) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336097181763) (lf 1130494776001740822) (lf 42336097181763) (lf 42336097181763)) (node (lf 141302345490649) (lf 6493974566855176880140) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 7453250308979743342630) (lf 3211559) (lf 3211559))) (node (node (lf 1333122667527831560) (lf 9150422830154240180278) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 57730333745161) (lf 1130511270018580522) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805726957799) (lf 882790193923571732) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 7453376415266868084784) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918820095555379332) (lf 109963377180726) (lf 999913479773749318) (lf 918820095555379332)) (node (lf 1507506) (lf 8412670170690432434248) (lf 1507506) (lf 1507506)) (node (lf 7449731143) (lf 6124994647185017716744) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 8560145016600784257046) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309023) (lf 137997836255240) (lf 4228309023) (lf 4228309023)) (node (lf 123709622493385) (lf 999907978054778888) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 7453367399271520305184) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079184) (lf 8633913990591875072044) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 1130500273828397082) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 7010528436916257636364) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522871) (lf 1071957877524906022) (lf 3522871) (lf 3522871))) (node (node (lf 1053944578930204834) (lf 8412724203990356328502) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 1130534360165761072) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076843046387410583718) (lf 101166210138132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 936853188446388286) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 122060287705176) (lf 1597573)) (node (lf 130303739076749) (lf 8265060181606887161914) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206375243971) (lf 138003609059396) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108541542600) (lf 909834881834975252) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322647) (lf 116561923440716) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709085573325) (lf 8560027915313891016712) (lf 123709085573325) (lf 123709085573325)) (node (lf 991349) (lf 7010483408616565243930) (lf 991349) (lf 991349))) (node (node (lf 33537050976269) (lf 7379562406379015110684) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197744825) (lf 1130488178260787212) (lf 141300197744825) (lf 141300197744825)) (node (lf 761885) (lf 765688905285664780) (lf 761885) (lf 761885)) (node (lf 3326221) (lf 8781695102167609573408) (lf 3326221) (lf 3326221))) (node (node (lf 11611185315) (lf 8412634126500250615852) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 138003608764448) (lf 127007083520195) (lf 127007083520195)) (node (lf 107598678076773038304280644) (lf 8560145011103226118156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 8560081977201117233194) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 8781541996272953114686) (lf 11074084997)) (node (lf 1450033) (lf 7527172407557188288576) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 1071971068376105040) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411962027) (lf 127558247841812) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 1671244) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133264076869) (lf 7305703361494888349704) (lf 51133264076869) (lf 51133264076869)) (node (lf 136904835801273) (lf 8560262112390119358490) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829787) (lf 9150503880653881835548) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 137999715434516) (lf 5033746499) (lf 5033746499)) (node (lf 15034212510) (lf 999881590043754508) (lf 15034212510) (lf 15034212510)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463))) (node (node (lf 15436529831) (lf 128654404042796) (lf 15436529831) (lf 15436529831)) (node (lf 57730333745223) (lf 138001058676774) (lf 57730333745223) (lf 57730333745223)) (node (lf 1062977070777794724) (lf 1071978766501003276) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260753) (lf 972878686393663536) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9887652997286160605188) (lf 102266124582956) (lf 7969903274725300846660) (lf 9887652997286160605188)) (node (lf 3959840787) (lf 8634085138372831739968) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898132676) (lf 7969624018563054534664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 828753600967917590) (lf 15906726093) (lf 15906726093))) (node (node (lf 1252030385236402194) (lf 1917034) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362575917) (lf 136355146301546) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 7969786161343779700768) (lf 2105565) (lf 2105565))) (node (node (lf 10625756967207516225552) (lf 6863008545114027376684) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1130507970141470742) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 7453205258689818394636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408169) (lf 7305703377987562766374) (lf 3408169) (lf 3408169))) (node (node (lf 58827831894059) (lf 8265006136212335362102) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 138003608846378) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805324288167) (lf 122056125661204) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490139) (lf 8560181059691454447664) (lf 3490139) (lf 3490139)))) (node (node (node (lf 385041) (lf 125356540198966) (lf 8560262136579375169606) (lf 385041)) (node (lf 34638307680279) (lf 9150539933640156676168) (lf 34638307680279) (lf 34638307680279)) (node (lf 16040730831) (lf 8559964864919107715080) (lf 16040730831) (lf 16040730831)) (node (lf 16040935630) (lf 7969876227838769135638) (lf 16040935630) (lf 16040935630))) (node (node (lf 837756402579759250) (lf 7822239228152575868956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911309471) (lf 1130493675550572552) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454554312) (lf 7969903241739952013320) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293443) (lf 8560172043696106668064) (lf 3293443) (lf 3293443))) (node (node (lf 2885984291) (lf 7527136367765052981292) (lf 2885984291) (lf 2885984291)) (node (lf 125907571875973) (lf 1130512368456482842) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 7231916387398939181068) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 8781505954281794551846) (lf 3506491) (lf 3506491))) (node (node (lf 33538393350187) (lf 9150611981338590085174) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 114361558278224) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500755045) (lf 882802288551657492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 1071961177267748926) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 106663500726404) (lf 3375485) (lf 130856783380590) (lf 106663500726404)) (node (lf 1062944631225090188) (lf 112162668904506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128656686547147) (lf 138003609075782) (lf 128656686547147) (lf 128656686547147)) (node (lf 1925227) (lf 936857579513495572) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 112163608428616) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085556881) (lf 7010510420318724866056) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 7969714100451206758426) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971467575436) (lf 8412580074508629049372) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115288670369) (lf 1130496974353940492) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 882782497342128140) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 7969741127546529169444) (lf 3260687) (lf 3260687))) (node (node (lf 15369347237) (lf 8486457131592242069548) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177416278210) (lf 1130500274499485732) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 107598678076773038304034852) (lf 7453376395475658784780) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 1044936280029069354) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 102265050841116) (lf 999913479236878398) (lf 13221798021)) (node (lf 4362477585) (lf 109964048269376) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 138004280361064) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234498218) (lf 7674539171474529533974) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10403111059) (lf 128657088397396) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 136353669906516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510599237843) (lf 999895883426693128) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531562716496056) (lf 999889287967440928) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671579287) (lf 8634031075386093895708) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 138001460477972) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 8781505953182282924068) (lf 3244315) (lf 3244315))) (node (node (lf 3288653833) (lf 7379535399074901999670) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874309) (lf 1130517866820010022) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 936831191234035732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 7969849220534656024624) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112709673787525) (lf 116559775957036) (lf 999917877686108228) (lf 112709673787525)) (node (lf 1466515) (lf 128655746220096) (lf 1466515) (lf 1466515)) (node (lf 8707854107422429315212) (lf 747672307484491784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 7674638250666331865110) (lf 15906480301) (lf 15906480301))) (node (node (lf 12215107735) (lf 7084324429206577840156) (lf 12215107735) (lf 12215107735)) (node (lf 35738356244535) (lf 138000118751274) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 8781505937789120135176) (lf 6510288969) (lf 6510288969)) (node (lf 25636487230) (lf 891813892027105312) (lf 25636487230) (lf 25636487230))) (node (node (lf 123708011454623) (lf 8264961094718503436332) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943860034904068) (lf 1130517865746268182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 141302345441489) (lf 7010501415318493364236) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 855785095410728998) (lf 3244331) (lf 3244331))) (node (node (lf 10994736881380318601250) (lf 105565330604086) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 128107668906183) (lf 138001058758704) (lf 128107668906183) (lf 128107668906183)) (node (lf 127008828350631) (lf 882793492458504212) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 8560226095687728234544) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1216014783430770704) (lf 105565599039546) (lf 8560262138778398425162) (lf 1216014783430770704)) (node (lf 101717107957927) (lf 8486529204579442917448) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966972615) (lf 6493974564656153624584) (lf 14966972615) (lf 14966972615)) (node (lf 203417436569650) (lf 999907978994302998) (lf 203417436569650) (lf 203417436569650))) (node (node (lf 102265185853586) (lf 8633895967397272535068) (lf 102265185853586) (lf 102265185853586)) (node (lf 105565935550622) (lf 138001058430984) (lf 105565935550622) (lf 105565935550622)) (node (lf 136354476007624) (lf 8781587002582412951560) (lf 136354476007624) (lf 136354476007624)) (node (lf 3547567) (lf 999907979665391648) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 1130531060154433562) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 8560181054193896308774) (lf 3277119) (lf 3277119))) (node (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 138004280049768) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121032807) (lf 972874282441244692) (lf 8121032807) (lf 8121032807)) (node (lf 3309935) (lf 122058945527876) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 1044943977549987910) (lf 548869)) (node (lf 97318390292621) (lf 8412580091001303466042) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 1130517868430622782) (lf 5167996995) (lf 5167996995)) (node (lf 8121032777) (lf 14899675156) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 1523770) (lf 1044957173300133968) (lf 1187857)) (node (lf 101717107859607) (lf 9150620998433449492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395977) (lf 6125057697579801018376) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 8560226081394077073430) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 7527109337371195686940) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 1130517864806744072) (lf 35738356162593) (lf 35738356162593)) (node (lf 190221686226970) (lf 1071978766232567816) (lf 190221686226970) (lf 190221686226970)) (node (lf 3260681) (lf 7969930276531855818784) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 8265042159511796252716) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 1130500274231050272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 122058139861004) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 8560262118987189125158) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 999906882167013438) (lf 4630585349)) (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 59928820162635) (lf 122059347632202) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076801067) (lf 972891874627551252) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456905) (lf 128656283091016) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 126457528238156) (lf 16711622839) (lf 16711622839)) (node (lf 1008921229322190992) (lf 999890385868472328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206716307144808) (lf 972878684917268506) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302559) (lf 8265042150715703230492) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 1130514566540247052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101304989) (lf 122055186087948) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 6912598055) (lf 8486511174787770613804) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 1130514568150859812) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 7969930265536739541004) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244363) (lf 8560181056392919564330) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827576452) (lf 123155772080156) (lf 8781623061066245931070) (lf 109960827576452)) (node (lf 11879678096) (lf 8486421113790339317824) (lf 11879678096) (lf 11879678096)) (node (lf 121510062301381) (lf 5682227753418909384712) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 7674566193072293806102) (lf 7315742821) (lf 7315742821))) (node (node (lf 945853788618670227) (lf 128657893703776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126004372998078634) (lf 136354475212896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 120960776315090) (lf 936849886690279432) (lf 120960776315090) (lf 120960776315090)) (node (lf 892989) (lf 999890387479085088) (lf 892989) (lf 892989))) (node (node (lf 14966841503) (lf 8634085118581622439964) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1130488178931875862) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212121) (lf 7969687071156861091852) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321))) (node (node (lf 7046733833) (lf 8486340043499488362550) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 1130500274902138922) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407277777123) (lf 747682203089190932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424599) (lf 7674728336952530599984) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112710479093893) (lf 1409068) (lf 8560199086184591867974) (lf 112710479093893)) (node (lf 12550824083) (lf 112163608428616) (lf 12550824083) (lf 12550824083)) (node (lf 7449747535) (lf 5682272789415183171592) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 1044936278686892054) (lf 7449960527) (lf 7449960527))) (node (node (lf 3959676955) (lf 8412490002516081475612) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 16846143605) (lf 4228341815) (lf 4228341815)) (node (lf 66526426865737) (lf 8560172030501967134728) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303889002688) (lf 7674701306558673305632) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 864779649745649808) (lf 8264979109117012951084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 1130493676758532122) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 7969741114352389636108) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3359031) (lf 972878685722574886) (lf 3359031) (lf 3359031))) (node (node (lf 102266125508770) (lf 112162400469046) (lf 102266125508770) (lf 102266125508770)) (node (lf 114912455598217) (lf 1130517867491098672) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394310) (lf 122056528363540) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424613) (lf 882809992917844030) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1161964990027153412) (lf 3424633) (lf 972891881070067792) (lf 1161964990027153412)) (node (lf 97318390243469) (lf 9150449853951027707962) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328513094859710530) (lf 1071961172771455038) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136904835899593) (lf 972881979022753812) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957261) (lf 116561118134336) (lf 8781695132953935151192) (lf 5435957261)) (node (lf 105015642841239) (lf 8265096220299510841420) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396644407632502259728) (lf 7305649318299359805448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 8781695096670051434518) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 8633913981795782049820) (lf 51129505521685) (lf 51129505521685)) (node (lf 1441187618913386528) (lf 1130534357481406472) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 794717) (lf 720652908340871180) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 8560262115688654241824) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 9150485875051465343020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912811079) (lf 1130512368859136032) (lf 6912811079) (lf 6912811079)) (node (lf 8634112179769926238370) (lf 7674701295563557027852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 7010555475006696325162) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 7969885257028256448574) (lf 4630683653)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 51132458639373) (lf 1130522267685158992) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355938164705535475754) (lf 122060286918676) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14027202705) (lf 123158993305676) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 8412724220483030745172) (lf 1531963) (lf 1531963)) (node (lf 14295916691) (lf 828759097586614280) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 8560172040397571784730) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2080595991) (lf 8412634117704157593628) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 137998775795732) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 7453160222693544607756) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211543) (lf 7969786163542802956324) (lf 3211543) (lf 3211543))) (node (node (lf 12215181474) (lf 125355869110316) (lf 12215181474) (lf 12215181474)) (node (lf 48933703852103) (lf 1130496976098770982) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062977070778040484) (lf 8560262104693537964044) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178833) (lf 891813893100847152) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 1277980) (lf 7674737355146901635140) (lf 109960827576452)) (node (lf 1466419) (lf 8634031095177303195712) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 7231754255613330292744) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 6125057705276382412822) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243039678521843716) (lf 128658162139236) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 4362575931) (lf 128658296356966) (lf 4362575931) (lf 4362575931)) (node (lf 5973270551) (lf 1071957875511640072) (lf 5973270551) (lf 5973270551)) (node (lf 2056429) (lf 7305703374689027883040) (lf 2056429) (lf 2056429))) (node (node (lf 10625612834976808796176) (lf 126454307012636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 1130496975025029142) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 7010483400919983849484) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 8560054953404329705510) (lf 3227943) (lf 3227943))) (node (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1130512369530224682) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407277777095) (lf 891797393312530452) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 7674737344151785357360) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918828891648401540) (lf 112162400469046) (lf 8560226107782356140102) (lf 918828891648401540)) (node (lf 1458340) (lf 8486457146985404858440) (lf 1458340) (lf 1458340)) (node (lf 14027448523) (lf 6493929528659879837704) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 8781505945485701529622) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 102815008792731) (lf 6863008536317934354460) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 1130485978969063432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930389) (lf 8560181037701221892104) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 7674728328156437577760) (lf 3219847) (lf 3219847))) (node (node (lf 1008911880453062800) (lf 102266124582956) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 112713432342661) (lf 138001058578458) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746396616225063072) (lf 7969759128750899150860) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3359035) (lf 7969849215037097885734) (lf 3359035) (lf 3359035))) (node (node (lf 128655344099490) (lf 123157516910646) (lf 128655344099490) (lf 128655344099490)) (node (lf 128107668971721) (lf 138001461477438) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 972868784883023892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 972881985465417790) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1044953873154637912) (lf 1335443)) (node (lf 792728653582860428) (lf 8412634134196832010298) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509461699) (lf 1130514570432561222) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117020816129425608) (lf 936856480001851412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288604689) (lf 128655746220096) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 9150539935839179931724) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085573321) (lf 8781388844198808289288) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 7231844337501482516506) (lf 958565) (lf 958565))) (node (node (lf 88521223397517) (lf 7527136358968959959068) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 1130491476795719692) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 792710503452540940) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 6494001601647080685604) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565667) (lf 8633995055385167888428) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 1130534359092019232) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280612) (lf 8781505939988143390732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 891813892698193962) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7969903271426765963326) (lf 13221568645)) (node (lf 3288719405) (lf 7822320312737077985344) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 1130534362313244752) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 1071984262045827092) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 136353133035596) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 126458065109076) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972254741) (lf 7453277314084833198088) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315186392) (lf 8781623041275036631066) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805829783) (lf 8265096193911231774748) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 137999849668628) (lf 13356277955) (lf 13356277955)) (node (lf 123160269275294) (lf 8559964867118130970636) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326231) (lf 7969849213937586257956) (lf 3326231) (lf 3326231))) (node (node (lf 3288653861) (lf 9150638997438796218412) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 1130507971215212582) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 8781695091172493295628) (lf 1892455) (lf 1892455)) (node (lf 3293521) (lf 1044936280431722544) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9887797112474236461060) (lf 105564659515436) (lf 7969930296323065118788) (lf 9887797112474236461060)) (node (lf 1499315) (lf 123158187999296) (lf 1499315) (lf 1499315)) (node (lf 8117504253868195217548) (lf 8559919828922833928200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 8560036930209727168534) (lf 15906726061) (lf 15906726061))) (node (node (lf 100066162565266) (lf 136355146301546) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362575901) (lf 137998105485324) (lf 4362575901) (lf 4362575901)) (node (lf 6510288981) (lf 7969849198544423469064) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 8560081971703559094304) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516209168) (lf 7084369473998944649260) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 97926090784102505085681668) (lf 1130511268676403222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 7674566187574735667212) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457321) (lf 7969786164642314584102) (lf 3457321) (lf 3457321))) (node (node (lf 10994520702001000833058) (lf 8412580088802280210486) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311039013063) (lf 1130531061228175402) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108608413863) (lf 738678302235164692) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 7969903263730184568880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 647185) (lf 126456051843126) (lf 1044957172629045318) (lf 647185)) (node (lf 34638307581975) (lf 8634085142770878251080) (lf 34638307581975) (lf 34638307581975)) (node (lf 13893198023) (lf 5903651732698609958920) (lf 13893198023) (lf 13893198023)) (node (lf 16040902862) (lf 999906879482658838) (lf 16040902862) (lf 16040902862))) (node (node (lf 86871888846994) (lf 8264961085922410414108) (lf 86871888846994) (lf 86871888846994)) (node (lf 864796144299327646) (lf 1130494775062216712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123159866671304) (lf 7969930263337716285448) (lf 123159866671304) (lf 123159866671304)) (node (lf 3318163) (lf 7453376406470775062560) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 7822284272944942678060) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1130514567479771162) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806339) (lf 7305703363693911605260) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 7674728331454972461094) (lf 3522875) (lf 3522875))) (node (node (lf 26941055131661) (lf 8634112154473037873206) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 138002669437008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273498697) (lf 891809487940616212) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 891820490707484740) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1071984267011932264) (lf 1089541)) (node (lf 1062946280693858444) (lf 8412670162993851039802) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128656552321218) (lf 1130531063107223622) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030211084363) (lf 122059078811668) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10805715085) (lf 116561655005256) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 9150593979034708475980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085524113) (lf 7231871349203642138632) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 8560009910810986151962) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017759898) (lf 8633941003393546321948) (lf 120957017759898) (lf 120957017759898)) (node (lf 141300197695665) (lf 1130500272888872972) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 891789696731086860) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565637) (lf 8634031084182186917932) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457260597442) (lf 138001058660388) (lf 126457260597442) (lf 126457260597442)) (node (lf 128108474425509) (lf 7674737324360576057356) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 7453340383171314171946) (lf 3293511) (lf 3293511)))) (node (node (node (lf 882795696314450053) (lf 105563585773596) (lf 8560226103384309628990) (lf 882795696314450053)) (node (lf 11215908654132681342992) (lf 9150485886046581620800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849541) (lf 130856782831726) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023324234301610) (lf 999883789738131478) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 1736788) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 125359358771296) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311307530437) (lf 8560081958509419560968) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058409375531192) (lf 8560027928508030550048) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 138001997414420) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 7010456379322219577356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 7969885242734605287460) (lf 3277083) (lf 3277083))) (node (node (lf 7046832167) (lf 7527109351664846848054) (lf 7046832167) (lf 7046832167)) (node (lf 44535120437257) (lf 138003608813606) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808365639) (lf 122055857192980) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 999903582692556848) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293082253) (lf 123156845821996) (lf 8560262135479863541828) (lf 95118293082253)) (node (lf 12550856883) (lf 9150639008433912496192) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898083468) (lf 792708304429285384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 999895884366217238) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100066162565266) (lf 7379472334386467536924) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592315) (lf 138000521404464) (lf 4362592315) (lf 4362592315)) (node (lf 8120967257) (lf 7305793433487435923464) (lf 8120967257) (lf 8120967257)) (node (lf 3129406) (lf 936849888300892192) (lf 3129406) (lf 3129406))) (node (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713432342723) (lf 138003608682518) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709622460577) (lf 7969732107153134878732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 102815948431523) (lf 9150449851752004452406) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 1130507971886301232) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 891800691847462932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 999917876343930928) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1071978770661752906) (lf 1302673)) (node (lf 101717107957911) (lf 8634103157169387765832) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040714439) (lf 828750301493461000) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 8560181045397803286550) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 1130507969201946632) (lf 105015844192414) (lf 105015844192414)) (node (lf 1117015867454554312) (lf 999917873659576328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 8560181050895361425440) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 8633941012189639344172) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 1130534358689366042) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 999895883695128588) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 7969903258232626429990) (lf 3309887) (lf 3309887))) (node (node (lf 90673421238059478307651620) (lf 7379562422871689527354) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769480) (lf 138004682702958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274569) (lf 1044931877552914452) (lf 7047274569) (lf 7047274569)) (node (lf 3342703) (lf 1044942878038360132) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 1071965575314260038) (lf 286739)) (node (lf 130304007577771) (lf 8486367067296275890234) (lf 130304007577771) (lf 130304007577771)) (node (lf 7181279307) (lf 1130522266477199422) (lf 7181279307) (lf 7181279307)) (node (lf 136904835916005) (lf 127555697704980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 136351925076026) (lf 1071978771064406096) (lf 1140957193)) (node (lf 135802102669479) (lf 128656283091016) (lf 135802102669479) (lf 135802102669479)) (node (lf 101553310987325458780586000) (lf 6493992579054663139336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 999917874599100438) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 7822257242551085383708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702576) (lf 1130522262853320712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 190221686226970) (lf 8781695088973470040072) (lf 190221686226970) (lf 190221686226970)) (node (lf 3326217) (lf 8560226086891635212320) (lf 3326217) (lf 3326217))) (node (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167501956) (lf 138001058627616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 1044936278015803404) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1044957170481561638) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 8560172060188781084734) (lf 1409392645)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 138003609108554) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 122059749982228) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940553) (lf 1638472) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 128656551526476) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008921229322158224) (lf 8560036922513145774088) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307144792) (lf 122058139975706) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214846491) (lf 109961632350236) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119008) (lf 1130517865075179532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832804045) (lf 1044912086343385100) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 7010555471708161441828) (lf 3277077) (lf 3277077))) (node (node (lf 6912663591) (lf 8634085127377715462188) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 1130517866685792292) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474179749) (lf 999913475881435148) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 8560262121186212380714) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960827576452) (lf 125354795368476) (lf 1044957172092174398) (lf 109960827576452)) (node (lf 105564995944592) (lf 112163071557696) (lf 105564995944592) (lf 105564995944592)) (node (lf 130306155323589) (lf 5903588682303826657288) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 7969714098252183502870) (lf 7315742797) (lf 7315742797))) (node (node (lf 1243008891726479364) (lf 1835104) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1126004372998078618) (lf 126459138850916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 118761551708356) (lf 972878683709308936) (lf 118761551708356) (lf 118761551708356)) (node (lf 761917) (lf 8560036935707285307424) (lf 761917) (lf 761917))) (node (node (lf 8191210140627843104918) (lf 123155772080156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 1130491477466808342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 6051252709085342334988) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))) (node (node (lf 7046832137) (lf 8633913996089433210934) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 138001058709546) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643271) (lf 792718200033984532) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490135) (lf 7969876242132420296752) (lf 3490135) (lf 3490135)))) (node (node (node (lf 112711552966797) (lf 136350985551916) (lf 8781560015069509140550) (lf 112711552966797)) (node (lf 12416606373) (lf 9150503904843137646664) (lf 12416606373) (lf 12416606373)) (node (lf 5302214727) (lf 5903633718300100444168) (lf 5302214727) (lf 5302214727)) (node (lf 7449927759) (lf 7674701301061115166742) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959644179) (lf 8633850931400998748188) (lf 3959644179) (lf 3959644179)) (node (lf 4228341791) (lf 138004682154094) (lf 4228341791) (lf 4228341791)) (node (lf 66526963769417) (lf 7674737322161552801800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 999903581618815008) (lf 3162371) (lf 3162371))) (node (node (lf 1008894837821505680) (lf 8412553061706957799468) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182403) (lf 1130494776270176282) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 8560036924712169029644) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408183) (lf 122058140074022) (lf 3408183) (lf 3408183))) (node (node (lf 128654404575394) (lf 8634031089679745056822) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668906181) (lf 122057602801712) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394278) (lf 1044923081459761172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 891817192172601406) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 122059750834256) (lf 1204357)) (node (lf 130304007577765) (lf 109963645616186) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813212455107) (lf 1130534361105285182) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117020816129425608) (lf 1044939574134423572) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731785) (lf 123158187999296) (lf 1071984269562069096) (lf 2214731785)) (node (lf 100617327796375) (lf 8412670172889455689804) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396644407632368042000) (lf 7453223270889304653832) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1728691) (lf 6051252716781923729434) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 102265050841116) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115691389105) (lf 137998104690700) (lf 106115691389105) (lf 106115691389105)) (node (lf 761941) (lf 738667307118788620) (lf 761941) (lf 761941)) (node (lf 3260685) (lf 8781623044573571514400) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347394) (lf 1130514567882424352) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1876069) (lf 7969849200743446724620) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7453277332776530870314) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 999907981678657598) (lf 4630814725)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 138003609157712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355929156955920744490) (lf 1044953867785797652) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7674638256168252833928) (lf 125358016593996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638710399003) (lf 123159530176596) (lf 34638710399003) (lf 34638710399003)) (node (lf 116562394103954) (lf 7010555456314998652936) (lf 116562394103954) (lf 116562394103954)) (node (lf 141303956185273) (lf 7453376403172240179226) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112411) (lf 8633995046589074866204) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 137999044263956) (lf 4765294659) (lf 4765294659)) (node (lf 15034212558) (lf 7674521151578461880332) (lf 15034212558) (lf 15034212558)) (node (lf 3227927) (lf 8560081973902582349860) (lf 3227927) (lf 3227927))) (node (node (lf 15436406946) (lf 9150611975841031946284) (lf 15436406946) (lf 15436406946)) (node (lf 57729796874311) (lf 1130500274633703462) (lf 57729796874311) (lf 57729796874311)) (node (lf 1044961022799544484) (lf 8781623033578455236620) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211601) (lf 909828291610361904) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 136349911810076) (lf 7969885260326791331908) (lf 1155085)) (node (lf 3959873587) (lf 116561118134336) (lf 3959873587) (lf 3959873587)) (node (lf 121509793800333) (lf 7453115184498247565320) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 6493992586751244533782) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1867876) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 9150639029324633423974) (lf 4094124077) (lf 4094124077)) (node (lf 22951952454) (lf 7231979435594699227144) (lf 22951952454) (lf 22951952454)) (node (lf 2056413) (lf 7453277327278972731424) (lf 2056413) (lf 2056413))) (node (node (lf 10625756950164884652048) (lf 128653330300956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 1130500273559961622) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 7231844329804901122060) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 58827026571307) (lf 7527136373262611120182) (lf 58827026571307) (lf 58827026571307)) (node (lf 119310502125765) (lf 1130514568553513002) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777063) (lf 936833390257324052) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 7969885249331675054128) (lf 3440987) (lf 3440987)))) (node (node (node (lf 918828892453732493) (lf 116560447045686) (lf 8781587036667273412678) (lf 918828892453732493)) (node (lf 1507492) (lf 8634031099575349706824) (lf 1507492) (lf 1507492)) (node (lf 14027448519) (lf 7969669054559328321544) (lf 14027448519) (lf 14027448519)) (node (lf 16040935654) (lf 7453367393773962166294) (lf 16040935654) (lf 16040935654))) (node (node (lf 102814874558611) (lf 7084369465202851627036) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405495) (lf 1130488177992351752) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762026697) (lf 8781541966586139164680) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 7969876233336327274528) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 9150422824656682041388) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1130507970409906202) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 828759097855049740) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 999903582021468198) (lf 3391803) (lf 3391803))) (node (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 138001998348358) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870067985174806694) (lf 1044926379994693652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 122058542874686) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1071975470918910040) (lf 1597587)) (node (lf 1062946280693907620) (lf 8486421110491804434490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 113263389532354) (lf 1130517868967493702) (lf 113263389532354) (lf 113263389532354)) (node (lf 136355080093896) (lf 1044942872669356052) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5436088337) (lf 1572928) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 8412724216084984234060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085556937) (lf 6494001586253917896712) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 7305631313796454940698) (lf 958549) (lf 958549))) (node (node (lf 121506840682651) (lf 7822284264148849655836) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197744817) (lf 1130493675819008012) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 101164465160204) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 15369281699) (lf 112161729380396) (lf 15369281699) (lf 15369281699)) (node (lf 127007486173379) (lf 1130494776941264932) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 7969876222341210996748) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 936849888971980842) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 8781560010671462629438) (lf 11074117765)) (node (lf 4362477615) (lf 8265042170506912530496) (lf 4362477615) (lf 4362477615)) (node (lf 121510062301387) (lf 138003609223256) (lf 121510062301387) (lf 121510062301387)) (node (lf 129207851638955) (lf 5903651740395191353366) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (node (lf 11584834534455804051498) (lf 128657088397396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12544308438262711230532) (lf 7674638242969750470664) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153058410315186360) (lf 6125057710773940551712) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12819112095) (lf 8412670146501176623132) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 138000118136852) (lf 13624713411) (lf 13624713411)) (node (lf 123160269275294) (lf 6051225687487578062860) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162395) (lf 999903581887250468) (lf 3162395) (lf 3162395))) (node (node (lf 2617548809) (lf 136350985551916) (lf 2617548809) (lf 2617548809)) (node (lf 57729259986953) (lf 1130512369261789222) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 693636807732150292) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 1071957878195994672) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9887797121270329483268) (lf 109962706092076) (lf 999913479639531588) (lf 9887797121270329483268)) (node (lf 1532083) (lf 125357211287616) (lf 1532083) (lf 1532083)) (node (lf 8707800064226900869260) (lf 693629111150739464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 7453250300183650320406) (lf 15906676941) (lf 15906676941))) (node (node (lf 10604437650) (lf 2031736) (lf 10604437650) (lf 10604437650)) (node (lf 4094009373) (lf 137999045009434) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 999903580008202248) (lf 5973385289) (lf 5973385289)) (node (lf 140754267504860) (lf 855785095008075808) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 106113677910173) (lf 7527091331768779194412) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 1130512368188047382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 7969714092754625363980) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 999895885439959078) (lf 3162411) (lf 3162411))) (node (node (lf 10994736874783114616866) (lf 8486367065097252634678) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128107132035271) (lf 1071950177655177258) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143526599) (lf 747685501624123412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 7969930285327948841008) (lf 3375457) (lf 3375457)))) (node (node (node (lf 647199) (lf 128655075131446) (lf 999913480042184778) (lf 647199)) (node (lf 1396149973036711974) (lf 123158724870216) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14966972619) (lf 7969687068957837836296) (lf 14966972619) (lf 14966972619)) (node (lf 131407344877774) (lf 8560172038198548529174) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 102265185861787) (lf 8412535038512355262492) (lf 102265185861787) (lf 102265185861787)) (node (lf 105565935583414) (lf 1130496974085505032) (lf 105565935583414) (lf 105565935583414)) (node (lf 136354476007636) (lf 999913475612999688) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 8265006130714777223212) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 1130517866014703642) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 7453277316283856453644) (lf 6778806307) (lf 6778806307)) (node (lf 3162431) (lf 7969876236634862157862) (lf 3162431) (lf 3162431))) (node (node (lf 59926672416811) (lf 126456051843126) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 138003206307928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274597) (lf 909823886718533652) (lf 7047274597) (lf 7047274597)) (node (lf 3457387) (lf 936856486981271620) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 7305793463174249873470) (lf 872488965)) (node (lf 3288719403) (lf 8486457139288823463994) (lf 3288719403) (lf 3288719403)) (node (lf 128656686538946) (lf 1130534361642156102) (lf 128656686538946) (lf 128656686538946)) (node (lf 61030211084331) (lf 1044943972181000212) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 11879456909) (lf 123158724870216) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 8634103159368411021388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008921229322191048) (lf 7305658325498614562824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136356019617974) (lf 828753601236353050) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 990879889489084556) (lf 105563585773596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 141300197695649) (lf 138001058463756) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 909804095509004300) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223))) (node (node (lf 15369281669) (lf 116559775957036) (lf 15369281669) (lf 15369281669)) (node (lf 126457663258823) (lf 1130507971080994852) (lf 126457663258823) (lf 126457663258823)) (node (lf 130307497681061) (lf 8560181039900245147660) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342663) (lf 7969849217236121141290) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 8781587032269226901566) (lf 1122313)) (node (lf 106114751766673) (lf 7822338327135587500096) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713566560397) (lf 138004683014254) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224435015574619766954) (lf 8559982887014198624278) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 126458870415456) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510330785989) (lf 855785093397463048) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056427) (lf 6494001599448057430048) (lf 2056427) (lf 2056427))) (node (node (lf 14966579355) (lf 9150539909450900865052) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 138002265882644) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401323098192) (lf 7231817308207136849932) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293467) (lf 7969930278730879074340) (lf 3293467) (lf 3293467))) (node (node (lf 7046750217) (lf 7822257256844736544822) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 1130531060959739942) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 1044917583901540372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 8560145030894435418160) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112710479126669) (lf 125355869110316) (lf 1044957172494827588) (lf 112710479126669)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 1695823) (lf 972852292208459784) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560081966206000955414) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 138001460928574) (lf 35738356211759) (lf 35738356211759)) (node (lf 8120901705) (lf 7453367386077380771848) (lf 8120901705) (lf 8120901705)) (node (lf 17249018081) (lf 122058140024864) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863938193) (lf 7084387488397454164012) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 1130531059885998102) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 6494001588452941152268) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391789) (lf 891813892429758502) (lf 3391789) (lf 3391789))) (node (node (lf 129204227498147) (lf 109963377180726) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595147913) (lf 1130512369932877872) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726941351) (lf 909815090625380372) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 8560262124484747264048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1695889) (lf 112162668904506) (lf 8781695125257353756746) (lf 1695889)) (node (lf 105015777091751) (lf 125357748158536) (lf 105015777091751) (lf 105015777091751)) (node (lf 16040845519) (lf 7969714090555602108424) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1130511267736879112) (lf 1581121) (lf 1581121)) (node (lf 6241738779) (lf 8560262102494514708488) (lf 6241738779) (lf 6241738779)) (node (lf 3178761) (lf 8781541979780278698016) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 1130493677161185312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 8560081960708442816524) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7969930279830390702118) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238057828838834188) (lf 7527136375461634375738) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262142083443753096) (lf 1130511271360757822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500738633) (lf 108863999754260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p43234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa91fd1a916cd48f604082fca4771afc896841b164610ec60b52398b6e2b3291bc09501222bc291ac1f1162d48ce35f89f8a4631b04344867d026e46b414e82fca45f2ee42df8c14a45b2064385522b8d7e2d9c5ba85bf225a2dca914c09501322e048708bbaa19319ec36490c9100120a636e86c9219220a2913cc1722de30ba912c03700d1488e40c8758a4430584195520d8d821afc9068acca43f049c080807b00aa487638a88170e11486e0188068a433011490bc6cf006204828cdc46d23354856234846b18291bde3cf807b0dee1c7a909c71900f5484603d838f0e32483e40387988ea31d443ea879ca3371afc8cd520d83a228b2905c5bf071d482600a81eca40f47345c252058d7e11a4235920397c644b45ef52018d7e26c433089b2a3ff23448fec66111a547ee8968c1aa3bb1cbc0694bdb97fa2f6c8ee91e4a3f300cc87d51f78132119411e46f58dea119458251f5808600cc59951df88da020a8eed1c7233a1b0435f827f235a460c17e81ad010204940a28011003205bc0bd841f17d22f4c8ef91dd03e207d458b51dfa3be2e925edcbdb02f647848f251eda3da01ea8f9c8070e5d47c635f8a5b0cc229628f7c72f100e1c628f6c71b0ec7446c06946f5844a479c11ec07b0e3a08f437a8762a3d704b45ae51e98c4e2d628f3c09901222c128f2c68904d5476e40b872a97b72f6c34491db0359478e03d9189a3121bfa8f0c27f03592f6e8ec8bfd0d7e004400c8bdb00fa02040928145026e107c5e9816f00222ea48ef8be88e7b1fe439e51df838207c48ee80431605477611584690c4e075c3ac86ed0e2e01ec04a8b9297b71b0417e827f22f2010c5ce8bdb03822bea8edc27f04d145e636586c100fa02748bc51d98d821afc8ebc18303d94756360830f23a709fc17b51d185fe09c417b51cf825a034a8e6c115235d472e0dd8beaa393206439c51c78d9a1b0435f8219238b08748e1c17d03d9470623b85388f2b205c3ca51bf8e7246f640c8716a3771bb48dcc71700f546de09b86c1236b0c5417c51b38e82053a8bdc6cb0d8245ea8d8c6c105f2020c17f845f029a01ec8c48740a35f1b0407b51ad8d8204dc18882f8a35706ec5e051a9827a45c28d3c72b102e1bfa8d2c14d018e468e3a1919f90321c8a5fec6c1233e468c5fe82a305f9468e8cf86c105f146860198042a33f051461f519d8d821afc0f4519b8876106a8ccc6f50ea1465e0188042a32b20b43fac81f0fe9464e14080d4a323027c122518f8d82462a8c6c3e90091462e05d80faa313205c38a518781fe2d0a8c2cc1f225a30aa8c1c6c1230301f417e517f82f606b28bec17b035d45ee052917986560be28bbc6cd0d0a00cc01a85b0a2eb1b6c85686a2a2e700d486d51718d8203ea8b7c47b0a7145b685686a4a2d7020417c476b86d2149c26146fb8df61daa8b4c185030e1a428b3c4ef22cb182c35a46f98df2204a3c0c7810611458e02f845ca2af455c404516184aa09aa8afc69b22bb0a9435c515b8d361b8415386b8a2b3443c00d46fd8dfa1e028abc6fd10521b728aac17d006e06823b2c82b0ec9454e29f87bb103e1f623dec80f0f7945460608690a29f02ac19547738fa61f7c3b9514d8f721f2e41587caa29705842b647c390561f0a8a4c6c1058e0b2413181e6a28f062c0f351458a4e195c1ba8452a28713b436f86b4a2831a8c3edc53f0953203440787da893f127c03f84a8a27f16ac36a84c2a27b0b8413b513b8d2e135c25b5139801e005c1bf513782fe05f41655135859644ce0be81e6a2630294021512f87e60122874c33d21d144b623a833d083d44ae5508aab0be62a92893d12719ea0ebc67451298dbe1af2893d11f19f20ecc67351258dbe1862165c6c10595448e03e807f0a691dde40b8776a24301fc0408166a23f0f141d68ceca23b1e6c88dc7f90e6144661cd91178b8e1744348511584ae09a2889c6950b36444636487e5101e2082887c17f03021a42886c4750731442e23b841ea2131ad434c83a0a20f11fc0414e1d8a4611626dece2d1b7a133470e5105827214c2881c6e10d79440634c86baa1ff028c02150fd81460fa4022416d8a4611720b4c16d00fa05a287dc3f1008d43e632d86d6a1ef11c425350f58c32184c34c86b90d961a42879c0a5008d43c61f58046a1df02a4876c31b049143ae40b87aca1d311d420b50e78d961b3c2b645618ac2156436b454f8a9e151c36b50e588e2438e253807d0a69436619b90d88a670cd41cd452f8a66020429750e18272154486fc4710a69437623783d90735436e05383e50089436621a90d788da105a86ac46f07b20e62869c6c9060e207440f8782a1a3067c0cb801aa19f14ac36b50cd8a22101c32390cb8a021b243e590c99056206a863c18303c9431634986a50b2a430e40587e3903e1f8a860c5110c9e42fe0fe87618d921d843ff8822a17b1a1c85dc65b2173148c36b50b78a22101c28350b5892a127404150b38d2617ac2f785f10cbe42c635290af8db642b640490ab905620a2854c0c301e9429e3458681035a17aa852c4dd09b22aba353c6930d4d428685090a3859a0b5448750a1923e0b44505509f949e0b4c4cf509d85aa426e16b897ea133247c16988e8a12f12ac256801aa12b093c16d9093859a0ada824d049205e16fc7b750918a1a1402351c6930d45) (q (ReplayFast.packedGroup 6 0x31a96dcbc5056a2f728e9c6c123a54b6635f86c1040607aa96bc27f065147860bd91e0a5ab0ad407452d1810e4b42969c08f010e2e145bf922516292cce00f802116662c3c9128b38a5a3014c02092cfa4ae1c32966c0b901a54b2e15a81d4a593143428152c78d82094a962c6a5039307243aa8810a5574aac03d46a58d261a92961c6cf0d82090403e809f024603da95cc2d304720c3295ac0fb0266048a94ec23914b54a6616682dd060d48fe36686bf0d8223560f6821a84a31dc495a82508edf207c3b74781811e04a40a680d3057747cc3a2425195ae463c3b886890cfa1b04128829b04a704f417c42518ee209c435f86c12572220c44a82cd253a0c1c11981c703760a9446a869321621a9432f880b247e207c94c876f05720aec12882530f014a7694e8786a57f02a412452bb8f6e1dfc38952b98d7e1b0495d47118eba1f54388424b813e092a912c09f041a489295bd1b716d52b5e5b692bf16ca4adc35f86c115ae2bbc95c8033249e010c87f8b2f00fa247448682f905ba2dba56bd2b715ae1dc435f86c1054a220c44a88d505ba0b345b7827f16ce06ec0df83070d4a4b0640687848497083412552bf8d124af60c7826ca577220c16e8894a5731b3c0909217249d4ade3b892b58d120a8c13546f38eba00343ea86f2a54b463c95252a98d4a4a86364880b103e20723aac7ff0ea9462603d918900811dc63b892a925414ace05192b18d12010c019826ca55f010c956c00f0062048c07c52ab8ff21c6a954c6bf05ca21da953c14301b54a9609f8b5ca5431afc36088828df31be43e044a98952150294fc1b5173d45b6360830f05ed1dc635f86c111061afc43b92a10ee21afc44a4771a3ca4a9436586bf0d820aa43b88adf16de235494f832917ba04cc07d800f21fe2bf40e3916d0db94a7e127831b253e1b3c35f82cf05a2218c425820d02451dc695286c106220c3c943824f0d9e1afc08e8b6b10960b4459782b9006e493c3b88aef101e06ec3b48276a54b1a2413652a3905a1f3640f87cca5430b34919824f253f0ae43ba929d8f1220d436e4781860e0c2411c82370252075c06991f30eb51db6941876d10561e02406c80f10194a6e38e807aa5332dbc8c78b52a52f46dc8e34b5196a24a568c78b6c8f77207c3dd528f83da2f224ecc2ff0d7e1b044ec928ea5271afc36089d914114a461878b6c93b30b9435f82dd13b11bf618386fd0ed94a3e17089c6a51b0584194528ba476300a944cc0308d2303a943c13d05f94a162f990c4a31f04ec8c75283849e0b9415c5281834209b293fc6bf24f711cc33947238e462064380526f96d2189c5ba5183846649ec5ed8bfd23062ecc0da81bb037a2e7457d8bfb24de45ee03e80a322f549be01986850cfa011c1ef926ea4fb00cc92f527ba3062fe493cc6bf24ef11fc339527588e6020a939c21f04422eb2938d20105f9492e360924aa4db07045cb52618136486a598c6bf0ce52cbe5988b2f161e03fc5894b2f821204045974b3196622d8c0838b14a4bf1afc021924380fe19ca8c9c141232546b635f866ea30746b435f91832403020433951bd971e04a45ac51ad8dd204948c1c6c124020bf25d0c1251706049c0948b69231e2d323b1c7630eaf1c6c3a7807b0cce06a2374c2330dd11bc603d91bd0eb11bb640b87568dd32ff491f8225235a0254376925f0de201ec38a86e90e12460c00e8031006600d48e3919d246a06d458b8ba10852015a91ad261246a2c6a8c1c6ed0d82010c03e918324030a8c17c46f18dda2ff491f82250d821afc900912d0de249b4025804900fa00cc17c924305fe47da936c6bf225a0f7c0de8c28a4032f6c5fe86cf0d9a1afc342867d0bde49b49009271083e106c0098337249e1172938d22f11a144be019912ea4031b3c36686bf00fe010c0098031006600d48e3845d083a490c900526d97b619f434285ef17fa1afc0538043002600c401991c72402490c236841ea4bf117c232846908d61bc460d920d828a14e2378c6bf225a308405383d900951bb65fe923f03761bb4234846b24a51bb65fe923f235a06ec04a822517b6497c57b807b0e2e1c6437686f10eb21d34936822524e2483458186270d7e234a906c6bf0d0a19f4200912d24a617bc2df920ca4e305d435f86850cfa075c3138b03225a49be2f79200a4db05d411286c103de471c0eb86271606494c8cd85bf0dea47440d4525f8d821afc0f491c70412498a92ac6bf179e44b45e651ada47e2ff492f91ad24a949ae0ba85bf035149a6403874ca4cf034c5a652658122022c5745243a4862e92931c1b503762bca930c1fb03ea2e6292fd25f026e0c4405181650086485c0079170a4bf0894360925f008601f404d80a705f2471c58a8b9105fe46748fb81f51705497e019925d836a2dfa92dc1410502036a92cc74524af201c381525583762bc2929c6bf160644b4580523f8d8248fc925c14105020bf291fcbdb24962d2c91f812924a5492e042924aa47f2f6c5a58bfd249a089403d87150e321ba437887410e5e48fc929d1ad170148fe91f86c101a609c417b82ff02a614ec2978bbca4a3189c5dc524f8136010a926c6bf08d211ac5dc912d176d492e048808b15ea465c58c523f816202e491f52498a722ef2923c09900f549162dc85bf1839490e0f781f1233a2f3a920c0ab0aba) (ReplayFast.packedGroup 6 0x1afc36081ed22db05f40db8ba8973b2d9c0dd8b6a966b4b640db8b648e9f08dc09a838b011e2e4a11bc23716ba0e2e11b86630d1219f435f86c1028a050c1508b53168a2d2c0dd81b7169e2d2496c8b4d056a4bc45b0838b034e19844e3438b846e050c5a581bb169e4bc43318b45028a2d4c0db8b4925b22d3415a838b045a04e45a3808f024a1d3c3bccb610d0a19f435f86c103b628ac3ac85ef103244b438b8b5908d201ea3a7c143046e2d2c0dd8b4f25e2198c5a2814516a606dc5a492d9169a0ad43608a2d0d0a19f435f8b610bde189c8968b5887171afc360816f02ea07b45a64237846e0e2c3a7877916692dfe35f846908d64bf258fc1ef03d11de6331872b036e06ec13a822d024a020435f8b1f170a4bec5bf8175056a0bb43bc877b100e1fe43a6875703524c645ca4b1f837604e458f8bf906362fa259ac38b046e2e745c481bb17da2f7418d8b34973b033c11b838b246201f40dd8b8725ce2e125cdc139028a2e2259ac07d04922f72401c81f100619ea3a7c2ff071608dc3a78b1f80fa06ec1248be88e9f04e403e81bb04922e12395cb7902722d8a1c5c237170204e45de4237846e0e2c395814517791cae395814525fd1cae3958271028a45b45fc472b8cc606ec3958b6b16da0c3c98d472b824a06ec04780b9259a1e0439880fd02021fe498d871b0e9e06dc5cd830f163e48945ce438b846e023c331812507162cd40dd922b16de2f7405c92cd0f021cac07e8101102e301c59086ff008248940118b9ea4572cd41c581b70376033c344867d054208dc33180810d0a1afc97b825116d62d9496c8b690ce62df49378627225a48ac2f789f6a5ef049411680b9259a1e0439788070ef2038c1764b358716198c11b8b6701722cd43c0524d856a0bb21c5c149019e198c0a3823707162d9c5da924d166b03fc59a52f181022cc2926d24d1632198c5b3808f024a1afc3608703056a2eb40f692e502fa49b45d7524d8cc62d9c11b808f024a1afc3608101029a1c0c3a382b50ff22eb438781e903de007c029470381724c5c074438b8292198c047812501021b3c365827516de4a3c05c924d01fa047c978814d06521d143a392e5100e1fe45e486ef0e061c6c113807b25ee010400683a307160cb41cc8c00a5ef01f401192f7173d493613a928f019e301c98e4237819e1b0417f823704e20bdc926827525e2301c947931da63a4c8c00f802316422e7c91281bb25e94c8e3318b6f017205240678147011e020436786cb0d7e010437f88170dce0034196841f0a5e300c2b6833106662ffc6009321879e0e6298ecc070cc605240678147264214bc29d931ca64301f400e801f004a2c849908bfea63b198c5b7808f024a010438188070e8a4c940a7528f8d7e1b040b78175251d301e0a480cf0cc6051c1d19323180a4c745ff83c1180e1524297531d8cc60524067931d028d4c9607f8b3aa6431124035531d810214bc2a48c07099a4c7c60052f18cc61b0413882f704ea05240678147011e049404080fd263a053c3a288070e064bc41d1852f264630142a48c07099a0f049905323874602041d883bd264330045ff931f866a0e6298ec1490cc61b0413882f7019e4a940a352f18d9e0524331811f01fa1b0413882f704ea2dbc067808f0082008c0dd92f125e94c5e39c88190e864ba60a792a58a7614ba926c2ff0d8208dc13882f705c22ed211bc2ff011e198c092807d254a4c6c5b392cd0e561cc440b87f90e121c6c926807b046e2e5c01181c1175e2ecc12092e903de4c5c58c42378cc62d9c17f808f00fa08dc5d7922504822c640f7801f262d4c6e331807d03764c6c1248b6aa63704940dd808f259a1cc43fc871b0e9e4be40db8b9aa63316d433b53178202014a98acbd925b22eaa5cdc12501021afc5cd8175044e01ec0d492050b6a19dc5f552f1a5ca092c5d48b99028a4bc45cf52a582921b3c08e8663827e198c9528bbca60308a410f8bdca54b476498092a5026604fc09e812518122e4c5e9808f04524c5403d8719100e1cbc06980b316814c5609f80810d7e4c4c613912d183611ac3398c3ea627020435f846708d2306c61f93118bc219da980c13f04e2198c5de917f175247645e980df04a2020435f81c5035a30ec00c9301083e30fc987c627184d4c360108b34a61700941e18040a61308c45ec4c1d8bc24c045d181c518394c1e1d5838ea60b16d40d7530385fe0922980c0810d7e173c33b4663a54a198c09f92ff83762fa297ecb8f225a2e32331c07d049204cc0db92fb027e0bfc3318ba9027e4b645e94b7f97064b645bf52fb80fa023c0438b7f162a4bde10682448cc74bec06f8251026604fc09280810cc61fe439887471726049436080d3029a02c497b52fb827e04f4952827518114be603e8248a5ef03f407c52f597ba09d45a74663844e05d435f871b0e9e01ec0d485b50cc619dc61f52f38d824a1a978c0b9025a0ad413a80e9259a47cc39d52ef93b2282238ec71d03aa1d763ea875c97371afc3608b9b23862f12975d2eb16f94b660be92d8a5db050c06b52eb856a2f623c7c8070f1d1e7e3bf879ea5d3027c9728bad04522ed4973c30f04914b9635f86c1040a07a2926c6bf08be49343398bc0a5c7487403d51bf856a01ec8df80e8a1d701ec24690eb0e294b86010808f01fe4b7e02092dd8e46))) (q (ReplayFast.packedGroup 6 0x2c8c9128c1c96830c04331823723b204943608bd3168a46140a392e717fa08ac03d87150e32205c40387410e5e2d045ae91d117254b9e07382370cc6051c8ea830101024a2c5f75185846e0c045a291d917a6049435f814118120ad4114807b16821c5c40c87390eb24bc4074800703b6306c61f912d261d2d1635f8c1b26264c62571c6bf23090c06331823723b20494978932306022df45b492e7045601ea180cae306022d12571cae3264a0c0499192f1046e4764092933900f64c0c0a29341979208ac6075303846e4764331814726062ff299cc301024a1c5440b874126724ba45cd53398e32201c3978715102e1d0499280e7046e198c09286c1028e47545c3933923a305348e892cca6732d74992c301019e05049834ae386022b8c5a2c14926212b8e571814516894c0e1158bd2968b2b8c07392f7046d2b8e180932517110c0699192f1046e4764092930900f61c5c40c873925ce2b8c09a8b45060203a405a80b916590c0611b91d9056a0c025a2c0fd046e4764991812525e24c2403d92e715c604e409a8b450e2e20643ac873901ce038c5e9934126724d0c0f79302a687020403e86cf0d9a1afc034806f002600e420f8452a683489499c530383aa05cc5d452e7a6464bc411b866301021afc99a841f25ce0cdc5b84ae3846e4764991812525e24c2403d8719100e1cbc38a88170e822b8c981934117054c0e571823723b24c8c09292f1261201ec38b88190eb21ce4073807d056a03a400381d503de0912599c03900d12b8e07e80e704662b8c0118b3295c72d1411b91d926460494978930900f61c5440b86ff0d9e1b2c981853b0ad2050c5718b91267f0ec40204ae38a2603fc5968b45046e4764991812525e24c2403d8719100e1cbc38a88170e821bfc08192cd0082054c13883b113b230d45e88ae30c3e189498e53038a5e2d065c980ff16812d1611b91d926460494978930900f61c64403872f0e2a205c3a08b45266a4c0c1808b83267e4d069958bd2a67f08dc8ec80ff166d4c0e9788b45266a08dc8ec9323024a4c2403d871710321d6415a930303aa07bc99f5303a5e22d1499a82b5046e47649918125261201ec38d87f90ef6039c03e816f23b24c240d6827126060bb299fc0e7267b01f4122533b802206ba99ccb5d16822ca405c810701d14cde0bc81770c9e432299ac23723b2198c999c251266349bc5be532f85660abc864532b8cc608dc8ec8b69024a4caa996c23723b22e0c3318b69024a2c6c0808bd32657050c5a692cd0e064ca616d814ca61308a49844b45a6464bc411b91d9024a020435f84010836107c21a919b08422d145ec8bcb04624b9c03d4b4580322d12973c719100e1e64196801907562d56982838e968b08dc9918125045201ec38c88070f322d1409c930525cd2d163319323024a08a403d8715102e1c245a28b8b162a00945978054968b08a49918663168a050c5bc8c1326562ca25a2c2292646198c9948b5516222d14995c025243d4ca6331823726460494114807b0e32201c3978715102e1bfc9948b71004a0eac0205329a59a4c9e13881aca6474bc41c4823723b2198c092846b08c648545be8bd917fa30fc61a919b181e04e40a18b2b056a2e545b081010e054c465cd8c09026e2e4a97bd1d517f107de92b87b081cf039c0fb8bdd028a2fa2945c6bf2621102e11482b50016102c0ed41f78cc6039c5b5823723b22f1415a812503ee2e145f48143169e1c0c07f8b3883ef04e45f440e781021afc33980e7046e2f6c94581f7046e47645ed838b01ce198c09286cb0d7e1b0497b8b7f00f64c9c38c8b6317060ca440382b514121e64313932296ff11a45bf53278272039c11b8bdb23b20e2c0fb8663024a01ec38d87f90ef61cac5e982b505da09c48bf81c1175107de07381f725ef2e5409c8c3e83ef198c11b80e717b647641c5928b024a07dc97b862716fe01ec38c88070f324c8e5bf80810d7e19849738139171e44b420f8b8d065a0cdc1c783ab17154b9e04086bf184e44b420f8c1b065a0cdc9734b7f8d7e2dfa98ec27321914c6e1b285b083ef2b5c0fb92f797060c0609c8bd283ef0c04092807d0d7e0ad40fb92f70eb2206438b807b16ff2dfc235813923f54c668968c26a5ef08e40ec41f788d213fc03d871710321ce43ac87a303b60764005800702f205dc0f781f503ee103407490c9084203f40378ad4a5172e6c60451dd900e4772073c6cb029208dc04086bf0ce62f6c19491d90cc61b0494582391416296c0e88b691792039c07182e517a6050c3c08b4ca51708dc8ec80810d7e19cc5ed838b0d9605241948663024a1b3c36692f7060a4a2c5b7804f0202047c10c88e8a5ef1afc360823d1416296c33292eb181d4a2e0408305181e4bdc232846908d64a2a97bc3050cc62dbc11b812500f6070438c8b9f25ee201c8bf8b530e5e09c49665215a42a307c2338c2aa60f30240a18b52a5fb1c5403d52fb860a0ad44af52f7973e2fb4915c28522fd0e2e9808223179108de04086bf0ce608dc0a0838b0e9f1d3c117823117691d3e5e0822d181d0e2e1c58c3f0e9e08dc0a0838b0cc61afc5de8c0916f248ac5e982b525ee11a423591fba3f6309a97bd22b17a605d409280810d7e01ec38b87191032201c3ac879903b6189c613912d083e306c19683370b7e4b9e9838c12a457) (q (ReplayFast.packedGroup 6 0x10145d786bf0d8207b40be926c880b01ec38c88070f3201cc2df923b0a7211c48b640e180f60c0403986bf0d824b6497281e903da07bc0b780e122de305438b88190dd61c5440b870917462c8c011840481c301ec38b88190dd61c5440b8709162e008c0db8bb916320ccc0704b178e2e20643758715102e1c245d28b170666007c070c0e100a5304e118812f00f61c64403879900e62f3c5d68b8717f345bc5e64b8780e616fc91d8bd108e214e25bfc30124f22f648ec8bc123962f648ec8bc1036e4c525a2cb45182a118493f8c16968b119c231927f18411886111822d175d0c065c3862116fe2fe4180812f056a2d12180c08701260c025a2cc3f04562d1435f912d183611ac03d8719100e1d34992932b17d2304c61dc6bf0d8219845174c1380f61c6440387990e2e20643ac838f038e0704005832f18762ea40ea8c1302f6169c01d81ef03414cae35f912d168a30fc60d846b045601ec38a88170e32201c3cc874d264a1c5c40c87590f5a01cc9748c2f265647ac2da81af02de19840ed532b8d7e0cb420e842109114c9661f822b183601cc5de81750b7e06a4138827501b62d725bfcb7f17a52d1635f912d18360eac1d88c1321b230ba310cb87187e309c310808f0122021c5c98be9165246dc60492e5168a2f4a991c5b714554c765de8c3f0d0a19f435f86c118364c5e2f792f78b7e28aa310cb87184e18845fccc0917f22ef497b8bda97f34bfc03986c117f20be2310cb87187e11a4097823100f61c5c40c87390eb21e8c98b91d917a6189c15a862103b6001c0745317970e30fc234812f046201ec38b88190eb22ef498b8bd30c4e0ad40ba81daa62f2ef45c38c3f08d204bc118807b262e4bfa98cc62321914c5e38b88190dd61c5440b87090d7e1b0497281e903da2ca40f7816f003e10169698053080a0386070800ca62701fc124530fa5d246dc5c84bef98020be41878beea60b01cc36092d5976a4b5417c530384e20bf2974c46d015a020a973c1bb17b94b561878bb2981f2ff460752d3803e015a5cdc08f01222e6c5c74b87970e495623c8b30970f49fc35f8b870ce548ee230833323d70ec41c74b87984e30bc23e8c1b24aa30245bf8bd324762e1c8f5523b8d8201cc17e83b1184e0ccc23086bf25a648ea5fcc30f17f14b4e1388c2708c2024c3cc879b100e1fe438c873100f6089c5de8291259a2d7292ac47d18360ec4199846101261afc0978b7f17a608a4925c07b0e32201c3cc923b871e47a62da866e96ff1afc3608b7ea3a302440438b1ca3372f140dd8baca30b1eb42445179977645b60dd8be4983b06ec5ef4c0797c62f560dd8bb8973746dc5f14b9983ea4bea5c5c16f001605d41c7930517712e1e9258bf896ff47640f6916d17791bce23c86728cc7027c8bc4237813a020a073c6bf0d822f3c8ec81ed177205f40db8ba480e71afc040866301ce021c049807316262ddc8cd8673266901ce073808701260204039923b0de604e461386f30272020411b8b31187e47645e9813718122d1615a8b418d7e1b0459ec627110501ce379813901ce024c04380910602309c0398be886032ca48cd8c2e80e708dc8ec80e7010e1bcc09c8bd3026e302415a813516ba02e49788073066630fc594862706022ea4912815704951bce0738091011e08dc5c286f323aa2e1a379c0e7011e021c58a80931722466c5c7823723b22e0c9788b950c4e1afc3608b890de60ad41988b8b080a112450c46f381ce023c0438b1501262e448cd8b8f046e47645c192f1172a189c04880730cc61b3c5c482b51726050c5a380b9060204749694301804605cc37981da81cf08dc33180810d7e0c040738b73225a4a2c99a4b2da3aa2f1a573c3a300811bbe38f807a81cf0c0411b91d9024a020435f80e7026a04dc09c8c09167a2f4c5a282b500f61c5c40c87390eb21e8c9788c1b225a30fc5ae86ef0e0702e407446ef984e188628982b50c4e102c0ec81db081a2b9416b933681cf0c0411b812501021afc5a081450286039c59e8b2d0c421bbc896928b25120ad45bf870315cd2dfe5b0846916b11bbe0a18145060208dc8ec8125171a4c5c3774621a3b22f349458620967b2cf4114822b18024a2c6074b3da3b22f245e6928b26112cb60738b4102860514180823723b2049404086bf00f61c5c40c87390eb21bbc896928b165a2cf407480070172076c8f48b60967b2d040738b2d0e2a205c3a08145024a0ad49748b88965b1c64403872f0e2a205c3a08145046e47645e4932b17051bbe5ab8bcd180202e496a40e781ce4bc43778ae796fe2e52377c301010203fc080918708ca11a491d8b3e8c4b201c3774621a4aa11a45ec40e79682051411b91d9183a039c984934081cf2d040a28143183a038c07e8301024a01f435f807b0e2a1c5c38c88171032201c37f87410eb21e8c39780e7167a44b43108b9517362e3c2058627081a0764210805103de01bc58a46218a26038c0a181450602049408180ff165a4b34138852f0a76054c3108ae70c3e18943138c0315c24c72573c1db13b2000c60380408c4309c45738c0f15c62764314862126392cf65c680ff1679039e11b91d9024a01ec38c88070e5e1c5440b87410602039c5e48bcd169a4cb491292cd173209c40e281b30baa2f5260ec0fd0602039c11b80810d7e19dc9458b8d0202) (ReplayFast.packedGroup 6 0x4c45b08b5924a3189c5a640e7a612024c22f80e104a2039c9ac807b0e32201c39792510b7e2d843b1c27501a5039e049845f269230ac5dc80e70ec62d629afc3890d821afc03980fb002a07b498480170762024c241845f01c24d34240841d0842461603d8715102e46129aecb95239a2caa3b1c17504ea1d8a9accbd90b7e2eb29aac0e104a22df49aa91d926b14d560708b7d04a22d9c9aa9359a4de11dc5bc535581c22cd29a5c0e116f12e4607080730d9e2e4435f867326aa4d2c99d535581c211fc9a6847d08be49fc59380730d824d3c5b98229231e03ec03d8b5701621c64403872f01a64d5413a8bb6a69711fc23c8c2726964764070847f269a117c93f8b2700e61b049ac80fb002a06bc2da934904522f4a9acd34b23b2038423f934d08be49fc5938b6904520c029a5c47f08f2309c070847f269a117c03986bf0d824d2c07d801503da4d64114935b845a2eb29acd27f26af2c9c180534b81c211fc9a6845f24fe2c9c35f8b67045a4d2a5c8cb6f235e2e4423f8c08a6a746bc5c8d35301052c9e0708073011e021c0498b91164e47345bb535581c201cc3608b73231e03ec5ab801501624c9c0695353813e02a409153518f2a1bfa904c0e100e61afc3608b6f24122f229a7c0e100e61afc3608b73179a482690480faa69b04c45ae918f16f14d2e8f493498dee48ea8fdc6bf23f546ae5ec91d9235548169028beaa68f44b42f75345814201ba9a1c53917a549469288bc0a4071afc901534197be11f45985273a4e6089c5d74301860201ea99dc47f08e630ba99bc2bb02a50c0638c88070f321afc180532597a611ec5e65305825e3022981c69321614b5622f8b30a3ab02d45a14c3b8d7e47a25f8c8190f452fbe01c806a978f02a40414b17975a4b9458c4301a3d248ea0f9cb2125ca2f22070c073060207cc0708085011e02440498b17266e46dc5c88b8788e2020a070c30100e6038429c4b418b7e2cb258bcc0521c22e22158c6bf083d03860f9830108f611fc0708c0105622f7c5ed8adf83762eda158c0730d8207cc180847b17de03860f9830108fe11c40708c0505622f945ed81bb17750ac603986c103e60c0423880e1180a0be41878bf481c307cc180847f181e11dc22f86bf0d820ec4070822b162e2d045ed8c0315be13fc3138a2f01ca0ac403d8715102e1eb4244842510512d06180847f162e07cc60780e1045611dc22f86bf0d82301c3138b8700f603945174b1783e60c0423b8b171682300c8ea8bf096832f1c0f9830108fe303c5a080e098272e3c3c08b58978f117c0f9830108fe303c070822b01ca01ec5c3c715102e1eb46094b1783e60c04070847700e61b0458b8b8718060be41878bf0970f0c0423f867d08f61a142f781f3181e01cc35f86c10c4e28ac2df92d4962f07cc180847f181e0384115847708be01cc36080e500f61c6440387990e9a4c140ba85bf247606a49818c0281c30c0423f81f301c22c5c8ec8bdb17912c5e180847f01c207cc607847708f6117c342867d0bde466c58b80e518762cb63608a2c962f2c5c112822f175d03860f980e123b22cb45e440e183e60c0423f8c0f08ee11ec238845f0d0a19f42f78bc7264a286407092e517922eb48db822f170e2e8437b40e183e62c8407091b7024e2c5250cc6cf0d9a013c213845914314c96360932494331afc3608a190cc2285a5e3c1f30602117c03986c101ca038c99d8ba301c24b945e482f9061e2f1a070c1f3060211fc607847708be2c6c0708b18a67707cc180847f181e11dc22f8bcf1772038611780e09747007c21380550e1620643d78ba2a67309d4996c627138d07ce0f9808500e6020c18084772659432e6108c350c4e432a99bcb8521c22f9299acbd925ca2caa996c1f30126021c04883010d7e1b042388bf918422f9459392e517a24c5e15a8b3c82ef1ce43ac87a302ed432e1c486850cfa1afc3609317177507ce1808073238207ca611c3bd090d07ce180807303e6117c29c4b7f860a28220f9cb7f045204bc180807300f61c5c40c87390eb21e8c0f98c2302ee45bc60a4c2383e60c040398c1d8a722e2e23d847f183d07ce180807303e614e256cc3b50762308c2a48c2095ab1d6439c8009001603a40ed81d50a260b5c30f90ca83e72dfc114812f00f61c5c40c87390eb21e8c60e817715c21c6440387990e2a205c3d682b5060211c461083b11716076c0ea81ef02f22f8c0f990cd091105e603f824482ef0ad4114812f09fe102c313840d03b60764210864f000e05cc0bc817703de03a407e82d700a2432456a8ad9265700dc0385325a45e28b28e5c82d0db1307618086bf23964c945bf8229025e01ec38c88070f321c5c40c87590e2a205c3d682b5060201cc60e923b174616d42108407084e4cec0ec853903de01fc23f806d1655472e18086bf23964c9693b8c2aa3972dfc114812f00f61c5c40c87590e2a205c3d682b5060230740398ba3080e076c29c817508fe2f0260ec0730a722fe6238847f18692e8e1d892a5090d2dfe1808b7f00e647025bfc30100e649e45bf916f24292dfe5bf8231025e0c04039807b0e2a205c3d68ba323b22fe460e916d80e614e260ed1d908e22f44609c3b10a5e14ec2464ba396fe08c40978301182603845d18301183a01cc8b78bb6983b01cc8b78c1c974708c40978b17980e)))) (q (q (ReplayFast.packedGroup 6 0x38435f8b350ce611fc5bc4b3781ce2b7c03986c105fa09fc17c86cb15c646bc07d80b1165a0cac0ae808308be01ec07380730d820bf41388719100e1cbc06980e700e61b0417e827f01c22d42596c6c100e603ec0588015235e03f407382fd052246dc5c5807f08be46c403d91dd168d2b8e0738adf00e61b0417e827f01c22db256fc0e70d1219f438a8731231e301c96392f3061e0a72398c091011e039c07092b716c51c5607380730d1219f435f86c10e2a0be417e82ff04e21cc48c791af01f648c414e80fd002a02c418781ed24e649ba398c6c101ce01cc17c80e116ce08849488b6a8e2b1c5407380e104a21cc43328bfc8e634b5438ac4810d8201cc07d80b1235e03f48c780e705f20bf491882ff04e201ec38a8719102e201c3a0872f029a034c5a3448197220c0607380e100e61a2433e86c105f20bf418792950539039e07080730d7e1b040738b6f01f6005c90480e101ce09441808bb523b22f243138c0f080b49e4604430189024b9c073c48101c201cc18080e723b20e2c20291c12699101635f912d0802038403986c1080a2dcc07d8017083e11dc8fd44058d7e01cc360840501f6301c00b841f083a117c2368477084201ec38a88170f5a30bc1d88488880b038403987310a722de2073c4810d7e0c04896840101ce2b7c90140e789020c0420286bf00e61b045c880fb002e107c073846d08ee30ba398c47726951016070807308f20ac400b917117390c06070825106021cc48ec8b35231e4d84180873123b22cd4360807301f602c400a8481180e463c0708251261210145968ae316b24774332807a965b0c0439891d9166a1b0403980fb0162005c00a8481180e463c070825118264c242028b2d081201ea596c0e104a2476438c88070e5e2cb4313932724cd2cb638a88170dfe2d0c60f80210082071c1d18c4115b317541ce4731880a120407080731722463c3988131269a45bc5ab4731890210143988bd524051cc6180874f09022e448c78c070d8201cc07d801501622cb439881cd15b2481423491aa95b346740f786c100e603ec05891af01fa301c8c7807b0e2a1c6440b88070e121cbc56c81bb261a014c58c820924d92b665a78763175d1cc6398916d187d1016180848101c2094420291d9166a463c6038c1326c22cd40399309071248548c48b37167e008403d8715102e1bfc02083b115b22fe429a4b3780e614e4984807b0e2a205c3a086ff01c2094403991af01fa11c45fc8b371746189c9ae91d1860a05328c4c0e104a2309c5e991798c4e30fa618d25116c1304e5f18bc50c4e2faa202c301090203843a7840518624d3460980e717f130c624083010e9e1014360807301f602c400a918f180e2cb429c83010e9e1204202918f180e1b0403980fb002a02c4596924909024bfa596c6bf0d8207b48f74405871219f434285ef242a03845be8b7516ce16fc20282e7165910160708b6b012210145bc4c1381c201cc29c934c980f01cc0478091240e4742180c30116612e460708b9c8603120407080730d7e1b0422f847308fe11f4593934d0602463c07d8015016207b41c58b9117be2d5c03d8719100e1cbc0dd80d3264e2eda5c8c4810d821afc039830101f600540f6838b01c211fc9a68473172206bc2da85cf180d0e2e980838b1789301e8c48c31038e2f9259bcb27166e2f44010933e972312042399179180e117c240862101c211fc9a6847326ad0c06070847f269a11cc593847d08be2dac5ba8b7716e6088c180448181c2094403986bf0d822e442408b6f181e03ec00b8c130c4e4826601841f08ee3022609c48124111cc6360807301f602c48c780e104a211a43138bad169a09d406987310ff21c6c03d808f010e2e0c8e68b1a890312040398539090201cc9a58b8b8d9e4d4a59ac0e1266512062408b351722476490e918f0d8201cc07d8015016246bc07e8bf90d1219f40d6827105362e2c03f80e104a243bc12482ff24de4ba43138c12a5d32d843c08b94a4df2d343c08b82a43b0384128807316ee2df4974926e966b120459a8bf981c2094403986bf0d8211c45fc847716ee308407d8627002a07b45e84b35890201cc59a8b8ba5d230ba59ac0e1269a2e443a7825100e61afc3608b35231e03ec00a80b103da47bc047808717a64d743138b8f239a2c9259ac0e104a22df45b38b3524dd120622f8b9101c201cc35f86c101264d545c5934d269e4764984921d231e03ec00a80b1035e12048968b5726c701ec8eec1ad0e3209c48ee4481a3b24c24070934d0126120c22f8251090217545e9807b0e2a205c37f93630c4e47ea9b1c0931686310401083c900814d3e070935517164d345c8874f26c52e2e070825100e62e2c8b78477269e189c60a53638126117c03986bf0d8248748c780fb002a02c40f691ef225a2edc5ab935f84ea47b28f7c45f01c209448f7807b0e32201c397935f0c4e2ee43b18b58a6bf2d843b18bc0a3df117c5d68b4d04ea01ec8f79266a43b024c22f80e104a21afc3608b7316fa44b49378b7525b24b940f48b65162607bc03d8023084e487402b53559722038412880730d7e1b049aa918f01f600540f6930901ce06bc2da935f08ee4d848c4c3b10126117c9a48b3f004246229afcb9126be4d52073c6c10d7e01cc07d801503da02c48c780e104a24d7c23b80e726c3) (q (ReplayFast.packedGroup 6 0x11a43bc4b2384ea2d6c58882e51431278635f89e093eb1afc2df8c171646109c33089e293c327d420389e096af1b0407086bf03da4b6497281e903de073c0978b3f242a01cc5818779046a2d160568b86967f029459a41cf81c22cc423e807f0d821afc0f68073039e2cd457e41cf839e49fc35f80e10d8207a40f792e525b22d1459f8b3100fe1b0435f8b51966a07b25a1cc2f18362ea459483330052109c0468057001a1896312870c967f01cc3bc8b02966b0044021477980e62bd45828af315d208b40148427011a0946971805681c31a1433e86bf0d8203840e78731025e4c146018bb51792303c8b786270bde30042df80e51455073e0e78b6f24f24d320e7d2792609038603980e104a21cc459f81cf0ef22bf45f68b43166a14e46044b3588f62cd25a1c0a506362b5656a81648ef31de48b78c268ef30e24344867d05421de45a183890ef214e456b4b4388f62b5e5ae827517791de615a86bf0d82271c3138c1d187d073e59f82510e6219f403986850d7e1b042f781cf15fa300c5da8c01181e029456b41cf8cfa094434285ef167e1cc434480e105421b0415a81cf17722d64615922f04ea27120e7cb3f04a21cc4344867d01c20a840e78b2d0a7211c43bc49d991da0b844804779856a2d043bc8b430cfa1a142f786bf0d822d3c5e0862713b22ecc18d8a08969f1afc360827516ae2d8461892f68ef30ad45a0921516861de45e08b3797762cdc5c0477982ea09d45ab8b4716b62d8461885bf012e1de25a1c07f0cfa1a142f786cf0d9a1afc36089c7138a189c2038bc1183e26f42dd845908a6310401890f0968301cc35f86c115ea2bb499c8b0c967f094439886890cfa03841508bc9179e2eb45a6827515c245bc5e94ae38062011a570cbd915b61a1433e86bf0d822f342f79359138a27d4240c2b3055e13fc311861d21910946128927916f109460708251090211f48b782350f03029404144818d1219f415081cf24f208d46049279166249fc15a8481184e1b3c36686bf0d822d745de8c1b04ea271c20384cd137a30dc22c8453006243f2240c45f16ba2ef45c9933b017209d404b91ec846b01cc58440e788fa020a070c23501ce1cc45718b25046a039c39880e10f0245bc57181cf181245bc1c4873115c247ec8b7838908d205dc5c988190e2e01ec04480971652489c1ec848095c345bc61f47818cfa1a142f78ae3014a1afc360878118062ed46008c0f15af16fc3138a2b01c6252c56ad21700851e0633e86850bde0ad43c08bb9182a2d0461547818a722cb2398d33115ad0386073823515c62c9411a80e715c6117c03f81cf166a45bc238873118062b845dc8c150f0230ac15a85bf00f61c5c38c8819100e2b543cc80e1071d1cc633e80e70d0a08d45718b3522de17bc238845f00fe073c35f86c1167e2ed46008731181e0ccc2df807b0c4e1c64515880701c61e644a5838f0746486259fc2b5167e432c9134b3f856a19f434285ef08be1afc3608b3f0c4e05dc51588190e2e01ec04b8b810b7e2e3259fc45f172a025c03d871710321ce48c38b39a3aa03a259acb3508de309c22f81cf181230fc5c98c2f166f025c8dd8176966b309c6048b2d987e0ad4313931c964f0fc43099177008d2b8e03986850cfa1afc3608af515fa2c0c58682b50c4e2c248b785ef25ee2c0256fcae301a9039e56f80e6964b035c571c00f21fd2b7e05486890cfa036c876829881cf2cc40e7847f01ce2e4c04b933a8f03308404b8b8e8e63301404b8b88860301cc5788097160908d61288301268601cc57b8bcf17b211a40e7873100f62f4c870823517a11cc60398af717b211a40528719100e1e64992833326b20e3c1d18045001e035a180c25106024d0a240c03121e50c065c18bcf17b211a40e7830100f6025c5e8847117a50c065ec846900e62bdc0528719100e1e645e9932508e20ccc9ac8bd1071e0e8c1d28bcb009b00d40264251966211fc5e94235811a2c6c0e9c031249d073e0e78229044e2ed20e7d35b1791039e23f845f00f61c6438d88070ff21d343bd8bd3262611fc073827100fe01cc06a800f00862c22073c2ff039e49340738b66839f2ed4073c6bf02ea47a40d440e18746012a039c0e701c201cc36082fd04fe4792070c0e700e61afc36080e10902463c07d8017083e11dc17c82fd24620bfc13881d281c301cc35f86c1090203ec00a81ed090201cc8c7830101ce0384128823517fa304c0e791cd238e460c398862703ea2c92398c30123351c9e06387158ff21c9a0e7c1cf01c209445d08627237908d60738073231e1afc36082f905fa48c417f827124ee074e360807301f602c48d780fd231e2d743c08b92839f039c0e781d30e2a08d492a8bda846b039c0e781d30e2a01cc36082fd052209c417c82ff23b246dc57191af01f62cb45c580fd016211e4937822b17f9074e0738073011e024c398930f180d073e07380e104a201cc3608adf23b20be417e82ff04e20a440e78b2717361cc48d780fb180e03f405891b724fe49bc3138bfc839f039c56f80730d820bf4148827f05f247643658b37166a46bc07e81d317b60cac8e6815d238e49d40e782352305073e070825116722f1458e934117ca00840e783b125a1074e3608b3500e603ec05891af01fa039c17e827105f20bfc0708251236e49bc0e98884966b) (ReplayFast.packedGroup 6 0xb840bb8be910321d2c8b7926b17bd073e36680290d7e073c36081e903da05f410e80111626493c36086bf03da05f45704b1380e6493c57c4b11836a2e92570c07324c62bd20e7c6bf2402073a56bcb8117322c620e7c1cf01c2309a0e7c029039e2b5c8708ae115c61c744a590e104691c7615a80290c4204bc36686bf0d82086459481f5011625ac2048bbd00f605d438e4ae3a1c22fa2570d0e117a52b5e0e784730a7227d2515c07303a62be2378c12f0d9e1b3435f86c10432047c0a882b502ea28ac56b8b1503ea022c4b581d508121bc256bcad7056a1b3c36686bf0d820c1497d8a09246a101c01989ff21b6116a56bc0730d822bc45cc8ae894570ad403986bf0d822be45c28b1d014e022408088d9121a07e42038409243e009c8fa4151825e1afc5e28b1b17060404045830502a224743a384092555286638d807a93eb1b2c0148329046a074c395c6cd0d8208645e98be917262e6459441cf839e03845de41cf8052073c39580e111f527862309246938f0e8c02248fb91f6252e01890fe91f71b3c366821908b22f4c15a8b29185e1b04213896103ea2fa23a7c03321fd1cae01481cf0c421cac070812f17a60ad40ba88f90e2e20643ac81d503de1d3a47ccc2f11db118403d8099012e2e123a7c09b0d9e047490d472b8d9e1b3422c811f01c22f4c15a88f8839f08d4070c47f0a7100a635f86c101c204940e78b6f16ea2d9c11692f10e622df496c92e503d207b42348b65162607bc00880290e9e0944044872a8e9f01cc5778429084e2dc486d8b76839f03840e7874e8ef3301460186cf0d9a1afc5908459023e109c080892e8e9f01cc57e807d256118960199130839f073c03986890d0a19f435f86c1145618945818bb918562b841508b5904ea1d3c5e781ed173a179c61485b913ed1d3e36082b513911896515874f039e038436786890d0a19f435f86c115c20a844e381390c4a4b6497281ed023e00643bc8b1100e61afc57a8aed161a2bc45798ae904ea11a40148101011223ec203921e8ef31b0407086bf0c4a07b400c81e903de1b3c4e3813925ca047c96c81cd0d1219f457082a11456073c09280810d0a1b2c366877908b22e742f385ad07360f7435a88ed17420b944f082751776286458b48ed986a2cac62084272255189607089c702721a2433e8ae1054228ac0e7807d13ea18941ec8ae30d1219f415086cf0d7e1b0408f894b056a23b43138b2f121923b63608bc1172a2cac5b08275020223b24a5c6bf0d822f6456d8bad16362d345c18275020223b424088fa8c4b04e435f86c10c4a252c15a8b3d0d822f045b082751391271e344867d15c20a8451581cf01c2049434286bf0d82271c96c92e503d207b40f7801915ae08d4588cb9d0bce437256bc6850cfa1de45ce85e71745271e5e982b515ae1afc3609179138d2b8607081431456073c11a808100fa1a1433e80430096004c1ef85e7074128ae97880e0929701f4039919715ed189636786cd0d82116408f894b056a07cc4f0827517762e043128b1893c31b045a38b5b0c4a2c424a5cbd117062eb458d8b4d084e040413a88f091f31b045948b93185e18960808427120907ce35f86c1138e101c4de41cf81c204940408b31242a1d3c0e78c03176a303c600928f066618945a980b911f2189c5e481f325b22e7c014800d0dd6206438b807b01124c4247cc67d176a02045988c0f180216fc34285ef0d9e1afc3608a2b01c630244a58139023918960679306839f19f4070808116621a142f7868913c2073c0708081166219f434285ef00fa1b3c34486bf0d822cfc1508b2d02722cdc57081cd25b24b940f481ed023e07bc0b788f9164e2edc5a58b81162e2e5c19980b9020200a4044800d0c4a014a593c07304ea2bb45a48b2703722d7a47cc07311f22d045db8af50b6e2c9c5df4b4191f22d04593924491f31b044e280e311f12d060398b0115d22bc42df810111f12b8633e86850bde1afc36089f515c22c9c5a08bb7175a2efc15a862726452cde33e86850bde01cc36786c1161a2f045b08c1f164e09d462085bb138a4bac07192e5023e23e2596c0e101022cc403e86bf0d822cb411a8b5117a5073e33e80e101022cc434285ef0d12073c4f0cbb9185648bc4f082a116b209d44fb49e18286309a0e7c0e101022cc43a7867d0d0a17bc90a81250d122cfc1508b430272073c02792e513c22b845a08b37162d2d0613a8b4f056a2d32570c6bf0d822b84591c2b5265927d60398af7056a2d024f0c67d0d0a17bc03986cf0d9a1afc3608b0d17822d8460f92eb04ea271c4e284070b760e344de8c4113760fac22941cf8cfa1a142f792150d9e1b3422c811f039e27845dd8b191702109c50c810105ca23c24f0c6cd0d9e116459189f513c1073e3608bc116c230d459581cf04ea109c15a89bc96872cfc070808116621afc3608b2d17a64b6497281e903da2d740f7816f01722d0a59fc0e101022cc435f86c1028608d45968b3f17a5073e61a9335262a2e54213808d0052487a070c0e100e62db457740e181c201cc5b68afc81c3073c36080e10d7e07a40f792e525b204bc5ab8b8d16da2e425d1c6cd0d9e116461f8ad7174327843309232973b02940088b9b87be011a5c8c0730ef22c0a5c6c0ad171711bc0414b6d81c21b0435f8b3f967e07b23bcc073161a))) (q (ReplayFast.packedGroup 6 0xc490b803503e22cec59084ff17fd1ce60398afd01460aca378c04525661bc237ac3dd0bc91bc601491d90de201cc581894b16191bc60399279161113fe22d81070852237a240c0a90489101626283848567465c05491d90d9a1d3c27f41cf8d7e173c33740458052476403986cd0d7e01140e78afd18062f745e48405181e189c15980a70902011c0198031242e085c91a8b2f11cd1206607807315fa1a1433e86bf07e20f6460585e524723002159c1cf180600a48ec8bc9080a303c3138b8900e62bf40e98778839f1b2c02283290052476436081cf17c62e3c5e783050565102e0bd81a0839f00a402286cb0652073c8ec840b09020ad437886f500861cae03e871f80fe14e2240c6bf0d822f145ec8adb17060c1452d848114151bd65e982b517d22e4c18288ec88171afc93d840a8de31b3c36686bf0d8200c490b8035165e116c48684071209102e01480450d960ca40e7812f23b20e2c35f8b3100fe11fc3958bd3006223e438b87191032201c3ac8799081619bc0bb85b5138e1bc41c78c1a839f47640398af9046a49e45704045839e00a4039804515f9073e0e780731606011401441cf8052073c0228073161a01cc8ec88fa839f49e40e746f188ce118460b466580e62bdc1808b0516022c2c1148461066618761d7921089ff086c12241cf8052011411a417788fa4a2a022c625014a47643668245232e086a014c177008a00a45b38b6b00e62bbc3a781b516c905de022802916de2dac365832916c60c140e7927916fa2dbc34486850cfa47c40bb85ef0542050c8b741cf96f201160148045039e2ed45ee807315fa1d3c94f41cf808a00a46018b89024e10149448bdd17122ed460786cb06521afc36081cf03da05f494f41cf812a088403d871710321d6435f8bc902ea189c94e81d682a300449274045805205440228bb917c601cc27f8b0282ef1b0450582e513b5011601481cf02a205dc09c90e10c3a1ce43bd866508d2188409780730de22bd49148bbb014605940b592170a7601141d1848d0f6e1dfc38f89e08de304bc0148621039e05440bb90e10c3a04e439c877b0cca1bc43a5846921c2479c03d8719100e1e6437a809d00e643845828469027245bc580816b066616fc1c7854d075a2c1a37ac073160a1b3c36686c115d2116421382dd14351bc637886f483e70b740f9477b8052073c0a881770c3a438409c873912961d2e0518ad48e7318840978beb178230d4230809900f61c5c40c87390eb21d2c03986f116191d2e0398b0d014604bc5ec92eb02ea07540f781f51656486c07e8b388c3b438409782ff0c3a1dec33286f503a61d3c05186cd0d7e1b043a546f580e61afc3608af50dea07bc0f5817d24c51dee310861d0d9a1b043bd894b0e9e085c4fa8bad172e0ad40f8896c93eb43844a5874f05fe04bc0e9923513e9252e03988fb8d7e1b0498b8af68ef71afc3608c1325b628ba38ec47b0bdd1bc605186bf0d821d3c37880428c3b01cc586871d17d505de0a8802900e605dc5818bb917c613fe3a78b1082ef00a40a884ff0c3a05da3a5c21d166a07aa38ec74f0e95199603986bf0d822be4051874f0cca1bc60088031247e07aa332c07300862be227fc15109fe18764a5823489ff00a40a884ff0e3a2f4a27fc07315f22b8c47d4151839e00a4310812f0d1219f436586bf0d820ca40a884ff17722f8c6158b8f060a0254613814305422d64949827513720ad43328bcf163e08f227fc1510d9600a419481cf0d7e1b0437881430c3a07a40bb820909fe2e0492e8b8489ff07bc344867d0542188409784ff060a0254949840904791d2e3a58bc089ff1a2433e82a10d822ebc56e8beb25ea13fc311c2dd139113fe27f86c115ca4a4a30ec6890cfa0a8436583290c421afc3608a2b0c3a2e045c18b95168e09d4591461d89fe04bc3608305012a4a4c2048c3100f61c6c3fc877b1626189c311861d15b62eb413a8ad6962704bc5e08bd904ea4932515c6bf0d82304c96d92ee8de300a43788be891db1afc36091791411054601481cf0c4204bc0a88bb917c630ac5c7830511da309c515817691db2f8c5c783050d960ca43608bcf05670ad450541518d9600a419481cf02a20acc378817711da01cc0e98af095cb188c30e8ad7a65e26e2476c621060a23b429c8bc10d0a19f423d85ef23e123b6182812f11da28ae29c86bf0d8211c40f481ef041227d68fb81b5174d23b635f86c103d208243a5c1b517551bc601481cf0de2074c11a46f18d960ca4367811f17261afc3608305187e2b9459481011202120448e42b3945605de36686bf0d8247140f441518d9600a419481cf0c4204bc342867d0e9627d457081510136020c22f847108f617bc15982b51626278438b88190eb21bc40ba817717811bc636081db0c4e2e541828a0a85672f645c1830523e1054601481cf0d960ca43a586cf0d9a1b0410c811f02a22b5c4fa86cb00520ca431082b308e214d429d86f0856700a40e786cb06521d2c367811f02a227d429c8175056a1884097845f08f60acc40c871711da2c4e8658c1685670ad43ac817703aa07d459541518d9a086431086bf0d822f6456d8b8316360c14080815111b6240448e850d0c920b3c159931895c301cc35f86c1161a2bdc5788627056a2dfa3a5c6210d7e1b046098baf178a4b6c9028beb1412) (q (ReplayFast.packedGroup 6 0x18fa5b3d19316cb003c0214b638afa16aa5b0c50d10011d6e3ad91f30cc92d7618a92be96b708ac9094b598a4e1b5a5abc2b5045200a43768b53000e076a5a9c2b5025e03a25a8c2fb04ba0b2a5a7c18f04352d36178808296971a341354b49828a2d125a3c145220d2d0e33a86730b0618fa5a0c53d090d2cfe32a821a967b053c02a8b3ba45a1d0a59cc33b07052cde23f8674965f11ec1cf4b2d8afa18fa595c7250e192ca62c185ea964f11ec1cc4b05960a031a591c42b00a92c8605390fa963f0fac0244b1d8a4e131258dc46f07312c6629e814e962f0f441cc4b1584ce1a42589c6b30c312c4603e82f8961b084c36b4b0b866a0dfa584c01907012c1e88781a0960b476c3904b038f4246ca580c4b501912bfe19a83a08a6711f42994afd865e0e3a57dc44d00d92be63c386c895ef01b4295811c95eb0cd41e8838295e7194c36b4af18f8e19ea577c14101b52bb6231825095d7014c574c70d0e4a031a572c335070120ae050844900d9209e19a8382904b014c38881d6904702ac0b3481f8d921e1c184433b86760ce4348481d806e084c228806c903320843ee853e853f02ac2504297852e1a0c14f47518ea20e3a3abc22f0ead205e2339348901f024c6114807816a4b823ffc5f1224d011609480448ffb118c8f547fb878e447a2cbc6950b2d166634a859889731a5c25c44b78d2e12da3fcd09d2131166e34a859a8b271a542c945958d2a16523f7c80f0fdd1f1640787c48ed3203c3b447e5901e1f923efc81f10391e9e40f87a68ebf207c3af4725900e1c923d0c81725f91b9e40b86e68f13205c3d047878f121e1a3bac7890ee91f763ef87dc8fa71f7c3e947c78fbe1f1a3e0c7df0f811eae3ef87aa8fef1ffc3fb47f18ffe1fc23d4c7ff0f511bae41586ea8fe720ac3f947eb90561faa3bfc77f0ff91ede3bf87b68f271dfc3c947d58faa1fea3e4c7f90f911d1e3fc8746801b2064006478d90321e32364c8270d91208641286c8903b2074364481b90361b22402c8230d91200641086c88cf7201433d46eb900219ea006c6eb00191b9e373800c95c70ad4097822905d92b8605c91ce8e6f049c39b4adf8d32459a31dc6bf0c750b1e36082c68c7f1afc31f463d8d7e18f2320c6bf0c8118e635f863885931b0416442c58d820b1203dc40100f52b76097934c80e701cc9294adb867a443256bc03321e52b5605391f8945700d487e49f580e62c324f0c073160d252e0398b0491f701cc58048f980e62bfa476c07315f11e8e0398af68f3301cc578477d80e62bb23bdc07315d51de60398ae88ee301cc577475980e62bf23a6c07316151ce63a2814c8e6f02d407f80e88e63162400d472f8dca1b5a38dc44d0ac11c6637190b881ab04d406a47178cb6085a385c13515bd1bc637190ba8cef196c2294665825e09d496646218aba05a227fc5570abe1b5a204c1390a9a059a1c5c54d02d10c0609c85388567195410c424b8156128a0bbc7d50ef901ee03d91e482a31d2c03dc00b0d820c3c97c82f88053205c39b400b801600a403986c100f604cc07d800f21fe2c0c57e8133235e03f48e6918f00e62be4576926515d22bac1118131004e0544029870b10321c5c4f08b0521c22c220a8c07303de07d48ce8af680f700a4039824b001605448ec838b005205dc8c7807315f248dc5768af102620c141598073235e03f40a687470ff21c6c03d845f0a722c220a8c02900e60544125c17715f90546014807302a205dc58141518052463c344867d0542002c0a881778e721b3c021924f00fa1cc20a8c0df0ee21024310918f00e62bd457c923715da09d4098807b0e32201c3978aeb008b02cc069400b808a00a48c786890cfa1b04005813301f600540d690ef0535002e01486f1008a4764014918f01be1a2433e86cb0d9a002c193829b25861dc48bf81ad043605440bb400b808a00a406f800b0ee206b4008801522e201f40218177808a4764014807316062bdc0bb86271619002e00580a509fe00a20f9c0170709002e022802900e62c0c0bb8b0d00162c240e7c13f1689002e03991d915ee189c234822915e204ac582830100f61c5c40c87590f460a8c96181ef03ae002c0b9840d15e6109c1258ae882ef01cc578812b23b21afc360817724fe073c33285b50cee06bc040801501f5011601486c1008a04cc07d801503e61afc36081ec83e71b040148045026603ec00780a9231e1a2433e82a100e607cc0218afc83e71b0409980fb001e473406f8771231e1a240f9826a8e9701cc57d41f381520c6c02180730d9e1b3457a8b0315da2bdc13a84070c4e07cc586927f08b1011601480450de301cc3788afc8e731b3c36092ac8e63048c8d740458052463c344867d054201120f9c1f3139d011602286f1814a13fe36786c1255d011606f8771231e01cc35f86c115ea2c0c5788aed045a04ac13a8045161a189c57b81ed002a45c4159c13f1611011603986bf0d8249fc582830108c201ec38c88070e9a30ec0d4816f02ea07b457b4029805247640228731056601cc577927d16d62d948d681c30b9e2dea159c04516ea00a48ec873102ee2dcc199846716de2da4114807315de029493f81cf16ee2dec1d784ff05662d8a27fc6bf0256025c92540458de200a4022873917ba01cc57e80a323b22f2460186cf0d9a1d3c0218b9f042e) (ReplayFast.packedGroup 6 0x2cae02a8b2b01914c469868cc2a61f14542a04e718c9a39c2986c3b1077a3fd2983c3b1075e340a982c6590dad39362668e4c975b0cbc5d64f199e3207047a95301836a06dc65c52ff8f1a0d5297ed0030b7e406a5cfc5eb173e17b297dc2e10dba31ee18388358f0e20d263ccc79037a31ea97bc1bf038e3afa7c0c203048131766fe8c5d037e37a27a0ccf91f0206dc7a04f25837606dc79252f58cb2066c978cc3b04d14bbe2bd85eaa5d70fcc02552e9808600440d652e78c6a18dc2f24bb982562ee2972c68b0d1e0632971c1ed04ba0b1a970c13b01ad4b6e01892b2a31b00d48c652d98026006496ad097098d1e963c787a4a5a711f41cd52d18baa45f2967ced503763b1a966c08100fe05aa39fc66d0b06179239ec337082d1c468b481ac80070ad40fa800301d20004003871080071cfc39e875d0e1e4b2c00180528e23087c38852c386220b12960c3450d214ade11381a8a567026c02352b181ae0a82957c6c10dad4ab61a892ab8ae6164a951c5250ad14a8636a811ca4df15ec9374c3f8b5a16ac01d8c3ea53f096c136529d8cb6019c10c529586c20dcc00d41f3801e07ca949c64d05a6064411c8200a3d70b848f55291807201c2947cc991eba0eac7af528b8cc2170a944c69924fb1b8435b52799f36361c0fa8fb4a4e7148c3718af2a4df18242d5526d8b5a1a341344e718322166a695ce711a5e108c6954e71884e10a47384c1f8692307a8dbd1b70a81499e24b856ca4cb1a3c135467b8cf6498e3e084b6a4bb14ac22c52558cbe1b6a929c80b0d451dd636487752505376632c8dd8a4a313ac261524f8daa0862926c4d91f39492e6ea81011a1d42c634982e5216149260fc81f11ae1491e347826c9ab7356c0fa8f26a48b15cc2ca4f9d97a220027a5c4070a0136e66db8d09020236e272bc1d1080e3e7472b82751e9548fe2e286909d4b064487d4dd98336086a6a6c68d04d934f669e8ea51bb2041c6a652398ede1d9a69ecd3d1d251bee37d8814a46f05d43735235803e010496792d2a467197c31e4d43821203fc6a14c37986e12da918c69317c534f66e481091a793a9607f81011a31380e0838d569b07380c75281071b0548be0c181aea34f4c2c8d380d2a45300e403652278fbe20b436d41898312062c348521f8a9a14da90ec0ad09492dbe19a8b6ea43702a418d82409b17108c2158d8a9de3416c29e8ef0a433027c102806ca42f04dc04152158152482609c8082a40f3fe41de900ca40b11f41cf520388de128a8fdc20323f305f40f251f7826e0bd28fac5ff150547c62fc85f314fd47be86186a4a3d70b4c18445998ae616628f4c03b1671479e21384231a35477635382d3254147569518502a39b19043298416a38b06ec6884ded837637b28dfc0ab013a34828dec01f2377109c02a471183ea1c42739c3c7077a39ca388c0530e220752381c12d0e0546de3ee8820960300b458051b3a25a43a48d8c6530c7546be86c8d1e8e470f0425a8723008146b605980b91a151c8e39180c8a3571134252519b8076006a8cbc58523271a743484061847e196c0308218a31311ac2db838ea30f01fc0d78011008d45e609d80bb01b90e1e23a8386a2ef0b0c0f2516d8c5a0b640e682c4a2cf084489fc09f00d944c6177825d058944ae1729127a2ae1a9a88fc52b00ce048a5a4cb490655443685586d896932d242b650fd920e0b5450050fb8ae216523f5c7eb0fc143ce3ee8832a1e31ef441750db8dc21b5a865c5211799432629084c2a13b0da426550998cfa1b5a7e7c4c30d1616aa1c3c33d07350df61be8013070d3bae050806c988300e421f8c3f866e0dfa61dc68d0b6130de3e08820986b1b7c36b4c318a1a1502617c7bb096d30ae0cd826c9853095c1364c2789ba1502611c36f099530863718562983f1ef425b4805900a1fdc3174c1d8d1616b42d5803b06720dfa60dc3750b61305e0f082ca982b15f431c4c138dc605841934c0f85b20b1a605c7d90a7d30261b7913e980f160400d4c0590261a9a601c36b08b9300640586a697ff16042bf801a97fb143c2834bf9a5820c225f5c15f02b2020a5f4c6430dad2f960f0863a97c74a843514bdf83c20b125eec1e117b7095c1624bd982920ca25ead2c917a71f3c5e8c80d0d4d2f3e2b9862e979b1b8c36b4bcb85864a1a5e4c4690f412f1619a9320978311ec09990a902be14c25dfc02701122eec5dec04523b61c225ddc10900a52ee6111830505d92ede2c18638976b088c182929b02ee0bb25d7c52502452eb601283ab071e4d440204bab97563f3c1e08fc297570eac1da8fc69753354c2158eea974f00c40354ba5817603525d1c65b08b52e8603f8675173f160c339456b8b6e19aa2b2c56b0da615925cec0531676053a5ccc0c104ae03ca5cbc0a5006a43c23b1c1310ec52e560d0825904d52e4e19a8b26904b089c0ba8824965b19445964b91826e05aa1f7c3ef00952e3e0a080d69713051429b4731815a09122eec58b0e61175e2eb85dd0d2116362c68690970b074c08d434186820cfc3484b83845246fa5c0c56102d12dfe1878b7296fb0cec1bf4b7b823209245bcc3210dad2bee1088afa96ef0c7436b4af7806248941068af696eb09541344b73815a09225b8c47b07412dbe1e8839a8aa315440b54b6d803e0ef4215804116d74b3c02a4b698ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x19343ef52ad86a21f9e3f392aaa4c70d4495687e7a4c61f9a8b1c52b22c55016a0286a2a61f160498754298c96509e1a987aaa84b1b04867542380760e0aa10c6610db130be1a98c2ea83f06448624b51813a01a2164c0f516a20b225e7c1cd179d4a160da8d109d37097489882ef0d360a9c9b282988863146c1698430986f15c494245c18af219842e04c078b6616b41bc8c06900b1a3489a47e58d3a0a723d5c697186d10c61a986470d2e208440088050f561f9421881f91d354b061a192c0953f1914a0f462b8af2198431549ab84ba0bbc1634995935619343258994935726ac3278a9ea83f1924323899283ff1d840ff493580a220843d58430925724aca0f89290a2e24d2a0fc5190a3e2a32495c51b0a2a1474495541d806e01aaa0dc93f0a3e2a52a0cc2e10611505e1198216a82b004c0355413a1861a8aa08cc2f24a5503e360825d232d503619e84750831502e81c902d074a408aa04c3f5006a0ff25a8c0f516a144462b98645222216529fcc07d27f1501e26f88a0a80b202c3e69090a8071a642f75401829623029fdcac927f62a1a9ffc41f08da11729fec08105f54fee2ff933ea7f303d403f8017083d4fde29383770991302e3e68c0aa7eb12640414bcf8c8a2f3a9f9c2e10db54fc625380ab023d4fbe3e087e6a7d311e49f453ed804e09429f5c345066e16aa0c5c18b02fa16b29f4c1ed0032107a5e9c4e317a642429d0d3a1105d4f9e27184e514e94f9627193e389ca29da9f0c36b24dd4f7e05584a6a7bb037c16353db8c0e15ec9ec53558c0e4d529ecc6990bc94f5e3308a828fff198455a47fb8ffe1fea9eacbfd229b453425b53d3813246129e8c83f240f481c66347d78f961f5a9e7c133065117061c685c0a61f05f42d850f38dba43cc98753cd86a244ea9e5c5ef0bce182c1cc53c990261a8a9e3c49709e2158a9e2c36b0b614f0e01d845c86db12641b6845c833b0de40ce85b0a743203435252f78266020a962c38d1125415e27084e315113bc60d392c4900b19142b988049bcb134c82b853d1de212d46f25057a0ae12d471340038446000a5cec08917392e0e0978b8295ef027c57b40cb805a032a59ec08916794b3e051804aa4934bdc9674d5ba492356a2b5c46b0ad5205e04988169d37191474d538f89064e829a4c655271d4cb61db932ca6874d0c9a452ad8c8a4ab28d5c0a1235547d62f991f496470234591521f8272487a5ddc02717754f06286850496db02345b652cb84524b2a935c22b24d549462909250a76706149d95393827e4e4a9dfc13f01e94d6e013935a98b314ac62c45998c8a1662970c0bb25c14ef617086dca777051417d4afb81422bea5b3c0a516cd2e6e0528b9aa73f1b0407c80170d7e03dc040841f027a002a60ac65118294e3609f939ea28f17249c64f2b827e42a265ac633228d323e65a8c8f03763caa65ac1b5036e32d29dcc47b17894ede0b092a2a76b17dc0c8864d21f5032e25a80caa76709ec0d853b182f606c29d7c57d0ca216b28e6d1cd0c754eb612b82c6a56f05d495b50fda1fa0b3416889169f37402c80e86271f353a6e1a985989c07380c564864b154d380e3238645154135166a28e031d354eae29084c4a753144c42153a7919e22cc1a988bca74b02b40548564a7471a741ce53a1876230129a0c69d0af617923ffd1f10ffd4cce05282488ff747c467c87fb19fd47c69a093329503320c62a8c73177e318a53dca8123e229ea9cfc0c301f54ace01883f125652e9e04d8ba6a73b05f40d0539b8b0e006a9ccc33516354e5e2e692d2a6cb060c0f34f199e3206ec9b252eb81464baa9cac5cf036500be01783bb0b220d5a9c9c4770a694e463298589082618e214ac295051e45a4348834500354e3e0f08216a71b19fc342868b22d206ba875c223013243aa9c5c167179a05929c4c0a525d54e1e025804900fe4e160098398a707192c86253818a56048a9bfc5a726fb0954136537b8a4e13229bad3750d454de608a806aa6ef143c25b53759016143c61750ad8db242b43534b3d804e2cf2649cca7197a06d46495373861e0bea9b8c4af0d21351608480ff1a894dbe32b90cea6db1a0434782a0a6d7406c80486271f314da62ad85550dad4d9e0dd8f7a980b30141de83c320d9301682683c920a11f1e26787c718094d960db8f28a6b704249ad5361841201a29aec17500194d6e0448054967b042459e4b2b804e022459553598b564d5e34584c8a65b0ebc99653558af616aa9a9c1bb1a293fd69a98cc307823fd29a9c3b5074e330237cc6f9096d4d460dd8fb2a69f0ecc1df8cdca69b0ec4806534b878e3ffa9a4d349209e0f2c828534987820f0c839534387560edc1da905ca6830ed41d883b721054cfe8ab86a4a67733b41d38ce4a67306d46594cf18252054a628ccf10852314299ac50f09714436351910d10114cce99983c7079241ca999d069079641b2998c549094d1bae35186eb10114cbe37c86a2a65b0ea467053258ae619142ca53238af616b2990c6190c2e15ec2d8531d8ae2164a98ccf7f0bdb06dc79f45e98bda19fc2f45317876a401274bc3ab1fed2cae0848b2a9a83350474b81071aa1350608480ff1a81316632d806708b913ce25e84f2988f14a42644c45988a3164621810118ad31166228c47020e31d2622c10901fe311298ac5a30701) (q (ReplayFast.packedGroup 6 0x1f643729458946b037c9d649a78a2a138c5e887cf105e140c36e898381be0b649d6481989c2145412b94d72952037c28187cf0f7a4ddc1a494c88fb3302c3ec8aaf0fb2529460587a9114620645618a53153229d44d393e7069a528240cc6970fb2529460587a9114629dc40c85f113062a74520899109ca28d24c1c5f1069a2b1427293749033302c45182570f521f6453b8697294a527406f8819153a29044c884e523b92066203834d14f24f523eccc0b0f52228c12b87d90be22064a598983133a29bc5268bd31571260e2f889831522101c51f8a95131e2f4e34984e714692a462f88abb09ce2a363518981901a50d240cc7d90be2302c3d488a304ae206482b898110161a8c5448a67a2a62aa251ac2d317c520663ec8c0b0f52228c40c4a33a26a09a240cc5f104ae206427091531302202c61949818f761f3425b85030692037ca5848198be220645338a331302138c32482d3246120662038a8c8fb3302c3d488a304ae527406f87d9296628d4548899d14de293455c848505a61a4c2738818946b260c2828a3f152a263c34984e723b91416203848514f214124c1ca3514c2260c539840705a61a4ca2b47d99816228c12b949d01be1ea45e990570a061f343ec853f28ea2a9a5e9c7a904ae527406f94510d2e140c3e787d30f9a20343de88210fb22f4c2709153096e14fc1dd8c338d462aaa5e9ca8d080e28cc1698980951b2f4c54548a3914629b612b8985855209aa451c8a304ae2614a2c86af04d526166058a6d155e29b454d8a6d18164a8406f898494db228c24f8c0b0c0e2a34a28866f14da2adc3ff8a93090a30cc84f949294db29bc530946914d92a3660588a30c0e1ea495080df04ae2a348a985030fa620cca68530f854a4582546ca8d0a054a8612b93ad226a4c3c88a82a525412a36a288a870fa620cc3e887f722da2a0a451c8a3146f527ca6583650317195c0c58257059603bc8688c069147228ca6a8c0b0f5228dca528a8d1322290412b869705a6527440d80df29a528de60588a31156228c60587a91136095ca4e852f09ea037c270850321121f3c3e687bd0fb252dc9bb48a3a9aa302c2108257293a037c45188b70842302c4c2c7a90d2e1084a528985069a135c9ea87ab080e294c16989a6930b29d451b898520f30b4c86648a38842302c12b949d01be1ea44518a71090a136c3eb48a3981610843d491531146191c32789889147535460584210f52095ca4e80df22a61a5ca6b94c1290e228c4c482d31471228e27a84d50a5e108420390b70fa21f4c3fb883322da228c83c86d1187d228e27a86b50d32228aa6bc19f04d9535660586e1055213d435e5153869a1214270915326ed534e3e58502a9a32a9ca108aa4a99f52bc01c8120a93b5274a219135002200641bf85aea99b4a542d554cba93e195ca64d4870b55531e9b294c584fe0b12950d4c3026e4a82a61c2fb058d530641087d30a0552fe1b985aea97b08e497d54bb82f617aa8e5c7df23954cbe23b8418a61f4c3c165513ba65e44eaa55c57b0b5d1ea628794aa885f101c270834d090a12dc21787a90f7d52e606f811aa96f0eec29f54b5869a4dda3edc7db0d4d52cea59864f0c8e2672a59ca910c92263aa58d49d226a510c2d880110daa52be08e8121013a01b2987d30f03ce52b6008801906fd52ae2868511151952a6a4e91350b59464e2bd9192a94f101c5e954a5a94a191c3248990a94b2a6432789a6a90f16042bf9486a9472adc324899ea9430b4c3d5549f8a56195c009806506f24ffaa4ec68d0b02510aa4cc239060d4f8e13f93e294f329e426a84dd29314f5628793d48317062ca4353e3a6ca2ac613282c494f32ac49f18a7895632ac426f8a68a9370e642f44a7989ae29e29a8cf6526a2331aa4cc4db14e5525e4d582ef01da035c14b4c0ba9220dec1b3825704da065ca4347d798164b22282c50d0a7e1f5c2825495895a434283bc40720ed524e2039456a92314a4264948f8d1e12ac25690d104d95236a3f82c7291704dc08e548984ca0b1aa43c265003652160779442a907137c44f4ee7a07614f4773426584c6099400d548190361f2c964547f823a048404e816aa7ff4ffc22d5447a88e0a8265ac2c5196a1a42a3ec0c92346053aa3dc337083151e66059090a8a35144a3bc6470c92265aa3ac485150d45b62bc866122da1b6aa39cad30c9226daa38d4710c8e19244cc5471936a193c554546f8da21ad235dc6070d7551b6324895ca0ef121483b546b82ba0ca2a34c4072859519e34084bd0d6931ee63d86da900b16ac40285b2a8cb19244d4546385b25152a30c1ab28bf17ac2f3945d88fa0e62a2dc14522914f8632b93e0a8b3195ca1254578a1a206c3e59090a21b137488654558d360974958c2c5058e4d9407680ef2561514e3ef878306195146553864f1365513e26787c50f9d5136564864d1365512e29383750991512634e85870d21511e9b282c4a87f1a2c340943ea88b149c032837708b9510e0f382caa883143448c543f835617baa1ec3c5077e0ecc826543b8d1a0b12254c4a90d4d50e61a484c89f3b1a4c7ce5437a86e145c28c892ca86f2a5c28f8940a86b1f3c41793c1181f1b7406f8c0ea32b198431591950db550ce360825d0d361a42987d30f03cd50c617d82c4a85f19148f792aaa85b18ac8ca9420a857) (ReplayFast.packedGroup 6 0x1f5c08e489584ae09cc44a850f181e1a9a519c2571465297634e85e6946730cc5198272949b14445494a339466143c34a8a4d184a47744d94a4d94b6414c4bf4a39831e1c7a519cab7112b414c4cf427384ae09ca3f3c5250dae113495147bf9fba3e0c3dcc1bb19f909ce0c58273132a1f9c3dc86e30a4a22523dccabb152a1a543dc87bf14ba26d23dcc99914920b4c3dc47e783161494360865d186909ce13988d68fa703b4a2d47b98a1e1f4a38fc2ab04d119ee154832684e709cc28788bc8c5b1a649ee42738316149451c816124ce28cc06f827311762f8c4524273831628e40b0852524ce15cc74d8c330d2a22f438f86990c5a0d443f384b70cf617d43dc89f721561f0c26882730db918b69eb862c947330cc5f086950316293453a869b183e26cc34a8a3906a21eac1698a5a94eb1a545268a7501be415c8a68be31311453634a8be31473509c51c505783161b7c278915d183d2936526942713392f8e1a8914d0a052f860c58c3327aa2f8434c869b183e415c5f1862ca0af1a54a2683510f561f9c16985f514b1307e36f8525092e4f1c9338139298614e406f811508ee140c22a8c1f0f9d2f860c58c3327aa29d406f80ed20ae2f844bf887705b20b84a2a895c97c31a54a2683510f560b4c5f0544d9476509e16987d2a0af1b7c29284f1092e4f1c93386b50a7204542f8847720ae1f9a9eec6df09e245929eac695213e1f4a316d1d50db2037c416862d059547568ea86d8a4cf1b7c27892668e3f062c53a80ed02c21b7c154832b0e62091438f93b6952b143c2888a9494bb2ae452e8aa905a6509a857c49b0926020a1a2c5290989062e1a290af03162af2857c257215d0d1612b8344a7371a2c255945e904316149cd47c58c8a20b441787e30f8a49149ea85988fa7208441487d305b24f742815447a892006a1a2d0af15820d1485790c310b950ce1b184c8a85b00ec1c0941f803206821a2c345215e2b129fac7b70e91303e40588090f9a42ac60785028c5b07343fa862ca0a719140c89052a18715cc32290c2a7df025c8c253e7a82616529eac3a9099d42be13690af226a4f2606f8bd4a6eb0b4ca5e52ad8c0243125eac4dd17a94a8606b887705b2511a8a9c03b160d45260c78c28984b180495e8c249b2f18042b98d97283e216a888c601267d430e300941e83fb07f4183507984ae20cc83c50af868a235a83cd13105464d94a4b505786921152829c6011849365e32686451339309635190c32489302e155826a97cf0aac88a4a8d951a166257cc35306a229924f7c35306a2298a4c1c2d910ed225632e92ae90ef475436e4833802a52121a2c345118d1fde0329380868b29b41a245058ae2200a1a2c18b17ce2654282852f14ae095c45787f7119a1b04203942d212230943e9841d06860d14419869128664ef434c89ee8fef062c5f389950a0a1fdc52b8877115d1fde0c5850514ae0b4c42f43038dba0c0c2a0450583162f9c4ca85050d2a1fdc43b888b85a6219243bc50d0fbe524c41693bd0dba518c43b47f78a1a21641699481130620a23e8c2d315f247aa282c89517ce095c2b9888b080e365c0c58be7132a22342948c0b01be4f043e887d30fee20cc31785050db9365e26a87be996b0a941354be783162f9c619d44d0c9219144d64be797ce037c0c58c3314ae4b243e98833277a1b74a3189f09867219434a8be701be225c28682d329012f9e12b8be698170474a3f813722912f9e295948c8c5b15cc3164be38cc226c25f0ca5714760d4430187e697a7028c0914bcf89de42722e1c1a70b8507f63c1875f03f92b0e23c92c1083d2a7e24893f4953b17d487d47bf880e0d4c9bb93d50f7e037c3fb8bcf05952a4629484cb04da00ec19d838089c313849564995953e265253ac6c128860b2c00a8a74951b1f2c3f04a7786820e8253ac019095e0622537c6952221299e1a9937714a74fbc2cd4a3384ae0aa45194a3f869a415482984271b2d28de3608cb4946b136c44e498589ae227a451d0af0d4d206e16c8bda903302fc06c4805815605ac3ecc0810949141616c81cd17b510be3c192b88317231c605818b134e22f20c5c8d3085e14143ec949f158a195c1b5860d0b5615fc0c547d98a0a2b146058aaf04ae2614a528c0b0f521a5c54d8a5513520b4c11c881b21a61f2c16c8a35216d141646b8a6d085e14141b594590cae1b9430688050b5616cc077857f21a114166058505048652cc527909f133e2a4c11c840729262f9c5f087c188ee106a282c6971166225c83c8864885f14142178c0b118e269c55b4505885e1f644518c0b15722a2456185150a0a299a3dec46d083510be4518c0b085e1ef446386570a56095c28689a714e2139c51b860515221a8c20088130fba14fc24184530b4e09b23decc0b0f7a2abc53b84e515360d349bb87c10c0a4f223dec2571816269c3de84e71526101c3028a8c8f7b302c4d38a70885f228c3ec842f158a302c5458abb0a0b1434a2c86570a56095ca6b8c0b09c2206428284010f7a0d242d39377222a1ee418987cb275a1f5e06f85028f7b14349908453226a120c06f87d68a0b13842868657212251e43e784830f7a09b49bb85a7074a0ef427e804908a644b4674442f9146302c3d48ac504ae302c2178a9514e6101c548949d01be1412217d471151610bc55547d99146))) (q (ReplayFast.packedGroup 6 0x51660cf9430a32f4eb409b94c2a30709548cb4f9185121a42791c8ed23061de26b6c50d28f135ae1b384ab0991356e0e6945883f7356c7c68d6b03f63c826aec145058d07e6077812083e307c47c88d7b03f23cb20f8cd5d03e207ec6b64d5d9aba07d4791549d85c20b744a95499815205aaa4bcadb0bd1524e01a8048983f096c60f42479622091a8cec07f0481460e8ce918303ea1e8a591c02b1645521e0be81eaa90b5204a41c25704d5520618893ac9fab04f407d4f7d9efa33cc0dd8fd4a8eb0cdc00d54719eee338c0dd8fc683af189c0eb42b18562002aa34c343082d518e32f9302a8b70b4ca4c54598cbe18ea075c0eb023a04d40625457859a0b741844fc59e1641041828fdc996f32dc7e283ab1f9951561d48ce8a89b03bca465431a74209aa4eec69d24ba1a424e5c9cb13b926ee16e89baa13b0cd49d04f25a13a32247928f16a84f1374a4154219f763cd40f88f9ea8130a749fdc0bf0d214f8e83a930721094f761d783c919854f566a685aca743096412d801aa6930d9c950525d84be4d22415c0391055427692e909ca693098400d52b188e212827abcfbf19b206ec7b84ca5a5623d5c0e38ca4a56306f40df8cba941b2274271889e8a87145c2a149dd941a0b944ee4543890a150a950d29f04da096400d525d838206d464c524599963ed40dd8f68a3bb14a48cad09709894576137826d04aa0aaa8a6c19b043944f6033925ca1871a3c14c509385ba424a51ac4d5146942767a78f25195941e634f8690a0af280417289d093970b8416e89ca9d37149461a4cb581861a42601c52b1805309613082988fe71fcc7a781bf19592e8e2958ba2983f03ec08d4be3849e2f860d3913c9523144441447f3837a071c64c411f95221fcc2be865503c218fc033852b033a4a74209821b032a0924054801b01de047a548c57d0caa078431d863f08f2105c19b819b0b612a169d086d8912b195435f888d8a4a2f323f9c1e10336095c5ed8269061e4d223e9c88d09ae22222ccc03700d9124e13985990316149426986e302c2159c3e9856d092614e22ccc27309a622540c58be10fce1664548827304ba134c0c593ab0d024ac416c93fa8b332f842cc818b04e6134c29284cb06921804a174599831609cc2698be10fce30cc44a825d0a4a32d4135826d2756132c0c791350d021a2c255834906ee186407693e30b320124a2f87e1215e0e7485587f30ff645b45424be184e62f845678a9097c309cc54890c314912a4644a8a9104e52f4623d83fc959f136445d4a9585e6020a548c4d30316235c36f915e951b125c544c4d909be29c2524c4d910b528f621c86d6931b143ca60489584e622544c68a48917f28f445f4a49917a135c4534a3d89ae22a24c6c27309a6062c24b8257031628f42b287d3131928f612b818b02b2263613682fb106744cc5ed482d87fa502402147e78a4a4272317c1cd0c5d1f3e54690b68c5f100431747c580fa0bea2a9c335073909ce139818b0a4a1b0412b826b04da44d4076855302c229b43718c330dae41e4091917f006e06840be82c505b2197422884cb222213ac16c85250246063c32e8b130fce017c29c8b4708f617a436e882d0fc61f144da93b5159d1f169228a8b0beb17d4568455384ae09cc0c585530f8a1f3c9d5868125620b6488847e99f0a3f7c0dd8cfe8f9f095c139826b0f8a154c619826d031e062c29284eb1626180435193e7101615bc2b985710fc6166c1a484c90d0212ac958827f28be2b323e2c89504e5154e12b827304da44d4076818f04d6062c29286c1112a32d43e786d10fd2153c29c854b0aa601fc23f847b2756132c09186810d1612ac01d81d300da4f8c1b485ef224a1f143fd8a888fd31f3c0c5827304ae09b489a80ed112a32d406f818f0a4a1b04569898d10664eac265868106922a442cc87e10fd21f2c3c390b50aca052485b899925722922419c25704da44d444a8cb5031609ac07680df106614942af8123006e06840be82c505064a842888aaa931b1f3c0c58273112a095c65a826b04da44d4076818f0a4a2a549d584cb0d021a2c255834900760da49f1859900924494a2f87e9215e0e743c385650ff6052451e92b913192a5612b818b04e6225465a826d0f9e1b44135818f0ab613aca2291250816068400c817d03020b14141945f0f891f3e12b827304d622540c58cb504da44d4076818f0a4a1b0436b865d0f9e14e4249847f08f62a549d584cb0ada12ac01d83690e9e4f8c30c87fb0bd21f145444a958f9e095c139826d226a062c44a80ed0a7211ec23f86c10a4a1b5c32e826b196a063c275854d1626048c032840b0bd22b4c3e2cad115161f14a1047cf8d82062c29282730dae19743e78a950fce048a54ac25704e6225465a8ad304e6225412b826d226a03b4920811504d6062c2758b13196a30cc2928bd127ee0ddc340868b08aa4ac4200912d05b209fc2f58a9497a3095c0c58273112a32d4136913501da490408a826b09d62c4c61985250d82102c0d0801902fa060416282d905061a44a2f84bd08aa100454ad19515a122560c588950dbe28ce12b8c0a912b095c136913501da20cc0c585250d821b5c32e88952756132c2558377003605f4a18489584ae09ac0c584ed05551f3e26584470ac509ce44a818b146609cc45d850f17a21f3c0b0852514eb) (q (ReplayFast.packedGroup 6 0x301aacac68304d155b632b85aaa6af15ecab64c1b8a4e0dd49ab8c1aab27191c28f87deab23504c95549378a32145449b558f8a26143448454418a265102ac6c5170a3e2422ac5c21b2b13027c03541958b02065460d49458a1a144c4a2558785ae14643ef558586a64aaaac1c6250655560623c8674aaff0abc281557d8876028423684a2aaf705842b343fba45a4d6a04dc3fb07fa026cabcc44917dd55de04994e08137028404d83fcaa0b00b4a8255758d3a0a8215ec1d1057955ce32a95718b0618eaa0bc1e103c60682512c52714494fae9f58418a12b0b3416d9095060e0734a0b556f835a0614134556daa6617ba0c8c191264955ae1a1841e85330a6414e81412812035aab4c6910bde45a4ab44b0980222c22ab4c28b0359559e12c8268aacb19640cd9322aac719642d64fc7877a3f1aab0c52706ea130a37dc2e50bf63c7437d86a4a9e30d3428d85ff28213cbe23f8477176d357609f8d5c9e3b069ca784c9399263c740dd81b71e5d3c7678e81c11eb1557e0968e8a98cf04b40938c66aabb0424013808900a6193c9ad547d816604a4a3e555b8a4a03d23d2c331081a1e941ab54d180625342775c0371dd5556630893151fc1555e158833700155556172824f056d554e32b85b29a73042407f8d38a1871a0486149d7940e0b944eb555182f60a440d6554f8256025c377553f88de0e7a37ed09505b61bf29cfc527099547ae9f9883523d53a562b180ab0acd353e34b851d0fbd34fe69f810701fe353a69fcd3f02123a526e6cdcd1a3937166e28d10965319cc59486749bc7004c0234dd19a4637440808de29baf372c0808dda9b9b37740808dcc9b8b37140808dd6a62b4e7c98a4e9d8212041c74e539f8bf618045635315959617dc5684b3b8c062b2a0aac08902124d6c59d8154a4b306ec6b34dff804601026e9c1b3035e0a1c8b4448b8f6e122a630c13d058603da087c10f009e52cc4264c5788ee1cf25f4c12924b12f660c185cf035d043e0a486e301fa04040848be9021e0e8c9cc8c5717b24e7c6e883b51b992f6662b8be9021e2f6408081090dc614842a48dd301fa04241d1939918c238cc1db81c71bfe0c3c6fa4c61827a03dc07a92af001e005c223931498af2fa40a4953f01fa040408486e318ae4e7c2a48c60a73f14849cf554d83120792aa5c6a10c312f660a486e317b20c9a9cfc5671e5613125ecd53f01fa04049cf810f07462fa437185212a9a553c5ec8b772a96111c04080f701ea005400780172a8603041c082c50cb2079a5ecc6e317b1553e08081091ba5553607e86e3029214845f4810f074654fc080939f08e2552c1944e39825638e29cfd39f0ee1552e36b8447015a128aaa4c3cd273136e61998467071d36de00f8040821f0424a9f86e30a421dec36b8db9275613ac2698db70c86043c0888f9caa8f01f404084a29b730524044953f0212040407e804f0dc60bfc290853b097a12b42b38f2b18ae007c02087050e8e33c40a98db9024a035aaa2c0bf01b936de5f48109020203f40a486e30a422a2c276915b0ace131495383391e562c6c6e68db7099a3742a3dc46d28f52fa60a486e30a4215b42768be911ad55060079540aa87005c00786530ca20e0215cc24f05712fa6a9f810902921b8c290856d0ef6134c087811117d23e72a9fc1490dc6148401a953f014e15b427580489b3b11942358d9caa83005c1c0533782524cdc069553f82921b8c290803522e6011c1f4856c87df029c1f7553d8cb216aaa9dc6551d3554e636f856c9633025c58c55379dce410247ac8f5034e250aa9ac57b0c0e16b2a99c183035954c6a3f8135023954be051816aaa5b11d419e83a0aa574c4c33a4b41875a2d02a7fc65129fd54a62308488aa4f1374893552588ee105aa0cc2d52831548e42e84e310b5289635f865321b527ae51282e513d554863f88830aa3f0a8c8b0551d85a21f7aa8dc69305a2147c954551985462dd2a8bc03b28e9545636f84f10d691dce3b98502aa27136437c86a6aa2304cc079550f8cb6090aa86c099091146d609b91b4aa1745a40d855098baa2dba017c423005d29de9d983a114ee006414381b0aa0f0f345c953bf81764efa391c0210e450c6618c86d6aa0b0cbc1d384b506a92ef65de935aaa070284236843b00d654060098416a9ff15f431d54fda33206a2a7dc5170fbd53e605984d0a9ef3fcc2df8fe6a9eb100431c54f381c64b22a78c24f04ed53be32f90aca4b3023c0a69259008153b61d59058a9d7145427184a8a9d309745ef543b97ca0784a1d4be58caa2f92a73c36f24dd53962f081aea78f148c9e34ba380ce2e8a933c52324cd4ede37193b6833b196c0ce53e98c6a4fa2955c6452555306e32b8c1a977702245dd54e3a25a002a5dac26305892dee0958bb488af02845bd445588ae1b5422a54e1877a0094020515980664562a15c6952855537e34a87dea9bb144440054db831e166a5fccbf90d49455e8ab86a2a9b318ec86385eea8ab4d0c671945519fd53568449071076e33f2a69c6810d060312a68c09b00d9532e2bf83670b5553260458002a97b1a3433f829aa96f177c34854b382c22ebaa58c69d0bd55136132944ca6930dec9a454a9895a03eaa26c529289a006aa52c137023552867ad81b7197d527e20d800aa913006c0779488a8f33d0c67f81b71f09) (ReplayFast.packedGroup 6 0x362147c28f0d220cec05f9097095d57e62308331081943b6199838e964b2c9469380a31a2e1d3c68781c321da345286ec3d91bc643723a8c7511a2957de0dc8d0e964b57e468e8b252bee3442afcc3df259d57deafb81b51a2e43bc68a55f78e9e343aafac3050f421d0494d817704e20a145dc8ae31a120ab468591ed2b5a02c4af04291825204ac68482911a3157c62e78d2700fe01f4af88c430f02573aaf8c5cf038a349a9fdc0bd27f557be0568d212bde029462181b71a2257d468e95f1035d57d60548d0d014a310c09480ad1a4202141d88dff1a4a1bfc3d0822b2be72cdc69455f1803201fc1d055ef88c2118caf6cd1f2a5a34729ddc30f277557ae0e38d26ab6f56dc33555e9814a34541ef8d27037a070c6888d1723c2343aaf3cbaf277d57961d883b51a42152469155e3855a578607e80f2abbf04ac11187a0abbb08a490950d5867a4352aedc1b71a2e0a14688519b8676466aaeccd17050a3422aebc38f0b6a16ec6888b35966a06baae9c099074a1ec46e64bd9aba62f6468a55d39a4a02949c480431a46003c26692ed1a112f666928bd90252049c68495c5a5c2342a5eccba508c2025c3d087ad17b2025c92c8d22a50b01fc33a4bd987e644bc68791e71a3a2f6429d91230095479e59785d525092f6623087ad231a346c8f383a5090d2e9610f8221044a344c6888bd91a512d760c2818302f608541628b5d030605ec10a8ba51a4248d65a28d24974b060c00a8d0d03de344c0d582ad02de120c2318097174a34a41159234974b05ec68781ab272a349c5d281c518852e960c1817b042a348423181ef2b8a343404b95d304361b4436a8123174a57561878d16a46b075491191b9025203746844ba58306344c0c2816f002a34641628327174a08a407991b9246a342aae9c18302f64ccc10a55d19a1e573e0e18d14ab9b01fc0528d152b9e0f7cae655cf80320e6c2ea95cd8386349aae5c1b51a1d2c965928d290b9e06bc00890feab9334841f8804aab8f4afcadfc31b1a2d2c9659284cd2b8e348c692938908e23454adf8d20964b342409a8b24ab8f1334691921f1a49571668b80a321d9570e01a90feab83026424655bf8ad64bac6934ba5825604c40978d0d1a12342c1428ba4ab7b0a1468b55bb88ee55aaacbc27f1a2d49ae1e9804c8f6b06f40da81bb1a4e343c62187b515aa34823dac22f0b7e11ac04c856b1a4e06ec621912f0e9e348c6869259075a1ec43da920f0faa0e3c335832d066649ac30d8d1f1a4a11dcacb8418a8f710d4a3d55b98cd6108430d8418ab6f1f543da5597829204a40938d091a164e049df526b8666347c1978d1b044a026423191850842315c6924d9da45e344a3bfcc4322fa0704687456b844a026423183af038e06f40e18c431a2e3444687874f23c2343468c812b1b3a462419683330dde461468f877f084215ac692861b265d36760e18d0f038e310c68b874f1a1a06f468891e11a3204ac04c822508c61bda5b3c12501b51c2e3858d270ea306e43128d0e8e17569c1d18b971a360f7c1f88d1d1b3a16fc1978751172e346c052822f0b7e49ac235832f04e21c2c6868d1716ce346402583a307e20e3cacb8d20a47f172c91f55b587a24e5a02ec05d02454f969f28ce3076241529f2c3a5075633d2506ca0d27ca139c45b55b390862114271884eab63217c32788aeab5f192c42c549d838e07047a149d793ae27541728a0493af0b8416e89c2938b275c17082dd1389280ea4e895505ca257a4e9c9d305ca280aad6c08f0299548ea9188669c4714ac2294d71a3ce38526b4cd691c4610a46904d698856108c68f4cf19ad208a46b847b388461e9216fc0970a7a0f1424687b10f5a1ecc8f987a10e8e2b8416f8cf0ab370cbc8c452b188fa53942f0801907414966231853d075a1232924c0130735491605991eca46b488c9654f3380760e1272ac087246937a63d78bf10819373621195289acf024c1e3848d03ee01026afd2bb0911325e917917d043532266448f331ed206dc6654c89992e06fc0dc8c88992f3c5c0e28c9898970b2c09e82c49893325c6af8c4b037a31226afc1bf038e357a64bcd7f24b231523f9c7f32489324e31188689503316c63c8dcd1502324c0dd8c969927324c6b34dcd9b9a06fc0e38e51177e357a6e6cdcd037a31ac5df8c489b9b566c6258109109131e69248c791905325669e88e298c7028422592b098bb06e40df8c9493830b7417089c098b7317462d8c63037637ba64bcd7f177e397a649cbbf1ca9321e06080f298b737a40de8c5a990b324c64b8dcd190a324c64b8dcd190d4a4e2c88a6a93770b844dd4c979926070c0e281b9192d32160de8c8492070b54166890282230444949532985a60b5446e470f88422ef2384c0b90e1a1c2438791f300521d1c570932901d156ae1d883a519c956a61dd9068ab4f029402555a58c6a1162ad1cc3f06f9568600880190705567e67b83b720d537461e685aa8973136425c4d459a8a3742acec52109d6308a925c4eb27553c5611491ec9bd306fc0e38de89d1f196c8674dd58d061a342f24c058be20edc6024dc3a496370a6a3cd471d1e041c6ea4dcd837e071c0e28f149a93041c6a4461d88ce0ccc30e4d419a823732acdccb30b76325aacccd0f0b22346a30ec08d0c39565e3cf954e800704040014c078cae)))) (q (q (ReplayFast.packedGroup 6 0x16d43fe8d1d0bc234a48a3c4650462484a7c8cd190262342409795c49bff00bc06b41d58e022dfc1eb83e31a32347468d822d065e4ba4689817526ba02c40ea429588d6482a0ead2e91a262dfc68c87050e8e1bfc376802f16e61cc487782ff03de34340ea92cb02560ab468595e10299034601784770f0211dc6ff8d291a3a346c241802f161e310c1fc8f910b6a16fc688917d0106451c687803d245e06cc0d78d13002a0064af780d1052a34227c8c463034a2eb26ffcd1d1bfe346a797d5c71a1937fe01784770f02310c23181a5166e16d45d6448f834a123c92c8d1c97e3098405f8f90891f0e8c29e81a5091e10848744b9b834a120c68f8d6908c2121a58bc02f0f011eb601793728eaf0fc4056804a85cf1ed468a422b811e0102072c24503de092432f914707122c3c23b82a71a3e48ec3cb92230eae174c3d68d130456189c40b81d9055a0b9c0728d191a164e34ab447ad83de11dc68f923b0f2e488c3ab82032a66060c1038d0f1e5e23541778d192bb608c46848131102d1d5e91781af1a2605bc0ebc22b03ad0a9e2da87571a2206cc1248245192e196430882a71a2d1d5e2da85bf2be51d46053804a881b2c9c009840d1a4e2c840098b9b1a2a2e945928d0d012a0cf468f83351a360cfc00b802f1a4235a423087511a4614f41dc84870f5a1e84aef8129024e34646848d0b165e0374a078fd48ea3479c8978d0e881b2c9c19e83351a36103469084551ad20eec44d440d964e029c6f14187805e08943c08d14805f061c621802f07464d4a0c3c02f0ea234843ab8d1d01020f1c1de8d23178a346a017c7511a4206943ab8d1d030e3444017846508c234a46928d1f0286051409f833d1a1234646858275081a310c57081bf2236349c38295b50ce3538468d440d8ea2348401784611a3e1d5c68e840d1a460f7456d440d830e34443a88d211a4a051468c81431a1209d409c8d0d027e46b40d2853d162e4cda017cdff0ea234840d2802f081a19c258bc07d05fe0c141248d14881b061c68887511a420694092822d242649a413a81a9000e47b21cdc335162d06960498097234d00be2da87571a3a1d4469081a518862c94686839b07be0f4c1ee8d271a36348c29e87571a3a54b43a88d21030e34440928d1f1ad20cc424387b10f5e1eb43c78bf10f4200bc20682270442343c30d8d131a2a05f410181e687371d5c68e808100fa378c1cd41a5a70a061c0d28d10a70b16d43ab8d1d030e344404095d91a362dbc9c255d98ea2348409291e329c14e160df8d268eaf19c43a88d2108c6061c68881250eae343404b8d25028a04fc68c91ad045a4d7a3abc1391a491d460c38d110eae310c9c28d270ea24e146938187037a3442ae4c3f1010201f41228b73094e1bc4aa353858eae310c1f8935380fa012a3abc1871a221d5c68c8d1716fe4d4a3abc671030e34443ab86652c0d1d5e0c38d1104ea04940408733223646640db81bb1a1e345468b873121de080c6868d13011e05d495b87570b6a19d469452e984061cc237ec2cd0df946be0c481ec8123025404891a79a1a2c9462150bdab2e346259ac5d5035d0b7e1ee9385008d061e03e818725d2576459a82df030d2cd60d6801100fa010c0c342df966a01f416f85cf0baa34a468e807d04e22c9468695c9012e57c46ffcd19028a349216fc1ab019e349c16f8d15038646846874b3580fa2cd259fc46b1a51061e3388d25028a04e40c38d0c8ce334240a18d24863b14842644187a34e349c621808f1a320494040807d161e19c4138917f035a54cc0d98d171a1e004400c8187030a344c2da85d50ba6173c0e086911a3a34a468a846b2bba2eb492b8d1b1bfe0e8c1da83b11a46348425e8b7306fe0c7412290bd094d19c68d38d271886023c68c8081161e46bc68781c11a2a345c3388d292be234742ea8a768ce3020403e85cf048a19c49178b3eabe30494118846b1a4a04fc8d691eca35f469c6938c43011e34640bd92d122fa34742e78d29046211acb019606a34f310c04781252be234a40e28d0f22fe45f4b0282710b6a34741db8d25027e342c8d68ae1234e1cd488d8d1b0f3e1c1402080050ffa0e3c6908467235d57c6621808f2be2581e685813f1a4958162f0917cabff080c12255f1abe2310cb028d1d08d657fcb01560598865814affc17b2bfd581605c95f11886580c23284691a42347caff833d024a0204621917f04e2469c68d83cd0731580e05c812526c557c6621822b046208946898d191a2a57fc8bf82f323f500360bd8d092be234940a285b50e560032ab5cd21015a070468a40d1a39a55aa006cd0f1a1234940b78011010611c423b8d211a3e00340218c42801b0ccc011923b102e1e5c068800cabe3060c689817b1a1e08ac69495f1168e3492b00c47d074157c61158d29043e3454af895ee8283050406e55ff838a343aaebc1832a6656f416f5599844608c468a8d2924eb02b493a532f88ee349216fc0a5035e010c34e8d09164a34341488d270026007401980352b3252ac68b827f1a3257fc68d8d271a420eec5928d0d012e029402582df07ba3474231832f2bae1e5c907878d2bba0d5c68984211ad24b9c9978d2485bf34846868d271a460fd429e85e1072a230469480830aca119409f82df1a1557fe05283ef1a46012c1ec95fd899a3472afdc1ad002a) (q (ReplayFast.packedGroup 6 0x51d4a848d1f08ce34723bbc3050dfe2b8c3bb82ad17712d9e1d183ab1a3a34942ea8b2e95c701d401786ff0e0a1ddc3a38ae32b5a57846854b45836602b469089c79a2e0026138828504fe0a1c13d8d09001234623d6c0ad0b0611b41228bb7040e19023abc57d0b6107563ab80a71886075468a8d2708e647142e786748eaf11cc2a8c02f01050e2e19a95b483ab349c2398b0f015a0b9c0ea84a3056a345c0568b7316ee196c12241d58b9e34443ab8c4307460f8c68d80251a2e43bc686808f045607540db8d0e85cf11cc33a42b58946148c25341db834a3484017808f1a1a02140ed85511a49076e0488d15011e56fc68640e98caa087203bc02f168a345462181bb1a22117c01785370a92348c59b85e12bf901d6017801700ea34740748d0b00ee117c23384631a4a347c6908417215e4e4a0b8c7b51a2101de69281db00ea34740b88d09099a348c15a8d111a4a01dc09481311a1a3464592854d188606ec68a9215062a4b3203bc1711a120ad468880771a2e09c41c58d1900ea34742668d23005e2dfc0da81bb037a0b9c687438b82e2342415a8d11217a02c49af407782e201dc68442b582e2342469281db217a02c400a93630262346400a82b485db11dc88241db805e02140d2808308e23482074c0e91a2205c468481db1a2a06d468780751a3a13340dd81bd1a460b9e621912f1a4d076e0ed8d2901d234440b88d09025a01d468e90bd016200bc95382e7010602b469084631a2e47b4692827104ea4eec68c42e7a5d2076e0ed80751a3a03a468882e702e234240748d110716345c13a8d1905da1eb21c5c0751a3a11ac0b88d09025a01da176c0751a3a11ac0b88d09025a42f4058827123da076e01781da81d3503c00a80e9056b565c0d640e982e2037ca69801516ce349c07481a50122348468a81ad0eae2dcc130829b18860c6c0478d0c81d316d45b38d270b92173c03a8d1d1a5211ac0b880df29a6342409690bd002e003c00a802f161e1bbc3cf84cd1a4a348c0748d15168a06b49c48d2104c2277414d8c43212e1acc91d84f91a3e0f9c06840e99a322d9c69385cf1a52271c03a8d1d08d6005415a8d1301d20ab40f281ef00ea347423581711a1204b485e82dd047903a603a8d1d02e2342409680b1217a13346918d25253605dc8dc91c916f60bb40748d0d05fe03f41c542b580ea34740b88d09025a02c485e84cd1a46349494d8177237247245a982b515c603f45bd82ff071634325b3c17100ea037c2f8935329a637542f2868b0189123e06080c30bc501d60b88d0900ea2d9c6888d1704ea3464138802f091e2dfe9b98d14891f123c9714b67938e01d2247c07504e205c46848015091e346413a8671835a3442247c671091e00bc1ca95e9010519c60078048891f005c8d34075a28e01d203bc0b1217a47b203ac017073201dc88d8705091e310c03a8d110ce234540488b671a420244a7081c71a3654246934b6787ae0f34693930b1a3519c600a802f16ce2f0203ac48f188601dc88d8705037619c468a80751781123e03b87350f6e0e8c59283d907a60f746868d211a36348c29e848f173519c60df8d2707ae0f443388d2080ef05c4684911900ee04a45e08d0d1a2a2c946218b7f238944660b88d090162034a5e0c1711a1242f4058802f010602140548d0d025247b25bfc02f010605c46848015161e04a40968d251a1a342c5e080c10bc606ba5b3cb8d29ca34a24e3c015264d05c601789c7010605c468c920d1a2202fc05e8017161e1e046938b671a3a44641ef8c4303762dfa5b3c02f138e020c0b88d19241a34445b38d290f6a2dfe68a8d1705020c3c3e24b67a41a34444e387811a4e02fc05e8b0f247e19d24e3c9c702e234649068d11034a4a9c6908d2908de34743da8d1516fe345a4e3c1711a32271c68b828116cd271e03f81711a324834688920b1a52271c23a8d1d0f6a3454aea8248938f42f422f920d1a22482c6949213241e01fc0078d1f1a4a11ec2388d1d1a4216fc199923b071e271c621417182e2482c0b8920d1a2202fc05e8b0f296e48fc6938781805e06f40df8d150f02310aa5bc67502e1512668a92e38376310a953c02f010a069404184731a4105c6017817103b702140d280831a4211c469241719a52076c6929449002e2dc468e8d17254e483468885bf0176342c85e812f2536466416c80bf017a003c00a8b0f04e20a2495b81a90d22344c0b887b525c6343c68a857d282e47eaa24c46b08d257b20edc02f03b61a7406d41db9a5202ec685812f05b2483468880bf017a42f400b8015161e1a442c1943f1a2605d415a944903b6189c68f910b1a49512685e9223237211ac2348d1d225a347aa1fc2c703d94836ade920c8bc7176c2f18690a81f00540d7520d802a06b285ed20d002a06b490693531a5208c485e5353a4164d4a9c2c1af26bb1764a5b5353805e14e4692520d9a2208b468c9353241a34929a9cd11045e4ba6694920b88fe34926f4c4650906347c6b48b9b0c4e0cc46f451e78032469e1d0914788f634926cec25f287e51225c6c46508d634845c68d1c801304c40d291a715b21bfc92b879523b6034c00491471a524ac468e84630ffa57742da8d9c95b3069458794e11a360cec02083a307620f2468e8ad91a4d469e09881a5000a000401180d31a1e1cd48f9917d0f3e) (ReplayFast.packedGroup 6 0x34742328d251a52178400e407596ce3424068846308d6348469480771a4900360bd80d1188606bc0068d15038e349c96885cf167e3472006c009005e02b45c68d211a52118c2f08d1c800301d40008d11000b565c5b380d1188606b40d9917f1a1e071469385d5001a3472000cb671a120024042807f01a2310c0dd87811a2a349c05680a91a42343409487a124261bfc90794e10352346c002800123da069c3fe839b1a3906a6004808500fe034462194e10082346c1e383b11a462f1468e407596ce3424004808500fe03446218d190262073c68a80ad1a4201d46888275037e06a46934075839e345403a8d19030b0344621917f1a1e008c0048b4516ce34240568d21026202140e281ad2a66349c0c28d130ba6577492b8ad8839f01d40688c43038206ec0e78d0f02f634420e7c0d1188606ec33840759a32073c03a8d1083ab1534176407584e22d9c6848131001202143d092130e8247cc0ea8b671a1204c4004808501a2310c03a802f1a4246fc0568d0d1a2a2b841828b7b1a16578cad6420782f6466a0eac0d1138e310a0e7c27116ce342468c81310012021403f80d1188606fc0dd8d271a2a02b469081a98f42484c8f686ff24d2000400394e1008206a468d83b10b6a2dbc68e41878406090a048c471243d002600480911a22034497141738a9213ea0b8c26723350246004809101a2310c0178b0f02e234848ef8d1f02e634742338333038e070469381d51a1e345c694917d23c245fc142827b050e08942da85c91a32342434881312426483c1c783a3076a0eac6928d231a36579435984f282e705c4690802f171505c600480d1188657ac00480d1188600bc0b88d1d02e616d42e78d29044a07046878d1723c245fc1428d191a1204c469288171a3e11dc0414173801203443bf41718baa073a004c5511a2a451c00440e589460ad4253865b179900262a88d1d001209240c380e51a2205c469092e901a2310c1178d17061e3e4440b8a7682e300bc91a40e5848a1b540b8818708be349c64b85cf1a52039469087ad03b605cc79741dbaa6645fc10d417381a2310c04786d500ea00bc0d58bad1a360f8c222849f2ab614844d5837d0b4e2352072c1711a4e034462180e51a49002668e824508be03446218075005e07bc0ed8249040e083c6898d0f02e606dc6888d1721de0c3c68681231a32023c095800904524a6c0d981ad0eba2d749658b5483b72c3c1248b771a2d061e017818703b63472148c47b0105061e0b881871a4d076e8a38082830f0a9c6924171830e16d40b8418781a2310c03a802f161e06fc0e28d111a1e345c041917f02f60a1c22f827b03b6466c68d9147175a34720b8c0d1188606fc0e2840d1a2103462b581870b6a0a4468e80d11a5205c46938075161e02940538d151a42118c1d786ef1a22177c0e18d0f1a2e00cc8bf817b04f6006c9ae919b065a0d0c68d838f1a3e483cae946ef82e21bbc693418782e2349c0c38d110ad61bbe03f87808ad70344694802f2416020a0c3c1af22fa0044687804302e2349c05295ce81a305c469380d10b6a16e46888187081b45f4687418782e2349c06885b71a3a16e468885b5030e57340d7418782e2349c06885b50b6e34740c38d210b7234449178d13164a3434017840d07460f4c1ee8d1b1a4614f46f4853588ea020a206c047230e49220c3c0a721b903460b88d27030e3444afb80d11a420a4468e846b02e2349c8b98d1b07520cbc1c7879d2332061c688840d014e1ed468a95ff1a261c2c68b8d0904ea34641879332881b029c0b88d27256e06f40dc8d131a2a57fc6874187881a48bc8be8186881b0a440b8865f00ea17a4206803302f6006c2c285e50d3a45fa206c65f02e20a442f48d271a1e061caeb95ce834b0894909418782e2349c0688d2122e6343c1488d1d08d6346c1d4832f071e1e5c91180a7005e344cae88173010611b468f824503de075a068c2911a3a05c4693856b1a2a569c0c38d23052234740b88d270ad634541d781a507d2346c57e920f1a4a1ec4068840c830f0a4468e81711a4e0ebc0d2846b164a343492c87b10f6e483c1c78333099a347c6928d090a6a11dc0c386ee94ef4cbc68f440d9b9a347a148d14702e2349c03a8b0f162e34540de81c31a22343c68b803302f6006c19f82670bc629da0a9c3af08c6054c9fa95c082e305c469482911a3a0f7c9cb801300910a465928d0d16ce34245bf8d21034a2e5c68a8ba5099a348c1f984630252484c9078291225e572c6884171972e34545b38d09081a34740b884cd1a4505c668e8b7f1a422b8c0b8440d87be10346924b9b87be17548c3839e972f569c5cb8b7f1a422c9468683df1a3a2f6469280d11a3d2dfe1f8875096cf01d46ff45359a1a00bc0938d251a1611dcaf38534963f00d458f4b5581e6342a57ec463074a2bf2571c3f3164a34345ec8d1f08c64e24025918d00920a4468a807f1a360044009879d241e08941d281af0faa1ec4a8685b52b710a46231918d0092346c00883a5065e2d520e7d1e71669007623d83a1003206ba004cd17003a3454148808f04e20a140048d091a422b8c78a91ad039e3492571c0ad005e1dde22f8082803b08a4148808f04e201d401781c70382345c6938d0f2bea05ec22f8777003a01045b38d1b00762b8a00ec45f00ea00740128d1b15c7))) (q (ReplayFast.packedGroup 6 0x31c392870d00a607d4aa68f96a94b09ac8b0825b01ba050c807544f876a0f047ff909d1fed51267d89447837650ce8bf8f62a84b02b425353cba84e22a2599c08f010e3542551c6830d1a179a4d7c4591666114a4ccc9991546193c4d749998c9a192c4cc52398c9a56ba5f1c4790e791db69e5923917c50b6e16d876c91e323c432588f693ab275432589cea8330dac5b1541389c64cd26e4c5ff0c9648c26e3c5fb0d492fe630493228b870b745fc45798af2170a40fc149103d37066e48dc7060a37026e8ca1b0c9628a22b3c567026a3a523b9c3d71ba10ae63b982b8a823038c289887695eb00ec2d38af493b323bc4ec540f820e4ba2477c2dd05ca23baa04c42708c2094274ace9502ca159a9fac0c51041284e509851912094f9628b851f128d4f2e16d82b8a78f052ca2b42618d1a0984a6653bb860a36345df8e66845b233c32288d2845308b41148f46a733231c44b814b10994e2665f8f31036e06cc7ad427984f20bda9bcc9e90df62ad29b9c0a314f5050605e8140a6c71a0c344868f235d4d7e06080f8a6a70b9436e532fa89e3d2a86ec0ab21b9468e68f91a2a4b3025c92c5327875e56aa7a5c5111e954c4609495aca6171194a864c038cae300a249c58f092509ce2c782728fcf13ac3f352e9825e5322971c4232bf1455e2909156a5a302b47c851298dc644a2965c6bf192d46461029190a2ab08248aa52b78066102a631c54718c509060568240a38f149ca194f23a38e3c8a5e7c527179d4aa635f953a9b6f021c6db518b8dbe4f1a5b1c65116c504ee09d918aa54f1afc33e86850cde4a2e2f5847d0ce549a60509578a49b1a5c9264b7b84c25022270c51509c12a2634c93ca94cf02545bd48bf8c96299a281ca89117d0db6287850280b7016c1b65255866a0cfc264524995b64e6422c40e781ce18e291dc09d17dd48d604e9378a43f08348c852158a4615b43688452a41b00e419b843f0701482e1d4959a94f729ec826d3e5076a0eb41d38ce094f729ec82683c10772339a826d04d078e337253dca7b209d48269888ffea3eb148427686df0ac5479e2918657092e47161b584529a4b1b8469251bf87e20fac62c51ada57a166a8d3c51706a6138ca0851a3a346062a3b4c76904ed468e32d94248e731a64977917f2645040e96481031861134627185150d4e53ac405880910261eec3e187dd097212dc26894f90a7e00b409480c7012e1c9439c519987fe2bfc1fe4ae38c164a2250cc13915c51c9e3938a18906b052c41a51878af649dc2f2515789da13128a5d54509892d2637185251692304a8a3c51301c6530289ec525229530be28d8c2ea25b1a4c95451298a4a55ea88cc4e5296943ce32d92aea1df15c42e150dd88e6485a85ec5fd034e3dea41ad3bd106a5062834c4e529e129ee53d90689f2b3a54251856295a72b443308ad29f2311cc2534f458af24a2a3b0c12b22ad014616b80510a3e1d841004a6b8d2a1a5c5354f2f8b06161c0f64a35833645724c2c6750c7122de51a8985116d3c7e03f86750ce61afc9ae4e6fa30209126ffd5331bdb2f6c6f4c2cb027a0bea694c2a516e9349e2d186129a4b0aa4691c2690d061ae2690c4ed2251347e32994248eaf19443ab4d1d849e200a3f7c7ef0b85346e26a90f29a3315bc92a863a95f30b74893456b89aa15aa538caf914e2345e1a78a929a2b04a40a7467b8dc219ea689c36b2aa5236e48088db059a2362480c2d3059e24024b7c2d705a225ba688cdfb1bda317a66fcce1084e337a687cd2b1cdd34361a083989a17005400c94ad180e0e0a037c09d00dd342620f84549a0f1b8c9574ce99632468c5804ca9816a1c8a3adc037024105d60ba875b2595325e32a90da98bb0954621d183288d30ee5ff819b0ff92f6678084291aa92f061a0839c962b066c565c6d5269230ec13645f9962a1ada2fad3a105621a4203ac0750bea17fc2fc8ac68beb17d456545518aa217fca094bad8032079237bd59b08d61bda5d2c015001e06825cbc03300912e361688f9c9717067c6144b6f96de3e247a281b71a0d2dbe62e8ca9038a3c7a5b3cd4d0b5d2d7634794d696ab15ec30494be968b06646144b3f88ee4822592c6d106492c5e24b816c961f22ac45684e311692b8e890853695b307441c68f9494f74f941de8ce894ef160c2be860e938f4b8414d498d8cb6128a49ac47b171121ee16b864f126907fe16b864f00a2147c0ff481786d24e7a3fec6590b611ed6077840c8f5b19440f1929516c51e060e8824f05ca0b3c15b477f85c2516a3aec4d90ad51c2e3418681188e1bbe13686718692536a2b5c3530a3612da2a8c5ff0b3513ce169942a881b003ca57439b8caa078431f42ed833209b2153c6d30da2114c22d8227814201a2110c6971319073e32d913c834b02540d241a999260b84172887a830b1b4c09140d1827a529203cd17f2a3e090203bd12d08a901d653d91f5151500be01c9474803b19bc33a84790c7d0036032948880131044002c653176d000600080d1188600146888221045a089c0db8d151a32344c6878d17061e061a002c00100f20344621802f000a346411195991a2a34844e381848003003400080751a3a002403f802f015a2e346908d29003a34443c08d270b9a19d2006c001001a34440689448801b00240688c43001a343cab5801d80ea) (q (ReplayFast.packedGroup 6 0x440439a8129008a47cc3a28d43201a213c26e814e851f38ec72d8d2f1c8a049c14783051cce47847304d35a2e634d46dd922b1c01177e1f483d322e610142ef8dbb1a6b38942668e1a8f3f399c266902a8bbf177c20283e907a645cc3a78e450e6b3c142668ef68bbf1cd495b817b252a030c1b085a107a600cc8bf804300fe45f434e93410bbe17d239ac405043e0f4c8b9803303de45fc39a82d90c4a34d4021807f22fa555c34e879f0bb2095471e479fa6821e7a69ac27122e634d239ad17f04e207bc20291730e6a189469ac1d31cb62efc6bc4735a2fe10141f483d322e634d439a85df82f606bc2ec85df00660a2c92f8e3d8d2236fe06182069a6b45cc10f83d302f61e7c9a081ae8f3f09c40f7951f03a6458498791e127761e5e52b860114bd1cd6733902b099a40e2202c17b24561e5a10fd1730e6a087c2028e848f2f45840d64405a2e648ac808428f81fe02d404480272349087e39a803302f6189420281af0bbe45fc10f840b03de38f410482550086497c8b0919b26ba021491580c31b7e38fc69a8079804e01e210fc40522fe05ec0d785d90b6a177c3128e4b07460f4c39a8e4108c600cc1b5821f23b21e7c1478dbf1d02397c71f90ed01321e5c9168b5f1a6a0824a684b5f804e041c8dd421f86c210148bf817b035e17643128e4b07a61cd47208033252a087caa880bf0016277210fc1af0bb216d423183a316be3a0472f8e590f3e43b404c821f1c7e483c909812501c2557a202c17b0809392e0bd8b31080b06b40bd8405035d2cc619b803302f60f4c0d785df08f245fc598925d17c62b0c1b592e71c7a102a720ce7d245640126cfc1311e291cd66cf873507d21d3c2668f0c9b3f1cd41e9874f1df91e7e1b092950186277239ac3e907a60e8c01981291c9645fc1388ea323b248bc20285d91d26011439a91f30f3e1d147209073163203f40848d9f04124982720c5b51c820cdc31a84cd13ba56ec8444ea38c4a45f41d183d307d2392c8bf84050d3a16d4138803302f63b7495b836b04aa497c8cd80b117c63a8c8f091609d47025c0948e93008a44747514edda2fe45f420295651c793a8e7208fa5206241942308f149c83118c7204e3da2fa1a74019817b04aa074c92f821906764d7432d90970709101634e83e907a600cc9a08e3d0bca102c36a865b0d1616142024e4b87d20f4c8b99083099a41b2720d0ed099a41ea71ece3d07a60fa4720869d0bca160c8b98033081607bc138874f22c218940e991e1245608648eb82ad1d463bf478684cd1c953a8e7518e851cd6397c2328a669d473a4c5df8dad099a367a749ce2f099a387a720c033081607bc1388e350e9e458478981d3245636d45df8e8c9c7b4d041e9926e9c731834a0c4e378ada04e42b14dbd889e2fba63ac39b08f22f92633d0a5158a135455d4c6598ce31d40948c649b0319542c581df0c7504be097812d025204c4749412f9b02049c0978e409b0338e471b4d3383c20aca643c4d911792fd69f289310a322a6a5f9c60926812d4ea99922f0d3a4b9c20e42c1827a0b0464340e5815a091423980e504912c162668dbd1c7a041c699490180fa0204253476388560352307c51f0a36248a0edc0750c1e40520bfd41b0a3a146c499417585ae258a06ac46527a5030617b8265298501e605a810715d5014ea52805300f23ec48b0817f04dd01e602980d5244a09ba029c26f1c02360401380531cc202cc06a948300f207bc135825b2a223a8c08380c11f62022c57540c180a60354a41807904d6096ca888ea322c207bc730820f0406076c7cb8f63236a05d47f540799c02360401380531cc202cc06a948301823ec405480791ec646d47f587630e5a467c06381071d4604cc38a40c1a90647e4060472181662c145704715973209aa060cd811c02014c06a94831f2e1c540838ea32a220304135471583ea022c70080271cc202cc57540539c02398476e80d529064584137826b0d1e1a0c0298d81244a3ec40bfc1d3288e3312029c12901662fcc01381090112031c8d287150e4a0bfc386874500a60154aae814f03de240428b8bf521a50356a418e0101fa45840bf826f04d6096c3908e6101aa360433280270e2a3faa06ac1d301a91c8606a817f2906074c09d811a81ab09bc8b080fd1c02331401080d51fd61c54a528e608e2b02cc063872123b61d8ca1940d582fe09ac12d826f2906199406a834a8ccb3f5408d434ba906458417b417f96a605fa06ad21f22c2520c06a832b0da60c56943811c82ff52947008cc5004209bc8b080fd29063984059817f01aa031c751872123b645fc7b1866523ee3faa0bfce01004203f405980c70e2a1c14392870d0e4209ac341868f04de4584a4181151b02021c6db805300aa07bc5fa817f1f623fdc8fd917f06963e5c91b8f6281ab09ac12d826f0d1e458407e8e0102c2055c06e8e6101660c5475181151b02009c06387250e2a1c343828b53198a03540438db700a64b7c0f7900d02fe311c27a4b538e9e09ba18ac26f062a1d3c66243159c0202cc137916101fa0084063872123b600a418a8feb0cca2d4c7b195331f2d0c5618a944882ff05fc01d909d03423ffc2d383b720214b7e1e0944f00763fda06acd81198a021c700802701fa0e8c96f917901aa046a96fccc51c02398405992de97eb02cc045802717ea) (ReplayFast.packedGroup 6 0x1d3c019856d023a4ccc368926f08161d8c1048ba7236648523b1c219162e50fc20b8bb68e6713ac37bc5210995174e84b84c886b3000c36a924f24de4ada197c32f06b109460198043014e021403f807d03e605ec00183f122fe0a94a8f869d04e2074c312826723c21d3c02c83a30ba60f7406a825109ee425c8c9935d08161d8c29c81ef1c4e2efc6d34251aa3e033c29d8baf0dee4d7485493ad025e1ccc7768de11aaa3b9477b8ed11d3200b408392e904463b249f490c717b23c040f7846704a11cce3998d4310991cce6fc8e0b1b9e00041828101123d1bde34e8271074617945f98821081602c40f7876302521ccc6fc8e291c2a382c70d8e2b04461bda3b1cf071dda3c247728ef71da2089409886f68e672efc99b8d8d060a35e22e9c3f50bb60e4c37a85f5023614e484b856518ce4e6478243f183e61d3c02c803302f60fc41f985d30c1618242e485cf081607bc133917f04e2189402181d300fa01fc042828f0d22425c29c87330aca319c6d28e25177e3c12399c5390aca319c39987631e1e38c45df8dae8ec711941128e2d1e1604a492247339af63b4c5df8dfa8e5b41048458fdd20b636ac118876288d713347e8421f843e03ea202d02f099a41021acc46b24210aee21b8a3c84f712d4016835882ef0004705842b1c110166202917f261e074c01980430c4a45fc03f917d03e6478413d805905761a740bd86f501aa05dc387c17b0dea1a74399870f0e5a4f84205865b04311cce1a191828e5b006c20c80c30b061a4237ac3930562123a0bbc0330086029c0e9800302ee1154459448f8726123c00d45df87ea13dc5d780f68bb317849ae83f5018613dc5d780f2857745fc0f9805904f600cc021917d014e074c001817b0576497c9ae85d900360d0c395845502ee490c5b188af1d16180455545d9800601640198043014e45f415d85e107ea05ec312925f22fe07cc13d935d212e074c00b84f70e56490c5b1840b02a60acc2ec8b5302ee22bc3008e8a8bb30fd427b801716c6102c0a982b316a605dc45a42bb8066010c8be917f03e609ec196874f00b2478434e80a700fe01f4001817b0dea0aea196c68b27e90aee1fa85db072617d484b82bb22de159215dc53118ce3a1a02cd17f03e609ec8f08033008645f434e80a7010a01fc03e81d30c4a1d3c00183a302f644bc5cd86090b92173c20581ef00b20a3c3489097065a1b4436a856d02360aea196c69d0d22425c08d8219287e2edca34816d057714c474395b3160a3502147c6cd23b2086202cc69d00b2087e00b80c30be901662da801b22e20cb48c184ab068603d422a80fd175e05dc58780591a6105de6958d0f02ee34b20f9d16122fd05de2158e7e80b301645878e830bbe1c34389920f0f6e0e3c2438e790a7a390a0a9c65b162d000e8bf825504d60fac10f8033008645f4202828f000645fc34e825507a6189406a8207010a01fc03e874f07d245cc0f9853923c239a48f0817726ba030c0978e491cba3a1c29e830502a639ea0bbc56526820a94a8f817718ce391a0f9c03307d20fac10f804322fe101403f91e1000605ec312807d0e9e0dbc84b93ab0a620a94a8f8e691c9205de72e83050f2d000e8bf8033008645f434e83eb04aa0f4c31280d5040e0cec03f807d03a61d3c1f49173000605dc345857b0bb2102c13591e1109e1c3c10581f327560aea0f9c1f31c3a0aee2989537118d05de1f5803322fa0f4c8bf82550d3a0354103874f0d2212b40bb803300861cac8b983e90aca0fac8808c67202505de1f483eb22fe00cc12a917d0d3a0f4c06a820700061a4406191730066010c8f0874f03a634f408d872b0aca54dc4a340d58d0a497c2f240458c022af2001c03307d60f4c021807f22fa45fc34e825505b2555c19d80030e1e081c1f4808504e2074c312874f07460a3c15d80450186046c39580d51a82213206ac177055a431c0f780d5099a36ac5df8f0a82ef13347ee8a671e1503562668e2c808b09c44ee935d23263cbc20582ad03de1cb402280d5177e299c2668dfa81ab04c42668f0f1da63c0c118842701a901160008045099a355a022c045099a1ccc6bd817717711cb63968d5114ce35d2396c1310e5a3b346ee8ef50446009ca04472d94ce2efc6fa470fa5ce107a15dc3eb0066010c8be828f000645fc34e825500fe0b64aab833b026209c40e986250e9e0fa41e9846508c60aec5988b531dfe36843878e20857711842318e191b36418c77a810916320aec0224003a2fe00cc021917d0d3a0fac12a807f05b2555c1038131010a074c312874f07d20f4c427935d01860a3c598872d08c611847578d9b1f963e8c0018ef48e5b45fc019804300fe0b64aab917d0d3a0fac12a820707a60fa431281d3109e2cc4058803307d60f4c1f4862522fe074c021917d05b201fcaab884f04e204c4069872d245a02146cf869d26ba081c061828f23da088c6788ea11f1e2d7c6f8484f8d3a37549a085e5040e102c345924f098a086432d81f2847b0c1411e479f925224cc39ac50f2499177e231846508c2419a147c5df07d20f4c8b980330e9e18948bf804303a609c40428d35080a0a3c427812f0e6a01146a191f30e8a05343cf9039060a3f5a3cfc79f099a0c147e6484f87a60fa42ef8d35006645cc3a7862503a61014147811b008602148bf827123c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50aa605cc0b27551dd607185130ee9382e60584c49c131b948674e018dc64a326fdc08105692d260b08b49225127f61558ff0939b19b404149bb937627344dd82e513f91cfe336873f08ea2eda6cccd99176d06260c481ea9bf355042e94df788f634326fac03b212d249606293f700352486490851f0a32298a490c9250a2e24826f9c4c9192a12b42558d8f8332064c00d49039206363c4fe4df1997a0c146414de7916a09aa2e2d54123350a662e785c50531378609a80da98a301fc0408164989f14a426284ad1bbd31366268c51084610ac6274ddfa56a04826eac4fb0e1d370e8cd826c9b83064c84b4dbb8a1a45026d8c6191b5f094480a4da99b3e51fa6d3d2e12a61368e8bc95309b43337c1504d9f827a522a605c68f181525c607a8ba51851244e994891305ae25c26cdd0f31a3e124a6cccadb0bdd363e16682d11225363628e851b1241362e28e85151249362612a8d0c9aef30bc92949898c9a19144c44d758b0653626b9c65b00ce086a6abc067024135568e182189aa7098c0f182c49aa301c494880370ead352e2ee869094bb06ac52e4cdfa7f6035a626ccdf1899351e154826e9a771b8469bc6b91a6b1a0c1354d31a2ce048a697c19b0cb249b2696c6570e3134ae32594dc9a371b8c9104d0f884610ac6d14cf18c32321264acb5f04d93026136868f188d2fce136868f09892f6616b912c9787195431d431386261b5a5dfc65723892ea65d4826c977317dc98e4ba98d1e4eaa5cec1b71ca12e6e8a184ed0d024eaa5c2cc79021231225afc68f09912d4e036811a9677195436b4405880a39a2254c4dd09512cc6033865b04392c3e32c8e9a960b0b8468d4a758a1e29d2576d265188d29fe34c86b894cf052c68d4a3da82e2f6a4a8c5210ac524fe0e08ca29253146491848eb859e0b4447548dd8f2e33e4a76906c916b1a3434186890d1e1c442f5489980762e52427c2cf05a223723ead54d0c7d1e5e9c7932719d91d8e1b5956c8e5b030ca5747218c1a0dbc27786b50da21b4c7e7470f8a52132a384c67f0d0213bc60445818b0205ec2d645df8bbe370a37ac6f5020e04046f046f5800203fc6aa466b974e498429186768c3b3bcc75680ff1c2d177e6a3810901fe34da2eccf071b522efc71443f18c7223521acc521095d0a3e6c381091dc1094612886010c0a29fa128cb3b1515087e6cc8ef3177e39da0f9ce8b1e2236c45df8e3282ef3c4429e908481ab280c7738c94819f000c5cb40b9875256a2042cb63282d01e682e9073074a420a02cc1091739015e3958564800705ec0d780032a3e45fa001c1f302f6000c1f8862504a2120c13391e10e9e00cc0c780570d822f6c1639533091e1a7415283f50086074c269807d00fe1c3c22a805926821794a0b856f11ae380c353880b0f9a4ab45648f4b154101669ae909721522ebc27b4057a2fe07cc31282a500f2226401983f10d3a01640f991e102f6000c312828f01aa099c2ec8691008601f403f821f0e9e074c152825109060fd41ac84f7175e02141388079031e02e402b92b7218e4f845b180cf025f08e44db40cf90ce0b4c067893f12a224cc34b90cc819f34f46a084631b3e22cc5e181fe80af07cc8f08059019e1d3c097853b00060fc43128251090616d41d181ef02ee51a402b45d983e6000c1f8874f00b2033c0e982a504a2120c147869d0066010c06a835900fa099c2ef832c86b307cc0bd80030c4a099c01990970ba61a447978358851f00cc02c80cf03e647840bd8003008601fc03e81d3054a1894128874f074653941ee85db07261bd43b182b1003627740978539095a319c396407980f20fc4128848300661e5c205817707ba1d8c44b86a107ba205c0f991e10e9e319c2978fc482ef196c001862522fe074c10c869d08aa4b9c8eb407980661e5c20581ef112e1a8412881f302f6000c1f8826723c21d3c2da8059019e0e8c03c83dd0c4a45fc02181d304e21a7403f8085051e1764196812f0d2251a484b84f70a76015e335800102ee18746f98df70056015a30ec305044637746f3861d1bbd05de08d84831a7a05dc498466b8236033c097866b0e1234f46c48d8b12611c2638484610e4243ac6a54721860a35cc69d802d01fe1c82384cd53060a35da335c027177e015c3358ee280af118421384872576015a335cecf1dea2ea41118aec8bb300cc0f9874f23c218948bf81d3008601f4205807f0d3a087c797835900ba03da05cc69d016202cc05c8821003631746e085e50956176203cc84f00661e5c205800307e2094424183f5006605ec0f9874f23c21bd4a72838903de16d402c83a3170a033c0978ba70faa19ac7558d8f00f23832335c7d51a8a19ac7878e311b5e3ad43848bba8fab023404b8d568cd708c4232929b230a1f54997866a8deb0e5437a484f83e605ec00183f104ce094424184d307ea00cc8f0839507260ac42f1909709a61d8c85247978d42094424181f300060fc4133874f24de4f840cd86430d9a1b54a6881230f2e0fd426587630726178c633892b095e030c6a288db1f391e5e00183f116c600cc1ee917f0086490c5f9476384a2120c0f9817b00060fc413391e10e9e00cc1fa856521ce53941c983950bc64e343cb86d50a4a148c9378ba708164ccc3b1479780060fc4128848307ea0e541c985db02f653940f9826723c2) (q (ReplayFast.packedGroup 6 0x429a733ce431cce18141b78edd032e067c84b906520c6134c833c6471f39419628584c8a0c70dbc2634e679cce2132817cc871d223e72733ce430c8e22f428e924c8c8f18142f8902f0c8e399c0cd8d12a05f4f84ab294509f2f036c5778135064d2d560cf8b549e1f22d41c993a08f3f144c36385110f3d3a467878e908eeb0b443ba4f09908e147c4574eab90e60b844484e919526147c49e4dc58d1e1a0c3888aa29a931a84155497b83523fb21c2c3fd07fe0e4c1c2496992f60b4c16689689a73371469c8d491d21287650e851b1429281e7848a06951f2a3c7558a969c9339247cb891a85830b041354fff95da09ac4dcc37106be4e824aac95505a60b344a9495593720b3c4aa4aad84b209b24a0d4bb214d24de49b894115593f460a592b89d6b3ad410b4fcf835a517a53ec65f0db1262e2948d6b17e65254262498993160b5c49349879312261c3248a7c9f9b196c5ac4fcb8a2614444984fbb93ca147c47e4fb18e5615a2673c57b1b1133761d98cd0980b30149968cdd0776339a7d2d3dd198a0edc7ff4fa3a0020edc6634f9785ae25e2302c605114d3e467c882cd05a625b27c8c97f059e282a7c7c95d059e27227a5c95d05ae23f278fca870c92262a78ad13d105652ca787c51d0a3624c2419c2f110653c2616682d312cd3c1e223837c9e0720842f34f01898e3bb62e98ee38a4213ea764c5a11d913abe1b2956c9ccf17ec3974e5b806e048a725c57b25de0cd4a2f46478bf62b343238aa49c530d9c7144d8986ea55b239aca470c9e25fa37cc8c70a2a22f22d7c8d30c92219224ace430b5e125439a959d0df11cd62d784950a42390c2f8857b1b121afc3288b630e6a532c77184bd13b9362672184950af617c46c486cd04aa464c2558b5d095a39e486881ab1e023bb26c4ce430af61a742f894e7299616ac757945f06ea06ac72d8e288e6b15ec2f886bf0ca22d8ca7394cb1c9606ac71444959da609542d78e430d4217c4ab28f030c861b3436886d50ca2195c6c48f01035609b40cf85a9092a399c247840d226a547c46d8735117912562bd9341000612543394d898be21a7427c8d891dea158c23d91869e07390c2f8857b0b560d2445e850f2a253c062bd869d25de389c2f34eff8cb2453277bc7f90fbd3b762f88b668b5f16bc769c5fb11a13ac61218c848e5f2b3432489b08df318142fd8a828b5f390c2f8869d0af63ac437c836f16c616bc7698e430e5e3ac437c85f10af60dbc5b1869d07f20e5476e86730bcd3b767588e430df20dbc39785f107f20e4c2bd85af29ce1b340d5819f1cf11be6758869d1c8617c476e83730df2010c1e98ed100fe4d049d786728df3390c852857b0d3a17c437c94ef0bcd1be672185f12aca390c7588edd0e5e1a8427b85f107fa4ac49f090e9182a1ea4852834928a2547c7ce86a70df2427a76ece430e5e3ac42bd869d0d4217c45b185af09ee0ffc769c0330086033c92185e68007000c2d74e5b883a396a758c5f11c86559472186a109f6509c12a8eb11dda2e5c0cb819f13c2425c8c94eb184aa509c35084fb0e5e390c34e8edd172e065c0cf89e1232614bc76985a923362df4061951f0dca433c0b48eb11e1638b467e90810792201a769ce430af617c43508edd033e0954297942709f62e5c4f091930b562d8cab686d51b1201fc0409133048a01b48b082a3259a048c76990a90592351417c8fc5123d3bb62bd869d0be216b4a5586cd06f60d9ca308e789dbb54648ae4d898d3a36243b94e298af60dec73c47738ce64d02397c5f11c863bd42bd86a10e5e4f843b986cd0da21b5432884a5248602ac05380a11c524d0452e839307aa0f342d78eed04aa43440cf81231cf23b72776c4a50156487496b8eec9deb11bc23993409ddb48748a784a48ee71cbc9f083a30af61a742f893230b56539c3b98ed106e60d841f0934125de497423981ab094a2ffc05591231e3e319c0618eb11e1638b44038cfc8e5f15ec2f8849f0cae55b4222837522e613f453c89e12a3e1cba773d2431f213b9662885689dc70dec2f893589d033a040054ee19b563ac40808f0a97ff17c494a8bff0b553b766338ed382d227848c980c31a8a21044258843294e2112768c3d3019e4bba525c4dd09b2292a767d52d08a93b36424814b11853b2625e86909d6b507410c4eaf972e524c2d94e4985a60b544724a0792f20b3c502497b92f60b3c503495f8c9653ea46dc8db1c920b4416b895e9d5b006400981a09d57146c5564ea3898a0f842644ea19cbe0a72749c18b1bbd3a1e925852e9b830bb46e04e8182a23c8a73fc371098d39e684b89dc9cd30dc4265400380060fe2733c393095e178a112c231044a3eea730d2e12759397e12a828104d5396e005827f0e95396619a945c9ca31a2c2624e4b8d3a517ca5884ab066a43224e3c25d138e0b1a724c2d511b5391e2378d0c9c8b0b3c5164e438c02233a720c4dd118d38fe1ae845280a3193c0284e3d84724a6271dc4d9117138ce12e82c725c20a82718c1ab29612a3e28b8515151d228e16e88a29c570da46f94e298d3a179ca588e27872a19ca6c6c4dd2159250649b851d1281353e16a8d4e9b170b6468c4a69835a51e2491cd8b14d2248a307cd8d0c1e2982710d4970d3d386e98184112465386617294109c2b04dc17e4a699b1614645344e0d859e) (ReplayFast.packedGroup 6 0x233c468860725114e36897826e9a7734ec15488d69a77235c27a8d3a934349dc93d856483a307444d0535d890a2aaa9acc5ef2ad245fc3478268a61b4c341d28cc0a693051417e533788f614c28b7c36f0c122d54a73916f29554cbe66383ab2001294e1a88a5327994cb61548d3aa65344849ef522b8b4e55845cb922a9fef404466283c31fed1d4e3a981caa637066c1374e6f85521b8435c86990d02440c29090c91a4e1b5a6b5c32b1cde0c9a60dc50f1499065660d83750a4e195c6b593ff006e174c0ca806900fe028420f9144a5af14442898914a57713646bb419d8336196c136819d0d1a4c6a0cec19b04da4a84346819c8c3f42c430f95548f3f1b0c3cf40c1a912030400d524b9ad632541bd92a0a36754b41fb518383264a8258acb15033630ec6158d6b06f64e82705c65704da4c841b293a0980f15fc8688c069a9f1ccc83281931751308e32b93212aa528e68c1826a94130dd4a48476b91a621e49978a3925761dac6a78a09008a1a94405924b09a61a4c61193492b264d641ba939e9847011492584d31c161924896850b1845382e022924b106e144c2d7912c9413353c51c804510aa20f450486492365353e3b592bb09a6262a3b5ca39257601146a787f90ed64e3c9a4476b9472353c3fc80450d4a202c3f18e0b0c9244b496b876b031e4c94467476ba576134c3b5868f0d421c7a96bc6a5101a1a4c28994dd1081382e41b938d10bd353e95d84d30d42382a51cc0450d4228e432c819b112e1a9440588150ede1e1c84a932d110928e651c9337008a225c96b822d008a1a944058d4f11794b5e352880b108e191496b4a39a576134c9ae932914714e3ea03938d8c8a46ca51cc8cf0ae6191402286a114714d76350935d033630ec1b3837b27421c7a9aed337257601149ae90cd0c8a211416a91b2908b1374422535d89ba223a994c19b175128e699490c5049a28e29acc4df11354d2626f883ea66f1a8495d84d31c164cbe64392baa65b066c5f34e0b8a52382a994c6a510161a4c2b98802a5774aec4fc9329008a1a8c40490ab27794a6e96f929aa6534aec52d51f3a3e609ba95dc8792576011435188150f0e1a84155889726521dfc4325329912e1a8c40a878710161dbc32c819b222a42544425327831e4572991cb9722b94b9e88f8b31a57e2cc296fcaed06ce25aa96bc8bd1a9e213295dc8cf008a1a8c40587e3264a063c35082ab04dd4ade5cb826e97a7012c96d8bd2a56b184480a4f45834e3d12958c367274103060778d9f01814ab60dd8fa8a53709bc44c8aeca51b4d8c10b52878c9225fa939c2cd05a62582936c973059e27fa470c2d505a623825a9c0db22f201f409a8b52a4c31924ac34c3ba53e30ec3fe868d05d9497e42394011121460e34791828edb0b343b64d9b8a56366a6ddc4dd1b75267604b899c980f15fc6035253a692524289ec6e32279493635f927294bb161c52e51c78a522fca384c60d0e113abe36781228aff15fc757428d857e4d8a0a0c28d028135ce25591c690f7147c43d47398c0e1ce2685c0111a152d0604a95de933b118c5a044e18c8a13824b5d45904dd18be6b9862f1745241e16b899c82eb241c1688174920f241c16788e091cf239c16b82cf1219239e4b582d111cd426e84d8975059e280284dc2d3059a258a504d09b107925f6926897d059e2822926c2d3059a25aa925c2d305aa20da48bc97505ae245a91bd237122a0b5c4b9523785a60b5446f505fa0be27fc1688914a0eb28841668a4ea0bf0b5416689049a07417c83a83ab1a0548ce8188cd90756409a915c49f240d1bce34686830d1e0d1c37985eea443319c80a521597d6047268bc3511a2d48461708ff0a3ef4194928403d80ca00f28f9c67115d9191e32389e8a3db26a456089ed0f02289a8ebc9ed0a2a27a28e2c50d118d470e60489b904d946ee0c794390b3546d685494c2a367144c89651878d1e471c8c151858a2623da485c5131215460e9fb93a0a29b134c2b68c66925f144c288892ea0cb0dc476ed09724953b4e022912c9c8748c4022ce43008a19642f8819b0b5a1a3461540459da61814721914d0be2011483280450c0a390c5aa8edd0c0a390c85286a710161f343dd93e1117a4ddc1a4926f0daa52bc06f836c808b219402282d7109945c616b88649dbb2d541b794e71dba45be36a81970ba5453e3a79582a29b390c24a85f10d420aac6978045092a1a8415594831f211cb636a86cd0e5a1a428a0c94f05ae26ca89fc93105ae265a891c93d05ae267a4b3d12312160b5c4b35123859e0b4447250e7a1ce242c16a8a04a23b062c7c850f3a1da243c16788e8a1db0b44875c2d712d9439e16682d11235433626e88c0a0cf065c5564e67a23e062a323cab7133e1e045104045a19a399c32385290c0a01147018e2b1865011683390cd1c8201142868f9ca19b399c3238605215b0dbca4850678c8e399c30284950d42302e275852918162fcc9d587330dc60584a5986871e2a1b5c02e881c8c8f390c3028ed327c2191c85287a920cd429e72d9085841a44fa323c4950c0a3b4c9f085f10c8e55948428c870d4e3e7440a8787214e146c4f48a4f0efe267a853c9e5132e1dfc52350859cce17c43028ed320cb2d54ab293e120c941ce061906321a141960b08baf00da028403e807f0a724eda831c019067e))) (q (ReplayFast.packedGroup 6 0x1a84281804509f201bc4f0819f0336044c2d085a92a3e0d3469695a306fe01c489c907b066a36b422590830ff6109c44d444b979a1b8c39895470ac20cac194955b04ce44d417e434d8d42140c27c804503ce3e9c0aa8923089505560aa87fb15b641ec313833528ba42320aad47b1dce41ec313908c82270c5c0cd819f0b821a84281804509f201bc4f082ff069a14ec696945100e236b40aa860f246238bc089883e82ab417467f9455077a2b6c841907b08de10a425180ab1c5e0554786434d8b820c5c0cd86a10a06011427c806f0d261a8c405834d12463c7c4c487de869b417467f9455077a420c24f857f16350c5e18b806f0b821a8427c850313c2229c1a6837d0e32148c2238c20869b01bc2e086a10a0613e4022834d114e1a4ca2a8adb20f609b4614824d26c61a8c7d3880b0c52200a1a6c3170dc6170435084f90a0627841a6803b06fa0e0c85d941e869b170435084f9008a140c037905d062e1b8c67f89e1114e51541de90831636006400981a121764e9a18bc5c10d42140c02284f900de229c18b86a310161eec1a49591126e12dc45c431799fe4174a2a83bd2106240499b908882eb0ef458d908282b71ff432c834d179901be0ad8c290b8201143508503062e0a8c351880d2a9613e44f081751a5a1b8c0ad86170af6419c349844f28a207ac03785a30dae142c879880080df514435084f926421b5438a831b00de3a44350850309f207c441b8b8d10a51c56371856d0e62551c17e8328889f1ff432c8bcd11aa48ec93480571b7905d60ad8c290b821a842818317008a1a8c40587bb101a1c541a4954b0c2e056c2278693109e514449584b702e9213eaa586a110530de4705417582ea200238ac5c10d42056caa58c232642190c30b8317089e30a43508503008a24ac8799230889f15ec15387fc869b235401c844f2b124a345be42a78cb2170435084f90a0627841538b77042e30a483381ec854f19648338c2911aa113c296415b862e1704aa586a10c2e15ec27c850313c2011413385a70b4a067c0cd82a71a5a2f34038850b069a0c442b0815b0d46202c3e68715275a037c85486910ba229ec85b889a8e2b011435085030d462034a2884f90d261c5453d8adb100205d44148a3f108120a65c690ea8e2b1a4c400884f10f90d3615385c12a96169435084f90a0627845e6850b033634b4a28819f00e21b8c2d3834d0e2a15923decd4514f620fa38ac6a10a0613e4395884d1a8a04fc29c847b048a29ec19482d910510d362e086a10a060c5c27c82a72a9616944f08bcd033634b4a28819f00e21b8c2d38d012a8e1ef419491e122660d34aad801716361c521a6cd4528e220fc421834d10811c56371832905b2142c350850309f220a44d08d8319550a9e2e0954b0b4e0c5c13386a10c2e13e428189e1054e44849948dab114d0a9e38a85c12a9616942d38317054e1a8428180450d4620243e184f9114e41342674dab94f61744686444b808a4c32153c19b033e0a8c2e086a109f2140c4f0849f1202112c19482a715b611b429b917f22662f6c67e85af1b06248c41f8b8d10f9360e5d581bb0fb73ddc1d58f788897127c210848305fe0c4c285844b21ca3c2c6d58e2d0fb6055238ac5c12a96066c2d285a7062e099c15186a10c2e15ec83384f90a0627840229225035a2ddc680850b0e2a174453d930c8e2b14b422a8adb158617ba18bc26f062e1704aa590670d4213e4281951f035a4d4218bc5c12a9616942d3931b29061a8427c8503008a489468093170dc60c5c0ad87151b064f4218bc317064d4c5e24086a109f2140c9e88317064e1b4c22e892b28ee43b49184317aa3e0c5c6b54c07980e127a986cf1f131248c2931c1a1048a006403f9243293549561a0801a9a0318640cd873099e7545c19b81970705215ea8f826b04ae48f490b4829907e227442b82d70d2e20a2658c021003e0002655ccab1a02189c6794c0599620e9465948dd980a2372915c03b04dd48269a1933a984330845c987faa0074c5c66549418d161a044a04ff799fe52747ef4fa5916a09b2087cc79021e3122750c5210b4a13243438bcc9d2f170414688d69907132492a86810d160e748bf945e98ab320c0878c549cdf2e5ca498c94998b0d9c1bd85a7254133067fb8cc507920eec6604cc599960ef47fe49c99f4a272251cd209261a3a5c66248c986c628e226dc4db119134ee69d8cc5075a330a69dc3b5269534961ba849e97ef2e5ca498a1984da1a3c263467ba8aa1fec24f844716b10a3615486e1051a134c69b428d94320a3445341678552520c921920102ce19eca8f82fc94330aa42768bf71cdd0a3637082a9051a349435c91030d021a0c33f922b21e92726665901107624012146c28d0dc20aa433d83252242286405494250096332480783b1077a400c5e28ffa851b0aa44e49289271a1d2ca41951f05521a649a4923d0ce62d2c9ac8adb1a1a0a349b549c98552272458a86131a6b34d493e49c99a760aa4a4189c89a770aa4a8c82550d3645f475049c983d248f41cf89c9109a38644424ad98d1a0d1a4e4c9c913ee2b644ae45c19a761b8c2e084d30a060aa469b4ff989ae1ffa3c0d32f1ff1170646b88a72a3e22f4154884d10f214749c792630b82233c3f6931b0ede520c432878111094e3e2f885fd251223422e0d2630b82) (q (ReplayFast.packedGroup 6 0x208c3df86190bd2437493b8950904713b430c8de682cf1e040f687b900de1b340cc819b0cb655040c9909718ba45fc0b387bf0c321fca0b3c78103da1ee432d806f0d9a06640cd95410326425c62e917f07020cd45a584fb02ce500a3edc48511651ee603787b923ca432a3dcc1990326066c3dc87bf0c32547c135909d116907b603781ed0daa198e93284c883db1e040c9806f0fb61b8c29090cb06560c946838687252e198c0f690c91d6a157422947db8f02064c03787b90f791efe3708a7e8f7313ec3708989064a448409b82370432520c0f64781833601bc1078781251209443a690cb25121ee226dd42709b51ee612887b88f7b499426347b98a5e40623c0c19b2a9616ee74b88d28b6f3fd43c04313862616e42dd900686273d7c2db8f6a81cb039465083c11ee903961e383b9193901be072806f172e4adca4993870096546455682a90eae029405384f90a06229c30c8251035a3d0c18981b51fbd0c4e7bc8f77074a3dfa09ed39d06410396037813d2a322ab418984f90a0603949d785dd84a229a2072c3130a0613e409e806f0c32185c3288757089e09bc61480e5063609b434187b9033a48ec77f40e580de0c4c30c8617089e04f43ab86510a0613e40728c410bba087413686830f7335d42e788be8bbb04f403783130c321d5c19b826f0c2e113c3288a77155a546435f81ad16ee10f413686830bde175e336841681cb04f403783130c32185c28184f9182a173c07288be8897351442640e5827a01bc18986190d7e2cb48c88c1501ca13e430b85030b9e113c453844b114221340db8c5f18fe04246294313827a351a17ed001269a331a160cf5f07623d8a09ec06f0d7e04f412b82c105fa547c536917f09f2140ca41948106360c4c5b185dd15b6154c60a90730bad177609e82fd0582520c037951f14da45fc27c850306360c4c328948102661afc4118856862709443f442fd858204f412b806f14da229c17e8adb06262d8c72c8c148627140c27c8251109a3c3471781091b5a00dc8aa85dd16d20e6c03842fd80de04f412b82c12a3e29b417e84f90a061ee48bf86bf0ff65154934803b1a66056c2be86510f7a0c4c19493ad0dc6301c34f8cb48f7b01bc32887fb0d7e17a4336831306521b8c480853729a90c4ea2a87fb06261114089854f29a91ee627c830f058a24acaff401d803a18ea191c07f13090b0609e806f0d7e0b042d385a505fa0aa430b84f9089e0c8ca408133104624fa191c06f05820bf41548617089e0c8c453444f95b6173460a4323827a0bf421b82a90a0613e4151917f058216942d3806f14f634041914437a4b63982191c44f14f60aa430b825705fe0c8c21b83290dc614bc3dc8fdc886f1afc18982c3165a1ef421b90d6864751c46c18c6518de317c65c8c7f18ee02cc016809501fe469217ed48302790b0609e8a6d0c3104f6037813d05fa13e43ed813d05fa0c8c28182c106360a8c27c825119fe3f7c0dd917f1f090c8e09e82fd058213e403785030f7e34bc0cb81e516c619442be8b2d29fe568c23c924d220a404a160c13d05fa01bc160826709f20c8c3edc197033607945b186510afa2cb456d95a3086a215a191c50309f209444538f0d1c5e21340848dad006e455419185dd0c7e2da432a80708bbb1afc33f858316720552191cadb241a5152160c13d05fa01bc2ee85030f7e34bc0cb857d0ca22d8c4d0832b06461b8c16081e5165a53fc56d8c412b4611e421a8b890fb5268609e806f23f62cb41228adb125702b442bc7fb114d1efe2ee813d05fa140c6d745dd827a0bf427c43218bba18ea17ec2a91a6904f6037813d06420bf430c8617032e066c27c850303ca53fc33685cf06021efa3dec6bf165a53fc1a1923e85fb04f419082a90dc20c9409b87bd22b60bf23dec13d0dc20c84154832509ea058c42b432180de0c6c05483211256186430986990f7a1ae2495c19b04891ef605484f50aae4b2c122413d80de24ac4c484f90c32185c28190670336067c2d385a52a3e04f437181e529fe173c15ac52f0f7d04f635f86d70652079459694ff15b619b417e807d027a01a415a87bc93130aa4370832a925701bc8fd892b09f2186468085a7165a2b6c49fca7b114d24ae15486e11256456c35c86810d0619fc6b5819b21e924ae15486e100de13d4495951f1ad524de0d38d389257493426982a923f617c40c786bf0caa066c9b4861306fa55cc2e68a3910a5248e82e90550792338a45fc8bf260232440dd8f2c917f3d5449f8f1a9143324479f83b11e79208e2b0882290a7228444e88bf1135213e7e38fd68ffb212c41c883b106e395c42047db8ff61c56770883e8c53328c7bb83bd1efd170653c9206889f1f6c651444b99463de41d88f7e86ff3eb47d583ab19590d367f78e6304ea3d9a18bc2a9220501be03788d2854f22ec46688bf1161056ea0f838280df01bc96d85c10d42140c27c8b970092012c6148aad001e01f405180a503da03cc6a2821503e223a20aad05d19fe51541de953f2105044e1bf849f066a1fea037c31720ce17043508503008a13e40378cff13c2044ca8c8f4304de0554696826d18521a0c346815b0b5a1b5438a81c106363f7a0aac1130b82011435084f90a0601bc18b90672a320d3413782a7185207ac45381551f4d0d36a5581b128f1044e18b90670b82) (ReplayFast.packedGroup 6 0x1c3c0ba913d14f227840b9936f114e05cc30b806f0e1e05d489e8a7913c229ec2ea862908721b5c2d281070bda33d221cc70f14f2185c53d85d50c5217444f086d52642066c1338d0d00fe11ec1228cfd0376213a0bac17300de1c3c0ba912908e2140c4f08d2d2a8e14e48944175aa3e01bc3878a7913c2127c29581730cae1b5c07e82ff087205d430ec8a9113a134444f443980de127c32b852b0e32240497a92f112d6167430b861d031610e4932834682eb01bc3878a7913c2127c29581730cae1b5c38c8b77063e4c840cb818500be43dc0d68d8319f905ce30c806f0e1e05d43718a7902e601bc38781750dc629e430c86d10da61c64a2a88a68e33127c56d846f08b6017c253461d8da61b44209939108b6017c4e644399202127c00b957d081e03ec9f8417580de1c3c28189e10872433c0ba913d089a52ca0bac06f0e1e140c30c81730c3a186403784390e1e140c4f0852b21f209447568175114d1876037870f0a061864453945508de50941288ff6887301bc21c85bba25244f423884a3014252ca21cc06f0e1e140c24f861902e7229c04ec923013a0eec1de8cfe813b33d41e1908280e314a4295837c80df01bc04e82a900e22fdc7718e6e821f01fc4d74071914e01bc04e817300320aa43de8197030205ec30c82510e9a01c45848527021e1314340945f0aa61fec223871916ee136c3f4410f80de05cc3de819700e22c24293809d05521864128874d03260a8c12c84d309f612f43df924d221e190c22885bb0d46202c3f191bb0d3e13ec128861902fa05ec00888a1021e0c449618f5712ce3b4c8c282e5121501c604e82a902e61ef40cb82510c3200640378071099605d429084da80e301bc04e87bd055205cc0cb861904a21d340be817b0302064c0c782a3002a036400884b109a613ec29d8521179a320c264864311ba25042ae807108722da42dd86a31016233c3f19325153a2b32038c8dd2a8e01c439890a918b6312463c802701123a7430e947d0fb631ca3decaad02e505d682e945502ea33fa0b9c173114d0d9e67e81bf035a3e0a0b9c06f013a05cc3de82a906ce09443a688250076425c44c93ab098a136c369852715ca19ea44cc06f104a02740b9803b212e13043de82a906ce09443a687bf0c86068426986550b761a8c40587e32376233a412c06f013a05cc3de929f248e209444c85530ff624fc00d93ab13430ddc24f493f904a01bc04e81730f7a22642a987fb248e0d8c9d5849e913301bc04e81730f7a0a8c49f8013113209b249fc06f013a4a7c0b987bd0546006c19a8fa49257190432e482580de027415181730f7a0aa41b382510e9a13ec3df826d185220940098039113206c4642831b18aa21349af85de91331a343418fce904b09b48c38c2905464a7c84e80f9116a06c4642831b22ce315442685df8bbe06dc69c436780de02740b987bd06f60d9c1ba9097254216a441288990d7e1efc9d5849f0ff62b6ca2e8c14913301142dd482582e601bc04e836706f64a842d4909706ea1ef4154874d0f7e4eac26d849f020e420a3dfc09d055201bc27d84c117991ef61548cc50c311ee60d88c848de7157446e4359a48e4dea14fce85077a39da0b9c173248e05cc04e82a900de1ef464a4173813a0aa403787b90f7e003c009819f04a205cc263939f09960d6424f84db053e1bca0b9c7b9013a0aa403787bf033e05ca30ece771c2e1874a3e8ef28fb70eac5998e7d1c3e3504a3e8efc82e702741548251114e0274151806f055213ec2908c8311ba05cc68147bfa12e3c023decee3098d1ee604e82a900de18640cf8ea1212e13ec263409da56e02723c0d00320290c5e36a856885fb26ac17792e1052d07b629781072101059e69d82fc820f1f6c463409d84de01bc083803b013a24ac44c409d80de02740838d350076059c35f86550336432c0f682510f7209ac26d849f0de642748f88cfe820f01bc083831709f61ef2083cd35013b547c0b386bf00de02742d386190c261efc08384c1192d027603781670d7e027430c8a770c2e523c328819f089e50c41a384132196186430b844f09f6127c49f4663aa664e54a7f409daa3e027408342c19472229a083c6e1290635ac70a848106490276037951f02ce1afc30d81ef0caa066c0cc90cb0c32184c51290db0b061a643df948322fe12eca18869126be36642e6834727d2041c1598989013a3ad2083c52f093e48940298ffb1ece33247cc8d851d4e38140128093020e20920b3c16704dd076e1608c9882cf01bc0ed803b1256059c44c81db80de076c18bc5210cc5076e0ed826e853f248c67f83bd21050a36890829e83b70c5c037828d0f021ef401d892b09b6076a3c0c06f062e1efc26d8781007624ac3df8db089b7136c9e5492b86ce50c2450c6190816498a3c0c06f062e1ef20b3c16704dd0c5e27d828d80de0a34469416780de0c5c0b3819b0c26348403a874d2196083c8be87f2862f059c0cc819b00de184c0f683170f0201d42a988a10ff61ee424f48a1a79619bc8468823a7ae2a1a3c0c31700ea1e023dcc36328611e0637984db02a91bce9e5832b8a5e42220f6cd3509f5059e0b3806f033250c419b81930332425c56d951f04d64dec0d686f30839059e3c081990326066c03781ed0f721b34368865b164a0cacaa08381212e317419a917f02ce)))) (q (q (ReplayFast.packedGroup 6 0x314c0dd8d64998f0cec9b8496b8afa19444b58269066e0ce434187d4998b3e540408e94996b13dc91048df8c9a237a3aecaa50eba2ad2656c72b175932ae23f898491471ffc4518a2088a746cc2294ca3807203ea650ca1b0a3628824eac97f0c9a295a4e9c9d52aaa281432589fe938327044e94c9d8c9619344c84c978c9619344b94c9183ce312a550c51b1541320e28d942898fb05942b24c77a26637b2639c06301d12fce36a8bf298e3321c46b4533870e14cc31c4c6f99b2409c1de903c98cb20ac2b08bae98bf11ec2b24c5d8d824da262ac51313b1312673a8c71075639ea622c4c50d024e6a611c527144930867778f05077a31fa1d4d2330752333c1db901e87530f0c1d48cd0982719344d44c07826a452a5fbc3e30ad92eb671b81650ad925be5fb8bad12dd2fde80f8ccf076a408a1bdc37b25612eb61e083a719a126f64de8b8585ca0b844ff49bd937a0b744e74b6f85ee24fa599d40b166640841d6901e96670e9c1dc902a96130f0c1e4902081f703ec6ef499b98fa266c76c40fb80da01f407d4af386ba194c20984971c452ae62878aba9447412c81983b719b5074655c81d114451ffe3ff8ab695b31a3c56c4a799376208c8224a7794f229dc80f83bb205529e68188a7920792bb66c9903d0856409a475c589175a23aa572d27324d91da696086bf08351b6e36d8769105d2b467fc84d7156d0ebe1d783ad078e33ba1d7ccfb076a41ba05cd59f07924c1c675407980f250f45689059075a414203cc079017241541d7904e95a30ee41d3906c959b336c81483bd207d2a76ac58216937f415c16e82e1137d245e326864b11be258470c895691c3238448b4a878d2a1a5c45c4a7f8b22497a0facfbd03ea364253cc3a5204d29de1d783a9204129b681a8f9f0c4e4112534d02319aa0f0c8214a3f9166192c4674431880e10c2512c6bf15e5282681c8cd5076240b24cdc3ab1db517762ee8cd49273095c9d08bad127124fe0d4893e93133b34449496f99aa0eac816493f8a5e410249cc68d11d64e82491c1e50039244623e84750c810ff604190b5072a0ff2485c50f275123ae2098b68919324e416b899a915303b417848a1a47256c2178c2f12759103e44c8864868f103c1a348998c9a233a427c68910532e5c1364825842a087432a91ae8fb709bc0cc94308b4718642d147bf91d625bc48846298b4e1852072c0e50c511e660b087990f7e1afc3608e0111da49c437447bf824e04a43b8918f0ef91ef69ef93808e8b11c425147198bfa2b4233dc67315451996411866f16dd18764678351117917b6615819b0d1a558a2efc5df1889177681c83bd204505767c981bb1e9902760ae809d07960efc1e28ce08b8315f432880e68b7751549a1934f2411168e128874c8aff3f7c7598fa7208638bca078dac853f0a7c6394173970a316a080cd41188a0eac69f800102e604046e544b18e7a26121b3c3bd07623f0a18acd691ae2384a0b9cddb075637720aec09d02ba0f041dc8cf882bb33941e390588227005c1c1406f9596492a011c02300de2e5c024804b25b630a4007815d014a06143328328804701bc0118113055205cc295836509ea0584609951f29060c521b2c8c915d905ce0378113055205cc68d852502c209bc85394b282e701bc08986e10552008c27a852915da09bc96f948304d6550434486d702e6057440e8dde82e714a437082a904d61a2436b8aed245634c44c44113804601bc08984fb02c2149468d8c1309f22bb48b08123023a48ac979888d1192459a089c02300de13e40898a0900de008c27c8113230e09b427d852929660a8c30c82510e9a2234228844d19062374453411380de008c27c84fb29661b8c0b0852902e6524458a924b033e20ac089417380de008c27c852909f60584a5986e305461864128874d111a05cc01c8b0922ce06b46788b0d285905ce2948c091be6396c77581139f6201b2011d32d004503367418e7318dd008e0b98113019a008c1b2896a804705cc2bf803b00de044c06688c907060cd45a484db0046229c3fd83639202437ca6a40cd822605cc03780cd02c21b8c88f8f14819b15fc151806f0226008c0b984db13c20d8c06681970a5e0d9c84440cd89b600ec128815b019a229a1b1c52b223e0c7c87c40cd99fe38bc01089e1007614ac07e82ff09620d8c26280cd23ba1a0434584ad0e4a05eca2f80d90e8a154c74493110cf60c7c786457f8046044c2bf865727a915fe03791c70a0605cc0118d0b2a321772089c06f02e610e44c580230afe00ec28189e10b52223408988a68aff01bc2dd806f02e610e44c5951900464ebca568503093e168c2a987fb0afd168e03781730872262ca8c94ad004609b434181ad1c9515fe545804514d110e6038837d1612471c6fa84c48047008c0b986190b4e09ba011c1730c32169c414802282eb354c0c54023914e01bc1518619131605cc89c80d90b46140c4f0888d093e169c07e82ff020e33d47418f3f1c4a008c05980c70e4a1d1498881c11e0a0c6c7eb417380de05cc0ba870f0a06229c037809d28aa54fc58d95652956005c2bf8eeb2966301a0bac8a700de10e40ba870f227a170221cc06f0e1e05d489e8a7902e603f417f84390da20c7c990819b033e099c0c285ed1c462b6c53d861c8bdb185c4f0806d114e01fc6d5443980de) (q (ReplayFast.packedGroup 6 0x397c577425f84be0982375cdd305410cbe04b832e89b31a4c26c86ea8ebb2f5456043f1873631d420b402f90be180442f802f07e2008c8e182b90d4a202c3f188d3274e4aaa1f8c2b910be00bc701951907e230a40a345d789ba2312282cd5d0a6d0fc60118c2913e60ae470186a510161f8c3498e91061e0fc4a8d8a2f2b0a28821f8c94f2b0a24f2017c85f047e00ba18dc01d0bae18fa11fc65f150900be017823f0572008c8e190a519f508fe42c8655047e353431d423f857200bca8c8c290d4a202c3b781cd047e051e35288092156202c3498bf5110a54749a988fc805f5464614802f0cbe22148588878805f216432a88950046546415c86a11b0206b401788592a320ae435f8655179a142c44a8c290d4a202c3b78693043607340a3823f061f24c4a8e8a1a847f1b1467895551ba1051e42c86551b021a8415c89eb0d7e2f3444a8c2913861a94a8c81ad047e008c15c86a104da09bc12686830d1a096c9af831b061e0fc487485ef0c2214144168547216a03640a345059016134c6bb875d0a0927ae6c088950caa008ca8c80e9042e54cc017c26d174e1a0c346825b0c7243a401795030bde18441fc49c38d7e19548654859aa322164300885f8572233a42cc02310b2470c0e848599386217c352880b10b21f8c73882b9274d21664cf86a12a4635dc42c485f9386217c15c8a8f13d6228489682cf185228524f5c2b90c9e44b41678c291451270e4fd89c31179206e40d933e93870ae451689c30d4a202c3f18e7113d612cc67d49eb8d4a202c3f18e7106a638346148a1a93870ae445c82b915421a9440589eb03a20ae489682cf1462134c61489c29463008c89e912908e2127451488a9010528b642f899f10b229246bb485f8572217a509c3530b3527ee01189f389d62ea24f5c2b9114107463508c2903a1272e272913a936f1cac9d249998cbe53d24bdc1ab054125ae294800f1bbd22ae26c88aa92cf0f9c5fb494986e60d84a4448eba95a248a451c1e32899221e1f183e70ac51ea69bb899e814b029410e438d89be229a1bcc9bb071a271215cc2b91876259c47542b998524df415c42bd933e38f451042b9857225243ab94ab0ed6182401142b98d4225ac3ab837924a60ae415e9519110e321c35188150f0e228c3d4851b148e3284440ce3d132d1ea6a288f9124610af61bc92530d4235346708c8712d61d5c1bc9253057216c436a826d11021a8c405876f0f521b1c126876b02c2191c08e851b01be25ec65082bd154d25ee4ab928312c12206a2886a3102220243f8876524623e3c44082cf05ca34fa440c881145925ae9be89489147228c52749499292259e011837306c24a824a4c6a10e3e1dac155868912d5245e91794c491ff514472148f19d225144896437986f25464475c6a122b90de661486a103a20de401193e1110f353467048819e8a28ba1bcc6a103a21dac475837904d91efe2729376857317c49d7804483a3074444089990f7e0ae444341d1910223c40bf87bf04da096c12c88ff0046340494a8757136e07ac569866f03a228c44fd82e5244d23c6440826d139623fa440c97b129209b44bd915d00461a3c12c91f713723254263850b09a6220447889671b621a9c5c6880a91e3142c8968f9d0c024332440c917219a245c35388811016449c89587cd11e227aa4bdc26d04b609644bd8023252a1d5c6d689cb8d1a096c12c8023252a16c436a8b5e92f7096c12c82f70ed60aac3ab8ce5252a13e4281897a92933a4445090f3190e3e7247fc2f70556090c47f4933ab1a284a47fc12f13963ea215ccd030572252447f89330d2a0b9454842b985721a548a342b993e60b9407182b89b6343ac41d4d2d9a5a25b26d7d4a11e6136b6a2880451d2236ae879912c9b333e3479081b51e91352e35f8d4a8fb301f43ec4d91974a360e3ad8ddf006e03ea6b8c33b0b192a7e54f845c99c3195c6b885ac90cf33844334cff9b5a395467f421983a6189410c4d1d867634721c3c38725a618f26bdcf192672327a52fc5831b3104be0978a5e9aeb104404141fd85a607f26b8d3c50c2d35a6a968d689ad7510c64890a89ad3580431e4d6584ae0b2c62589708b1b443c2c6475b8eb652ba6a9cdf306e20d7c6a3d183003534fe78e88609a7700dc8424d39974a4a7a69ac96d14523a94516475d95661d744f44d319816008a697ca930c9e267a696c64f1435348692992df131652441338ec886cb0aac1b24d1d9e6609b268dc95d0c9e2792681c5130a2224ca680cb550c123c3a196c68d065933ee45988bd1aee233a67cd35104ce22fa227c609089d2e365c68e0d106d285e0d893b12acd270e4408c2f10fd1d763dd869313861d72282c6930d46202c2828d77100615c450b45058a0a287a678c64b13c933be176943085b7052c16d49c38ae23472478c8f129e6270a672c37b0ead198e32881b10cc61602670c4dd10b933461c690bc8edb038c3b64cb78d2e42fa09ecba5027932b62f88b6300892aae2038a92936f2aac4db4ca390ca193c4594c059bbe328ca674abd98262af21b3ccb706ce30121bcc6570d1a4e841bc85b097af00440344bd197a246620e8c69703a22f5a61ecc3d239525462908cad12a1000669f8dd700013316a9f85ba8de7148437984ca9557193c5554107820e229a3a2ccc50e561d145d64c539af6) (ReplayFast.packedGroup 6 0x1f8c2cd834900be1c3c385917f150a197c49788d080bf016c03086a310160bfc07e88bd09a20d6202dc6a100c2016c15b80230322319c15b80230322017a15bc0670dc642ec0b08eae832314ac715405f8cb614ac01184f700be46fc4f086d7223e2de418f929d2a664d4202fc65b0a5630e480a86d7063e447a02dc0610a56008c350805b0dc649340b08d31092e4534351880b0fc6017c0c888d280bf016c03086e31b364cfc4ae82e512d9016e2c780610a56008c3238653144a016c7ff91c3063e1fdc11f813c80b7429432386530d4a2024855880b0fc6018429580230f52193415b88a9065e145426c805f0932016c22c8a9f03f2104c1a4947505a2258c2c945158ca61a9440490ab10161f343f193b50a1a2afa197c56f22924f9a15bc7a90c8e1a94405806105fe03f44878583056e24ec70682cf23ae1454197493b89a2289a15bc9e914420b3c15b490f8f521934352880b0fc6163c49d93b51a6a243c55f493ba6f228823d4c6470ca61a9440587bb00c214ac011895b115224ec2c184d900be2a7c1a487a892c7078c6c5493b933e269c4d28c131275256e03082ff01fa258c4b2912b09a2256a4b2c4d112c9258e4ac912b12c5266624c91629277452461b493386d21c3a323c0610d4a202c3f180230c8e470c0c7932511a524be2f783db0bcd191e030818b0d4a202c3b782ff01fa191c26891ec921f1454706490993ca2a6ca938d8d26a60b6432f943b143523f6329841108e6388a473d18128d5238684b8d4a906714ac08e94a926f5188e9c891b103c6006a26cc9cd0ca635d431c4359953630bc55742d185a25222174c68b0639018630086a100c228cc03090a100c21dac1748583028e0d6415b888486b301844ed8623267d0ba603086a114660d6403086a105ee163c30882e900c2296437d8a0a86b3018435082f70b1e18444ed862313f90ba6155921085a3078c55840618c020182157c03704d901860a386a510161f8c0309325285e063c1a4835900c21a9440587e3264a063c1578c290d4a202c32286951216547444242af80c21a9440587e3264a063c2b988fd055e30a448742af927a093c26c406191a61a9440587e305d21b1447382e9055e0b440a38833110a095c03042af85d21b14352880b0fc6239c47082e910661a9440490ab10161f340a386530db2197c36e863917ca10049e082af121d23860a3924d128d20ce0a382e9249a45c435288330d8a2024855880b0f9a1f8c0a388e111cf15bc34692bd0b292386329850c90671b1c35288e3059e24243e3c257181d143636c8999212101860f08bdf18ea01845a642e985d20c3c0a38653225a21e439987c70a1a22123e3c6a5101242ac9a947338b1e103a286c1e117ba018416c8e1b16990cbe51382b70df6160c55f430f8a1a144c4a342eba8260db407f8c3085d349340a342b78d4a202c3b790b12aaa197c0e691b0828f180449782e90ed619542c78733020a063c0a388330d4a202c404876f215624ec86286791a3223840e6905f056e24cc89642e9861e04140c788e70d8a30dc363858f00460e8c0a387330d4a431440588130ae61f8c3ee8a9913c6166ca938d8d09ba0ba4175853f0a820cbc3e3430f8d2a163c0a388e70d4a202c4978105031e1b14862880921562384363830e91cf163c39988e71277163c51f492f8c02163c0a3913f0b1e228439988e797ea44b20a3c601028d22ee0f08dec828f041445d818f0e664e0c2b988d3020a063c32586a5101242ac9c1814711c3195412b8bdf03c2362a45dc64b0a2244b43dfd17110990d461a887be9067066416c89fb13791cce459860110661ccc08281990326192c0c788bb1dba229c1a791ef0b3522ee3b581050332192c0c786a510161f8c2cd83531d2244b487e825703c237a44fd4733820a20cc45d864b031e1a9440587e30b360d241a787329177192c082818f0d4a202c3f1859b06a623844e948338c02008c3258105031e4e0c352857310161f8c2cd835311ce24bc89688330326066476e88ba91cf04140c7864b0d4a202c3f1859b0046239c896893b0a42270c2758e69273a3594879493b820a063c32586a510161f8c2cd88e7225a0d4c9c1856f224624ec12b81e1182e0fc4625801701e924ee42182d11441239e1a4802307461ccc748483391ce095c419894f2269241e483893a8e671ccc453485f8802073431f410590be4df408249d39d2228f2477c495225921fe2c189dc8613147c8964105820a00bc350830917ce428a184c02f0d422f9c01781050c020c2416888ef267d0c260178a0a83a3180495d41058c0200bc3508a8f13a621fc43686a5101620543b7878717ce0b840e88309020a4a0c50d487f93a62a3c300802f0d4244b44f28be70c021a9440a878710161dbc32182b91142425443f49d3805e4b5c0178a8f139e18043b582b90d4a44b44058c970ede30a44ff89d321621bec0e6865f2ae62912547ca8f0a3e2a443008fbb0d4a202c40a876f0f0e0746017876b03a219546149095121d2a4601792d7151f192c300912c949307348494a3d8c9644b2518c4e71b9128b654b864f134528561a889ca93f7066c51e49f38bee43ba4f5c01123051c860cd8c3a8e131c2439040d585ee0352492cd7312490a6634e82988fab1afc3ea49718a4a48524a7c97101ed21661f58ed084c3))) (q (ReplayFast.packedGroup 6 0x40617b810103522822080c66f15a20eba07dc55329260dec1ba826d0b4e2e6c24f88568133008c15587210202524404c86b30d621ab427a8b6316ce4dbc74d8525033e099c2cf872d18ee360a04cc10129221c8401182ab048602642be865116c61d5c74d86ab0d5e2e5c13388b70d224dbc2978963093e4ff4966895f1f8a222204cc10129221c8401182ab0cde03ec5cb8267013254fc0ca86df0d5e062c45b85bb05ee29e20cacb970cde1c84011936f093e3bac74d85250246169412585bb27fa11b44118c77137629948148d95085240da04cc267172e19bc011872104865244155895f1046026436f893a81332e5c0cf80fd0e42008c9b78b5318ee0bdc4dd903f208a38447e0902919b639b404c80b30e4503ee0118721048604041558c29121e353413682f726de16c412d86d517a6256c07d953f11cd03ee5e9824301f629ec4ad40fb965e0e7c1ce85630102004c07d947e8203008c15581eb0d661ac4356889316ce099c5e08b67032e067c5b187210046183c46e8227032a13d49b482db0aba167caa385f9115242a417b810113b20ea20cac4ed032a127a307cb6300461c844898f1f0c4613d45b188230cde008c390824316ce4ec430782f71376412c7b981bd1f81183e3908b6705b6183c5b18823032e510c06f91d4915335ac2fc4623904619bc2768195124214bc61e41eb83d6099c5cb80230556188c4af953f0b761aac357859d0b4a1a4436b8909236a01f46fd462383d6067c0cb92d504ce1c8401182ab115215f43288b630d561abc34886d70c46248a38acd3d107d188e8da807d0102357433a806912c6148c3118169116e030c38a4963a8d226124afc09d14f61aac5e048a98cde008c390824303d6099c5cb8823115231dc17b89bb20963f040e38cda9153008c1338197172e4ec415586ab0b3a1a446b582f713763f0466d81bb1ee507ae39080230eae2d9c61488a905ee090c0f58b7f2a7e239c4adc66f05ee208c4dd88a39f823cec0e08cda83d7008c39082ab048630a417b890f0eae09b4556868d276607ac2d886d50cae256c4af88b71146074c9c381f114062cca4afc5632a722eb4597937292b719bc17b882313763f0479d81b51ee524ee0c588b705ee26ec8224927aa163212487c6d10d5e16ca484c2f711cf06a44b742db8cae42e2071c83f05b6038c43e48a99596132a26bc4d7117920ee6bd8f28843730a40118eff0436177c11981cd107220f437e883a8edb249c54189df0eda283a451c107263233d244accd11091224e5cb949316cd0b6e435889f111221f416d883e911b19d48e6487f8a5e127c083900e8b1b06442c6471d88fe1c72413c49526051fde30386b68f5308e44d646f588f615a2001d27b0005176633789f4800300046a083a50dea3a6437a8d431b9d0e5e2ec8e84868f0e5c1a34799a5b611523aec13329310a9e39582a68e171a6c36f86b688eb1afc328888c817302e49f140e788ea039a323d28714b5174e98a8611025e090c3378ad31fc5172e34a895e88b70da462c8ba30906116a2afc015001e005c73c84f486b314bc24f835909b613ec8404515a3ba0ddc26544d9963a0e0426343178b0619b42f78a5f08f611bc18b4499806e089a22dc4011ad90d9656d924908b50d66562935d15150cbe12e8c0e863f27342f342b7a76a224a153d1c1135d099635f887e847f490c781422583ba2ed20c8c6bf167504f6031896a81d719544e68a5e80b709944518dec800b00bc3b5865300c21afc350805b000a03ac2b0911e81d7073c20982ab0fb50016002802f00c21a841b24005800a016c54686a1005e0aac3b5865300c209bc075852b00ca4f0a075c6a100c200bc3b582ab00b609bc075874f02be05642c782430ca6102c09e89cd0c221fca075c58f0d420184017876b055609bc329852b1cb604f4300823e800b016c017876b00c21a8400280eb05560a9c57987da81d70184017876b000a016c32986bf09fe447a002c02f00c21a841b286a1005e0aac121805b0ed601842c780eb054e0e8c24b819102b2057c0029315256900168068fb30842186c2da89cd000a405c2089217044a1194adb930a83231a8401782ab00c2163c0c8826e854f1a842c786190c0240520c8c76b0ca614ac72d94ef027903ae02d802f0ed6194c35f806101d606442af90ce81d700bc02d876b0ca61afc075806083231a8401782ab00b601842c78191114e186495b8baf1392330403288268323016c017876b0d420aac32980610a561afc2c78af3219e09bc2a58ba51cb604f449c84af1a961a7c2e58601203103ae2ad90ce80bf32ac31c405b805e1dac32986bf00c21a84704402f8c02008c030805b005e06440cc805f0dc6149407584d3227a2d2424e804329662c34106879881d70184350805b005e064402f858f112a380c698818f27ce15cc2c782a680bf016c01781910332064c011806100be3ffc2948d5304ce425c2e980eb098a0d2406d84d32b221a94062880b1012037c3f190ab0eba0adc8dd405f8d42319c02f42b78c9624220c8c6a100b600bc030858f0322149415b8d070cba3ab429281611cb64e7445486c1034206046988ba5004642d425793b7160e549429c869f0cda190215bc52502c2396c37194b300da34ec47341919c82016c2c788a1005e063c61b806100464f9c351856f1016) (q (ReplayFast.packedGroup 6 0x6c6011889f107e21ac41a888881c7227c41f889d10d622241708a6680b325bc0f78d3300b21f4c07182e105aa20e202ccd1118a6009c02c815b9dde3be41d58c7e81c71f4c46982e114de21ca03cc90301c5017e0258b7f00fa01fc05185390ac9000602f80230556184c00080792926154c108803b06463ab40ad81a1114e06040d8807104261a0426c432384ce00ec0c983230d621ab474785c4864701c421c85151d1e1aa459c42118002017c03c80712926184c01182ab04da4ecc19192e706fa10e45cd86b10dae321410881230eba0482191c613292609b49d983ae84271fec35a882b0dbe07ac09140798002017c3098023055601e45cb8267114e0c8c35886ad178223741b181559d3615740aa8213175d0d8e27a849f1202468c920883282ab3a6c2ae8baf089a3baa080c5291be501e630980230556302407d80790b5a040436f8c2904da4ecc2cf8b2f2a7e0b6c9514101916e13d40aa407981f630243098023055601e4614826d27660404113c8b709ea089a080c6132552199207dc1d3009630a4136807d0146307a03cc0230486184c13693b31909000602f861300460aac00094930aa6229c080803b04ce01e41be815b1672196c35486ad213211143fd40798202099c000803b2762017c45385532926184c01182ab173603ec0c9909700f21fec58e849e81f7008c1558b9b0076090c0d0818101f606c635886ad097a17e207dd4930ff649a407d410180be229c2d680012926184c01182ab02020df468581b1190a090c0ce88b709ea51e20cec6df2175044e0078112820316b4309802305562e6c13691872766127c0838f4080f31ac435684c106761632000c05f00460aac03c86b10d5a067400082671782229c27a8b970c2623749b485550aba4ec4011859f06c62c34107810086c72e5c9d886130046090c1b18bdb22aa04021b1c24327fa1f14251844d020103ce9608416800301e4011805f0c2630a41b183ef03a6012c9c3804900fa028c00782f501e6000422545ad8bfa180c563444b93761c521b1c05f00f2067461484f500460aac35686b10c260d8c2d6844b27662f042cf45ad9852184c01190bb04da1a3c2cf839f073a01fc009824900d620922cfc2f703520ea21b1c02318520d8a225c613075f008c75843638eda28ea16dd2bf1909067601182ab00f21ab4358805f0c2613b40ce93b1172e099c5e088a711ba127c5ac8fcd089a543c07d421b9ede335c0df9046833b008c155807909da05a402f861318520bdc0ce83ef03a6012c9c3804900fa4a1400781b301e6086c000ca770002276210dc2f70a5e05a44dd90491a7a21220cec023055601e4276805f0d5a30a40b48613043609b4347868d230e096412d93b326be132424f80d90daa2374a96839f240a0e7403f8639002646bc03588d50339086e17b852f02d226ec10d8f37204a29fc823407980be008c155861300f22e5c1338323114d029626384cb0d021b4c35a40798c26008c1558c29143201e413686830d6a1b4436f88b705b6074c052804a85b70bdc11382b5835229a203cca191852184c01182ab04860b6c45b82b50d6a1b441368aad0d1a4ecc67c804b270e029c03c89230b3d0c8e662895e85b7184c36f86b5056b1a0c136422785ee26ec8218f35038a335210dcebb19020714788419d85ee177c3fe410182e6225441c40fb82d205cc41b883926ea20f204cc1690329017e04c949300460aac02f80fb0d661ac435685ed26de348412194ad227206c40b88c8481f7017c04c949300460aac4c580fb0afa19443318e9b116e04040cd92e7096201fc12488be8203017c01182ab01f619442be898b013204049d7819f032e099c0ce86d30d520cec0608922833b262c3288e9b116e4dbc24f852f020e4202080c6510afa1abc2d3936f185223aa07dc05f1316008c15580fb03362c3c0ce8c29116e127c0f6859e81f7017c4c580990aa6524c01182ab048603ec08085a91d36062c45b859f0ff620ac24f938103d74b349ef41019a9a09b42d6868328dd03ee4c5949300460aac69385a71d3609b445b93b319f1017e01182ab00be1acc2f6809900be008c15586b10d5a1acc12180fb09ea04040cf826705b62df2080c0230486524c0f540fba9260dec25e8ec9124d017e04c949300460aac07d857d0ca2198c02f819b2ac61abc982806f1856040407492bf0492086c03e8b98820336f4620832280bf03ec33180990aa6008c15581010b4e089c02f88b70046090ca4982b480bf19442be86df05b6568c258805f182a31441738564844f090c331949306ea2e6c948849f02d21fec0cac173107d040607d8c290ca215f41368259124503ee04c85532926008c07d8c2b0336196458a819d155a095c46a926900725624080895a81f702642a9949300460aac07d81952762065c2d385a904ce089c1d7859f0ff6112c2228c3506c5112e9349139093e551c2b080f30895167e17b866f14f10ebe0118c76844f008c121866f0aa6524c45b86df05b630d489c929128a2142c0f888db05ee089c3fd8ad10ac2288c0b989d8844f0bdc33788231376303491341f1992203d4a2141eb9a161ee20cac0990046524c2a982ab01f630a4121895b020251ec934866f032a22fc0118c2905ee54cc0f88a0314da218a0cac023292630a4121895b15a219bc17b81a91145) (ReplayFast.packedGroup 6 0x90c98981ad255219ea038c0711e723efc0e08cd880e30ebc65781c51e4d017615586990d6a09e436f88b7056a089a01ec05f04da096c614802305561abc359803d00e210e436b84511bbd00f601182ab0d661abc00085f100be09b412d80d904b21a3407d8c2900f22b6c2ea85cd007a22dc04c805d019a09e405040cd88de127c9ef90cf089a4e02050c0e5019a177413a89c113ae26fc27089f880bb02845db403d8046017c61480fb04da000415586af0d663a6c453852500f2173412c868d0d1e09e402e803d27420d1c5f58baf089a15b202ec525021e19740bd846f04960174251417b8352135c2ee410f95b6028632a81e50c8102664dd82791e6a33540d681b71ed901e601182ab0d66017c13680fb1852229c13c88e680bf008c15580010d32016435986b100be03a4345857b0b0a028403c803b07023f34583407980460aac02c86b30002017c074857b01422e6c0b485830b0a1a2c1338b970d324dec20e80791a1a391c2ed807f08f60924a0e809902e621044639077109501e601182ab00020164359805f01d21a2c2bd80a126f62e6c0b4858304ce2e5c24f88dd00f245fc10885e9032a490c12440e984ce1a648bf83788143017c13380230556000434c91e900b213d402f8267172e063c01182ab0d621acc00086990142343403f808118a245fc0748379062e148ca0e931302f6530c06f810f032905ee27a852300463cbc07b924f02f5043e0b98841108e345c3e7884a8143000401182ab0d320164359805f04ce2504348858309ea2e5c050917f0bd2490c900816505f62f6c51b91550406082c9b488dd032902864538b970046167a02fc05f00460aac02c86b300021a64136868f0d1a22d405080eb866a1c44a2f40a18d1e2e6c614802326f6127c17b852f01d5017e01182ab00b21acc000805f270e3e9202fc0230556000402c86b301aa13d4358826d116a0284136805900460aac359825900be008c12181f480bf008c155805909ea067400086990d661ac406a805f04da043c12c8189032206c40fac1ad190906c65b981ad0ad249dc5514189821e30a434788b526be1b54285818926c62a7410b80130425062656d873f176e0e642f080130312562464241899852008c41282330bbe276454390a1147e434c41e417b85ee06a469e8841108e20f4421884b086220da087c259004606b416d40e99a1a391c37a40d58d322d9c7258d0b0359017e02c802305561ac402f40a186fa4ee45e295490a463b9202fcc2909ea29ac02f8523033a28944c3887d10d61dd441f405f94d620fc43e886b147e1dd202cc0230556000434c805f04ce016435a86d30142311405284c502f600ec4a084ad24a9028601182ab00021a6402c86b50dbe1b4c368805f04ce2e5c06a80a123d2038e04e8e470b75035613386990bda4d5439c819f16fa2b6c6868e47021d016602f826700460aac00086af00b2038c0d880230c0e2e5c34c80e900760cec1c084d91f9a2d64a8784ad273a11442238d6501f205a429782f703522dbc06a81f51f4103a634c939f098e127c0838a7b1a1a020423d93fd236a06a481d40e380460164155800100be099c05088b70c0e2e5c34c80e31d5a508c011816901d2391c9cc815a81d305a49cc8c2081c722dc303869903322ce4297861d20b5028601180e280b3008c15586af0002181c02f805922ae1bdc255852100761b5c1c0844712a1016601182ab0d5e0004303805f04ce2e5c34c8189086e0164756942301424ff43e28d0d089603a20fec23903f90286756942300462e5c9d680a10897148c5128c768143008c453844b0aaa551c4a74059a2fe181c34c80230332067445d805927fa1f143398d0d094617bc410832d01e214e463e4059804608440cc8b3922fe14ec2f88b97031e4eb45ed820304161b5c28588a701421554723854712de01640988c488aab29ec2b28f2b222d062601182ab0d5e000430385f100be099c5cb818f0d320bdc2aa8ead284606242918a251866229c1b18e4712de275c4df8c5514a5155601182ab0d5e0004303805f04ce2e5c34c8199033a2ce40c4c023114e0624225cc510142092c1b1418985ee06a44b78d0d1c8e317a050cc510ab2343453d405f80460aac00086991852017c35a86d30dbe09b434784c5116e2dba02fc02300be09b415586af185209e4050802318522fcc5ac852f093e03ae0d481072075028601188b7127d017e02f826d0d1e008c15580010d321c4405040e9914e128c53d40a180460aac1368ba91852096c346868f0d5e0004303869904f2028412188db114e03a4619818901d61b5432e858d089a03e454381a912161554225881f0fa516365d6872b0ac503ae0118ba918521b5c291935f06fa06a407593450ac2112a075c1a90486039453d8adb0b9a2b346478d990c4e234a074c0e90daa194c3a240e98dae1f542918adb06fa2422050cba904b2181c6148699004606741be88a70b1a551c07480a10daa1d12050c8d5014206a4251846f12dd03a60118b7301d20284075458d8d1a29ec2e687450daa297c46a858d0aca1c7439594150731163695f928c8aab0bdc0d4942110c9112e69e884c875f070c0e38c8a86f31a44831945e86c729ec6fb85628427008c989839916e62372000c02300021a2441486c105ee002c200875906f201ca108d1551bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c6f58f5d0c82122c09282df193255dc04987050e8e3d9c2a6813f1d823a7c07f814e85bf02042cf82de89171904245854d1ecd14d61ee804a891719047ae853b1ec6167c760848b193203ec29a8f6089170f7456d848b0b9a394a245cf5d1ec63d842118461012e14ec6f58129167a358433580fd1a2a122c3a441f7a5b6358207dd57703ee03ea065cc992aee1c048cf80ca8c833d747b28deb096a22f231fc0250455188e8b98c988b1b108421f858d090d18761e6920285eb04b48ed80290f422b8438182e304e20ab417a8f5a8c1f45cc7ae40879b6e021c5b54603993236dc3f98c89244a35820d2c59f034a088c7b58b471eb517e664c92571b6e35843f9921f191117ce29e8ec11ece04e499b45df8be6235a228d57708460cc422845dd820e3d8a228d2ff0e010c6664c80931766114418c8b791eb62e0c7a387f31e4a169c8aa44518072167c40e845122ce3c921e4c3c9114d173e0468d5f00a904d609a916101b517362cf8b6525da3d9a2e2c04b0b3f1cac7b34141825604a47ad81411ca516362308f608b031edc2444567a9263d721c5c3c107960ed47ae8f6907163d7a2acce9f25c2394a2aac5810359151e3c38e3c8a2b547c017450d85522b8c01144e1a516179a26bd0d1057112ee34c86b48947527c36b4493a7c24faa248c5a706f911ae12b8dec88bb173c8be403d807a22fa22ac03115f6153a226c68b0d1a0312225c4f12316125c5e84431897a0e0a216c2ef03150bf65b1939c85df44c40f182ef035e0bf2177c69d05de0a8c4e3441da67a4f3a17ec2a305f90eeea7f8c1521d24d5a1d7c6990d750e6ea9994fe86ef4c3c000948286c71ae434c861285cb1a643fb424b83360ae2124c2a5000107a61728f1c831b097448b8e328307011486241598f8a092203cc3b106c5016e3d48a5680b31a1c340805b0c1601e40b48c510a421b7c27686b90dee056412590e1215e0ddc2b38137212e0164347868112f5056627686df12a101e602d860b01fa14a403c84cb09da1acc97592cd03d644146648d85201e2db47fd4079a57e12f402d860b073612ac1d79097070201e40c181eb02b242ba0c1c52900b60e6c25584ad0d1e1a2c1dd92cd030501e6305868702fa4a7403c8b9483072cc40c685cf030646c4749418d951206340f486532b490eee30586870d021b7c03c86b8875f12f401d91c680b712ac256868f0d161a1c3409143259a05a429483af0d6a02943688c4f024203b40b5949901560eec02d84170c7e078c6e1405b8d021ad43688529228612ac3458bcf288a1454a2f81ab00b50eee339818b1512081c10e43af8d02450c0b48529259a12ac347868b0d0e12f4277945f1a1a17941d792cd27be117436b86b110fd0ebe3409143259a1a3c0b48529095a1b4435b81211bbe4bdc9218631058a09fc6f6439b895a1a043039143073612f425d816926aa2d8c32c8e92873712ac340868b0e12181ca2f84ad0d1e1a1c35a80a50da2081ca9a437998ae43642b14363996201021a3c67f0d1a1baca5e4323997e3d6c0df8ff0838f0c8c0e38ced037a327a0e3c1c726cd0c8e7e98cb3037e3d4a18bc02305550bc67ab82f1038e06fc7a842f1995e06f464d42db9ee23ce40da8fbe856b1b54999821c8467216493742279d9606f476142179346052c4bc42138a520d1438784ad180907a60c581e8842300bc3b5420195864d1a078c0f105e107d664e8a2c83db062ca4341e589ba50120dbcc170d1a0e6a0d8c679149234620ced1f9165906561b587570afa4f8432b8985165a305403f849111fa115401b936083131a5432787e30ebe1f7c738842d040105ee17b800a82ab202c40487cd21561432087c5cd240903ee2308423101d03ae06c80db001e01f402140e981d23f7206ac05f01aa2152074c46b1cb900f601e80e901d606d46bd84cd18d503ae64684cd18d103a678c81c103763932072d2cd0ce9035611c8864819b267c11c8a4e813321c4170888e80bf08e444b403d907613347278b9d18d9000601180010d820bdc344826d172e06a43ac400180460aac000869900be00f4690857b0c0e03a430380d4807b008c155805f000200f403c80cd18520262066c0790d32099c066803b06460684205818106f10336623868b01d102661368c09253e096445a8335003600e44b540798a521a6435786b30dae471c1a28e510e1e099c25584ad00760e04103844708a2048c0908ddf234647d40af871d25ed00f601182ab00be000434c803d04ce47a403c809901ca13d435a86d30199039634c8525019b45fc1bc85830b0e161401180c1168a31da04cc0230556000434c803d04ce47a403c8b97013213d407188a68133008c17b82ab00021a6401e826723d201e45cb805f0dbe1ad40aa88a70352028203cc02305561acc35780010be200f4133805f00f2063c04c88b72346127c0f688b710a502665cb869900463a6c29288a706c602649fe87c51b3e020a04cce4700462e5c5ed93ad12de082c0778ead095e1a442c1865d09263aaa03cc699172e01e445b88a700460bdc0d485dd1c8e25ba03cc52500460bdc5cb88a706c6391c473405d841e090a01ec0230556000434c826d0d1e1a3401e88b501d6017c01182ab000230a407d826d007a017427a825904f201e404c40a198de2c2466983bb199d02660d4807080f3) (q (ReplayFast.packedGroup 6 0x1ac7b083311bd612d4016827b06aa16442108d3b1e2d001e0358f61025608c405b8c99066237ac25a802d242646e45e487250f1e488c3a08355084210a46b08031174e534407e81ef09162c047a780072432075c7a340b78782023c8f1863e810f02d474f40799ece01e40a2859f170d01e60148f651bd63d8c29e8079193200846b3407980523d947b18f6700d63d846f580791ebe021c7ae84230cb202ea043c0291eca3d8c2cf8f67029e35845a38f6b03ce01e47af806b1ec20ccc0438f6907d602da05dc4232a09021e0439188816f053c0fb4087a41e1ec492c40798b3e051414840299ece01e40438029016e053c0fb81da816f3d9c043859f08e24cc2014cf67010e37ac2cf80cb06263264010808f00821c04916802908e21524250842108921972014cdeb1ece0c4c64c8021011e010438387b70dfe00a48ed9257019601ac7b080791ebe119c7b1814f1ac200e405b8e53016604a406987a1034a04fc0a28e9f1eb60b8c39b40b79ece032c0a78d6100723d8c03c8f5f00d63d8423383331bd60c4c64c8021011e010437f8795071e1c1c3db925709a6167c5d88bb302860694093814102563a7c7ad80bb22f22d1c1498f6b067616f400d816f0dce02dc57894f8834b01ac7b084670b3e1e840d280831e9e11fc7b58b5b1e8e075424443138196021c335414f9bd6042402640cb8a5e3d74043806b1ec201e47af84671bd614ec2a48f63012e108c07d848719321ebc916935b03ed021e2978deb010e3d7401683a300d63d8403c8f5f0666119c29d854909e23d8c04b842301f6121c64c87b107e6483c3c78f6915fa177c1ab4087874601ac7b080791ebe0ccc2338deb0b3e0f841f483e71ec632647b48097004201042fc86ff0e761e548ed838f06262d1c7ad812b16825774883813f02863a7c72980b501fe1cdc5f486fd01a501e60358f610b3e4ee47ae80791ec6025c04383a307ba3264063d5770e0e1edc6e640878b3e01e49dc847b07320cfc043831d029d021e043859f00f21772043c47b0732167c03c8d73029e13d203cc47b0a920f54253406b9bd601ac2ac8ec100f23584084804d018e01e46b085591d8237ac084804d01963d74016806b08da10841f78c99251e021a03cc0791ecd08f664c81e787464b6a03cc1e71ebe1564760823d08763d8c04b92a500f1079e2ac8ec1047a10ec7b18deb01963d7420d8e9f016a049c07f844308823d9c1ad859f010605147ad82310452088c7b58f4f0c6a08145eb81e68883156420d823d08820472221c463012e00b4393441b9ece08f4221844100d62ecc36b854b272508f611e835b88ee3d9a11ec23d21d23d7a11ecf6700d6171464c94d1047a152c2a281910f8108f62e28c9929a207bc5d380fd00620d6c7b184631ece156476080971bd64e4c74f80b5024e14c420d81451eb62e0c7a3863524323dac7a78231047917161ad8f630b8a3d9c2ac8ec11bd6173c29d9393100e3a7a2e7c35b1ec6032c7ae95770e0a1d1c7b385591d82025c2cf82df010517160658f5d07460e9456d8f5e86b711b403541d588424862065c06b1bd619ec6b080cb009a042476081d51ecd032e337806b9ece01ac2e78d610196019c6f584430882199474f859f17660d6c07f8ec102724e2a1adc5cf1ac201ac06580671bd619047b240cb9bd63d942e78d6100d610fc7ae84b5005a10ec7b183b90842199474f80b50b3e032c03480fd16021ca43c9835b0b1e2e5413740cb9bd63d9401880ca80d711dca8086ad1eba19942e78d610b3e01ac07e85c51d82046435d45c59bd63d943328e9f016a049c67485c51ec51aee2cf8b3f02391ab62e7867b1ac119967b38477027e167c04146598f1e1ec44ce4641887e3d749cf84b51279173e7b28deb009e009c2ac8ec1011204240268f670b9e3a7c86c8f5d096a1904729947d0a764e4a320d3bf175e4e4a2e7c5591d823d9c6f58109009a3d942e2c641028619622accf670b3e2cfa252c3d90b89107e2cf926a818f0f5456d407988f60cf420f861b21d210846f58adb074614e416f813f027205143a187410e923a7c7608f5b239248b43db80ff0e6e19945ab82ad1ec63d1c9f4848708ca3daa02ac445094214841be404d9bd615647b18deb004e01e47b2804d00aa031c64c92dd1b6d031e063859f24d6031c02684a50842315c7b344a59ec63d7c23180791eca013402a8deb004e173a02ac3ad094a3d7a026c0791eca031c7b1808d1bd6009c2cf8f61084e0154386872501921a3464c86ad07460132356cdeb004e3d8c7b28f61084e023402a87130f6e118426a84868d1b0f1c04340799ec602346f580270d5a326403c8f6115d246f203cc6ad1932031c7b1808d1bd6009c027868d1ebe4b7403c46ada31a031e7b18f5d16461c343928deb004e031c6f58559816602d42ac442b88c610ac1d285ce8d1b0f3c56d467b8b3e10fc19b87db245119be21a846c8cd7167c02644a587462b6a236c46d0b3e12942a48f668ccb37ac210843b0cbb4d6c6b046598b3e477a320cdeb0c8232640478ca921b23d72320ce53099a43547af448b812a47420a7c59f029e49ac0a78335091617361cc847b1ecd122e7b18c99012637ac010853b0b3e0e8c02087050e0e1d1c3db848b0eee1232245c53b1ece0b7e6f58143027204fc7298ec11d3e03fc68a414f8a76) (ReplayFast.packedGroup 6 0x134c0b781d70d46204c3ee84eb03b621349cc85190a81076e0ea814704ba05bc2758529279252320ebc495028d075626981d5119e075c60041d5a15a07520ebc88502de076c2e588b3000a12540eb41db859a145444b41d78b1e07540b784eb09a6172c45981d7081e471491841d782de134c22d41d5910a05bc269884d03ae233c030849503a9075e442884d02de134c0a781d58d46202c3e694f2828f00140a3802f038b13bc0d2c2ab1ffd05de1b4852709d6470c2058ba526f6369c9b68fd51b5105be27588c6829f0dbc656414d8c0e12ea0a2c9f30fd64c720a1c49702da074c22941418cc23d14a9093f2827f008c8ae40d984fa036209cc8a5080e226a09ac51f0c9e2002095c12b07960ed4818412b99ba3362094d2ad197d049e7e98f7b037633b208cc4eb1a9d022e044808b1da9043e1a48cac81ff0114a1740fb8936458a06ec375195a36ec0f2848308024512069c57b0b562f1439c40cb852a16fca7e879c81933e0423540c7942e001a05dc2dd104d02d6169823905c231ea04bd4df0ea5024e06b80bf098d02461e88552810f5194560406b93ba1c42026c1772111010623e847307e900e60cd8242806341846da842920fd00a61138ee8800f001c76080970842021c7ae802900620f347b1806b1ec2109c6b0923b0072013464c83a31bd6008404980410e02467c07e92351d3e02d406487070f6e11840488f6509aa123204bc04d193200c41d18deb004200a40438f5d079a3d8c04980410e0e1edc03595291ec1021e0488f6500620e8c6f5804d1932008401480071d8201ac7b08bb3096a11447b1846f07ae3da40e28f17010e1c046db86031ac21fcc22b8d3b0e3646aa043cdeb01223d9425a804d193201ac7b08331005200c401083a308a23d8c1eb8f69038a3c5c0038ec10b3e1e348cf8355084210a46b0941d01fa04540438b00812300c41d1804d193200a40358f6107aa0f3c7b18f5d0126031a018c0071d8200c40358f6101223d740268c9901f614ec2978f66812300a419a85cc80f3520c91e404d8052107c03c8f65009a3d8c014806b1ec237ac7ae802d06620ee421184b506aa1e2c3c887890f924b8c30d809107be3da402284e90a7617ca048cdeb1eba01ac7b0804d1ec6108c03c8f65096a0ee4048879914c102467ae806b1ec201347b180791eca0ee42118029273e1bdc2f98a6280f300a42cf8534809b1294014c0071d8204d47af80071d82167c7298029099a3d9c7b2840901fa074c6b083ef009900a664c80291ca63d7c0038ec1099a3d9c7b281390a9a01e486f81da80f337ac010806b1ec23d7c23380791ec6024c02085810e0d01e600380911d8100a672980071d8200a4018cf6321c23d9a014c42100d63d847af80071d82109c2118d611eba00e491d923501fa046474f80290126326451584cd1ec900a62418deb016601ac7b08f5f08ce001c76084cd1ece3d9409c8a2b1932076c010804106320bd437f400780d63d847b3800708ce11847af8f630052541c7ae4029805201ac7b0800708ce3d7c2308f6308d23dac0188f651bd601e464c802104561c043c684b50662100c1aa40799ece00a40358f61000e119c7af84611ec611a47b580311eca37ac1ec91731eba12d403c8143165e2c6c0879101002e4b647b48a73092a037203ccdeb1eca12d40358f611ca602cc96d80cb1ac100c67b2859f07460e2c64c91731eba0efc7b48de3272d001e0148f65000e3dac018838b193201e40a781e71ac101e60038f6b00523d94018838b1932183c0038f6b00523d9401883a3074e0efc7af810f1ed100c60038f6b00f23d6c09580291eca3d9c6f5859f00623264010808f045604a43808705044608a491687471e9e441c09382df027e358429e8e9f040a3d8c07f8ca910563d72018c0071ed601e47ad80291eca3d9c0358f611bd6167c5d980310176088c7a791070c4a04fc78b8e9f016a03fc04b95c922e63da47ae859106622c0413d87930e51025e6f58f67000e3dac2cf80791eb6441c09f8e9f01fe02d40a18e53025600a47b28f63029e33a46b084cd1eba034c7af40319ece11fc0148f65029237ac5d98097011202547b18d611e9e00c493a92b315f604fc7b48af722e6115478b85b325b63d7490e8591102e12d445c40bb9ece001c7b5847f00f23d6c0148f651bd6167c05d80ff1d3e04fc04140bb825646e491687a10e82049c6b092130f1e2c0c2458b190a763d3c7b192d125660f947b480bb1eb9049e0958deb0212053c5dd848b029a07bc7a782ff0481001e03c8f5b025637ac11880071eba049c6b080270112053c0a081290c4505060038f5d00523d947b383a3028232641da8b931ebd05061d180070acd049e0038f5d00523d94093823d0b3e0f1c1da8f631ebe112430e412780f23d6c118812b1bd6049c64c8021011e04a68f1822a824f001c7ae80791eb608c40148f651ece167c5d981271ec611c4415844907ca26342a784a0824f04ac2cf80970a7a553c58187b701fa16345f740d387a64b6a065c4291655001e0358f6100523d9403c8f5b025608c405b8c991bd6001c0f38d61011210a41fd91b8800f00a47b280791eb604ac11880b7193237ac25a83491ece001c04b8089012a3d8c6b08f4f00624acc57d8f6901761e2c3ca920b1ebe0f6456b8c631e2e16cc26592928177))) (q (ReplayFast.packedGroup 6 0x202c404881321561f740ff81e5042e05dc4df86dc842f4ef44ac41ff859a07fc4c88177144d07fe16681ff02ee0a4450841ff8522263a0dbc0df080206da0f2c64b06a6469c13e8a268313095c6ff417784ae22ea088c5ff1429019628a81890c9a07bc350811103ca07fc24a81f710161f8c10b85290b1e45740c78ba51bbe166c03283490e1e05dc6ea421783120794294811103de163c3508d9122b907fe0f2818903de1a84155929a838b071410941e580c2193424a811103de236c896944100c207dc40a87871c7a563a088c1890222163c0f2806103ee202c0ff8845042e13cc8298944842f414c48e41ff83de1a8402888410dca308a0f2c1890c9a1a84614818f0c021a9440587e30b360d2416f870e8313145408881ef03120b4c16781e5144e134484d41e58a2a06241698a4b0d4e1be43e341898312125437c864d2259062601786f90c9a07bc3008005225a0b4c84f8a55234e291a088c0fd00c2547c16b864d00c2125489686a5101620543c3944102224ae2028c05100c2192c24a81ff03120b5c184418983fe07940c7805100c2125410b891905a608e40fb81891015085e325806104aa145c47788db181e07da0ffc05100c21a840ff88e303ee145c40987dd062a219c2a041ff80c2192c28f88ef05aa2152028c4211c9250dc02888e512f2085c02d84210d260c343c188a10fbd01463278421286e39240f2818f0d261b243ef87871016014448d877f03ee23da028c69300a207fc0e68d6504722814a0881f713ad05ee360817a82cf059c45341918dca064204ac0190caa162c0ef831a811f023c04a8cbc86ab01d430a8b970e99011e3a5917b008d0c6e18d863a86871afc91793850c790896112818a865f23442fb88ce843b0874593430f87ae3b3a10ec47b16e2182c88441838b4e47a20b6c7fb0aa60272020c0410ce9050e0e991a1043903fe07f84d3008a1a84643814302da060c866898b04962114433864917b1060e2698c8703060ae42908197033e46520c1c143119d05b664385d709a6137c4538143119a0dbc86484ad0956135a0a1c0ff0286163c022822d2259050e0a1821101fe011436286a5267e05b41978882828715cc322821104aa4af40c140ff861e0d5428880ff09a60d0c02288b1028650ba187c30f068603fc3f3838c86ab03fc269830f06860d543f3898b280d0d5607f84d30686262c28888ae82870d2438740ff8a2222ac07f830f0a16134c3508e3b0a06195c1b593e1028503fe567804501fe12cca1740ff949a15cc1a186c3008a365c35280ff218a202c1a4818f0fea18ba1a1c51310990c3e187942709ba134c37c8511126622b219cc2a52a2a0002065c22f01950cce0cd8268866308e44d443199196211c49b887283870c641988ebf03863b1a198c1b9036a3b5218cceb91d6e06f475e4315906e21540a5885c82230b4c326875f0222537a189c69922c90c0e06e91dc85eb148483284ca85c7192c3f1835323590b7e06e84fa8593474ca7142c384921ae214ac70909da1b7c29091c70e1e39a408c834517360de4109939d0d16221c9578b3712550a4e8e18fff0e1e099c37742918d8e1354181427d8fc645242cd427b8c1a499c689874f0479090635188130fba150488687610cd2199c9f7853e828f1b7c0a3423d8c5a112a119d3950aa908ae1198bf884530ce421840d984e2001205ec0bd01b1089e28785008447161c71840098cda002210fc03b19e500ae015842a840b13c401142018d6e0a94316800083630b740d841f7892a1a92069c6b30d32194439f80d283cf07fc42f887a83af0d84937416d8d4a202c3e6957f225904e60dd8006820f15740f540e184ae09ac18b8c290d82186430b859d0b4a066c0cb9193086e041c6b580e1058e55d4061845d21a20d0c31c40e18c322e2c61481970d82095c13583170c2e464c2d2819b020e35ac84b869d013e008c8f082f314be038428184f901aa3f72083cc290c32065c5c5825704d60c5c36086172326425c2ce850309f2169c2d2869d0336027c08381390686006ca4480c323c20b2c31a8a5e827318645c58c29032e1b0412b826b062e167430b809f0b4e16940cd9193212e13e42818107089e1a740118b2d176e11743368e3305b20b0c4b88e0921660d62083c25704d61b0434e8c29172e531c89a8201018649542f7927b1c4629ec09c8f7c813f520c011824303de4c4c97c95a704ae1b0418b827116e6020c054809f03ae0b1416582830502376430c82511852063c02e8397020e10849c082c92152005c348856f1742079c2c1863d070e235c0fb816d26f61e5c50684fd19fd07de46b8349022610f426284d30d46202c3f18597119d079e00b93f91a1211642938112820f008c12181ef04ae4be498983170106027c0eb8dd90c32094405482c5050209c45b98c29072e064c14182cb020e2ebc0ed80f5072e005c20b88b3062a343c10f40319c6a36d47898e8d00622ef20edc6c12a8205c20ebc0230486080c614413585ae04d20eac2a50d360954a49874b24562ce20b7c50d05ee17d20a3c6e11381040e6528fe081bb037427788d681bb134c0b78147119e053c0ea884d0d46204c3ee880b0f9a03746dd9091020622cc212892883ab051c85688ce828f134c0b781d70d46202c3e681d5028e076c4d580df25910796210810483b7) (q (ReplayFast.packedGroup 6 0x2349f6409d84aa0c24011809c814300ec15281a10c32088a039c047009200eca4982550046064c03981db2a82466c367800b1d0246a4588916b283a485c08e407384aa0c240048023124a01cc04ed2c704fe0b641528b1d09f6134c7e6912504a217a446b808b8cbe45d2039c2a5163a13ec6b9865b00120954aba800b00d63f349b485c90097152c05c4049808e00242d081970b4e52c42f2827f0092339c5f1800b1c51012602385a10012169ca58827f0bca065c12a80492336087c0054049808e168400485a7296209fc00b8049001611e41584049a272168400485a72962011c13f819b0b520a94a498255232613e406187fb275a3bd421a90c71685011ea4982550e96011c34e87e5035609a4103804b0092044c0c185a1075e1c2c2af404b83561a74a49874b0012095410380490306140c27c8fa32029012612a8e29036d011e12a804705360a5c8be9594808f011c30b82550091011e12a804700931a6c14e917d1a51011e12a8269290609548be94930012008c588916b008e091c3f94047a92627243a58333131a01d402a86d7200a332c1da90150ab613ea018c4950e31002601880490096022c19a8009292601cc9d182550046495401d804681170cd4004949300e64e8c1a482550046003c98f855315b62c9c03f808122d60a8414d85db166a0a9473c83830a0613e4ab285c121121254a398ab91f221eac55d4073a746095401186bf0e960b24150916b00e5012e0188009066a4e8c12a80230116012c05f931f15b61a448b5800a81171a142b7868b00620124a498009066a4e8c1a4825500464c7c2a992e1009645ac2e385e30af6160ca1f800f184a044caa084d9054a134c27d931304a234e432d929d0e2e13fc0c7807b0d4e202c3f1859721ce022c1169230811731e462d810d108d01ee15288d6809300c400a804900974c7c04080d680934c7c004833527460954011916b054206ac1ce4009809600242c5931f03c62442004c04b0d820cd49d180230092003caa1807b0a6639e498f8009161501eeaa1800f066a160c2be8387282e4a7a025c6c1066a4e8c12a8023009601ec0248c912886030c0778691261e45742d0894e80f701ec98f847d066a29741ce407ba61e0382025c335261e1b049d182550046012c165826b22ba28d44f5818f007605c408980c309b21a44269856f04a2235c11693e7119d012e9878335274607740118049001e0cd4011915d146a455414881130702149c1b240498d8209548cd80479a524572018c0310032005c12a833f00260cf4023800b18860e7c03f804b2a7e0d0434d8049013a3bb427c40498062095419e804700160dd41a0404780620cfc009801704aa008c024807b008e0d04621953f06ea330203dc33d002e0954141828106821b043be91a902a22c443b888ed025a1ba45a3823480630de4152808b01c200c403d837904fe0a949d1839d09f213ec174945e811700c4011916b073101ee03d8081073101ee1bc8b1b00f600c401182a501c20be2018d3a304aa2b6c1cc839d270e002c040803101c617542e38da080630e640408adb00160de415293a309f213ec01882e919bd00c61bc82a509f20e6422f808100fe2b6c0059387073a517458d93a304aa008c13882a10baa178c0d580a1212e0c245ae919d04a20a7c92380370062059407e80d51fb63f246bf8b6d197900c6098808b0062035411892451bf901ee152802326460272039c3890d7e01cc158807b050223b43be92c70ee204b433986e886f32c6c1bc804b00fe0e621bcc39d19821d2c9d18255222e171c2ea8b7b21862e3c3f243758d36174430b4369a2fe55ba1add3fd1711032617b87c501910516322866102890d66209819486af0894a44430985da425a181c1930356077c97240c78552143406342fd96ee090a147c2fd226500ae9c3804b0146029c80892db1b0e4014a498e071ffa0a3c01542d5834e21e2148c20b273901be1b7806f033e065c06e92d484fb3d143f687f10fea20c48b6412b81ba205a093d1c31ffe099c176826d03260c0a07cc0f901ee005c040888c811f1fa409388a702560ed46f892c48117023c0458d58842f1afc33e86850e9a4a9c02285e715a627d2102c2ab000d07fe329841111fa18e2080c349020107961e088a683a3081499641b7802e33bc5d241918c9e26c209ed2bd2649044632b86bf1c11013e350802f0422013c088819100c1013e03289a9027a04440db8061114e145c32585290bfe0d3c27384850d4a202c40987a70fba10cc2a1804f0292048a09ec065000a07444cb40958d1612b4255809507e204f400d41d1805e018410881110d4206462948190822300140888aaf036e27bc37c88a70bfe272a088c1b7114e074437c811083a307440028a9283a307942ff81d083cb06dc45341d183a21be40f28a3083a306dc017827d149e00140178a47234e17fc45341b7805e07fc10b8a4b000a0194353880b101242ac14881b712e607444ba41b78f9a0014108802f05aa273c0db935313fd0b563e68211005e07444e89353036e2802148c21703fe09f6002802f1482074455741b797aa06dc8484217842e01820ffc06103fe085e01786a1034907fe30086a50df2079440490ab00ca28f400281ff005e08440bb8005005e26f436e41ffa77a255a0f2c005042200bc03282cd0d4a) (ReplayFast.packedGroup 6 0x2dec977839321a100ee12e826a80630d841b9925d04d500965ba86090062009401d8473008e1dca01dc57b0c1200c4a5880cf008e4014111802500960fe2018c0250c122fec2bd869d072617845bd803121a24eba018ce27004b009430493e10af61a742f393410076503401883d5079a4404a55953d0e623bac9b292791f3626d201dd3e1007500c630490110af6179c9f0940d00aa0f3c01840558c12402c9f0857b2a7a16ac7fe93650da2108c7cd82e5155100c6304910111ad009601280310af60ae43048223296240140238003009718242d4804b201611e4249404b8c120e8c2da8db90f36446c12f860917f6464c94a8271016202fc0618e65239e3aa2023c6090ca2097c13540318c1200942bd82b917f61a741c985e116f64342012c57b057218249f083a30b1e1a7480e85e72682033c1ca83930062332c8088465008e40541e7953d16c63ff49b28419004a3e6c3d9900a808f03fc01dd0e9182900c61ea83cd202a2d8c07f4009914e01ac02a804b008e458401d8009004600c49b488dd16261c8412180d506cd00c6018916100e601ac152803b001201ec30c80090076011c0358073006201ec8b082a500aa01d40c784d300462374045847304a22ca415281a324f6235c32a86a301aa072203dc5a50ca2237493d9340806345840398055008e0a9401d84f90a42132425584ad21a237cc011806b007600248b082a50c2a015404684d3006201ec35188150f0e202c3f18885011e0ea404e82dd10a902760118e3d056e2242047c08d22c22214011806b0076002446e807300aa011c5b982a509f21bcc269803100f61a8c40a87870a4213242568271050209fc7ea81c7023a4b1424c8e3d15010236011805509a645841528047006201ec35188150f0e202c3f1803b09f2148426484ad095601d4039818f00d6012c004818d11a243446f982d90c2a23749b4864310ca43eca2d889080f701ec8b040758d0201d2045c5e50d1601d618e84f880e74584152813e80d745841528023264501568b082a500464c8c8b0803b054a011c02a806b19c61bdc281406b807600242dd9161054a186401d800900461c8412180d51755015601d80090b764584152802300aa1864390824301aa2eac6594055874e0eac01d80090b76458415280230c321c8412180d51971012e01d8009109e23ec47c804b074e2782025c6cf0d0e4584152803b099213e2023d161054a13ec01d9161054a011c26d80091832278460883a50ea230b2023d161054a008c023805502d2136c9cc804a80ab011c01d800922c24df45cb8a7b054a127c2dd80230c321694704404b807600240ad8eef1df21d441d28f04808f458415284fa807700ec03980090d3a011c8b0828526fe4bba01dc0730012012c01d8b7500aa012a01dc03b00ab0a9430c403b80761a74a4982550e960cec14c81b71b3a006a025c07300ea002434e9493008e09542d1826b050a52c42f485832486012c3fd847300aa39448f4813e809701cc004804704aa524c03a869d0b460cec1358285296201ac09f803b23d20e047e6865b009613ea035c68b04aa01aa03ac69d2926095415281d522021d2c25e8b4b0d2101ce987825504da09540398613292616b43a6804722c20a2419d82810046002401d91e90702149c03a81931f9a196c8ca804b0dc901d601d8613292616b43a6802304862c1c9ce8ba504522f6c09d87fb088e112417383210afe03fc2e94073a92601cc023930f22c20a140118a35048601d42d08c8480eb01cc8b0825504da524c023930f050a085c5f88289032e05c2039c6170b4e34a2035d15304d9012618a806524bd011e9be8047054a524c004802300921a0433e869d05060a1c314806b00ea01cc3fd808b16e6023a045c02303d615849d58f0680e7011c152802300120124340869d05060a1c03586290cfe524c1a484d309f213ec0458073020e153405c4073831e095413888d700e6103c11688990326447c5ef892501f245541018a808117134c0c7834911ae28fc039c551119d01ae0cd85a9008e0a94024869d0c520a1c141867d29260024011824300e61fec0358c651c12127a039c047054a012434e86290cfa524c00484f9098213ec84c804ba6d2012a035c00900461fec5c0809d011d012602382a529260954024862900d61684046827f00e601ac0cb80232926011c02482a50c52022c2d4834900121a1c60e817109f2140c06187fb088a11240908b811a8a235c48595131085023602482550119027624a88d68117168401d8255011602368be82a08117065c152825504fe425c039c2170d2101ae02382a5009218a401d9493001209540118355067647a41c0806b241a10d43fd84bd160e443c6b88691124a18dc1598347013e094a035c2550092011c152835523d200ec19d83810a4e01d431494930012008c035840b03424e74583818104522da43fd84470ba60bf407f87e880d709541aa91e900760cec1c0852700ea064c184865b232a35c449284d309f60d0c9b482a1039e0b6463088d7011618f2024c03b008e0a94a498255009201ac2d18b3880d70124023803b054a0024a49825504e202840f78193061201cca8b920d066e5504062826509b2108432d8435221613ec04e9575011a01ac27f85c904a207ca046c77b05621d643bc894b23b2117c23c8add2612)))) (q (q (ReplayFast.packedGroup 6 0x1a4c06c806103ee20340e280a1025602fc00694dd22220b7448240bf992e537448a408f83ee151c40a404980c2125400680d90b1e01944bb8a270092170a006c00d009e019404786f90d8607dc40680d90d26072c0bf408f8e660034027849501b244b2006c60103b607dc12e8c0f017e069404781db03ee2024855880b0f9a097428785111526028457986530a4a1b7416c93ad058a037c07681e30a1242d4200800d08b107764ea80e3149d076e0d281d58d4a20342c780051142036434994dd225a143c54941a5817e1a842c781d5034a056a0eac1cb0b1e228405f80a109d607dc12e880b0fc609b4338870e839f228447741cb8256028205fc1c50b1e02840da8d65025602fa0e2c1c50396216c28e88e88397018424a80d90b1e103c89641c580c207dc40580d9121650aa0bfcb6129ba2642071c50f11dd03667c886c101b207dc40587e304aa125407186c50b1e1a848ae818f174a3ab461b859511a215bc34e937081b31a84155948301b22552071c6c50b1e1a84050812b02fe013c24a81f710161f8c07182df052505fe05084eb036a18040bf41b5814213ac17a417f814204ac362858f00221a9440587e3052604149ce8d6511b50366300858f04e203640ad802f00c206d4352880b102a1f8c3c381cb038a22842cd81cf03aa0d4c5728a4702fe0c1a0ead09b019a0c1c52741cf84e226fc1a98b8483971804138802f00c2013c2c786a510161f8c0ad81b501b2071c0e5858f0d42180406c827102b600bc02780610a4a1a9440587e310121d940da81c7039e0bdc15587db04d6005c12682771bbe08340e98128839f09c417b81cf05563cc20e7c271039726fc5c281c98c96284a0dac60104e200bc0d486a104e2063c38f824d0d4a20243b282f704ee068c0da8d491f524ccc6d741c789d60682035c529025639a48ee80190b1601aa0dbc0151bf106ae1768d4683431c3c8e38345042610e44dc8dc0833b0114542408b81162a6a0c6c1931559060e53d83f7114d05c685680a082830bcc85440a1801200aa046c8850142235c050808d025607dc40a87870282319c57c888e8283125c2b2814928ae225a050d30f011b018446b918b118d01ae0be831a808f279c479926112b100ae0ad86050056011c04680230d42229c30b82b9089e092c12186a10b4e5244352881110121d54855806b014208e49de895c8143169c0c781cb007e0aac1bf406b8d4a203412582b9033e065c84b869312fe247c09a944b148d011e302802b02b60ae40cb819f031e0234328857d0496008c350869316c63624a6583490d4a20248558047148e25fc0f3891f0a52030409640478afa067c0cb90970d7e2d8c1bd86910046090c0358239008d01ae4ae93f30cbe53fc60a95331c4100ae0c6817102b60ae4046824b0d4206ac01580a10c2d00ae0cf86510afa229c5b18c3f005601ac585819d18ba0502050c15b011a092c0c681ab0046090c0c181710572067c32888a70b4e113c0d08b2106fe16dc62e855d05ee266c18280a08343056c04682b9089e169c0b881a1114d06ae0ad818d02e20ae40cf808d0d42229c24f806b0b4e185c22781a1972e28e2035c8a716c62c2c035418d82b605c4125808d031a0ae20c1c17102b60ae4046824b030606360cf893904d5060e01188a7149e1394351880b0f76008c4539119148d05fe11c899682e31a8418b415b919e0014350861900c2229c2ff80230d4a202c3f1815b055647cca41834b0c9626f47f8415b914e233c2ff86a510161eec00286a10c32008c1be815b06a22a4a0adc5ff0d4a202c3f186a10c960d3c834859b1ffa063c38f825704f226fc81341518d1e0c2205ac2e1016a356c0fe41418f023e8c1d983cb198502e63288233017104fe34c86df040104ee30686510b5504c636e90f10ad504be2fb8140825b15f432891f90635044e2be8651165a53fc18d81d72b01043e12e8a95058e03b40414057a1fe010c24e805680030024000410d80062342083c1e7021e44b207cc8df1259038e028923681c3018446740bf82fa041205cd5332ae102c63308ac881433f9c45384911fca0e941d58feb15aa32fa04ec5250139027e3608e9b031502763608c34811f03fc139408d804600243b5408b89ba0902042c1a7040900ee01d896c80f74ddc5274075810e138ca5140738a261f7a035c02b13910176486864911b1015628586f9186a05fa025c57b0736179a023c2ab1f6900ee3248a2e8007000c8b7800880632e5ca4985b08007000c24a86a100121824012c4f718ce0caa001c00305b215ec34e849500121824012827f28c6179a001c69d092a002430480030d9a08ac3a6400384960ae401d8009004a18249f08b5504aa1a748c9800305460954350879f11de236c5ed82c71c6600c46df80848077002430493e116aa065c2bd869d0c86514493781d70d7e1cfc00d89dd0e7a030c9d6819c800709548c9800927c215ec34e85250eb6030c97090d1198e4db419f80028063531c719402596ea15ec30480312a7a2d8c01d94870b561b4417286d50d9a009424a93e1008e06ac0018395281a178402e804b00aa0a2c135405d872600dc995801b091e103202ac6d1164a0c9c99e8bc6800718245b1857b00064d02025c12f00ba3eac7c58faf1f6e35bc21486271551011e304857b006216ac3668b750d3a) (q (ReplayFast.packedGroup 6 0x1a9440490ab00ba4d4c7c7404780d21be4022804700ea023c397912d1c8a26c203ac04700ba01a4027824b008a1a9440888090fe21d9403a89b300f607a44ae4075808a01d451786fb13f101d635288110fe21be43248075225901ee7a2895280eb3d147c74047809e092c023805d00d201140c586a5101601d48a0818b04ae1b140228f4b04fa269c55f40758df21a4c3ef89a7010d011e02e80690df201143498aaf0d4a202c40887f1011e062c02387ff29461f7c4648579120d0176a8f803b80d2013c01d86430cae01d4022912d0df205c45fa403b8076013c034805d0a16092c3b5945111de01d6027806904964474027824b0ff10176285824b01421dac0fb880b0d2604ac2958ef700ea021c32394a315f200bc4d3805c8077013c12580a10ed607dc40a878710161a84034869300f6023409586f90dca4abc46d87df010e191c01d93c71c7a23a2046c07b009e092c03486a10ed61b94a2892af11b62fd4477407b809e0ae4125807b011a53443a78122811b01a403d804f0496062c350808d00fe2c4437284a2811b01a403d804f02e2092c15c81ed001a01b403486f9031603f43b581f710161f3435086930dca090ca2886d70fbe23b43d18f230ef2426c1b692e90eb101ee02781710572028403480450d420dac4cc91a100f638243a690a507da278203dc76b03ee202c125818b0d2605c437c87f501424f841b58e23080201ec3ef88150f0e023432388851c7a218a046c0a127c2092c350864910c24f8433085d91c1101ee362897d0c5625a2034c04500f6023c034808d28a23f2c04d408d809e148c05093e1092e2efc095808c81770114478409b8ff244b2034c04f00f6023c04d8045014200340349451225a0ae40cb86a510161f3487982572886037c8a080bb05ae42dc4cb40bba16e24c2034c6e30cae148c1b58b17092e01a45a8856900fa0a9a04dc0a11f9604ac485408f8496013a03dc04f0496013c02286a502e201ec4d98ab7011e5144553851b225a0b3c3e38a2e811f013c0b8808f014101ee0278171014201ec047d1e727c2023620080450d4a202c3e6819d044e1ffa03dc04f02e2149402286a510161f34a288c1b225a01ec0b08a751556140203dc04f008a1a9440490ab10161fd43b58f9104aa45b40864073a86e44b2032c1190141018628c84a9021612e2027c005119d010652b8005059a44b45508ab2805f138c35388130fba202c3e687bb05d50096656836b0c0900360cf82b8800b00340028025005e1a3c0208dc102090106020818f009d0106032804103ee0094006880b0fc6125432581010b35013e923802e808300940178005001a084404a8060805f00942c786a1005e056c0278c0b00c100be8b0802500ca192c24a81f710161f8c050802f2a3e0014082818f0b360d2492881690b2a15d42bb856f21f60e8c12a88090f8642ac13891bb098e3a1c36784d30d221a7414389891d8a1b6406584ce805f14a48dd91c2804b18040208025005e00144f28a4705c24cfa020c025001a08440178177004a00bc35080730c021a9440587e3008101ce4428601004a00bc52782cd0d261a944068d2a804b547c350802503ee202c3f184950082019600288b280834c9c0e44025800a2a4c00281f7004a097460d8c0e804b0094a8f9074804b07dc40686931a55003e0a58c26800b001412a81f710161f8c24a813d11a60284095800d000a07dc40587e3092a163c350800f0c220234032804103c200941a48073080231c4050812b000a07dc40490ab10161f343dd876f0fc61254006865b00f64ddc04785710362287a047c5930d861402039c00d0cb6001412a81f710161f8c24a86390ade4af42cb40258b1e184435f8073004a148c24b8676804b04ac0124073825654b404740418cb6163c30880410d7e04ac6b48bc30c7a15bc039808f811e1b9427b82bb07e9023e24b83f903a6054a039c65b069210fc5a7859680cb196c2c78611008204ac3f1952b2c024a140a180650e2e4a74159818f013613dc24b83f9069210fc2cb856f16d1019632d952b250a050c095858f0c2201040c681af2c0218cc31a82e7105a13dc0398c84808304ac9c8835d00ca13dc020408d8d7e04ac3788049854632d2007c6bf014204ac00282550d3a160c3488049001e004c2574049801a028400282550cb61a742c186bf0d220c0ca8f80490a46019400d80c31aae00342c180a1092e1a84a8f812b22ba01cc20081f710161f34485850080e7196c5b482091c39019624b8523082638fa024c6bf000a095434e85830d22003432d86a11c1201245ee8141182d012635f800d0cb61a8470480a1000a160c297812b03ee13dc0aa808c801b145405d807300ca14ec024864d014204ac05f800d01b2023c0718a20817f02fc05d80d90b1e072c0ee40bf80e6019429d8048817701cc032853b000a0122039c97f01b201cc16e86010d4a20543c380d5060d01ce006896c8093012403980bb03ee20543c3880b0c02095405f8a4f05c6291a05fc601001a02fc17182bc817f220450d40bb801a163c0e380a080e71804350858f02b6302c0ea40498092018406c858f014207140da812b002204149ce8181017e01cc32580ba80e707dc405869300e502ee006858f0c86193464b89950c76258432f80ba817f02840e2812b0b1e02fc32580f8817f) (ReplayFast.packedGroup 6 0x28402786510afa0ae4009852508ea00340cb801706b20dac0ff80fb021e030200bc04f0056028415c800f023e004c0cb8525002e1ed494a4017801e013c01581710afa19440018cad0d4a202c3e6801700fe2614200801d01be2ff454985110a0d0076015804f001e047c00982b90a4a1d6a00bc02b009e003c08f82b9002614943ad802b001e013c08f82b900261494006806d03f2434465686a5101242ac0768083082a005a009c00f0056013c009865101420ae4269806b2149004e007802b009e1a9c40587bb00264cd412b8171155e2024855880d004a50d2009c02b009e1a9c40490ab00260074012c401002f29f460a4013809e2e2c001800f0056047c353880b0f76004c32880a1057215f48be83a30c36001400b937708020d240168195182a26145b1928505ce117c03687a50852108c6bc8d631b4a06ec8978c4c803b1a84007802b009e15f43288003004a00bca4193ad0622044400e402f805e003a012c00f004a00be077800f0056013c05082b90ca2095c5c5819702e22ffc55789810d490096015804f0572003c08f857d0ca2000c08e811b0a5600dc036807f275a12c416c8cad267d005e350800f0056013c08f82b90afa194400186bf26ee0d2465686a510161f345fe80df002e1b9468f8025023600dc036807d00fe095ca4193ad130a530c14180f2804b347c328857d003b1afc12b9483275a465c14192cd12c61a4200bc00f0056013c08f842d290a000c007802b0026013c32880a1057215f4350811f023a046c369852b006e01b4a35811300fe0afc4c284170d3e1da2009c02b0142013c15c800f023e15f4328800302f24cf424089850106487c20080ad18061cf465686a510161f3400994b917f9004e01580a1009e0ae4007811f0d42090c23a933d02f215f43288083015a487c6018003130a1cf465686a5101a105c12b842d002e004c0398401286a2aba007c02f003a092c012951f0ff2003a017c02f004a07dc12a86c3181d00be012801d049600bca8f81f7102a1e1c01d87351a5a035494c403b804a0074125951f11b6003e00e800d005e04140cb80a1001e3b74817400f800600ac012801d0ca215f40178105032e092c00782ef1245003e007802f003a092c012849517ea026a007c003003a0094017824b03ee204c3ee849501420e8c3618735001e193c0458aa4801f23a400789a8803b00740178025092a07dc40a8787008e0014a1b802b0076011451f912c808b001402290e6803b011c002802503ee202c349805100c2007472487de803b000c01280570d421844017810504aa028401586bf0caa0194a7481e105e6007485a867f0b12347410c8d6907f101860178a3e80af01440238005005e00940fb880b0d26439c51f87de80a300bc0028f08808f547c012403b800a00ec02881f5132624b47e88a42805f023c0158653014204ac01281f704aa000c027857d0572065c491890b181d0096050802b01c219442be8057004a011c095924d00c200bc45e404781c2092c012804700d217ec03a8bf51b5501d6070824b004a00ac02b804700d217ec32886bf179a142c6d540699a361bec69640478056000c07082b90496015c01285fb032e00342be86510d7e1a8412b8047003601cc03486e300f60b64981865f00ea305203dd3ad083a03d2039c19704ae1a7c470404781c20ae40cb800d005615f400186bf0d42005c0399097008e50c2039c0251b8e3a443e340699b8e202c3498061005e34bc5579587133d00be01788c680c3371c0158155128d009602b80e1005615f432880a100060184095924d004a1a940348155128501a655a802f157d01860018aa500c2038415c818f049600ac2be865100061a4c0c880691d2201cc16b810680e7000c4a6406980c2000c07080a10d26053c352880d026a2532030c0e10496000c4d8405781c2092c001805713620384125800300ae0ae40c7806114b200ac2be8651000602d43bf81910f0a2a9440680250d49018600189f680bb26c411c8a5880af0384001802b0cc61a84042805701c2092c4ae823913b5015e07082b9031e21e42fd8ef0808f099c83c404597ba0b6499f403b800a39240394003809e00ac32880a100061a84937834929ce319c353880b0f764ddc45e40038056194405081d724de092c15c93e1025a00340cb800301720d2400d860929ce1a8401d84750dc61e7c0788045229e011c3f94045805602849f086510b06075c18d926f04960ae4096800d032e006c35086bf000600ec07890b508ea35443718bcd0c12539c21b806100d2015c02e804480d311d46a886e30aae463402240618d4200ac23a879f0692092c023c179010626dc26986930d4e202c3dd93771a5e1f7c4cf82d7008d01160229177065101760b1855707f90116a699481077602bc4e6403b8ca2075c155943080570174027824b009e00ec0b8803b005604ac034806117ea0114a288daa80eb1a7c9604061809e0ae402291331035011e25b893c8077013c12580690076011c030818b2281018603a8047809e011c03480a101fe4f8437c88fe80770284034807b031600ec027804705fe4f8405d80450d4a202c3dd808d05ae267c03089a8811b251c268893c80f7017403486f9008a01d489686a510161dbc324896d0c3e51b203ac03b05fe01a403a8a2721da13445104075808a))) (q (ReplayFast.packedGroup 6 0x2bfc09281371ff6404c80c90091dbe0f7c23480b7199101ce006932d0b6a06cc003800b001253dc1ad807280f316d40d9800900f201ec29785b5036601ca03dc081001224d403d4081800e002c7f994f70b72020403d40798b6a002c03c8675010711fc7f740798b6a01e433a40818016002449a83db1fe101ee00383db07ba40642dc81bf199901ce97e800680d7008c01f82f680ab01247f340539fe2068c0dc81bd06463cc43128fa8803f01147f5400b801a014c28686e105b20c9c012800b064a02a459f801f10ea54b4063958125f9007e00680530dc20b6419383250152002c59f80251f2e14340d9834c8017003402986e105b20c94005805500464cb42778009003e14b436b832701520914107826e803f00340298023265a1b8416c832700aa143419280a904d609bc341825b244a49f400f824507ce2b646c74055801a014c37082d9064e055c01183250152020c02a83910fb6091202ac00d00a61b8416c8327064a02a4122800d00a6008c99687db04d61a0c56c83e724f9014e01294830351011e006803f252a18340264009a9060034029800900d618b49d8804700aa271400381a71925014e0238055001200fc0d4404780aa0024023948305ed011e006800900d61b7c039917f0c4a01ec02384ed197e0c8c5b98053008a01247f28af51fcd011e00686b90d3232fc7f6804703ca3f9c2a98fe480f7003436f84f11a6d002600686df22be13c4004407380d601ec0cd807280f7003403986df17da42ec135868f0d06455c35c84f106fa3f9453888ce80e703547d4406b801a1b7c03584f11a4501ae88a8023001206a400680090dbe01cc34c86b909da04fc172911500460bdc0308daf00d617540d68b732b420b02039c009004644540d4802300c2002488a82f7271101ae65f8f3103823ea2030c001256d01365b185ed031500fe1bb800c807b070c8d08c788063003c40c84c4801f003436980310d6a1a0435e8529001e148499681690d32090c0008709006a4e641978ed4806b003499680d4806300343698d37007a00d4018807d23422862018c035098e0034294932d009a1fe401880d50a4e1c2451f803d174e00fc01a852102d21b4c18985f10a1642a48af8a1927620c640c78096809b00d4263868f095a12ac0d5403d806a2864006932d0a5200d496c86d300620c4c01e83a10102131c34586d500c21a3c989821d095a457c0d5806b05f603540d48fbc807b00d426384ad0d1e4b640d5800d265a148401a852703061f6404990df16e603540744035801a1aac29480310e121b4c18986cf097e024458f800f22a600d41364031800200c201ac0bd276600f2018c00d0da61ae434084c7001a013436a86d30d7219fc01885210a4e00d40a6809102cd013600686d300020d8a01ec00d265a090c01e400f962a003a012d30f0019003e0068527147e131c369932d004a0cbc0078ba722e60ad4133930f0099009600683130491003e006930f001a003c263832f0a424cb42938a3f02d20d240d98001031a0d7c4dc92a1003601341f1954924d21f645b98173108e036c0b9884903de031407b8a8111760094425404d801a063c290852f098e4cb40b4850b0d9e0d2403988bb1ae21aac026888f118221c4461812f118901ce006932d02d20bdc85081a9222654dc4604035801a1c2424f400f9cfe131c2628521163a127c00684c5006a1b4c0078073058501d68359081008e33da039c00d0d321aac2a98166801f003435a8699001d01b60959187000209aa035c257226a005464880f4802b0054131913702fa312c07a4069a3421fca032c2571aba14e2030c08100fe039a02ac1d10019010635f940d02f500de2f88037001a1a648a18055001a4c3c006806100ca17c401b86992a92010423993d90bd21a143884041801a010403080650a5217c401b8699228601a44108ea3036e11243de4069801a018403285f1006e1a642f285eb035a49fc8b44065806e003434c85f10d16519c84b86d12a9201a2020c0610be2003401b869900820f841e683130da20194345909700d317942f590d9044654cc2398b4280cb010401b800d07c20f342f883130da60194239806880cb01041f0800d006e0c4c3698061079a4cb42f88699228604ac3ec835f00ca0bec2fa85830be249ec034ce5127b1019601b800d008217c41f082a52201010602084710be2003401b86992286438a020d5490be2003401b869922e6450c11a8041051a149c22390db02d1010602080230be2003401b869922864e62020d1731902010477d40618be2003401b869922860dc44d0405786e24a0202ac36f1a4900de468803706de0cba028c3ad114d013e1d588a680930ec44534047876a229a022c3bd114d01061db88a680770f1445340378bfa229a017c3c3114d00b61e388a68057262c0d040258bee051200fc091061d00762be813a802f007c34640138d123712007c16d114d000e0018054801b000c46b400581622b1a001c08f002e003c00289f1002e000c0028ac7002e003400286fb1451003ea8f8017001e22840098495001a001450381cf00822872007c005002e000c350861100261254007802b0d7e194c29590cf003a090c02d8e091c763f7c2a59558803b12543508bcd0091005e001802b05720034328857d032e248a009c04f02e2003a006c00f0056) (q (ReplayFast.packedGroup 6 0x41c44381570071018e213801680b30d7c00483a107a20464080400782c6001a028c0c9000d00ee1338006805b024c003401f811a001a009c02500d5002600480a1000100260128007002600242ae8167029a0f54080808d029e012c2958a25035a19cc2c380f28027007c00484d302920034058802d0026142c294852b022e009403993ad023e2284543803b0fbe01443c1812502d2030464180ba80a322848db4013804a004a025c0c7173d00ee06280cd28a5004e00981ad22fe2ab2009c0070012003403980b1005a486c01d80130266042c02840139bc20034080804b016219cc06380130bce113441082af0241012e0008009018e160c2f5800d016200b401d83dd000e01cc90d80508077001c04680c7031600fc09a92af0b0618c4497402d801a040405880c7005a009409c815504ae2d1409e92f701de08fa016c00700120034080814b0162031c0128073011a012c016803b05da43fc0c681ad00a30444178403b800e02c4063868f04ce00ec9d0814b00c500ee012803b116900b6344802d02c1012e62c95571d1d00b63b482b0803f002400681010002001c012857b018e034c339892f01ee45fc1e78b668037031c2c1831e8013031c07080cb029600940588009031a06b400f85830bd600b400d803b87260002016c19918e5006e0128009018e038406580b1003e05542c1818d2aca00b408086d3232a43fc0ac801b0002030c6ab8384803f009406380e1019600240c681ad029602c400f807302021b2c36886730bd2004c2f382ed068209b4196807b022a3552016c0c701c2032c058810100121b4c0a780ab00ce4bdc0904009818e038406580090202441405886d3014a13140b68d7300b204ac1cc92db105600b200fc0cb01621b4c08d4009805e031c0708009019602c402586f9029200ec4cf82d3003e2aca01dc0c701c2002406580b10076009437c81491116031c070804b00a22c144ae405184720c343c1942b0179012e36986cb0da2031c086857b02d6075c86880810eb500ee06380e10196009437c8149155e1a5c01d89ed1352031c07080cb23d61f4432f8abd0096021a01dc0c701c2032c0474009804a031c07080cb0d9600ec9ef847308de00242f4403b804a031c07092cf0136032c039803f01aa05bc0288fbf00763ee20b7ccb91fae0f247ef416d814a1314a67811500b105ae04b8762828f001c0c1809307f1018e0318824817b016c4f892fb017903fe5538661154903660078c0680e7041403940a997d60062040c0c322a101d606380a925dd006600c8011010101460a384d501fd012606c8006805b01d40168ceb00a233f2016c02d009241c20b4c3310615039e1ef83dd01cd04fe23d80af801e0e8457f84ab0985010641c82e1015d002e005804080bb002c02e400d827e003204ec09d0019027e04f800c82cf002c3104165862600320b1c33900190586005817a81a7034c006415b84f600320acc16f0019051e0a3800c82af0a540064155801605da02cc00d001601620a9c23d0019016e005805a829f002c402414d801607aa0a5c00b257d0516005931281cb002c07240cd8016033204cc00b0131035600580d480bf002c02f414180164be209ec00b232d04ee0058c768273002c0c440a5814a003209ac00b08d504be0059498825b002c45d412980164ff2092c00b1381048e0058bac823f002c7c8411d8016314208dc00b1b4504665cd800c822738e40064111801606a2087c00b26650436a9a800c8217002ca974107aa2a0032082c00b0f89040600592cc81ff002c4df40fba8ce003207cc00b28fd03de9ed800c81e74f6400640f195be0032073d1090019038e278800c81c31ad400640d98d5e0032065c6df00190326354800c818f1a6400640c58016293a060c00b148102fe00582f6817b002c52b40bb8016294205cc00b05f502de005816a816b002c0b240b1801605a2057c00b107902b60058a588153181c00640a18c16003204dc00b0485025e306800c81271acc0064091801625fa047c00b14a90236358800c811713b4006408580160562041c00b27310206168822480f70b441ab4079a34230a2039c00b172101a600580250311007600685ed003a510a02ac00b030d014e16a88d0809f002c0128275060a21a2022c00d09de000600080068073002c6288300805f002c44b40238016276a00fd42b085d002e00682a9000d002600681b30e221a2c9ec4007801a4c3c137800d000e007c8bf80090a1a182c3e280c900d1001e003800980122342003c00d003e002c305836900a6001a00fc36900d6002c0308cbf0046001c00f8fe502522dcc9898feb263e015200fc01f00d6002c0308cbf0046013c022802f1fce3fac7f88b730baa04e47d4401f801601ac0308cbf0072007c7f340398366001c035800b00c232fc01180491fd62dcc094401f8aa654fc00f8fe4801300240358061004616d40d98007001601cc7f985b91fe2184c6d78039025101ce2da807308fa19d2039c00b00c232fc2da8fe700920b9c7f54009801a16d40058079265a002433a93fd010500260068079265a16d40d9800700160024039952d00f60d6c23d8537220a3fcc7f68fe915fe049476b822f0b7211a47f280b71fe20f7c65f407b80f201cc2da81b3000e002c80d85b91fde00340d98007045e54b499693fd05f6) (ReplayFast.packedGroup 6 0x200140508002800b23440038025000a00ba003c32f000e0002002c00510f1001e04b8002800b004c0d382e127e61b6c41786790fdd000e012800322f209849d68111003d000e012800300d254cc08880bf000a001c0e980cf042a07ec4324007800600940348111017e00148bf8070800b009404d818d0359000e0128003000a044400c8c28800b000c0878003000a00940428007065e014c7b840078006003401280850282051429b821a800b17b404d4003804a002400b803f1852000c16c93ad17b600148aa800701de003c0058173234201fc053806500220034025809901060f741e98de51e15004600b800305b22f6c6148007275a00148aa800901de002c0b991a100fe01941978014800f005c614800305b22f6c00291550012004433f800700360cbc2978014803719fc003868b18521b042c285831b1e45640c581730015004600b8c2900060b645ed800522aa00fc0048011175e06142978015065e329406385eb07ba059200acfe11f0e3a2c0278f108023005c614800305b22f6c0029155275a00240058173234201f407a400b804a0102002cc2905b22f6c0e693ad031e095c01f80250bda0354005867f02d6328c00287ad0275001600280ef0046003c74887bf196e0242005c03f275a037c5ed86c1000e004400787bf001602042be85af0441002e01f817d04ae1eb40f84003802e30a401f8009004a002c0828129002a000c063801d2aca15ec9f085e70b3219cc0b9801b01a2213200ec00d004a04a412b8505002a329400680250252095c2828105003a19cc09680d51fc1007600680c7001200f42f38583003a399c041401d800a22f446388cf026222ca001c025001604a433a8003065e234401282d500263e22001c005004a002c0948675020a005400b8257007e007416594ff01be000c0ad86f910ed000e61485ed001216640b98003109a2ebc0264003800a037c36085a9013e000c43b401d9852065c2f68257007e00945e59133004e0072005c0171852095c01f802505e22f6c8d0803300fe002c94280210bda04ec1478027822630541b0841680432f6c197941723fe412a005c2f118524684053807f0066074c5ed803f001a002c0258021282e0f4c03b8aed1165005e0048025022202fc178802903a6005c00680211c1e39ac6c98fbf0166009c084808900be2baa010c52f1f7a06f47b7400b818e01840128d0127c201d4115800b072a0d0436880e6802f00940298025017e04447b88f51065e17b406a4009804a002400b80150e9e570c6148b6702220cbc16d4017804a005c08880bf05e1005e642803b0012009401f813d0266005c05880b5023a038c24e9198802f0094642803b027a04cc00480ef002e01fc0af8105250a14c40548047065e423c00988d0802f00140128c85007604f409980df007e063c00480b7013a054c01082f117b6073410580d500460314056850f002e4752011c00505c221bc43688510d2e0b4c8604021804a04a490b401f81b603ac0a095fb05e100560128015017d00660128055026900560828078802301340ba8948801f22f4002c001000a037400784c4800b00440028681008a0382002c025005a003c00084c5003e0044265896706e200146149097002a44dc00c80ed0171007e000802d001e00aa002c025003e14ec01080450002001438780b08043007c29d852f0002007c05f811101ba003ca9b80232a6e003c00880e1208e1a0401b84c2803f000401081250232008409285210062007c045802280630084092808b0a420004015c0050995008e1f184ca80430044010800101ba003c26584c507c603ea010c0210046022c00485210022158c09f800100da055c00281230146051a011c021017e011406c8009020214bc05784048043007c2978011000203c4022806d144e02fc0d9802b282223d47b7401f80221484045856c8023008400f802500620044065852f013600d4074402180021b4c00f802106e206348ca40218da6007c265401180460004024801f002202bc012814500fe06cc0658101024e0082011c00100921b4c00f8011015e11bc734807f0046010c12c803907fd0086041803c80231b4c00f80210046004412c84cb0073032c297809b000201bc02483d304da035420581028047000403786d3003e132c4dc80568043000409580250da6012402886d1003e049c728802102a21312010c01103262a74a9981df09c1004e012801310f1005e00980250045004e017937510ca00e42fb80170cc2004c32a88d28027069c17082710cc219a42da81b31ee2021400980bf020a3d6415681430476329c6f7802123fa2b9c0f086ff02ba1bb40ec4039802e233c33080390bda26ca01cd3af0336219200bc017012e000200bc8cf0d2a15c400b824f04e247f4442815510c9005e401876717c10016095837106be0dbc1a4800900b200e4080873d01ca02c40958005026e01ec01540058202441405891dd01fa04ac0a78009021604bc11b8063000a005c06a8d8101fd005e65d8fdd1fb2005c6be40058a22040411b812f001e131425680d7220a02c400480e9000a019c02e8d8101f2313c06f898304490016002809500b5019e288800f0c962ee43f087cb0fae0482031c101220a02c407e814f1a0a421c6d9908b00c641f201cc00f098a1a0409580090196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43234 : (runProg 6 (evenMask 217) (s43234,get4 s43234 0) p43234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h87 h90 h94 h107 h109 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z4880 u12 12) u56 56) u76 76) u109 109) u120 120)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u47 := (R u63 (R u45 (R u43 Z2413 43) 45) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43234 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7750 u28 28),(R u1 Z5 1)⟩,⟨Z1102,Z5511,Z1102,Z1102⟩,⟨Z1871,Z6576,Z1871,Z1871⟩,⟨(R u20 Z2681 20),(R (R Z7132 u28 28) u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4820 u12 12) u76 76),(R Z7843 u47 47),(R u71 Z331 71)⟩,⟨Z1373,Z5696,Z1373,Z1373⟩,⟨Z2024,(R Z6790 u47 47),Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z7281,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,Z4966,Z654,Z654⟩,⟨Z1608,Z6004,Z1608,Z1608⟩,⟨(R (R (R u45 (R Z2316 u41 41) 45) u47 47) u61 61),Z6880,(R (R (R u45 (R Z2316 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2316 u41 41) 45) u47 47) u61 61)⟩,⟨Z3352,Z7474,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z847 65),Z5247,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z6300,Z1761,Z1761⟩,⟨(R u121 Z2542 121),(R Z6996 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7625,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7771,(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R (R Z5548 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z6656,Z1924,Z1924⟩,⟨Z2729,(R Z7157 u74 74),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4843 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R (R Z5740 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2078,Z6813,Z2078,Z2078⟩,⟨Z3071,Z7332,Z3071,Z3071⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4991,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1652,Z6068,Z1652,Z1652⟩,⟨(R u126 Z2386 126),(R Z6896 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z7503,Z3412,Z3412⟩⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6372,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2596,Z7021,Z2596,Z2596⟩,⟨Z3661,(R Z7657 u47 47),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4740 u12 12) u76 76),(R Z7791 u47 47),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5601,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z1959,Z6712,Z1959,Z1959⟩,⟨Z2771,Z7193,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4883 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R (R Z5847 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2173,(R Z6840 u28 28),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5036,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z6160 u47 47) u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6925,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3469,Z7559,Z3469,Z3469⟩⟩,⟨⟨(R u20 Z982 20),Z5424,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1833,Z6448,Z1833,Z1833⟩,⟨(R Z2634 u59 59),(R Z7053 u74 74),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3713,Z7704,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4779 u12 12) u76 76),Z7817,Z289⟩,⟨(R u121 Z1277 121),Z5653,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1981 7),(R (R Z6745 u47 47) u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z7252 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u45 Z606 45),Z4927,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u63 Z1560 63),Z5930,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2253,Z6858,Z2253,Z2253⟩,⟨(R u126 Z3303 126),(R Z7451 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z800,Z5224,Z800,Z800⟩,⟨Z1741,Z6232,Z1741,Z1741⟩,⟨Z2500,(R Z6961 u28 28),Z2500,Z2500⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z1058,Z5459,Z1058,Z1058⟩,⟨Z1855,Z6509,Z1855,Z1855⟩,⟨Z2658,(R Z7077 u74 74),Z2658,Z2658⟩,⟨Z3775,(R Z7730 u47 47),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R (R Z7756 u28 28) u47 47),(R u1 Z16 1)⟩,⟨Z1108,Z5517,Z1108,Z1108⟩,⟨(R u45 Z1885 45),(R Z6592 u47 47),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2695,(R Z7137 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4826 u12 12) u76 76),(R Z7849 u47 47),(R u7 Z336 7)⟩,⟨Z1377,Z5703,Z1377,Z1377⟩,⟨(R Z2053 u56 56),(R Z6796 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2960 121),Z7288,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z663,Z4972,Z663,Z663⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6020 u47 47),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R Z6884 u74 74),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61)⟩,⟨Z3372,Z7482,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6316,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z7001,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7632,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z7775,(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6668,Z1931,Z1931⟩,⟨Z2738,(R Z7165 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4847 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1433 90),Z5748,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2082 u120 120),Z6817,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3104,(R Z7360 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z710 7),Z5002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u94 94),(R Z6092 u47 47),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2393 126),(R Z6900 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3420,Z7515,Z3420,Z3420⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5295 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1821,(R Z6392 u47 47),Z1821,Z1821⟩,⟨Z2605,Z7029,Z2605,Z2605⟩,⟨Z3675,(R Z7688 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4746 u12 12) u76 76),(R Z7795 u47 47),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5606,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z1963,Z6718,Z1963,Z1963⟩,⟨(R u62 Z2781 62),(R Z7199 u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4887 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1497 u94 94),(R (R Z5857 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z6845 u28 28) u47 47),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7429,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z758,Z5045,Z758,Z758⟩,⟨Z1712,Z6180,Z1712,Z1712⟩,⟨Z2485,Z6933,Z2485,Z2485⟩,⟨Z3475,Z7569,Z3475,Z3475⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5428 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1837,Z6460,Z1837,Z1837⟩,⟨Z2643,(R Z7059 u74 74),Z2643,Z2643⟩,⟨Z3729,Z7710,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4800 u12 12) u76 76),Z7823,(R Z294 u69 69)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5665,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u7 Z1993 7),Z6750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2843 63),(R Z7262 u47 47),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4934 u56 56) u120 120),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u63 Z1571 63),Z5956,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2268 u12 12),Z6865,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z7459,Z3318,Z3318⟩⟩,⟨⟨(R Z807 u76 76),Z5230,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1749,Z6248,Z1749,Z1749⟩,⟨Z2504,Z6971,Z2504,Z2504⟩,⟨Z3575,(R Z7595 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5470 u56 56) u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1859,(R Z6524 u47 47),Z1859,Z1859⟩,⟨Z2662,(R Z7096 u74 74),Z2662,Z2662⟩,⟨Z3783,(R Z7735 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R Z7761 u28 28),(R u65 Z22 65)⟩,⟨Z1118,Z5532,Z1118,Z1118⟩,⟨Z1900,Z6616,Z1900,Z1900⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7144 u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4832 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z5713,Z1384,Z1384⟩,⟨Z2057,Z6802,Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u122 122),Z7294,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z667,Z4977,Z667,Z667⟩,⟨Z1638,Z6036,Z1638,Z1638⟩,⟨(R u62 (R u45 Z2356 45) 62),(R Z6888 u74 74),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,⟨Z3378,(R Z7486 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u20 Z877 20),Z5261,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1792,Z6332,Z1792,Z1792⟩,⟨Z2576,(R Z7006 u47 47),Z2576,Z2576⟩,⟨Z3637,Z7639,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,Z7780,(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),(R (R Z5584 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1949,Z6684,Z1949,Z1949⟩,⟨Z2749,(R Z7169 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z387,(R (R Z4855 u12 12) u76 76),Z387,Z387⟩,⟨Z1455,Z5772,Z1455,Z1455⟩,⟨Z2136,Z6831,Z2136,Z2136⟩,⟨Z3116,(R Z7392 u47 47),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5009 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6112 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6913,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5304 u56 56) u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1825,(R Z6409 u28 28),Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R Z7034 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,(R Z7692 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4769 u12 12) u76 76),Z7801,Z267⟩,⟨(R u57 Z1253 57),Z5632,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1969,Z6726,Z1969,Z1969⟩,⟨(R u126 Z2803 126),Z7216,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u43 Z506 43),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u62 Z1510 62),(R (R Z5866 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R u43 (R Z2212 u41 41) 43) u47 47) u59 59),Z6849,(R (R (R u43 (R Z2212 u41 41) 43) u47 47) u59 59),(R (R (R u43 (R Z2212 u41 41) 43) u47 47) u59 59)⟩,⟨(R u126 Z3201 126),Z7439,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z782,Z5052,Z782,Z782⟩,⟨Z1726,(R Z6196 u28 28),Z1726,Z1726⟩,⟨Z2489,Z6939,Z2489,Z2489⟩,⟨Z3505,Z7579,Z3505,Z3505⟩⟩,⟨⟨Z1032,Z5433,Z1032,Z1032⟩,⟨Z1847,Z6476,Z1847,Z1847⟩,⟨Z2647,(R Z7064 u74 74),Z2647,Z2647⟩,⟨Z3738,(R Z7715 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4806 u12 12) u76 76),(R Z7827 u47 47),(R Z298 u69 69)⟩,⟨Z1341,(R (R Z5669 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u71 Z2012 71),(R Z6761 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2874 u87 87) u120 120),Z7267,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z637,Z4955,Z637,Z637⟩,⟨Z1582,Z5972,Z1582,Z1582⟩,⟨Z2285,Z6869,Z2285,Z2285⟩,⟨Z3322,(R Z7465 u47 47),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z814 1),Z5235,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,Z6264,Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6983,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7603,Z3593,Z3593⟩⟩,⟨⟨Z1077,(R (R Z5496 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1863,(R Z6548 u28 28),Z1863,Z1863⟩,⟨Z2666,(R Z7107 u74 74),Z2666,Z2666⟩,⟨Z3789,(R Z7739 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R (R Z7766 u28 28) u47 47),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),Z5538,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1920 u69 69),Z6640,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7152 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4836 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,Z5734,Z1389,Z1389⟩,⟨Z2069,(R Z6808 u28 28),Z2069,Z2069⟩,⟨(R u121 Z3046 121),Z7302,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z693,Z4984,Z693,Z693⟩,⟨Z1642,Z6052,Z1642,Z1642⟩,⟨(R u62 Z2364 62),(R Z6892 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R u90 Z907 90),Z5266,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6356,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2585,Z7014,Z2585,Z2585⟩,⟨Z3645,(R (R Z7649 u28 28) u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4736 u12 12) u76 76),Z7787,(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),Z5594,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1953,Z6696,Z1953,Z1953⟩,⟨Z2766,Z7179,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4862 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u61 61),Z5784,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2159 u41 41),Z6835,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R Z3120 u122 122),Z7400,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),Z5016,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z6128 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6919,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3443,Z7537,Z3443,Z3443⟩⟩,⟨⟨(R u20 Z974 20),Z5418,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1829,Z6428,Z1829,Z1829⟩,⟨Z2620,(R Z7038 u74 74),Z2620,Z2620⟩,⟨Z3707,Z7700,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4773 u12 12) u76 76),Z7810,(R Z271 u5 5)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5644 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1974,(R Z6733 u74 74),Z1974,Z1974⟩,⟨(R u126 Z2816 126),Z7236,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4923,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1553,Z5898,Z1553,Z1553⟩,⟨(R u43 Z2245 43),Z6854,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R Z7445 u28 28),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z788,Z5212,Z788,Z788⟩,⟨Z1736,Z6212,Z1736,Z1736⟩,⟨Z2495,Z6944,Z2495,Z2495⟩,⟨Z3519,Z7586,Z3519,Z3519⟩⟩,⟨⟨(R Z1047 u5 5),Z5439,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1851,Z6492,Z1851,Z1851⟩,⟨Z2652,(R Z7073 u74 74),Z2652,Z2652⟩,⟨Z3759,(R Z7724 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),(R Z7837 u47 47),(R u7 Z316 7)⟩,⟨Z1368,Z5691,Z1368,Z1368⟩,⟨(R u71 Z2019 71),Z6780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4961,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1603 u87 87) u127 127),Z5988,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6876,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3337,Z7470,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z830 1),Z5241,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1757,(R Z6284 u47 47),Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z6987,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩,⟨⟨Z1082,(R (R Z5503 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1867,(R (R Z6560 u28 28) u47 47),Z1867,Z1867⟩,⟨Z2674,(R Z7123 u74 74),Z2674,Z2674⟩,⟨Z3823,(R Z7744 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R (R Z7751 u28 28) u47 47),(R u1 Z6 1)⟩,⟨Z1103,Z5514,Z1103,Z1103⟩,⟨(R u45 Z1873 45),Z6580,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u20 Z2682 20),(R (R Z7133 u28 28) u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z4822 u12 12) u76 76),Z7844,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1374,(R (R Z5699 u56 56) u120 120),Z1374,Z1374⟩,⟨Z2030,Z6791,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7283,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z655,Z4967,Z655,Z655⟩,⟨Z1609,Z6008,Z1609,Z1609⟩,⟨(R (R (R u45 (R Z2318 u41 41) 45) u47 47) u61 61),(R Z6881 u47 47),(R (R (R u45 (R Z2318 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2318 u41 41) 45) u47 47) u61 61)⟩,⟨Z3353,Z7475,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z849 65),Z5248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,Z6304,Z1762,Z1762⟩,⟨(R u121 Z2544 121),(R Z6997 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7627 u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,Z7772,(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5549,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,Z6660,Z1925,Z1925⟩,⟨Z2731,(R Z7158 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4844 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1421 90),Z5741,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2079 u120 120),Z6814,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3092 u59 59) u64 64),(R Z7357 u28 28),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4992,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1653 u94 94),Z6076,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6897 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z7508,Z3413,Z3413⟩⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨Z1818,Z6376,Z1818,Z1818⟩,⟨Z2598,Z7025,Z2598,Z2598⟩,⟨Z3663,Z7667,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4741 u12 12) u76 76),Z7792,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5602,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z1960,(R Z6713 u74 74),Z1960,Z1960⟩,⟨Z2772,Z7195,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4884 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5848,Z1487,Z1487⟩,⟨(R Z2183 u122 122),(R Z6841 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),Z7414,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z6168 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2480 u64 64),Z6927,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3470,Z7562,Z3470,Z3470⟩⟩,⟨⟨(R u20 Z983 20),Z5425,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1834,Z6449,Z1834,Z1834⟩,⟨(R Z2635 u59 59),(R Z7054 u74 74),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3716,Z7705,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4780 u12 12) u76 76),Z7819,Z290⟩,⟨(R u121 Z1279 121),Z5656,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1984 7),(R Z6746 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2837,(R (R Z7254 u28 28) u47 47),Z2837,Z2837⟩⟩,⟨⟨(R u45 Z609 45),Z4930,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1564,Z5934,Z1564,Z1564⟩,⟨Z2254,Z6859,Z2254,Z2254⟩,⟨(R u126 Z3306 126),Z7455,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z804,Z5225,Z804,Z804⟩,⟨Z1743,Z6236,Z1743,Z1743⟩,⟨Z2501,Z6966,Z2501,Z2501⟩,⟨Z3550,(R Z7592 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z1067,Z5460,Z1067,Z1067⟩,⟨Z1856,Z6512,Z1856,Z1856⟩,⟨Z2659,(R Z7078 u74 74),Z2659,Z2659⟩,⟨Z3776,Z7732,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7757 u28 28),(R u1 Z17 1)⟩,⟨Z1109,(R (R Z5518 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u45 Z1888 45),Z6596,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨Z2700,(R Z7140 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4827 u12 12) u76 76),(R Z7850 u47 47),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z5705 u56 56) u120 120),Z1378,Z1378⟩,⟨(R Z2054 u56 56),Z6797,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),(R Z7290 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z664,Z4973,Z664,Z664⟩,⟨(R (R Z1631 u28 28) u64 64),Z6024,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2348,(R Z6885 u74 74),Z2348,Z2348⟩,⟨Z3373,(R Z7483 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5255 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u43 Z1770 43),Z6320,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u121 Z2551 121),Z7003,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,(R Z7633 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7777,(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z5577,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,Z6672,Z1937,Z1937⟩,⟨(R Z2740 u61 61),(R Z7166 u74 74),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4849 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5750 u56 56) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2117 121),Z6825,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3106,Z7366,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z713 7),Z5005,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u94 94),Z6100,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2394 126),Z6909,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨Z958,Z5299,Z958,Z958⟩,⟨Z1822,Z6400,Z1822,Z1822⟩,⟨(R Z2607 u122 122),(R Z7031 u47 47),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3677,(R Z7689 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4747 u12 12) u76 76),Z7796,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5610,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1965,Z6720,Z1965,Z1965⟩,⟨(R u62 Z2789 62),Z7200,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4889 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1498 u94 94),(R (R Z5860 u56 56) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6846 u28 28),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 Z3195 126),Z7435,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z774,Z5047,Z774,Z774⟩,⟨Z1713,Z6184,Z1713,Z1713⟩,⟨Z2486,Z6935,Z2486,Z2486⟩,⟨Z3500,Z7572,Z3500,Z3500⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5429,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1838,Z6464,Z1838,Z1838⟩,⟨Z2644,(R Z7060 u74 74),Z2644,Z2644⟩,⟨Z3733,Z7712,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4801 u12 12) u76 76),(R Z7824 u47 47),(R Z295 u69 69)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5666,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u7 Z1996 7),Z6751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u56 56),Z7263,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R u63 Z1572 63),(R Z5960 u74 74),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2279,(R Z6866 u47 47),Z2279,Z2279⟩,⟨Z3319,Z7462,Z3319,Z3319⟩⟩,⟨⟨(R Z809 u76 76),Z5231,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨Z2505,Z6973,Z2505,Z2505⟩,⟨Z3579,(R Z7596 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z1074 u69 69),Z5488,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1860,Z6532,Z1860,Z1860⟩,⟨Z2663,(R (R Z7097 u28 28) u74 74),Z2663,Z2663⟩,⟨Z3784,(R Z7736 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R Z7763 u28 28) u47 47),(R u65 Z23 65)⟩,⟨Z1121,Z5535,Z1121,Z1121⟩,⟨Z1903,(R Z6620 u47 47),Z1903,Z1903⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7146 u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4833 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1386,(R (R Z5714 u56 56) u120 120),Z1386,Z1386⟩,⟨Z2058,Z6804,Z2058,Z2058⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7298,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z669,Z4979,Z669,Z669⟩,⟨Z1639,Z6040,Z1639,Z1639⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z6889 u74 74),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,⟨Z3380,Z7488,Z3380,Z3380⟩⟩,⟨⟨(R u90 Z895 90),Z5262,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1794,(R Z6340 u47 47),Z1794,Z1794⟩,⟨Z2581,Z7007,Z2581,Z2581⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,Z7781,(R u65 Z64 65)⟩,⟨Z1182,Z5587,Z1182,Z1182⟩,⟨Z1950,Z6685,Z1950,Z1950⟩,⟨Z2758,(R (R Z7170 u47 47) u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,(R (R Z5776 u56 56) u120 120),Z1459,Z1459⟩,⟨Z2147,Z6832,Z2147,Z2147⟩,⟨Z3117,Z7393,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z733 71),Z5010,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z6116 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6914 u47 47),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5307 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1826,(R Z6412 u28 28),Z1826,Z1826⟩,⟨(R Z2612 u122 122),(R Z7035 u47 47),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3692,(R Z7693 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4770 u12 12) u76 76),Z7804,(R Z268 u5 5)⟩,⟨(R u57 Z1254 57),Z5634,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1971,Z6727,Z1971,Z1971⟩,⟨(R u126 Z2806 126),(R Z7217 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 Z1515 62),(R (R Z5869 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2242,Z6851,Z2242,Z2242⟩,⟨(R u126 Z3202 126),Z7440,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z783 u12 12),Z5208,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z6200,Z1729,Z1729⟩,⟨Z2490,Z6940,Z2490,Z2490⟩,⟨Z3509,Z7581,Z3509,Z3509⟩⟩,⟨⟨Z1038,Z5436,Z1038,Z1038⟩,⟨Z1848,(R Z6484 u47 47),Z1848,Z1848⟩,⟨Z2648,(R (R Z7065 u47 47) u74 74),Z2648,Z2648⟩,⟨Z3739,Z7716,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4807 u12 12) u76 76),Z7828,(R u7 Z305 7)⟩,⟨Z1353,Z5670,Z1353,Z1353⟩,⟨(R u71 Z2013 71),Z6762,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z7268,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z646 u69 69),Z4956,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1591,Z5976,Z1591,Z1591⟩,⟨(R Z2289 u107 107),Z6870,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3325,Z7466,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z817 1),Z5236,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1754,Z6268,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z6984,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z7604,Z3595,Z3595⟩⟩,⟨⟨Z1078,Z5497,Z1078,Z1078⟩,⟨Z1864,(R Z6549 u28 28),Z1864,Z1864⟩,⟨Z2668,(R Z7120 u74 74),Z2668,Z2668⟩,⟨Z3801,(R Z7740 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3873,(R (R Z7767 u28 28) u47 47),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1127 u94 94),(R (R Z5539 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z6644 u47 47),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2719,(R Z7153 u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4838 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R (R Z5735 u56 56) u120 120),Z1390,Z1390⟩,⟨Z2071,Z6809,Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z7303,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4985,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1649,Z6056,Z1649,Z1649⟩,⟨(R u62 Z2365 62),(R Z6893 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z7497,Z3386,Z3386⟩⟩,⟨⟨(R u90 Z908 90),Z5272,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1814 u67 67),Z6360,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2586,Z7016,Z2586,Z2586⟩,⟨Z3647,(R Z7650 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4737 u12 12) u76 76),(R Z7788 u47 47),(R u65 Z71 65)⟩,⟨(R u20 Z1199 20),(R (R Z5595 u56 56) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1954,(R Z6704 u47 47),Z1954,Z1954⟩,⟨Z2767,Z7183,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4864 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),(R (R Z5786 u56 56) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2163,(R Z6836 u47 47),Z2163,Z2163⟩,⟨(R Z3121 u122 122),(R Z7408 u47 47),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z5017,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z6136 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6921,Z2454,Z2454⟩,⟨Z3445,Z7538,Z3445,Z3445⟩⟩,⟨⟨(R u20 Z976 20),Z5419,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,⟨Z2623,(R Z7048 u74 74),Z2623,Z2623⟩,⟨Z3708,Z7701,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z286,(R (R Z4774 u12 12) u76 76),(R Z7812 u47 47),Z286⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5647 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1975,(R Z6735 u74 74),Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z7243,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4924,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1554,Z5906,Z1554,Z1554⟩,⟨(R u43 Z2247 43),Z6855,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7446 u28 28),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z794,Z5215,Z794,Z794⟩,⟨Z1738,Z6216,Z1738,Z1738⟩,⟨Z2497,Z6950,Z2497,Z2497⟩,⟨Z3521,(R Z7588 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z1049 u5 5),(R (R Z5440 u56 56) u120 120),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1852,(R Z6496 u28 28),Z1852,Z1852⟩,⟨Z2655,(R Z7074 u74 74),Z2655,Z2655⟩,⟨Z3760,Z7725,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4813 u12 12) u76 76),Z7838,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1369,Z5693,Z1369,Z1369⟩,⟨(R u71 Z2021 71),Z6782,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 (R Z2948 u41 41) 57) u59 59) u61 61),(R Z7275 u47 47),(R (R (R u57 (R Z2948 u41 41) 57) u59 59) u61 61),(R (R (R u57 (R Z2948 u41 41) 57) u59 59) u61 61)⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z4962,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5992 u28 28),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6877,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3339,(R Z7471 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z6288,Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7616,Z3610,Z3610⟩⟩,⟨⟨Z1088,(R (R Z5506 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1868,(R Z6564 u28 28),Z1868,Z1868⟩,⟨(R u20 Z2675 20),(R Z7124 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3824,(R (R Z7745 u28 28) u47 47),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R Z7752 u28 28),(R u1 Z7 1)⟩,⟨Z1105,Z5515,Z1105,Z1105⟩,⟨(R u45 Z1876 45),Z6584,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u20 Z2686 20),(R (R (R Z7134 u28 28) u47 47) u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z334,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R Z7846 u47 47),Z334⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨Z2041,Z6793,Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z7285,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z656,Z4968,Z656,Z656⟩,⟨Z1614,Z6012,Z1614,Z1614⟩,⟨(R (R (R u45 Z2319 45) u47 47) u61 61),(R Z6882 u47 47),(R (R (R u45 Z2319 45) u47 47) u61 61),(R (R (R u45 Z2319 45) u47 47) u61 61)⟩,⟨Z3355,Z7479,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z5251,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6308,Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R (R Z6998 u28 28) u47 47),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7628,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7773 u47 47),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1927,(R Z6661 u47 47),Z1927,Z1927⟩,⟨Z2732,(R Z7163 u74 74),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4845 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),(R (R Z5744 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2080 u120 120),(R Z6815 u47 47),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7358 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨Z705,Z4995,Z705,Z705⟩,⟨(R Z1654 u94 94),Z6080,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2390 126),(R (R Z6898 u47 47) u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u20 Z924 20),Z5293,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1819,Z6380,Z1819,Z1819⟩,⟨Z2599,Z7027,Z2599,Z2599⟩,⟨Z3665,Z7671,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4744 u12 12) u76 76),Z7793,(R (R Z189 u67 67) u76 76)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5603,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z1961,Z6715,Z1961,Z1961⟩,⟨(R u62 Z2777 62),Z7197,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4885 u12 12) u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1495 u94 94),(R (R Z5850 u56 56) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6843 u28 28),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u62 Z3192 62),(R Z7420 u47 47),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z751 71),Z5038,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z6172,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2481,Z6928,Z2481,Z2481⟩,⟨Z3471,Z7566,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z986 20),Z5426,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1835,Z6452,Z1835,Z1835⟩,⟨Z2640,(R Z7055 u74 74),Z2640,Z2640⟩,⟨Z3719,Z7707,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),Z7821,Z291⟩,⟨(R u121 Z1280 121),(R (R Z5660 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1987 7),Z6748,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),(R Z7255 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u45 Z615 45),Z4931,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u63 Z1566 63),(R Z5942 u47 47),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2256,Z6861,Z2256,Z2256⟩,⟨(R (R Z3315 u120 120) u127 127),Z7456,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z805 u76 76),Z5228,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,Z6240,Z1744,Z1744⟩,⟨Z2502,Z6967,Z2502,Z2502⟩,⟨Z3572,(R Z7593 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5461 u56 56) u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1857,Z6516,Z1857,Z1857⟩,⟨Z2660,(R (R Z7079 u47 47) u74 74),Z2660,Z2660⟩,⟨Z3778,(R Z7733 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3860,(R Z7759 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1114,Z5519,Z1114,Z1114⟩,⟨(R Z1894 u5 5),Z6597,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2706,(R Z7141 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4828 u12 12) u76 76),Z7851,(R u7 Z338 7)⟩,⟨Z1379,Z5710,Z1379,Z1379⟩,⟨(R Z2055 u56 56),Z6799,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),Z7292,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z665,Z4975,Z665,Z665⟩,⟨(R (R Z1632 u28 28) u64 64),Z6028,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z6886 u74 74),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,⟨Z3375,Z7484,Z3375,Z3375⟩⟩,⟨⟨Z859,Z5256,Z859,Z859⟩,⟨(R u43 Z1773 43),Z6324,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2556,Z7004,Z2556,Z2556⟩,⟨Z3633,Z7634,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,Z7778,(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1942,Z6676,Z1942,Z1942⟩,⟨(R Z2741 u61 61),(R (R Z7167 u47 47) u74 74),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4852 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,Z5768,Z1447,Z1447⟩,⟨(R u121 Z2119 121),(R Z6829 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,Z7375,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z716 7),Z5006,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z6104 u74 74),Z1659,Z1659⟩,⟨(R Z2396 u109 109),Z6911,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5300 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1823,Z6404,Z1823,Z1823⟩,⟨(R Z2608 u122 122),Z7032,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3689,(R Z7690 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),Z7798,(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,Z5613,Z1235,Z1235⟩,⟨Z1966,Z6723,Z1966,Z1966⟩,⟨(R u62 Z2790 62),Z7202,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4890 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u62 Z1504 62),(R (R Z5863 u56 56) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u43 Z2198 43),(R Z6847 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3197 126),Z7437,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5048 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1723,Z6188,Z1723,Z1723⟩,⟨Z2487,Z6937,Z2487,Z2487⟩,⟨Z3501,Z7576,Z3501,Z3501⟩⟩,⟨⟨Z1023,Z5431,Z1023,Z1023⟩,⟨Z1845,Z6468,Z1845,Z1845⟩,⟨Z2645,(R Z7061 u74 74),Z2645,Z2645⟩,⟨Z3735,Z7713,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4802 u12 12) u76 76),Z7825,(R Z296 u69 69)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5667,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u71 Z2007 71),Z6753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7264,Z2863,Z2863⟩⟩,⟨⟨Z628,Z4952,Z628,Z628⟩,⟨Z1574,Z5964,Z1574,Z1574⟩,⟨Z2280,Z6867,Z2280,Z2280⟩,⟨Z3320,Z7463,Z3320,Z3320⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5232 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1751,(R Z6256 u28 28),Z1751,Z1751⟩,⟨Z2506,Z6978,Z2506,Z2506⟩,⟨Z3589,Z7601,Z3589,Z3589⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5491 u56 56) u120 120),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1861,(R Z6536 u28 28),Z1861,Z1861⟩,⟨Z2664,(R Z7103 u74 74),Z2664,Z2664⟩,⟨Z3786,(R Z7737 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7764 u28 28),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),Z5536,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1909,Z6632,Z1909,Z1909⟩,⟨(R Z2716 u84 84),(R Z7147 u74 74),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4834 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,Z5715,Z1387,Z1387⟩,⟨Z2061,Z6805,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7299,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z680,Z4980,Z680,Z680⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨(R u62 Z2360 62),(R Z6890 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩,⟨⟨Z897,Z5264,Z897,Z897⟩,⟨Z1797,Z6348,Z1797,Z1797⟩,⟨Z2582,Z7008,Z2582,Z2582⟩,⟨Z3642,(R Z7645 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7783,(R u65 Z65 65)⟩,⟨(R u20 Z1183 20),Z5588,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z1951,Z6688,Z1951,Z1951⟩,⟨Z2761,(R Z7172 u74 74),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4857 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5780 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2151,Z6833,Z2151,Z2151⟩,⟨(R Z3118 u122 122),Z7394,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z5014,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R Z6120 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6915,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3430,Z7535,Z3430,Z3430⟩⟩,⟨⟨(R u20 Z971 20),Z5308,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨Z2613,Z7036,Z2613,Z2613⟩,⟨Z3694,(R Z7695 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4771 u12 12) u76 76),Z7808,(R Z269 u5 5)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5635 u56 56) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1972,Z6729,Z1972,Z1972⟩,⟨(R u126 Z2807 126),Z7225,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4899 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),Z5878,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u43 Z2243 43),Z6852,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3207 126),Z7442,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z784 u12 12),Z5209,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1734,Z6204,Z1734,Z1734⟩,⟨Z2491,Z6941,Z2491,Z2491⟩,⟨Z3512,Z7584,Z3512,Z3512⟩⟩,⟨⟨(R Z1044 u5 5),Z5437,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1849,Z6488,Z1849,Z1849⟩,⟨Z2649,(R Z7068 u74 74),Z2649,Z2649⟩,⟨Z3756,Z7719,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4808 u12 12) u76 76),(R Z7830 u47 47),(R u7 Z306 7)⟩,⟨Z1358,Z5689,Z1358,Z1358⟩,⟨(R u71 Z2016 71),Z6764,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7269 u47 47),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4959,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1600 u87 87),Z5980,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6874,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3326,Z7468,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z823 1),Z5237,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z6272,Z1755,Z1755⟩,⟨(R u57 Z2515 57),Z6985,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,Z7607,Z3596,Z3596⟩⟩,⟨⟨Z1079,Z5499,Z1079,Z1079⟩,⟨Z1865,(R Z6552 u28 28),Z1865,Z1865⟩,⟨Z2669,(R Z7121 u74 74),Z2669,Z2669⟩,⟨Z3803,(R Z7741 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,(R Z7768 u28 28),Z35⟩,⟨(R Z1128 u94 94),Z5545,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6648,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2722,(R (R Z7155 u47 47) u74 74),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4839 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,Z5736,Z1391,Z1391⟩,⟨Z2074,Z6810,Z2074,Z2074⟩,⟨(R u121 Z3059 121),Z7305,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4987,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1650,Z6060,Z1650,Z1650⟩,⟨(R u62 Z2367 62),(R Z6894 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,Z7499,Z3388,Z3388⟩⟩,⟨⟨Z909,Z5273,Z909,Z909⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6364 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2590,Z7017,Z2590,Z2590⟩,⟨Z3649,Z7654,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4738 u12 12) u76 76),Z7789,(R Z87 u74 74)⟩,⟨(R Z1206 u56 56),Z5596,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1955,(R Z6705 u47 47),Z1955,Z1955⟩,⟨Z2769,(R Z7185 u47 47),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R (R Z5840 u56 56) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2164,Z6837,Z2164,Z2164⟩,⟨(R Z3123 u122 122),Z7409,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5018 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z6144 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6923,Z2472,Z2472⟩,⟨Z3446,Z7548,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z977 20),Z5420,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1831,(R Z6440 u47 47),Z1831,Z1831⟩,⟨Z2625,(R (R Z7050 u47 47) u74 74),Z2625,Z2625⟩,⟨Z3710,(R Z7702 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4777 u12 12) u76 76),Z7813,Z287⟩,⟨(R u121 Z1274 121),Z5648,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1976,(R Z6737 u74 74),Z1976,Z1976⟩,⟨(R Z2821 u120 120),(R Z7245 u47 47),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4925,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u63 Z1557 63),Z5910,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u43 Z2248 43),Z6856,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R Z7448 u28 28),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z798,(R (R Z5219 u56 56) u120 120),Z798,Z798⟩,⟨Z1739,(R Z6224 u47 47),Z1739,Z1739⟩,⟨Z2498,Z6955,Z2498,Z2498⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1054,Z5441,Z1054,Z1054⟩,⟨Z1853,Z6500,Z1853,Z1853⟩,⟨Z2656,(R Z7075 u74 74),Z2656,Z2656⟩,⟨Z3762,(R Z7727 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4814 u12 12) u76 76),(R Z7841 u47 47),(R u71 Z320 71)⟩,⟨Z1370,Z5694,Z1370,Z1370⟩,⟨(R u71 Z2022 71),(R Z6783 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),Z7276,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z652,(R (R Z4963 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1605 u87 87) u127 127),Z5996,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2294 u76 76),(R Z6878 u47 47),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3341,Z7472,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z5243,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,Z6292,Z1759,Z1759⟩,⟨(R u121 Z2538 121),(R Z6989 u47 47),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,Z7619,Z3611,Z3611⟩⟩,⟨⟨Z1098,Z5509,Z1098,Z1098⟩,⟨Z1869,(R Z6568 u28 28),Z1869,Z1869⟩,⟨(R u20 Z2676 20),(R Z7126 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3825,(R Z7746 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨Z1106,Z5516,Z1106,Z1106⟩,⟨(R u45 Z1879 45),Z6588,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2694,(R (R Z7135 u28 28) u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4824 u12 12) u76 76),(R Z7847 u47 47),(R u7 Z335 7)⟩,⟨Z1376,(R (R Z5702 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2052,Z6795,Z2052,Z2052⟩,⟨(R u121 Z2959 121),(R Z7287 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z657,Z4969,Z657,Z657⟩,⟨(R (R Z1628 u28 28) u64 64),Z6016,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u45 (R Z2320 u41 41) 45) u61 61),Z6883,(R (R u45 (R Z2320 u41 41) 45) u61 61),(R (R u45 (R Z2320 u41 41) 45) u61 61)⟩,⟨Z3359,Z7481,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1764,(R Z6312 u28 28),Z1764,Z1764⟩,⟨(R u121 Z2548 121),(R Z6999 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7630 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7774,(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,(R Z6664 u47 47),Z1928,Z1928⟩,⟨Z2735,(R (R Z7164 u47 47) u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,(R (R Z5747 u56 56) u120 120),Z1427,Z1427⟩,⟨(R Z2081 u120 120),Z6816,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R Z7359 u28 28) u47 47),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4999 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u94 94),Z6084,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6899 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,Z7513,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z926 20),Z5294,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,Z6384,Z1820,Z1820⟩,⟨Z2602,(R Z7028 u47 47),Z2602,Z2602⟩,⟨Z3672,Z7683,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4745 u12 12) u76 76),(R Z7794 u47 47),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5605 u56 56) u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z1962,Z6716,Z1962,Z1962⟩,⟨(R u62 Z2780 62),Z7198,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1496 u94 94),(R (R Z5854 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6844 u28 28),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u62 Z3193 62),Z7421,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z754,(R (R Z5039 u56 56) u120 120),Z754,Z754⟩,⟨Z1706,Z6176,Z1706,Z1706⟩,⟨Z2482,Z6932,Z2482,Z2482⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u20 Z989 20),Z5427,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1836,(R Z6456 u28 28),Z1836,Z1836⟩,⟨Z2642,(R Z7057 u74 74),Z2642,Z2642⟩,⟨Z3722,Z7708,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4782 u12 12) u76 76),Z7822,Z293⟩,⟨(R u90 Z1316 90),Z5661,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u7 Z1990 7),Z6749,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2842 63),Z7260,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u45 Z618 45),Z4933,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u63 Z1569 63),Z5950,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2259,Z6864,Z2259,Z2259⟩,⟨Z3317,(R Z7458 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R Z806 u76 76),Z5229,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1746,Z6244,Z1746,Z1746⟩,⟨Z2503,Z6969,Z2503,Z2503⟩,⟨Z3574,(R (R Z7594 u28 28) u47 47),Z3574,Z3574⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5469,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1858,(R Z6521 u47 47),Z1858,Z1858⟩,⟨Z2661,(R Z7080 u74 74),Z2661,Z2661⟩,⟨Z3782,(R Z7734 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R (R Z7760 u28 28) u47 47),(R u65 Z21 65)⟩,⟨Z1115,(R (R Z5529 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1898,Z6600,Z1898,Z1898⟩,⟨(R Z2713 u120 120),(R Z7143 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4831 u12 12) u76 76),(R Z7852 u47 47),(R u7 Z339 7)⟩,⟨Z1381,Z5711,Z1381,Z1381⟩,⟨(R Z2056 u56 56),Z6800,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2963 121),Z7293,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z666,(R (R Z4976 u56 56) u120 120),Z666,Z666⟩,⟨Z1637,(R Z6032 u74 74),Z1637,Z1637⟩,⟨(R u62 (R u45 Z2354 45) 62),(R Z6887 u74 74),(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,⟨Z3376,Z7485,Z3376,Z3376⟩⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨(R Z1788 u3 3),Z6328,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2560,Z7005,Z2560,Z2560⟩,⟨Z3635,Z7637,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7779 u47 47),(R u1 Z45 1)⟩,⟨(R u7 Z1148 7),(R (R Z5581 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1945,(R Z6680 u47 47),Z1945,Z1945⟩,⟨(R Z2744 u61 61),(R Z7168 u74 74),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z386,(R (R Z4853 u12 12) u76 76),Z386,Z386⟩,⟨Z1450,(R (R Z5771 u56 56) u120 120),Z1450,Z1450⟩,⟨(R (R Z2131 u107 107) u109 109),Z6830,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3115,Z7377,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z719 7),Z5008,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z6108 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6912,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3425,Z7520,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5301,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1824,Z6408,Z1824,Z1824⟩,⟨(R Z2610 u122 122),Z7033,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3690,(R Z7691 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4749 u12 12) u76 76),Z7799,Z247⟩,⟨(R u57 Z1248 57),(R (R Z5614 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1968,Z6725,Z1968,Z1968⟩,⟨(R u62 Z2792 62),Z7204,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),Z493,Z493⟩,⟨(R u62 Z1509 62),Z5864,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R u43 (R Z2210 u41 41) 43) u47 47) u59 59),Z6848,(R (R (R u43 (R Z2210 u41 41) 43) u47 47) u59 59),(R (R (R u43 (R Z2210 u41 41) 43) u47 47) u59 59)⟩,⟨(R u126 Z3198 126),Z7438,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5051 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1724,Z6192,Z1724,Z1724⟩,⟨Z2488,Z6938,Z2488,Z2488⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z1027,Z5432,Z1027,Z1027⟩,⟨Z1846,Z6472,Z1846,Z1846⟩,⟨Z2646,(R Z7063 u74 74),Z2646,Z2646⟩,⟨Z3737,Z7714,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4803 u12 12) u76 76),Z7826,(R Z297 u69 69)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5668,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u71 Z2010 71),Z6760,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7266,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z631,Z4953,Z631,Z631⟩,⟨Z1580,Z5968,Z1580,Z1580⟩,⟨Z2282,Z6868,Z2282,Z2282⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩,⟨⟨Z811,Z5233,Z811,Z811⟩,⟨Z1752,Z6260,Z1752,Z1752⟩,⟨Z2507,(R Z6982 u28 28),Z2507,Z2507⟩,⟨Z3591,(R Z7602 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z1076,Z5494,Z1076,Z1076⟩,⟨Z1862,(R Z6544 u28 28),Z1862,Z1862⟩,⟨Z2665,(R Z7105 u74 74),Z2665,Z2665⟩,⟨Z3787,(R (R Z7738 u28 28) u47 47),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7765 u28 28),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),Z5537,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6636,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7150 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1388,Z5732,Z1388,Z1388⟩,⟨Z2067,Z6807,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7300,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z682,Z4981,Z682,Z682⟩,⟨Z1641,Z6048,Z1641,Z1641⟩,⟨(R u62 Z2362 62),(R (R Z6891 u28 28) u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5265 u56 56) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1803,Z6352,Z1803,Z1803⟩,⟨Z2584,Z7012,Z2584,Z2584⟩,⟨Z3644,(R Z7647 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4734 u12 12) u76 76),Z7786,(R u65 Z67 65)⟩,⟨(R u20 Z1187 20),Z5591,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1952,(R Z6692 u47 47),Z1952,Z1952⟩,⟨Z2764,Z7173,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4861 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1469 u61 61),(R (R Z5783 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2157 u41 41),Z6834,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨(R Z3119 u122 122),Z7398,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),Z5015,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z6124 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6918,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3441,(R Z7536 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5310 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,⟨Z2619,(R Z7037 u74 74),Z2619,Z2619⟩,⟨Z3696,(R Z7696 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4772 u12 12) u76 76),(R Z7809 u47 47),(R Z270 u5 5)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5640 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1973,(R Z6732 u74 74),Z1973,Z1973⟩,⟨(R u126 Z2815 126),Z7232,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u62 Z1520 62),Z5890,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u43 Z2244 43),(R Z6853 u47 47),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7444 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z787,Z5211,Z787,Z787⟩,⟨Z1735,Z6208,Z1735,Z1735⟩,⟨Z2493,Z6942,Z2493,Z2493⟩,⟨Z3517,(R Z7585 u47 47),Z3517,Z3517⟩⟩,⟨⟨(R Z1046 u5 5),Z5438,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1850,Z6489,Z1850,Z1850⟩,⟨Z2651,(R Z7069 u74 74),Z2651,Z2651⟩,⟨Z3758,Z7723,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4809 u12 12) u76 76),(R Z7834 u47 47),(R u7 Z315 7)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z5690 u56 56) u120 120),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u71 Z2018 71),Z6775,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7270,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z4960,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5984,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6875 u47 47),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3328,Z7469,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z828 1),Z5240,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,Z6276,Z1756,Z1756⟩,⟨(R u57 Z2516 57),Z6986,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3606,Z7608,Z3606,Z3606⟩⟩,⟨⟨Z1080,(R (R Z5500 u56 56) u120 120),Z1080,Z1080⟩,⟨Z1866,(R Z6556 u28 28),Z1866,Z1866⟩,⟨(R u20 Z2670 20),(R Z7122 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3806,(R Z7743 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,Z7769,(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5546,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1923 u69 69) u109 109),Z6652,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2723,(R Z7156 u74 74),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4842 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,Z5739,Z1392,Z1392⟩,⟨(R Z2077 u120 120),Z6811,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7322 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4988 u56 56) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1651,(R Z6064 u28 28),Z1651,Z1651⟩,⟨(R u62 Z2368 62),(R Z6895 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5274 u56 56) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6368,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2593,Z7020,Z2593,Z2593⟩,⟨Z3651,Z7656,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4739 u12 12) u76 76),Z7790,Z141⟩,⟨Z1222,Z5598,Z1222,Z1222⟩,⟨Z1957,(R Z6708 u47 47),Z1957,Z1957⟩,⟨Z2770,Z7186,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4866 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R (R Z5844 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2167,(R Z6839 u28 28),Z2167,Z2167⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7412,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z5019,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z6148 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6924,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3447,Z7557,Z3447,Z3447⟩⟩,⟨⟨(R u20 Z980 20),Z5421,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1832,Z6444,Z1832,Z1832⟩,⟨Z2632,(R Z7051 u74 74),Z2632,Z2632⟩,⟨Z3712,Z7703,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4778 u12 12) u76 76),(R Z7815 u47 47),Z288⟩,⟨(R u121 Z1276 121),(R (R Z5650 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1977,(R Z6744 u74 74),Z1977,Z1977⟩,⟨Z2825,Z7246,Z2825,Z2825⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1558,Z5918,Z1558,Z1558⟩,⟨(R u43 Z2250 43),Z6857,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3302 126),(R (R Z7450 u28 28) u47 47),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z799,Z5222,Z799,Z799⟩,⟨Z1740,Z6228,Z1740,Z1740⟩,⟨Z2499,Z6960,Z2499,Z2499⟩,⟨Z3528,(R Z7590 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z1056,(R (R Z5451 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1854,Z6508,Z1854,Z1854⟩,⟨Z2657,(R Z7076 u74 74),Z2657,Z2657⟩,⟨Z3763,Z7728,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4815 u12 12) u76 76),Z7842,(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5695 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u71 Z2023 71),Z6789,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R u45 Z2304 45),Z6879,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3351,Z7473,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5244 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z6296,Z1760,Z1760⟩,⟨(R u121 Z2541 121),Z6990,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7623,Z3613,Z3613⟩⟩,⟨⟨Z1101,Z5510,Z1101,Z1101⟩,⟨Z1870,Z6572,Z1870,Z1870⟩,⟨Z2680,(R (R Z7130 u28 28) u74 74),Z2680,Z2680⟩,⟨Z3830,(R Z7749 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43234 ok43234)
