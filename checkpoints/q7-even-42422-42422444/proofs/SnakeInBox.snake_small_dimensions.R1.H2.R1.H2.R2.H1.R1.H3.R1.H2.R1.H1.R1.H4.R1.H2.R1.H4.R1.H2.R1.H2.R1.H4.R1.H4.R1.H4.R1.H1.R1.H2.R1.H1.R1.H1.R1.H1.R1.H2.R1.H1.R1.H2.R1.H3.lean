import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s19182 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 954857685714108460) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 1117009263874228308) (lf 4228243495) (lf 4228243495)) (lf 15034212566) (lf 3359083)) (node (node (lf 3288604689) (lf 8855355988668131672116) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 7969669054559328321544) (lf 34638576050203) (lf 34638576050203)) (lf 136355549880488) (lf 7822176177757792567324)) (node (node (lf 990879889489035404) (lf 963870381855916086) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 7969669061156398088212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974935) (lf 85768618590236)) (node (node (lf 1384489) (lf 1080969471202115648) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 8191291208715307974694) (lf 46734814781461) (lf 46734814781461)) (lf 3309873) (lf 954855486690852904))) (node (node (node (lf 872488965) (lf 8855491092258906521644) (lf 872488965) (lf 872488965)) (node (lf 131954281685164) (lf 1080981565830103126) (lf 131954281685164) (lf 131954281685164)) (lf 1013431976714764448) (lf 3391859)) (node (node (lf 117108525670533) (lf 1008905279020679220) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 7010510420318724866056) (lf 4094009373) (lf 4094009373)) (lf 15906726093) (lf 6715425576528734748700)) (node (node (lf 6510092321) (lf 8855491097756464660534) (lf 6510092321) (lf 6510092321)) (node (lf 15705137346) (lf 8191291198819703324692) (lf 15705137346) (lf 15705137346)) (lf 7986864223) (lf 8633850937998068514856)) (node (node (lf 128104447402121) (lf 117661971955796) (lf 128104447402121) (lf 128104447402121)) (node (lf 103367511432038939215151126) (lf 8781560015069509140550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 7527082324569524437036))) (node (node (node (lf 73735) (lf 7896044232040197341236) (lf 73735) (lf 73735)) (node (lf 12148048020) (lf 9150639029324633423974) (lf 12148048020) (lf 12148048020)) (lf 56631493189671) (lf 3441021)) (node (node (lf 2214780937) (lf 9150639001836842729524) (lf 2214780937) (lf 2214780937)) (node (lf 4362592289) (lf 7674755336560062316552) (lf 4362592289) (lf 4362592289)) (lf 16108085482) (lf 7527109337371195686940)) (node (node (lf 1351717) (lf 9150539925943575281722) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 8781505945485701529622) (lf 130306155323533) (lf 130306155323533)) (lf 3227913) (lf 100066832859176)) (node (node (lf 128654404575394) (lf 16107044954) (lf 128654404575394) (lf 128654404575394)) (lf 66526963769429) (lf 3342673) (lf 8633895976193365557292))) (node (node (node (lf 81000834017446539126980612) (lf 112162266251316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 450601) (lf 6272559592575707807752) (lf 450601) (lf 450601)) (lf 57731273498665) (lf 11543085063)) (node (node (lf 18143888236565) (lf 12214632502) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (lf 1085498367919587504) (lf 10469720092)) (node (node (lf 774711505958748292) (lf 918839883811356736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1712209) (lf 8191327234213792120864) (lf 1712209) (lf 1712209)) (lf 3522845) (lf 112161460944936)) (node (node (lf 130304007577771) (lf 954875277900152908) (lf 130304007577771) (lf 130304007577771)) (lf 1558297154224275482) (lf 3375457) (lf 8855301941074556616748)))) (node (node (node (node (lf 548875) (lf 963864884297777196) (lf 548875) (lf 548875)) (node (lf 62125695672361) (lf 1117009263874310228) (lf 62125695672361) (lf 62125695672361)) (lf 53332689952801) (lf 3506539)) (node (node (lf 5570256915) (lf 954862083760619572) (lf 5570256915) (lf 5570256915)) (node (lf 12819325099) (lf 6125039683181291503624) (lf 12819325099) (lf 12819325099)) (lf 1630363545429098570) (lf 8633832917002489233436)) (node (node (lf 1826977) (lf 1008906378532306998) (lf 1826977) (lf 1826977)) (node (lf 126458200121538) (lf 7010483405318030360596) (lf 126458200121538) (lf 126458200121538)) (lf 2039929) (lf 1008892085149630492)) (node (node (lf 2751782921) (lf 1053947873035321408) (lf 2751782921) (lf 2751782921)) (node (lf 12544308434414017740820) (lf 8781505959779352690736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522869) (lf 8486466136592473571368))) (node (node (node (lf 4630618117) (lf 100067638165556) (lf 4630618117) (lf 4630618117)) (node (lf 1482899) (lf 128649974808666) (lf 1482899) (lf 1482899)) (lf 7181475939) (lf 3252619)) (node (node (lf 954848892909928580) (lf 1080962874132348980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 8560036922513145774088) (lf 4362592311) (lf 4362592311)) (lf 15906480301) (lf 7822230220953321111580)) (node (node (lf 15101075617) (lf 9150449853951027707962) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 7010483406417541988374) (lf 42336231399437) (lf 42336231399437)) (lf 210014640521278) (lf 6862999535715749363752)) (node (node (lf 128104984289417) (lf 126458065109076) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311441649815) (lf 8781650096957661364312) (lf 119311441649815) (lf 119311441649815)) (lf 3211591) (lf 8264952087519248678956))) (node (node (node (lf 9740061023700435124228) (lf 8855274923874838855732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691307031) (lf 855777395541000234) (lf 3691307031) (lf 3691307031)) (lf 131407277777095) (lf 3359103)) (node (node (lf 729111) (lf 9150422830154240180278) (lf 729111) (lf 729111)) (node (lf 106115624206496) (lf 8781650052977196253192) (lf 106115624206496) (lf 106115624206496)) (lf 62129856913489) (lf 8633913981795782049820)) (node (node (lf 55528894308389) (lf 112163071557696) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132620) (lf 8191264178321450680342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162383) (lf 9150404808059149271080)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 123709622509781) (lf 3473749) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 123157382692916) (lf 112711552966797) (lf 112711552966797)) (node (lf 532533) (lf 7453151213295266594824) (lf 532533) (lf 532533)) (lf 62129454227497) (lf 12080021515)) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 8781316788803793485836) (lf 55531042086981) (lf 55531042086981)) (lf 958547) (lf 131951865233436)) (node (node (lf 56628540153895) (lf 8265096213702441074752) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502292496) (lf 8191102056431446442020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162407) (lf 123156577386536)) (node (node (lf 130303739076749) (lf 1117004865827717196) (lf 130303739076749) (lf 130303739076749)) (lf 15101305037) (lf 3514795) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 1080958476085837868) (lf 1204357) (lf 1204357)) (node (lf 91882494582086001678942224) (lf 9150666041026793046100) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1585320401457250336) (lf 3342703)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 7969714090555602108424) (lf 4094124085) (lf 4094124085)) (lf 131407546245323) (lf 94568469331996)) (node (node (lf 1564823) (lf 1116992771199811638) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 7969714097152671875092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040040) (lf 6641602578033813061672)) (node (node (lf 7046766629) (lf 9150639008433912496192) (lf 7046766629) (lf 7046766629)) (node (lf 119311307415701) (lf 8781560010671462629438) (lf 119311307415701) (lf 119311307415701)) (lf 3391803) (lf 8855446054063609479208))) (node (node (node (lf 11074084997) (lf 819754094939258932) (lf 11074084997) (lf 11074084997)) (node (lf 1532067) (lf 1117021358502264922) (lf 1532067) (lf 1532067)) (lf 13134604255219359170628) (lf 3449251)) (node (node (lf 954862087519248516) (lf 9150593965840568942644) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575611) (lf 8560081958509419560968) (lf 12953575611) (lf 12953575611)) (lf 7584211051) (lf 810733701544968220)) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 8781370837496880168982) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3195139) (lf 7822230227550390878248)) (node (node (lf 1044931881915957384) (lf 14362034262) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 122060220711062) (lf 3342663) (lf 8855247897879028072492))) (node (node (node (lf 1376393) (lf 7896071253637961613364) (lf 1376393) (lf 1376393)) (node (lf 104465886920854) (lf 5903588682303826657288) (lf 104465886920854) (lf 104465886920854)) (lf 130857454854342) (lf 3473791)) (node (node (lf 270345) (lf 8633941017687197483062) (lf 270345) (lf 270345)) (node (lf 12953452704) (lf 6051198665889813790732) (lf 12953452704) (lf 12953452704)) (lf 1657386792662138928) (lf 7896071240443822080028)) (node (node (lf 88255274378863047984037892) (lf 123158187999296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 8781695098869074690074) (lf 5436465223) (lf 5436465223)) (lf 3326223) (lf 837761895707918376)) (node (node (lf 33538124898341) (lf 16107044964) (lf 33538124898341) (lf 33538124898341)) (lf 123159866687700) (lf 3424599) (lf 9150422824656682041388))) (node (node (node (lf 385035) (lf 131953475846196) (lf 385035) (lf 385035)) (node (lf 991285) (lf 5903633718300100444168) (lf 991285) (lf 991285)) (lf 13282196222757368004648) (lf 12214255627)) (node (node (lf 88521223348365) (lf 8633995060882726027318) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 7453160222693544607756) (lf 117111747289221) (lf 117111747289221)) (lf 1666396741098553426) (lf 9150503880653881835548)) (node (node (lf 88859811120685952419553286) (lf 8855392024062220468288) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131956429430988) (lf 8781650068370359042084) (lf 131956429430988) (lf 131956429430988)) (lf 3309863) (lf 131952670539816)) (node (node (lf 1062944631225090188) (lf 9150666036628746534988) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832738461) (lf 3457381) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 1080958476085919788) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 1080981565830021206) (lf 132504104607917) (lf 132504104607917)) (lf 123709890961617) (lf 3457393)) (node (node (lf 46732801187861) (lf 8486466143189543338036) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 7453223270889304653832) (lf 4362575917) (lf 4362575917)) (lf 1071986469458493610) (lf 8264916049926136627228)) (node (node (lf 4362346525) (lf 1053942375477182518) (lf 4362346525) (lf 4362346525)) (node (lf 13691871426) (lf 7969786154746709934100) (lf 13691871426) (lf 13691871426)) (lf 958525) (lf 7895981175048344272936)) (node (node (lf 97318121824421) (lf 126457528238156) (lf 97318121824421) (lf 97318121824421)) (node (lf 118761551593620) (lf 8781695118660283990078) (lf 118761551593620) (lf 118761551593620)) (lf 3277119) (lf 6715425585324827770924))) (node (node (node (lf 13221601413) (lf 7084387492795500675124) (lf 13221601413) (lf 13221601413)) (node (lf 4094074901) (lf 9150621011627589025888) (lf 4094074901) (lf 4094074901)) (lf 1892455) (lf 3219847)) (node (node (lf 14429905047) (lf 1116991671688265780) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 7453367386077380771848) (lf 1581121) (lf 1581121)) (lf 7449960551) (lf 9150395794262824747036)) (node (node (lf 1351843) (lf 131953878499386) (lf 1351843) (lf 1351843)) (node (lf 114912724082829) (lf 8191102048734865047574) (lf 114912724082829) (lf 114912724082829)) (lf 3482023) (lf 810740298614734888)) (node (node (lf 58827831877675) (lf 136353804124246) (lf 58827831877675) (lf 58827831877675)) (lf 5973401685) (lf 3457357) (lf 7822239236948668891180))) (node (node (node (lf 614411) (lf 8486367063997741006900) (lf 614411) (lf 614411)) (node (lf 8120623157) (lf 7674476113383164837896) (lf 8120623157) (lf 8120623157)) (lf 130857387475110) (lf 837755296490422279)) (node (node (lf 50031738724379) (lf 116560447045686) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570601027) (lf 7010429357724455305228) (lf 5570601027) (lf 5570601027)) (lf 132507057856689) (lf 9150449837458353291292)) (node (node (lf 99517413531813) (lf 131954281152576) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989323) (lf 8191210140623480274976) (lf 6375989323) (lf 6375989323)) (lf 3375389) (lf 8265006128515753967656)) (node (node (lf 11068316684945203691532) (lf 136354877866086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 136354476007636) (lf 3440987) (lf 864785692495446060))) (node (node (node (lf 3288473613) (lf 8265060178308352278580) (lf 3288473613) (lf 3288473613)) (node (lf 991273) (lf 6493929528659879837704) (lf 991273) (lf 991273)) (lf 136905372803241) (lf 6641584557038233780252)) (node (node (lf 720662262378037388) (lf 954863183272247350) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561924366468) (lf 8781505939988143390732) (lf 116561924366468) (lf 116561924366468)) (lf 958517) (lf 8486457122796149047324)) (node (node (lf 100066833784994) (lf 8634040102376557953088) (lf 100066833784994) (lf 100066833784994)) (node (lf 5839167571) (lf 8191210143922015158310) (lf 5839167571) (lf 5839167571)) (lf 3522861) (lf 918826689671823400)) (node (node (lf 4228259887) (lf 8855401042256591503444) (lf 4228259887) (lf 4228259887)) (lf 6510338135) (lf 3424615) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 548869) (lf 8634031084182186917932) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 9150593983432754987092) (lf 7449468967) (lf 7449468967)) (lf 1843297) (lf 3391851)) (node (node (lf 5436088337) (lf 9150503893848021368884) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371881812010) (lf 8191029983444245594120) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1925227) (lf 756690505345335324)) (node (node (lf 1319067) (lf 963870382527004726) (lf 1319067) (lf 1319067)) (node (lf 127008023044291) (lf 7010456383720266088468) (lf 127008023044291) (lf 127008023044291)) (lf 974903) (lf 1053928081825939484)) (node (node (lf 26940786663461) (lf 1116998268757950528) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972254741) (lf 8781650069469870669862) (lf 48933972254741) (lf 48933972254741)) (lf 3326257) (lf 9150539916047970631720))) (node (node (node (lf 1409359877) (lf 9150638997438796218412) (lf 1409359877) (lf 1409359877)) (node (lf 1499317) (lf 1117010363385938006) (lf 1499317) (lf 1499317)) (lf 1013431976714698912) (lf 3424627)) (node (node (lf 117110136348821) (lf 98962758123572) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 7453232278088559411208) (lf 1564735) (lf 1564735)) (lf 15906726061) (lf 6862999529118679597084)) (node (node (lf 10625756967207516209168) (lf 9150639002936354357302) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1679437) (lf 8191327227616722354196) (lf 1679437) (lf 1679437)) (lf 7449862207) (lf 8855211866882985787432)) (node (node (lf 97318121808009) (lf 14227816532) (lf 97318121808009) (lf 97318121808009)) (node (lf 103367511405016791359471638) (lf 8191327260602071187536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178821) (lf 7822230229749414133804))) (node (node (node (lf 188423) (lf 837768492777685044) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 9150666050922397696102) (lf 1499191) (lf 1499191)) (lf 61029808136231) (lf 3473789)) (node (node (lf 270359) (lf 9150666023434607001652) (lf 270359) (lf 270359)) (node (lf 4362477601) (lf 8191291192222633558024) (lf 4362477601) (lf 4362477601)) (lf 16108085478) (lf 7822257242551085383708)) (node (node (lf 55528894275619) (lf 1116994970223067194) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 7453367393773962166294) (lf 130305886822541) (lf 130305886822541)) (lf 3326217) (lf 7527091329569755938856)) (node (node (lf 128655344107691) (lf 16643981402) (lf 128655344107691) (lf 128655344107691)) (lf 6510288981) (lf 3375445) (lf 8855256905078282829868))) (node (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (node (lf 8120623145) (lf 6493920521460625080328) (lf 8120623145) (lf 8120623145)) (lf 66528037642343) (lf 11543085067)) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (node (lf 111063963566275) (lf 7969660049559096819724) (lf 111063963566275) (lf 111063963566275)) (lf 1085498367919390896) (lf 123155772080156)) (node (node (lf 810740302977712260) (lf 8633995066380284166208) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62128917192783) (lf 6272640672762163413028) (lf 62128917192783) (lf 62128917192783)) (lf 3326241) (lf 116559507521576)) (node (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224209946) (lf 3408225) (lf 9150449846254446313516)))) (node (node (node (node (lf 286739) (lf 8855401020266358947884) (lf 286739) (lf 286739)) (node (lf 62126769446957) (lf 8634112170965712289876) (lf 62126769446957) (lf 62126769446957)) (lf 53332287299617) (lf 3162479)) (node (node (lf 10134659219) (lf 8486457135990288580660) (lf 10134659219) (lf 10134659219)) (node (lf 12550758555) (lf 7010483398720960593928) (lf 12550758555) (lf 12550758555)) (lf 1630363545429098538) (lf 8855193845887406506012)) (node (node (lf 1269911) (lf 100062269751350) (lf 1269911) (lf 1269911)) (node (lf 15436792007) (lf 7231844334202947633172) (lf 15436792007) (lf 15436792007)) (lf 8121032793) (lf 8486511165991677591580)) (node (node (lf 7046766631) (lf 1080969471202197568) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486509076) (lf 8781650074967428808752) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3359031) (lf 8855401018067335692328))) (node (node (node (lf 4630814725) (lf 7527091336166825705524) (lf 4630814725) (lf 4630814725)) (node (lf 1532087) (lf 131948912345178) (lf 1532087) (lf 1532087)) (lf 7181492323) (lf 3375481)) (node (node (lf 954862087519248530) (lf 1116991671688183860) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228341815) (lf 8781397851398063046664) (lf 4228341815) (lf 4228341815)) (lf 1080994218401956012) (lf 7896017197248293535772)) (node (node (lf 123708011454621) (lf 112162668904506) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388872717) (lf 7305631311597431685142) (lf 44535388872717) (lf 44535388872717)) (lf 210014103650366) (lf 7084360464600666636328)) (node (node (lf 792726454291169416) (lf 128657088397396) (lf 792726454291169416) (lf 792726454291169416)) (lf 122060287959238) (lf 3227975) (lf 810742497637990444))) (node (node (node (lf 11275411588) (lf 105565196386356) (lf 11275411588) (lf 11275411588)) (node (lf 34638307581975) (lf 999910175803162698) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777063) (lf 3383707)) (node (node (lf 270357) (lf 105565330604086) (lf 270357) (lf 270357)) (node (lf 12953567408) (lf 5534689831825006821388) (lf 12953567408) (lf 12953567408)) (lf 62129856913457) (lf 8855274910680699322396)) (node (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 8191291199919214952470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3211535) (lf 102265856147496)) (node (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (lf 136903762043093) (lf 3490133) (lf 8264979109117012951084))) (node (node (node (lf 94568470126724) (lf 12080414772) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120705077) (lf 7674512142180183867400) (lf 8120705077) (lf 8120705077)) (lf 66527500738601) (lf 918833285130780679)) (node (node (lf 10478020867438799962132) (lf 7896125297933001785398) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953868503918561476612) (lf 5903633720499123699724) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 974947) (lf 136349911810076)) (node (node (lf 88858040197222780681601030) (lf 954868680830386240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716465226540220432) (lf 8781397866791225835556) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211559) (lf 11275108392)) (node (node (lf 792728653582860428) (lf 9150593979034708475980) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101304989) (lf 3375461) (lf 11543461932)))) (node (node (node (node (lf 1335429) (lf 1116987273641672748) (lf 1335429) (lf 1335429)) (node (lf 91882494649641645491159056) (lf 117654455795798) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1585320401054597152) (lf 3375473)) (node (node (lf 3557007381) (lf 963869282344288308) (lf 3557007381) (lf 3557007381)) (node (lf 4094124077) (lf 8191075019440519381000) (lf 4094124077) (lf 4094124077)) (lf 131407411765419) (lf 7527046286976412385308)) (node (node (lf 1826967) (lf 1008906378800791606) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 8191075026037589147668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040024) (lf 6715389554328785485864)) (node (node (lf 3288670217) (lf 116561923440716) (lf 3288670217) (lf 3288670217)) (node (lf 121510330671253) (lf 8781587032269226901566) (lf 121510330671253) (lf 121510330671253)) (lf 3440955) (lf 1035920280117870632))) (node (node (node (lf 13221568645) (lf 8633895980591412068404) (lf 13221568645) (lf 13221568645)) (node (lf 1532051) (lf 1035951066443448416) (lf 1532051) (lf 1532051)) (lf 13134604255219359170596) (lf 3473785)) (node (node (lf 5838921751) (lf 1035926877187637300) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 7969849198544423469064) (lf 12953575607) (lf 12953575607)) (lf 7584211047) (lf 8486313007608072929308)) (node (node (lf 2886000675) (lf 12483067962) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 6125057705276382412822) (lf 114912724082885) (lf 114912724082885)) (lf 3293443) (lf 7896017203845363302440)) (node (node (lf 1044931881915941000) (lf 123159664394326) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1777753) (lf 3195211) (lf 9150395803058917769260))) (node (node (node (lf 106507) (lf 864790090541957172) (lf 106507) (lf 106507)) (node (lf 4362526773) (lf 6124949611188743929864) (lf 4362526773) (lf 4362526773)) (lf 130857454854310) (lf 3506559)) (node (node (lf 729121) (lf 8855301946572114755638) (lf 729121) (lf 729121)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 1657386792661942320) (lf 864776896402423836)) (node (node (lf 88255274414891845003001860) (lf 12885721152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6376005711) (lf 6125057710773940551712) (lf 6376005711) (lf 6376005711)) (lf 3227927) (lf 8855274917277769089064)) (node (node (lf 24741897609229) (lf 16643981412) (lf 24741897609229) (lf 24741897609229)) (lf 1117015867454570708) (lf 3490135) (lf 105564659515436))) (node (node (node (lf 9961593105863934033926) (lf 136351522422836) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 532521) (lf 6051207670890045292552) (lf 532521) (lf 532521)) (lf 136905372803303) (lf 105559156588551)) (node (node (lf 121506840682645) (lf 9150503894947532996662) (lf 121506840682645) (lf 121506840682645)) (node (lf 116561924366530) (lf 7674521151578461880332) (lf 116561924366530) (lf 116561924366530)) (lf 991349) (lf 954848888949997596)) (node (node (lf 88859811120685952352403462) (lf 9150539929242110165056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15034097868) (lf 8781695104366632828964) (lf 15034097868) (lf 15034097868)) (lf 3326247) (lf 136350717116456)) (node (node (lf 1062946280693858444) (lf 963886874530332756) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008927826794610844) (lf 3506533) (lf 128654404042796)))) (node (node (node (node (lf 1597603) (lf 1116987273641754668) (lf 1597603) (lf 1597603)) (node (lf 132504104607913) (lf 1117010363385856086) (lf 132504104607913) (lf 132504104607913)) (lf 123709890961569) (lf 3482023)) (node (node (lf 117108525670547) (lf 8634040095779488186420) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 7674584199774221926408) (lf 4362575901) (lf 4362575901)) (lf 129758144315562) (lf 774704904525938716)) (node (node (lf 6509830173) (lf 1080963973644058678) (lf 6509830173) (lf 6509830173)) (node (lf 128656552321218) (lf 8781505944386189901844) (lf 128656552321218) (lf 128656552321218)) (lf 25502318652) (lf 774711500924616744)) (node (node (lf 92919941079177) (lf 128656551526476) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960574849172) (lf 7969930296323065118788) (lf 120960574849172) (lf 120960574849172)) (lf 3309887) (lf 6862999537914772619308))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 9150639026026098540640) (lf 3557072917) (lf 3557072917)) (lf 61029942616135) (lf 3375485)) (node (node (lf 117659959222418) (lf 8855473082258443518004) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592317) (lf 7674728314962298044424) (lf 4362592317) (lf 4362592317)) (lf 110620845065368920025317422) (lf 100066027552796)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849485) (lf 7231979443291280621590) (lf 121509793849485) (lf 121509793849485)) (lf 3514795) (lf 8633886966795087544360)) (node (node (lf 102815948431523) (lf 15033172058) (lf 102815948431523) (lf 102815948431523)) (lf 66526963769431) (lf 3490125) (lf 7896026213243641315372))) (node (node (node (lf 1155085) (lf 8633941016587685855284) (lf 1155085) (lf 1155085)) (node (lf 4362526761) (lf 5534689829625983565832) (lf 4362526761) (lf 4362526761)) (lf 1908841) (lf 918820090991050759)) (node (node (lf 12550643867) (lf 117659958689846) (lf 12550643867) (lf 12550643867)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (lf 132507057660081) (lf 112160655638556)) (node (node (lf 99517145063557) (lf 136352327729216) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989319) (lf 7674728328156437577760) (lf 6375989319) (lf 6375989319)) (lf 3391773) (lf 864783494143279144)) (node (node (lf 11068316686594672459788) (lf 131957099724906) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 52232909840411) (lf 3473755) (lf 8265006130714777223212))) (node (node (node (lf 5435957261) (lf 918833286741590068) (lf 5435957261) (lf 5435957261)) (node (lf 11511308769138041061416) (lf 7010438362724686807048) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 136355549880550) (lf 6862945485923151052828)) (node (node (lf 990879889489084564) (lf 8634031089679745056822) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687883331) (lf 8781695091172493295628) (lf 56630687883331) (lf 56630687883331)) (lf 991351) (lf 8634031075386093895708)) (node (node (lf 126455112851618) (lf 8855401031261475225664) (lf 126455112851618) (lf 126455112851618)) (node (lf 6107603027) (lf 8191237165519779430438) (lf 6107603027) (lf 6107603027)) (lf 3178801) (lf 8633995053186144632872)) (node (node (lf 7449485359) (lf 9150548947436481200212) (lf 7449485359) (lf 7449485359)) (lf 6510338127) (lf 3457383) (lf 7896125292435443646508))))) (node (node (node (node (node (lf 155659) (lf 8855392013067104190508) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 1053958868151599188) (lf 7449600047) (lf 7449600047)) (lf 53332690018385) (lf 3441003)) (node (node (lf 5436219409) (lf 7896161325630509187124) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371881811994) (lf 8781325793804024987656) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 61030076801099) (lf 8264898035527627112476)) (node (node (lf 1319063) (lf 8634040096878999814198) (lf 1319063) (lf 1319063)) (node (lf 14362927298) (lf 6051252713483388846100) (lf 14362927298) (lf 14362927298)) (lf 7986798679) (lf 1080949679992815644)) (node (node (lf 2751782949) (lf 1008911876358930496) (lf 2751782949) (lf 2751782949)) (node (lf 12544308436063486623812) (lf 8781505956480817807402) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3424565) (lf 963862685274521640))) (node (node (node (lf 4630585349) (lf 9150666019036560490540) (lf 4630585349) (lf 4630585349)) (node (lf 1532085) (lf 9150621006130030886998) (lf 1532085) (lf 1532085)) (lf 1013430876934635680) (lf 3473779)) (node (node (lf 117110136283269) (lf 1035926877187555380) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244535) (lf 7674593206973476683784) (lf 35738356244535) (lf 35738356244535)) (lf 16175177933) (lf 98966515908636)) (node (node (lf 12953329821) (lf 105565599039546) (lf 12953329821) (lf 12953329821)) (node (lf 44535388921925) (lf 8560262109091584475156) (lf 44535388921925) (lf 44535388921925)) (lf 210014640652382) (lf 9150359772062875484200)) (node (node (lf 128104984289445) (lf 123159530176596) (lf 128104984289445) (lf 128104984289445)) (node (lf 122610110881991) (lf 8781695128555888640080) (lf 122610110881991) (lf 122610110881991)) (lf 3195205) (lf 7896017206044386557996))) (node (node (node (lf 319495) (lf 8264979113515059462196) (lf 319495) (lf 319495)) (node (lf 4228309031) (lf 9150666053121420951658) (lf 4228309031) (lf 4228309031)) (lf 108203214782563847118798918) (lf 3506557)) (node (node (lf 5972959255) (lf 102266795671606) (lf 5972959255) (lf 5972959255)) (node (lf 11806208975238779502624) (lf 8781587002582412951560) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16040935654) (lf 837755298638151708)) (node (node (lf 29140078370853) (lf 9150593969139103825978) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 7674728322658879438870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178765) (lf 819747497869492264)) (node (node (lf 1053944578930204834) (lf 15033204832) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8120901717) (lf 3391829) (lf 9150404810258172526636))) (node (node (node (lf 112710479093893) (lf 117659824472116) (lf 112710479093893) (lf 112710479093893)) (node (lf 991287) (lf 7010429355525432049672) (lf 991287) (lf 991287)) (lf 66527500754985) (lf 837768490630152199)) (node (node (lf 15944730714125) (lf 128655075131446) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 1085497268139327664) (lf 10469802012)) (node (node (lf 810742502000967812) (lf 9150503900445091135552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62128917192781) (lf 7010510435711887654948) (lf 62128917192781) (lf 62128917192781)) (lf 3195173) (lf 117659019165736)) (node (node (lf 130304007577765) (lf 963882476483821644) (lf 130304007577765) (lf 130304007577765)) (lf 1558295504352788506) (lf 3440993) (lf 112161729380396)))) (node (node (node (node (lf 548899) (lf 94564711612460) (lf 548899) (lf 548899)) (node (lf 91880723694654925561987088) (lf 9150621005030519259220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 10403094675) (lf 8634031088580233429044) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 7305631303900850290696) (lf 104466155389082) (lf 104466155389082)) (lf 1630363545428901930) (lf 6641602571436743295004)) (node (node (lf 1564827) (lf 1053942375477100598) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 7305631310497920057364) (lf 1663051) (lf 1663051)) (lf 13872496543863466164312) (lf 8634085118581622439964)) (node (node (lf 3288670245) (lf 1116998268758032448) (lf 3288670245) (lf 3288670245)) (node (lf 121510599237829) (lf 8781532989073698357310) (lf 121510599237829) (lf 121510599237829)) (lf 3227961) (lf 1116985074618417192))) (node (node (node (lf 9463472261) (lf 7896026217641687826484) (lf 9463472261) (lf 9463472261)) (node (lf 1499299) (lf 136347495727194) (lf 1499299) (lf 1499299)) (lf 57731139264581) (lf 3408249)) (node (node (lf 954862087049461892) (lf 1008905279289163828) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11732417495893935570990) (lf 7231889363602151653384) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 1957999) (lf 810733700873879580)) (node (node (lf 123158188531868) (lf 116560715481146) (lf 123158188531868) (lf 123158188531868)) (node (lf 1495239061920104460) (lf 7969714098252183502870) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162371) (lf 98967321215016)) (node (node (lf 1044931881915957412) (lf 131955623329876) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 122060287959190) (lf 3260743) (lf 8486313016404165951532))) (node (node (node (lf 1122436) (lf 7527136372163099492404) (lf 1122436) (lf 1122436)) (node (lf 11437512784544503480342) (lf 5460866824533992112136) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 128108608413863) (lf 3408255)) (node (node (lf 172041) (lf 7822284278442500816950) (lf 172041) (lf 172041)) (node (lf 12953567392) (lf 5682263784414951669772) (lf 12953567392) (lf 12953567392)) (lf 62129856716849) (lf 105563585773596)) (node (node (lf 55528894275589) (lf 117660629778496) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898083468) (lf 8560262110191096102934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244303) (lf 7527109343968265453608)) (node (node (lf 33538393350187) (lf 15435874404) (lf 33538393350187) (lf 33538393350187)) (lf 136904298930391) (lf 3359063) (lf 837764095402262572))) (node (node (node (lf 112160656171140) (lf 126455917625396) (lf 112160656171140) (lf 112160656171140)) (node (lf 434217) (lf 7969660047360073564168) (lf 434217) (lf 434217)) (lf 66528037642281) (lf 918833285130780683)) (node (node (lf 10478020865789331144716) (lf 918834385582129206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940561512599404548) (lf 7010438364923710062604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 974931) (lf 8633995046589074866204)) (node (node (lf 88859811084653856798556166) (lf 8486457142587358347328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716473473078771728) (lf 8781505953182282924068) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227943) (lf 126455112319016)) (node (node (lf 1062946280693907620) (lf 8855473095452583051340) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832804045) (lf 3391845) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 1008900881242652716) (lf 1597573) (lf 1597573)) (node (lf 106114751766697) (lf 1035945568885227606) (lf 106114751766697) (lf 106114751766697)) (lf 123710025179345) (lf 3408241)) (node (node (lf 5704491029) (lf 8265105214304626065460) (lf 5704491029) (lf 5704491029)) (node (lf 4094124061) (lf 6272631650169745866760) (lf 4094124061) (lf 4094124061)) (lf 130857723322570) (lf 7822194192156302082076)) (node (node (lf 1827007) (lf 8634085132875273601078) (lf 1827007) (lf 1827007)) (node (lf 99740291233317385788735498) (lf 7969741118750436147220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712007896) (lf 94569274638376)) (node (node (lf 7046832169) (lf 117661435084876) (lf 7046832169) (lf 7046832169)) (node (lf 120960776315076) (lf 8781623061066245931070) (lf 120960776315076) (lf 120960776315076)) (lf 3506491) (lf 1116985074618499112))) (node (node (node (lf 10000375941) (lf 8855256909476329340980) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 1080987063388242016) (lf 1482805) (lf 1482805)) (lf 13134604253569890156580) (lf 3506553)) (node (node (lf 10256777044238822162438) (lf 1053941275965554740) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819325111) (lf 8191210127429340741640) (lf 12819325111) (lf 12819325111)) (lf 7584211023) (lf 8633886960198017777692)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 7010501420816051503126) (lf 121510062301387) (lf 121510062301387)) (lf 3318163) (lf 810740297943646248)) (node (node (lf 1400875) (lf 14362116182) (lf 1400875) (lf 1400875)) (lf 53332287348821) (lf 3244363) (lf 100067101294636))) (node (node (node (lf 221195) (lf 8265006135112823734324) (lf 221195) (lf 221195)) (node (lf 3691421737) (lf 7231754255613330292744) (lf 3691421737) (lf 3691421737)) (lf 127558852591782) (lf 774704900767711239)) (node (node (lf 729097) (lf 9150449851752004452406) (lf 729097) (lf 729097)) (node (lf 4765294659) (lf 6272559594774731063308) (lf 4765294659) (lf 4765294659)) (lf 1657386792259289136) (lf 8265006121918684200988)) (node (node (lf 99517145063587) (lf 126456722931776) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 6272640670563140157472) (lf 7449747535) (lf 7449747535)) (lf 3277079) (lf 105564391079976)) (node (node (lf 33538393350181) (lf 128658296356966) (lf 33538393350181) (lf 33538393350181)) (lf 136354006221012) (lf 3359067) (lf 7527136367765052981292))) (node (node (node (lf 1140957193) (lf 7822338320538517733428) (lf 1140957193) (lf 1140957193)) (node (lf 8120705065) (lf 6124994647185017716744) (lf 8120705065) (lf 8120705065)) (lf 132506789404841) (lf 105559156588555)) (node (node (lf 121506840682637) (lf 954863182601158710) (lf 121506840682637) (lf 121506840682637)) (node (lf 112163408068740) (lf 6125039685380314759180) (lf 112163408068740) (lf 112163408068740)) (lf 958565) (lf 8265096193911231774748)) (node (node (lf 100616656707747) (lf 963875879414054976) (lf 100616656707747) (lf 100616656707747)) (node (lf 16107839692) (lf 8191120071929467584550) (lf 16107839692) (lf 16107839692)) (lf 3375405) (lf 918826689000734760)) (node (node (lf 3288719403) (lf 8265105231896812109908) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3539301) (lf 131952938975276)))) (node (node (node (node (lf 106663500726404) (lf 8634112148975479734316) (lf 106663500726404) (lf 106663500726404)) (node (lf 105564995944616) (lf 9150593984532266614870) (lf 105564995944616) (lf 105564995944616)) (lf 123709622460577) (lf 3506545)) (node (node (lf 117110136283283) (lf 8855401024664405458996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 8781388844198808289288) (lf 4094074925) (lf 4094074925)) (lf 130857655943338) (lf 8633850931400998748188)) (node (node (lf 53330676293661) (lf 1116992771199893558) (lf 53330676293661) (lf 53330676293661)) (node (lf 15705145547) (lf 7969876226739257507860) (lf 15705145547) (lf 15705145547)) (lf 1941725) (lf 8264916056523206393896)) (node (node (lf 97318121824393) (lf 131955086458956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1761367) (lf 8191291225207982391364) (lf 1761367) (lf 1761367)) (lf 3350935) (lf 7084360466799689891884))) (node (node (node (lf 13221666949) (lf 7527109350565335220276) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764670996) (lf 9150666047623862812768) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 61029942616103) (lf 3391869)) (node (node (lf 2214780949) (lf 9150620987438333214772) (lf 2214780949) (lf 2214780949)) (node (lf 35738356260897) (lf 8781532959386884407304) (lf 35738356260897) (lf 35738356260897)) (lf 132507192090855) (lf 8264961085922410414108)) (node (node (lf 1368227) (lf 9150503897146556252218) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 7969849206241004863510) (lf 130305886871693) (lf 130305886871693)) (lf 3383707) (lf 8855247895680004816936)) (node (node (lf 129205167038635) (lf 819290) (lf 129205167038635) (lf 129205167038635)) (lf 6510288983) (lf 3178833) (lf 819749696221659180))) (node (node (node (lf 42334217805837) (lf 8855301945472603127860) (lf 42334217805837) (lf 42334217805837)) (node (lf 532535) (lf 5682263782215928414216) (lf 532535) (lf 532535)) (lf 62129454243941) (lf 918820090991050763)) (node (node (lf 102265051635858) (lf 12214550582) (lf 102265051635858) (lf 102265051635858)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 132506789224625) (lf 116558702215196)) (node (node (lf 99517413499013) (lf 7822338327135587500096) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731143) (lf 7969876233336327274528) (lf 7449731143) (lf 7449731143)) (lf 3440925) (lf 8855301938875533361192)) (node (node (lf 97318390292645) (lf 136355146301546) (lf 97318390292645) (lf 97318390292645)) (lf 50033349713947) (lf 3490139) (lf 864785693166534700))) (node (node (node (lf 3288473609) (lf 8486421107193269551156) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 7453160220494521352200) (lf 1531963) (lf 1531963)) (lf 131957033582760) (lf 92369446043676)) (node (node (lf 990879889489084556) (lf 8855392018564662329398) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512300269574) (lf 5903633724897170210836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8121147447) (lf 8855392004271011168284)) (node (node (lf 1035927981128999074) (lf 105559827890240) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107619411) (lf 8191246172719034187814) (lf 6107619411) (lf 6107619411)) (lf 3211569) (lf 7896161319033439420456)) (node (node (lf 3154468903) (lf 1053958868151517268) (lf 3154468903) (lf 3154468903)) (lf 6376087639) (lf 3309929) (lf 8633995055385167888428))))) (node (node (node (node (node (lf 286731) (lf 9150539918246993887276) (lf 286731) (lf 286731)) (node (lf 1450033) (lf 1080980466318475348) (lf 1450033) (lf 1450033)) (lf 53332690018337) (lf 3457387)) (node (node (lf 1812127763) (lf 954862083089530932) (lf 1812127763) (lf 1812127763)) (node (lf 1414163272302936090) (lf 5903651732698609958920) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 61030076604459) (lf 756690506016423964)) (node (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 15436669122) (lf 6125039689778361270292) (lf 15436669122) (lf 15436669122)) (lf 7986667575) (lf 1116978477548650524)) (node (node (lf 3288670247) (lf 9150593972437638709312) (lf 3288670247) (lf 3288670247)) (node (lf 12544308436063486623764) (lf 8781695107665167712298) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3473717) (lf 963862685945610280))) (node (node (node (lf 2483134469) (lf 7084369478396991160372) (lf 2483134469) (lf 2483134469)) (node (lf 1482915) (lf 1117015860944044122) (lf 1482915) (lf 1482915)) (lf 6913040483) (lf 3506547)) (node (node (lf 810733704834072708) (lf 1053941275965472820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362592315) (lf 8191102041038283653128) (lf 4362592315) (lf 4362592315)) (lf 16175177901) (lf 7527082315773431414812)) (node (node (lf 15100813469) (lf 864793389747929146) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 8781650059574266019860) (lf 44535388921869) (lf 44535388921869)) (lf 210014640652350) (lf 6715425583125804515368)) (node (node (lf 128104447385737) (lf 14227898452) (lf 128104447385737) (lf 128104447385737)) (node (lf 122610110881943) (lf 8560289168072744091736) (lf 122610110881943) (lf 122610110881943)) (lf 3162439) (lf 810742496966901804))) (node (node (node (lf 581639) (lf 837768493448773684) (lf 581639) (lf 581639)) (node (lf 4228309015) (lf 666609718516678668) (lf 4228309015) (lf 4228309015)) (lf 108203214782563847118798886) (lf 3539325)) (node (node (lf 188425) (lf 8264979114614571089974) (lf 188425) (lf 188425)) (node (lf 106115691323553) (lf 8560262102494514708488) (lf 106115691323553) (lf 106115691323553)) (lf 1974385) (lf 8264979100320919928860)) (node (node (lf 55528357437477) (lf 9150639005135377612858) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707800064226900869260) (lf 7674755344256643710998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3244301) (lf 8633895973994342301736)) (node (node (lf 128655344099490) (lf 128657893703776) (lf 128655344099490) (lf 128655344099490)) (lf 8120967257) (lf 3424597) (lf 7084387488397454164012))) (node (node (node (lf 112711552835717) (lf 12080332852) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362510377) (lf 7305577260705321746440) (lf 4362510377) (lf 4362510377)) (lf 66528037642341) (lf 837768490630152203)) (node (node (lf 33537051025429) (lf 131953610063926) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042021443) (lf 8559955859918876213260) (lf 55531042021443) (lf 55531042021443)) (lf 974965) (lf 128653330300956)) (node (node (lf 810742502202318980) (lf 954868680159297600) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 62128917192721) (lf 7453232293481722200100) (lf 62128917192721) (lf 62128917192721)) (lf 3227941) (lf 11275026472)) (node (node (lf 130304007577741) (lf 963882477154910284) (lf 130304007577741) (lf 130304007577741)) (lf 15101305045) (lf 3490145) (lf 116559775957036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936877918961708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494649641645491191848) (lf 9150639019429028773972) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1585320401457315872) (lf 3309935)) (node (node (lf 1220755) (lf 8855392017465150701620) (lf 1220755) (lf 1220755)) (node (lf 4362575931) (lf 7453205256490795139080) (lf 4362575931) (lf 4362575931)) (lf 1630361895557480490) (lf 6862963500321660567580)) (node (node (lf 1826971) (lf 1080963973643976758) (lf 1826971) (lf 1826971)) (node (lf 58829979623499) (lf 7674566191972782178324) (lf 58829979623499) (lf 58829979623499)) (lf 16712007896) (lf 9150638988642703196188)) (node (node (lf 2751766537) (lf 8855491103254022799424) (lf 2751766537) (lf 2751766537)) (node (lf 121510599237781) (lf 8781541996272953114686) (lf 121510599237781) (lf 121510599237781)) (lf 3359035) (lf 1008898682219397160))) (node (node (node (lf 10000343173) (lf 819754094268170292) (lf 10000343173) (lf 10000343173)) (node (lf 1499283) (lf 1117019159478976602) (lf 1499283) (lf 1499283)) (lf 57731139018789) (lf 3424633)) (node (node (lf 7822230220957683957892) (lf 8634085131775761973300) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691405495) (lf 7674611221371986198536) (lf 106115691405495) (lf 106115691405495)) (lf 62129856929895) (lf 8264952078723155656732)) (node (node (lf 2617548835) (lf 12482986042) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 8191075027137100775446) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3187075) (lf 7527082322370501181480)) (node (node (lf 1044928033423917192) (lf 136353669906516) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 118761685827734) (lf 3293511) (lf 8633886968994110799916))) (node (node (node (lf 11275411588) (lf 7822284277342989189172) (lf 11275411588) (lf 11275411588)) (node (lf 12819292327) (lf 5534653800828964536328) (lf 12819292327) (lf 12819292327)) (lf 131407143297191) (lf 3441023)) (node (node (lf 729109) (lf 864791190724673590) (lf 729109) (lf 729109)) (node (lf 106115624206496) (lf 5903624713299868942348) (lf 106115624206496) (lf 106115624206496)) (lf 1657386792662138960) (lf 7822284264148849655836)) (node (node (lf 88253503491431971867082756) (lf 12885639232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 8781650060673777647638) (lf 5436465227) (lf 5436465227)) (lf 3293455) (lf 7822257249148155150376)) (node (node (lf 26941055131661) (lf 15704342628) (lf 26941055131661) (lf 26941055131661)) (lf 136904298930389) (lf 3408215) (lf 8633913990591875072044))) (node (node (node (lf 112161729912964) (lf 128654940913716) (lf 112161729912964) (lf 112161729912964)) (node (lf 8120606761) (lf 8191020976244990836744) (lf 8120606761) (lf 8120606761)) (lf 13282160193960349040680) (lf 12214255623)) (node (node (lf 10478020867438799912972) (lf 918834386253217846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111747289283) (lf 7231799293808627335180) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 8855355975473992138780)) (node (node (lf 88859811120682653817520134) (lf 8634031095177303195712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353741) (lf 8191264186018032074788) (lf 132506252353741) (lf 132506252353741)) (lf 3260711) (lf 128654135607336)) (node (node (lf 1062946280693907596) (lf 9150621000632472748108) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832803997) (lf 3424613) (lf 11543543852)))) (node (node (node (node (lf 1335443) (lf 9150593961442522431532) (lf 1335443) (lf 1335443)) (node (lf 132503030833321) (lf 1053959967663145046) (lf 132503030833321) (lf 132503030833321)) (lf 123710025179297) (lf 3441009)) (node (node (lf 5704687637) (lf 963869283015376948) (lf 5704687637) (lf 5704687637)) (node (lf 4362575925) (lf 7231862342004387381256) (lf 4362575925) (lf 4362575925)) (lf 130857723322538) (lf 774704903854850076)) (node (node (lf 1318945) (lf 1035927976699265078) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 7969759133148945661972) (lf 129206375243971) (lf 129206375243971)) (lf 16712007896) (lf 7822194198753371848744)) (node (node (lf 7046766601) (lf 13690945612) (lf 7046766601) (lf 7046766601)) (node (lf 120960776315028) (lf 8781650082664010203198) (lf 120960776315028) (lf 120960776315028)) (lf 3244351) (lf 9150638995239772962856))) (node (node (node (lf 11074117765) (lf 9150404814656219037748) (lf 11074117765) (lf 11074117765)) (node (lf 4094074917) (lf 1117015860944076896) (lf 4094074917) (lf 4094074917)) (lf 13134604255219358924836) (lf 3187075)) (node (node (lf 118209782145171) (lf 1080962874132430900) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935583414) (lf 8781505937789120135176) (lf 105565935583414) (lf 105565935583414)) (lf 7584210991) (lf 8855247889082935050268)) (node (node (lf 11476967587) (lf 128655343566906) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323595) (lf 8191093041535610290198) (lf 130306155323595) (lf 130306155323595)) (lf 3416479) (lf 8264952085320225423400)) (node (node (lf 58827026571307) (lf 128657222615126) (lf 58827026571307) (lf 58827026571307)) (lf 66526426882133) (lf 3391821) (lf 7527091331768779194412))) (node (node (node (lf 352267) (lf 864790091213045812) (lf 352267) (lf 352267)) (node (lf 450613) (lf 7453115184498247565320) (lf 450613) (lf 450613)) (lf 1071984270166769830) (lf 774704900767711243)) (node (node (lf 1269787) (lf 112162400469046) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 6493920523659648335884) (lf 5033730115) (lf 5033730115)) (lf 132507192074417) (lf 864776897073512476)) (node (node (lf 99517413499043) (lf 128655746220096) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214727) (lf 7969849211738563002400) (lf 5302214727) (lf 5302214727)) (lf 3293463) (lf 7822284270745919422504)) (node (node (lf 11068316686594672508964) (lf 131956831289446) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 136354476007638) (lf 3391835) (lf 7896071249239915102252))) (node (node (node (lf 2214731789) (lf 7896125296833490157620) (lf 2214731789) (lf 2214731789)) (node (lf 991297) (lf 6272568599774962565128) (lf 991297) (lf 991297)) (lf 136904835915945) (lf 6346436651858344083484)) (node (node (lf 121506572181645) (lf 8265096208204882935862) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561454579844) (lf 7010483400919983849484) (lf 116561454579844) (lf 116561454579844)) (lf 958549) (lf 954848889621086236)) (node (node (lf 127005875314855) (lf 963875880085143616) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107962577) (lf 8560081975002093977638) (lf 16107962577) (lf 16107962577)) (lf 3457325) (lf 8265060171711282511912)) (node (node (lf 3288719399) (lf 8634040113371674230868) (lf 3288719399) (lf 3288719399)) (lf 6510338139) (lf 3359079) (lf 136350985551916)))) (node (node (node (node (lf 1089541) (lf 9150620983040286703660) (lf 1089541) (lf 1089541)) (node (lf 131953275011240) (lf 1053959967663226966) (lf 131953275011240) (lf 131953275011240)) (lf 1013431976714764496) (lf 3359091)) (node (node (lf 99516339626117) (lf 9150548929844295155764) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 6494001586253917896712) (lf 4094074909) (lf 4094074909)) (lf 16175177963) (lf 8855211860285916020764)) (node (node (lf 6509830161) (lf 8634112154473037873206) (lf 6509830161) (lf 6509830161)) (node (lf 128656552321218) (lf 7969930269934786052116) (lf 128656552321218) (lf 128656552321218)) (lf 1933532) (lf 8486276985408123666472)) (node (node (lf 128104984289447) (lf 136353133035596) (lf 128104984289447) (lf 128104984289447)) (node (lf 52232641372183) (lf 8191327254005001420868) (lf 52232641372183) (lf 52232641372183)) (lf 3375425) (lf 98967589650476))) (node (node (node (lf 13221798021) (lf 7822257255745224917044) (lf 13221798021) (lf 13221798021)) (node (lf 12148056213) (lf 1117021358502264932) (lf 12148056213) (lf 12148056213)) (lf 57731273252903) (lf 3416479)) (node (node (lf 188437) (lf 8855491096656953032756) (lf 188437) (lf 188437)) (node (lf 4362592305) (lf 8191246156226359771144) (lf 4362592305) (lf 4362592305)) (lf 131957436268774) (lf 102265050841116)) (node (node (lf 1400995) (lf 954865382295502906) (lf 1400995) (lf 1400995)) (node (lf 130306155323589) (lf 8191210135125922136086) (lf 130306155323589) (lf 130306155323589)) (lf 3178761) (lf 7084369471799921393704)) (node (node (lf 102266125508770) (lf 15704342618) (lf 102266125508770) (lf 102266125508770)) (lf 8120901719) (lf 3211601) (lf 819749696892747820))) (node (node (node (lf 81000833945388945089052676) (lf 9150449850652492824628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120705079) (lf 5903624711100845686792) (lf 8120705079) (lf 8120705079)) (lf 66527500755045) (lf 1053928081825431559)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 1085498367919587536) (lf 117658213859356)) (node (node (lf 810742502202319010) (lf 7896125303430559924288) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7449862223) (lf 8191237162221244547104) (lf 7449862223) (lf 7449862223)) (lf 3490077) (lf 9150449844055423057960)) (node (node (lf 97318390292621) (lf 136355548954736) (lf 97318390292621) (lf 97318390292621)) (lf 1558297154224275530) (lf 3318163) (lf 8633941012189639344172))) (node (node (node (lf 5435957257) (lf 8633995059783214399540) (lf 5435957257) (lf 5435957257)) (node (lf 33539064422427) (lf 7674521149379438624776) (lf 33539064422427) (lf 33539064422427)) (lf 136355080093864) (lf 7527028272577902870556)) (node (node (lf 990878240020267148) (lf 9150539923744552026166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 7674521155976508391444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974951) (lf 9150539909450900865052)) (node (node (lf 126456052375714) (lf 1053947873035239488) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839151123) (lf 8191264187117543702566) (lf 5839151123) (lf 5839151123)) (lf 3244337) (lf 954855486019764264)) (node (node (lf 4228243499) (lf 1080980466318393428) (lf 4228243499) (lf 4228243499)) (lf 15101321431) (lf 3342697) (lf 9150503889449974857772))))))
set_option maxRecDepth 524288 in
private def p19182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf8e1fb83e2991b31bc645c37b19131764643c5c7070d321610d82d09907158428d4c8185ca10c263fc0a1073531f6300863a98f70f041c3838501220b94080834d022e0d842094c7984320b42167c219059d1566618855880a70164029832c98e3016402b8c7098ef028c1204c758c5e1812639c21505950cb61b2832c98e310a42474c6f86f60f9230fc4470bf6187a5e6c31d06420b7c5e64c6d85fe15c62b880488a9f153c2cb82ac98d70fac080402d805a01b2634c4a9069512ee264843b0975191e01e864698cf0fbc28f463f83ce18fa07ac0f50a3d3196250849a98c7135c10f4c6189b6147a62fc3ed0a3d31760f2849a98b7023c0544c5985aa0bf2624c0110099309e29e828297b7127c24d4bd985ba0e941824bd580360bd25d5c13902c1192e1cf80b48c8f0e4417b4645802e0592321c13902c918fe1a0806e8c7317541ef41e9806e07a41a1806e8c6f07a428f463198561492314c171184e0bfa29ac0530a6901ce02280728a5f011c29746238402312230dc3f117b518461f78bd88c1f00ec5ea40498082012221ac4f5086905ae022816a80c3014c03042ff808e0bfa189c05906250bf602382fc8603011c180416f808a05ba0b9c04502e505b6022816c82e301140b840b5808602d2188c0590621017e029805e847b13e411e438b89ee0e2a1c4c4f707110e1e27b8386862b016418a438589ee0e12305c299175510de27a8436886313d4218443389ea10ca2fcc6310c4517be31885f88ba318c42e845e98c6217ba2dbc63f0b6d156e31f855a8b1b18a42c645678c52159a296c6370a59168631b860a8b1316842c445798b4215e22b0c5a10ac1179e2f485e68bbb17a42ee45d38bd2174a2e5c5e90b9516ee2f485ba8abf17a42af46078c36181a2fdc61b0bf516e630d85b88be3186c2f845338c9614ca300c64b0c0117de32585f68b3b167430845ff8b3a17fa2e0c59d0b81177e2ef860e8bfb177c2fe45318c7214c22d2c6390b49159631c85648a37191c28d46278c8a146a312c6430a3513c631384f08c3f189427845338c3e13c2007c533001d14c6298800e8a5b14b40074bef87de2fba62bc2e106093156250851e8aef186c2bb4c0b895207b22dec2450ad9166e018804c8b2f177c2cd456d840201142de8c0b0ada18a42cb4c5387f220225e4c0311791013e027817898a304d40b04c4f809e05ea626c0330099312e2818bc087bb0f745e0404f8026013a29ac53500c116ce266836a8ae3169c29f40738ae201ca2a4c6390b65059e0c4804100e6152431b853f009200040b34c4980aa021c1258552988f12145e0454d8a9a01ca310c1c700360c822a6c54d0a8201222a8c55100e50db6204836c82cf059c0b6460d8c7e188427845bd85020ab22b8c57102e1166630685988b6316742d845358a6a01ca2a5c54b00e50db6039836d0b7a1522622c37d07ea0f82621c1030201164631f8590988309cc4ab4c1b83c6306a37dc6fb111a025435a46fb8126025c37d4c3f822e0b3229dc53b0b9530f632685d78c7e175a317c6310c5d153e2a780728b8b174c2f486528b3f18fc2e2458f8b3e163a61dc50107f214a261ccc1905a130de1558284986b0a1429ec53d0b1d1926325864917f530ce314856c8a8318a42a04553808601cc2a980b49863192c2c74c2f84ae1f025e0c4f10a362f0430f4c2d8a5230ae28d8bc10c9130965d985ea983b2f3c21946418c82146a60dc03700d515c660e856c8ad304ac1684545808a309229ac5490c6e1512297c5690ae214bc29a853f0b5e306a614c54d00e5306e60d80488b5718a42d54c278ae2177c2d74c25826605b2611c02f00992f1e0188bc6984300c40274c1f805e012a2a9c553183b18a42a645818a6a160260dc00305fd30660788c06982f041c1684c158276071a161c2c30419169e31b85a68aab1554306856e982702046044c11805a0132607c5350ae1303632686038c7e180a0b3c57100e614d42a7415f82be004c0b34c0b826605aa604c20d00e615ec31b8548980f00d40354c05826a05e2601c13502f5186626885398a7218625dac4fb0a4e2ed42864c018796144a29dc53b0c6918f610d863c97ff046c2074bfd81b203aa5fdc4fb0a512fb628684f30a6e18b231ec11705a114f629e863b8c76146a208c51b08222fb431e4bf982422fde2078bf58bc614de29b863d0a352fce09083bd081d167e29e859e97df0f2c5f74bf18a0614a25f7c0a3072d162e325858a97db18fc2f146238c4613c22aec55d0b8f18c42e34beb88e614422eac64b0ba92fa62ea864b0c55143e239850e97cf13c42ec86310c452f962e185cd8c9617325f1c28d046207022c2c6310b092f8628383bd17bf02cc1d04bdd8a4a133c324864b0c252f661f38bd897b70fa45ecc12d17af041c16549f185c20c624f7c2e1064127b64f6845d08ce27ba4f6c9f108be27b25eac0a7002e058a5e9c60d0aa92f4627a8437179f146c2f786310c810d261f48348979b0fa41a64bcb8952147a5e4c1a3009d2f1e0d3804e8b7b18dc2de433385be0ccc18c4bc587e2147a5e1c51b0baa2f06325863a977f04ec0df4bbd8c5a17b631f85ec9777075c28d85770c36190a5dcc4a9176f0fa428f4bb58c562ece325864897630a941478282975f04ec0bf4bad87ea0df41ef4bab8416075a286c4f30a19) (ReplayFast.packedGroup 6 0x35b23cbc1f30676147a36cc4f91ada1b64367896e8db313e43cb86d30db21b5c1bd84fb08522f9c67c479789f20a7c2058b9c877713e43cb840b053e1b4c36c83bb0da11e5e4be898d077625da35ccd730f2e227c35c8d5c913f1abc6c288548d731e5c44f8c751b0a1ab435c83bb0d5531d663a88568f2f229c45788c10776226a39dc26704d61e5a14dcd730e7635746ad829b081622e413a873885370a6c35c82750cf1356e42b8855080a31d24b7c96f081625aa36ac9851ab61b526accd590815323627c829f0132102c646897c9b0b0a6c20588a3115a22e444b811d077535763678d5c9b070dbc5e64d8185122c8239dc85b0e7623026bbcd77141135fe69d89da9afb0c1422c4d7b8766144a5dac4b1176935e62058c7d140d35de135896a9aeb30ec44d4d7389e613dc4484d7189662ac2653c40b0c4a329c51a4d6d9ada0a7c14b86d49adf09ac51b4d6d9ada28dc13589849adb13e420546c785220a7c3634d6b84b2244a6b4c3b30a29359e1358a089acb14dc3168d009ac71adc14a884885f30be42194d6184ce1e026afc62d0a191b3e6af829f052e1b3a6afc6a90536213a6aec889111a13d42054d5b853e102a6acc84b19270a6c3524b9d931a2d6e12c88ce96430864165499187820ed44dc4561840214d2205c4291929102627b829f01321582203c99104b22342202c3b3080e1014205840907062c4a203cb21173a101c5ad489f87820ed444f473b84ea1cea63ac85f18ea11ac3954c7d98fa324a63ac85f10b6215c680842918ea123a590c3831642101c587444589fe1112109c08504252d760228b5c8587020416144bb86ba12ea5fec29517f9349e2518d26997712c465d4ccb88be332a188c34f0621355e22e8cb09aab0aa45f84d53807e0bd26a8c2df0735353e22180009a9b0d942064d4b829607626a4c12b1a05351e04b8cd89a8b11dc2884cd388b614420bec46119a504d609a817c998b331424b452f83323012000c0010a5d05ae097818502d5350e1748cc89a830a7c15087b29a7f0f9c1cb4d3d819e296a69dc4b30962275269cc27704e2212a236c9d308da1daa69bc2e90ec134d622e846713b1118e4e98463139934ce097820102d534c616e83049a5f0f045f6431185ae0c9418841c188920c1a09dc13b038134b6015842f05d934ae2508317092934a66948d2b0d1a052434d4d2b828a051c3584d298cee1a1c0a586789a4f06f40f64b0194da031c5804d2587720ef4691c3bf1405348600a83049a3f0fc40804d1d86f60e125facbf50825106620c851e9a370fb41cd4545825e05aa222c4b3088907f60fe854494b3129c28f432995820ca452c4c6d89f61492000c00d000231b268cc11717ed169e2808c2c8a7f14fc2d382fc94e303245384d178186296a57eca71017e297a2aac0d1019a031c57e40b582e6155405a4b4b871e147a561cb4b018e2b0a68accb30bc132be054824097cb0de46578be517c132be04b8cae82a704bc2d485af0aca303c2fe815302de09642384d1383520142027c19d009d14be297816c9a2308ac0e34d0f825e080c0b64d0d85be0c6209ec13d02f1021e04380b49a17023c0098227014d34260938d029a0f189430384888bb7181c2ed46f79a0e024c04b86f69a0f1ac404a88889a0b10a42184d0387d6108a65dc3f7197613bc2768489181a149265dc3f7197633e2680c4fb0a1933fe2778381086933f628e8cfb81fa03ec01a806e8b7318942dc833099f30fdc1ef4cf78596081c2684cf588fa14425bcc15903d52d961238b64968b025466c4af389ee0aac57b461f81220e1a0b4c1690c3d2bbe5a28af3064a2bba5a2c32706522d1259fcb3f04922de2679c47702fd33c664f8cdc99df0f342894ced85d210c2675c14117a133a62788ce78b960e12672c5cb09e1161e2f8858699c7024407f4ce187ce0f241cb45618a3615840764cdf885210ca66ec3c319b70dec1c34cd986f20ee41c34cd78c4a14e426746198c32189266ac6250be210c2669c14719613346303848a96ef30ac2934af785262dda269c6250a72134a070c0e11612039457b4c3581b230d2667c3f707c114ee29d8386999b17e43274c87990e19025cfcc9f0709038607080e315b100e601c806e96ef06e461343bb975a0eec1fa8b5f8bae178c207452d808a04bc2964b5d840230a2204c409080a102c5af4409973e10245ae4ab189fe149a554c1dd026e06fa0c9c193156206245bb4193832a061c0c98aa89997119c4eb446388c6117c4e846498c9218aa664c4290869331e26885390c6530f661e83e0998b1274250831899870f6c1884cc1807602b24f8c9ef13e22a16250849694fb2a142438a7c997f0d7421d82fe842713341094cbd874a0c2a65dc5dd0ca6176c30384b1091232e6275852483cf079c0374cb7859a03cc28f4cb587e201a40804cb39766149261fc2a3187d32c62138432995f0de41da8386995b103c2f3865299570f9c28f40b187ce0e52055c0b1002202aa654c4b10a4d156e2ad85e2994f181c6494ca5893e147a651c2e1060d0be62f4860485e70bcc00a82f89943189429c84d4993f172c3134c9d87ee103a64dc141048132662cf85ed086213bc1c24c97895a1492246c63b0c021232270c21b09c132563128607091d15d63008574992712c42464c918b8e164a647c12b0599)) (q (ReplayFast.packedGroup 6 0x2f0239ac4f71146228445588530f4e0f0414c8d651462116c22f846b04be12b445287350da620ba3c6c29d065d1c7e14c8626857713dc0b483f70bba194c15d86268bb7260c133878c891b176c0dd42bb85762fea073c0ef01ce13dc38f8099053e273c24687f28e3f037c27b830d114e1ebc58982a117d218ec45786d98baa05a2271c36f063912360a584098c82161411e4335976e0c72077c0af0639017602e80ee81cf039c06f831d015e1b645f48c89053e026427b871f0c8216145ce830d0e3e13dc14f863b0c02159c29b864d0c82161404c8d470a3e08ac19a89170a0608f412a84e3095a123429381b503a60a8c204872581ae0a32271c4e309be086c3c9471f853e13dc18687ef146212e4256829f09ee147c19a84e309be086c22d8b0302921c94239871e9913037c5f4829f013213dc1868d5b0c8218ec2c285c70c0209645ce8c89095a1224277822b070e0f044894c899912116c6ac4d5b845609643da46d98db20c7405780e7176e0a7c04c84f7061a356c5188641095a12e42c28b9d13de1fdc58587f09ab713dc4f7830d1a8e190431d85c70c02159c6ad84ad091213bc6bd83869ab72c2c4e64d51902605a440b4d4789ee28dc0dd8a2c9a83052c58146d981ce026414f831d015e1b6463ac4f718e91b6611586d8991313dc6b283c113892fa6190801500d6360a073c30d17d20c740578d4708523544150851f1a820cd40738567091232243d64d5189ee0c3451884ad1aa235664eb84de9aa312e4436847310e52fa618e80af1a8e3564304c2a10f3d039e15087a70c12039c2ee83b31aa20fa45f44d59885213dc32084fb1ab1351e18e80af1a8e0a843d54d47863a13dc1868d469ab313dc2fc837b10cd35463d381690f51351e320863b0b8e175406f88a306f605a445683e906de107c1d986f7070d34461cf8ae487170e2c2f94d0787f214922bac14b0ae9329e1578c9f84360b2a646c2470741322e2b384890d663226256847309bd2e7e27b8b9e98fb13dc63e86268e1710a422d847308661c2c2f586010acd31fe1518c2c8aeb10a4664843305ca116c1a684df09ca016c2568207091215d40ed4c7d8b96351a48bc91d0ace2fac48b4c7b86de108a3c9c4730f2531d63208585173a09ac3e94be986de107a2ddc25311e1102e2f48cd308650cbe17484f70c4e190420585bb0bd20cbc0e98d42978711e42884b9d829608f22b3c42b097212220a7c567029d2d6e0a58d4296271ebc15084f70f5e22d443f82e900ba189c2dd832e8717172c1c54b0f87b20eaa586c4b9146121f65f5887c961711cc2284745993e0e2a19dc379190d07be1fc8bf6815f02bc28f833b03de07c410b87448de704e4379474584621d140b14b09961204441d84b09851a042c1d84b07895a28c2582cbe702d118de10c81ed03de0cec31b4b0388523072518c4291a0d275e19a851e938f0a54352498d81b21b924b7c46710e122ee00e80a71aa1227e134898c8f2f0f1c4e2474787f2284a3a2c01506411cee23389dc8deb1bd441d828f10951c161f682f118fd1bd614b829112491bce00a81628db309ac5ad46d786f217e236ac21503e50e161c58385047633fa057cbc5015d1b4e0bb84568da30dec1f881690bb2175c2e385e318f502be05786208d9f172c2f945db86f60f040b485db0bb1039e1bd86050c12171c2ee80e68d73119c26845db8b8e08e41c3456182d20dec1e08c8881cf31bc0738386880f322c0b44405993e0e220ddcbc302d102be05781ba8777176c0b4429b8c2a133a145c4ff096614920ddc51f07d206d418683bb080a13e414584f9053613e40dd8cbb18fa0a7c37041bb83762742145cd79053e0a2c37a41bb89f210a4205848f053e18240dd8704880b21a44388cbb10cd0eee186851f07d221bc4e389ab09f21b9c14f86270bba05a44df42b5896212e44eb429b994e0a7c371428b8de632ec37e41df896212e445d41bb8bba05a61bd8cf881c30dec67c83c117d23402057cd81036a0c34191828b0f2e077c0ee82171b06227c19a80e102d213e405782b50536158436c411d946228ea057c4f90642006400a80af05be06ec4f781b5061a07246888179080a047408b8b9d0ac20eea08ec4f90db20a5c2058d67023a35ba202c1bb1a220a6e39d840682d30c8400c8015015e0b7c4f781b5061a0a6c08b8b9d0d7103860ee821703be05a414484f90642006400a80af05be06ec4f781b5061a34443a380e10d9e102c6b0896e81c306ec0bc84f9036a0c340e480e1173a10142b0c2970816094c1338744880b13e436a84f9080a10a4205848f053e182436986d10bba2eb2202c75b04aa233a070c4f9080a0a5c205811d0e12244c04c82a901c22c0a08ec11d04ce1a1a08ec099023a2c245828b0b159e2c4c5878b0d160e00ac03d8353008e1582202c4f90daa13e420286d708160a7c36646d78dae25f4646809907ee2c4c0718ae48e8f255c13382530e8d05a610b81bb13de06d41868d5d18ea06ec0da8d1102f205a426f8455098905a627b845b08e6356427b8739114622cc418837b085613fc25c816898eb0c340da8d5d114e216c457837b07ee33e468885dd1066194c6aa489f86420b7c0ef8c6106991e5e44f8796973b04141d8489f864200540dd8163113e147a518c3f71461227e19a84e309ca11d426243bb8776) (ReplayFast.packedGroup 6 0x1f726b0cd6110ad359e6ba896718552f3e5e78d049ac309744184d5d8e5a09844144d5b86c20d12668c625085233426acc97704ba240a3fcc4f50ff20a740a58d47881619025fcc3b317f11e361e5850e84a7094c425878d129135064a9826910d53496134887a9a4709a44534d1d84d2219a67fc29705321e7a129c85b07860eec36c82528f1b0c3c3c687d299cf09cc3b74ce392a609cc3b54ccf84d2224a4c3c297130d32ee27a8b028d9f0ba468e86cf086d32ce1de89a0992f0ee44d9481d903a103205ec0bd081d134e105829909a51f8e4cb87eb129e27043f182990962082c2694c958baa0f82645c97505322022644c86910ce31d6431886f10961e7c14c830f09ee0a3262fc90104aa1e1247ac8f504aa1dfa606c3f9051523b647682550ee920762f3861c8fb71ef412a871a8f271f6c40788210f8220741fb85030f252fee1b289ac97d317f42384bdd8962140c2924bc1904e261a5dec09719b92e76507896d13c52d2603780fe96270dec6674b0f8786272a586c10507592c2e43483c310c52c261e383c3135d27d669c887304d2256a4c8c379173d0ede1db8991078e34944fd43b793ea0edc4e549f59a4627d21dbc3b713652c1e1bb834c960b0d944304a1d87ee229a4c2c89b106626144ebc37d17c1261e3d08299109921463d2829910a1217e41b825d10bd261645383f51135260e1fc83f71125259e3d7829910b522fe44088a9117e259c4b6c30f051925a661d889c92cf1ec414c885c922f0efc4d94915846208cc00e491184ae09b439f48cd84ae2342429c26910a522ee0598859861e2d22429c27104ae2352417c4b118d9209e1878cba8fc70d944e047db86ca276a3d9c4ed0546122c1f08725836a1c923c9c4b317b91d5e1fc89748e8f0f2c1ca448f860a11521f1c11517c50a3631d85d50c4a181c1fb83e319f2035c27784ed091e30b40da828c87cb035c1f2457788b635a20ecc4f90c8218942c28577047a076402d8ce28e6b052c14e8bd08e3b08c400e470d87f22ffa385c25712191c2631d84ff09660fe465947078ba21762381c9db08ce273a380c1fb18111b6614b829d0fbd1b4e12b89148d6b129428f40e1853a052c07046ad87ee1d1a34dc14b02921c7234cc3cb075502be057831c8d2f0ff41fb8a1c8c6f216414c87ac8aeb0a7c14e869a8acf2ef428644f182961c6a271c0d7051b0a8c14640af815e137e2528c5e81c319042c285e9047a038421a442d84ae24721e0c265104d09ae00a88ba81c30b94048839a815f03844d580af085a09ac0708beb078110b634b831c815f038418e84a504d62f1435480af0f460a8444484f513de0c342168b07161510b6070831d094a2f1435480af0f460a84444888b09ea0c3458643c1861a26a427c85670c0e189414e87e684d709ac07089ef061a0c74252842d09f213c41e084df140228244038a0308520a7464a8627036a17745d68b0913f5137e25284f101c227bc26f83210036275c25284c50456138c11584e5043605e422a44e388b6138a26fc4a513ae129427880e109be116c11584e384b2138a278c4a51b0218da271c4f911f20aec3dc448d8296201a135c0e1085a09ac138897284d7123427884e3085a0a5c135831d07d2129427c80e1061a189434b85f10aea201a135c26b08591a5e25280ae89e30384216830d091a10a4278896712e625a41fb833512da1a6425686968d3312246068c6c8d2f03844f7825904de23343ab84750da513c627c89ef061a0a5c1358a011406189c2ee8bad161e27ea246c0e11aee10b60708862866b159c606832e8377339c2f940ef86f6039e1bc8a1a81c30384252831c81c30cd407080e7061a03bc0dd8bc5063906ee27b870d0e061ad40dd869c87770ba44cd4339885a2f02070c0e101ce03bc19a831d178a275c186848d08520eec288842909ee116c23c8d290e1610cc2f586d906710eee35786ad0776322a246c4f70d621c2438081bb0d350f062718d4917d10ce634b82bb0e01038607780e1063a0fa41b7842306422f3400a812700d50cbe25c84ff0a49094e1bd8b9e81c3039c27b830d01de094c0708339091a10a4197837b09e20f7c6a8829d078228c2278c4290bba189c14e822b0f8a140c278432f90261c1c14e832f178a27a2246c81b053a351a19cc4f7061a13ec24684290e6a0dec19c831d0bb62f1434c473589ee0c3418e8735053a0aec518845b08d612b427087668e6b2f1434b46d185d23262246c6d1091a08ac6b546d184b21586115890a81c313dc18680e1117222ac458842906f605a42ec822b106e148628185f881c30c3418e80e110ce21a419cc37b085213ec27b8b0481c313ec18686b1114622b40b483f701c21b442ee845b0672194c64b84de85770a746a0425381de13dc4f7830d0576094c29085610fc6261c0ddc29d037515861bd84f709f61584214848d0fb6176e14e8bc0891b13dc246456189ee12344c2452186f613dc14b826b1a8e10a4518863b0baa0f7c1e0c5211781094e27b82530fb2260c4be829d029613ec2148c750c8217a467f8bc084a727bc186829709ee09ac4098d47029628c458185db095a12e422d8a2f04a6115c0bb891085771cd415d885f10aa05a41fb83c10ac2175c2f180cb081d0aee27b82bb0f6622c414c81ba85770dec27b84fb057622b43d484290532))) (q (q (ReplayFast.packedGroup 6 0x234a269c9e710f6140427c8c2d055208ac477431194261ab42808225114613e461682a90ac10af64c4896112fa0c3c356896d063a292a129c1b71ad20894105c85705321eaa0dbc09b09ea06dc112820b057a094c18884d312da143c5e18ce68a1f13d413488be89a7134c43f822b0b75134e26982690f41134e27a83f710c20aec22d8bf90a290c464c38297053222fc4b383f7061e31d419a83cb0a1e1eb2129c09b036e089410582bd09ea0c44129896d12ad094e4b184e904a62572188c09b036e089410582bd09ea0c4414e87d286230c441fb88bf10b60c3c63a83350796143c31b43118faa0a7442642bd89ea0c4426983f7057a25b429b864d1aaa19d427a863b0baa14dc32683f70a02138c5d6852502760f74256822b084e248448f847308a50af61fb82970532259c42888bf061e0cd45d687ad0bba175c28786530bc60ecc61d82bd081d134e18884f5130e14dc32683f71aaa134c214828d07ba1fec27a89870a6e19346aa84d3065e15dc66982ba87bb18ec2ea850107ba31122bbc87d117d0c462bb87d307ee13d42ed896d0a6e25e42e7837d0621176e27a829d12ce2144214830f0a020df45f38bac8aef13d44b187d512be2134214850106fa176a105c7eb137e026c112820b129e0a644cb857709d313d41f783cb0e8e145417284e88aef13d414c86250be2268c6a1814b1911082e0db820b129d13a622d8bce882304841fb896d17ee0f0c4d543638786264a105c4f506c61044115890104161ef2208c2a90a06355461686531916179c5f9436387f219cc1398bc30f09082e14c8756836f13d404d8225036e0d8c1fb84e904161ff43d783650db20484208420b89ea09a41fb82990a6e178c105887f06ca10342bb8ca089d3152c14b8bc089c731142718c3a89a708ac4784363813626fc27a84c70fc506de4a781b712ae152c14e8bc083b70d945fa41b78faa209c3ef409b87e21ad40db81db0136262c515881907ee0a641b18269116d0d8e5f78a07024213dc274409b844a076c1b18811013622d427c8d6909a5026e0ed8225036e0d8c3f783f1102212c414c82f90136169e134888886c726244be885707ee13e46b485370c9a2f7411588ce85f30fdc27b853706c6193465c41db87e21ad40ed89db07e21ad40db81db05f208942d383f709ea182c38e87b102420f0c14b8bf68e3b10a41fb84f505321c7c29b828d06c6177432684871626355406b822b03b220d2305c3f10d6a026c134888e8b4f13d442e898f0fc20a740a586250c8217c42e38cc905ca1d1c5de897089d30f0c5fb42f99302089413488a883b713d417c822503b60fdc27485a70f5e1b6429b864d1aaa23422d3c1db044a0be467f854b89ea14dc31d864d0baa180424544e983b6089417c84f5053214dc31d864d0baa180424584d387e219042e3863b0baa06dc27484d31626035c6b0809119b913a61f8809a89a709a4446448b87ee10a4258852b0f6614920edc22505f2076c13487a683b70be411283f11a460a6427a84b11462076c0a5886685f31f4c11284f5036e253c17c848b10b60a7404b8cf0891706dc112894f05f213d421484b106c60a74425436387ee14dc31d864d0baa18042958b1309160a8c39242f987e2252c04dc3cb0e8e0e5c04d80a105de1c720e6c42909a207340ea82f91ab1076e186820b053213d428d857903b6016c30586250be2332424382e51ab6134a0dbc5a701ae0fc435a81b70d5a0d8c4c58a2b144231142ee86531aaa08ac48d4363836e169c06b86ad06c620b4407854b09ce13a41f085dd0ca6355429284b111a708ac48c482d844a204613488a286c71ab44bb836312f91f5e3eb822b12011f5e2808525096208ac48641b78b4e035c1f886b5036e20b43eb880f101620446228121077a2d7a407c82d101e1fa42808c450bba194c6aa85250962234611587c0901f20b4404880f02420ef428084b10fb3345420747d7905a1f5c3f083630fb106de27a85a701ae0fc435a81b7053214dc31d864d0baa152c3398d5511a23114115890691a328643abc121077a2fda339c3f707f228622a5c2990c76175429b864d0a9635543398c4507c213b429284b10ceb08ac4824673853204845fb8225077a333a2a5c22504d2260a0dbc3f10d6a152c3ab84f5036e14dc31d864d0baa19d41b183e112f213b4339467592ea25fc2808673896214920dbc3f10d6a152c3ab829d036e08941b188508a971d5c4bd898106fa31142ec85d117c208ac46943638a020df462285d90bba1744329852509620c461158be111a106de3ab867312ea25fc33a8501077a10a425885250c9a194c2f686030bce3564244840f081a07440db811f06c633242a585490621240e28085031205233627a8bce905b0fdc62947058a02140c41641d9829607622d3c705045608945c585a68e0b2e2c4b484f5045608cc1f880bb08021ad438282690eae359c48888cd0a2a12c423b84bf175203245a7470592d2089411583f104621ad41e8870502ca0884026891119e706ac67981b29acf1d5c4bd87e10a020a74616475787ee1d5a4b4c96917170a8c5f14969844a13d41f886b51ace100411084c110961e7c4c18299171630ac4b44b8b8962082c5c54d6181f6041c5f145a79ac213e46b486ad0b4d244613489109ab310a424545a78b4e35626b4c297053a) (ReplayFast.packedGroup 6 0x19342528525095a0954270878283b308ac47f41d18136280c4038973053213d450083f702422c245fb41cd88ce06de27a81b70a6e18ec58186150c0213440e58d58836f073430a85ed0c06337c0e88d5882bf0ba44ce40d78c7217aa04dc0d70136271206bc22b0136035c11286d3115d035e04d82250fda035c434814b085213d46a340d7853a21a2057c50106fa0ff461e852880cb019468f409b84560894057809b116a095c48c409b815e026c11281df0456300443584f90c82171c29b864d02be0fdc4b68bbd11f227845ee83f10d6a281a057c09b03be08ac05780d709ea08ac32085c70e162ef4600825711f5035e27a84e90c82171c06b854b12da2ef421487f907e21ad412b88fc81af035c0a5831081af10a420540af89ea026c11281df045602bc4538a1d1066140c61682a301ae300444640d78c7617542088b12815f10a427a809b044a077c11584e910ce152c4b680af06f6312c41440af911e0af443a409b83be08ac04d8225015e13e406b8a29066a287a06bc22b03be026c11280af09f2240c35680d702bf095c48540d7851a14dc4b6864d0a4a12c424283dd13ce0af451040af8d5a08cc451409b83be026c11884010456094c1f780af0e16035c12b890481af0fdc27a863b0baa14dc32685cf06fa311427180d7036a07645f087c0815f13d41158429015e152c4b6828d07ba057c15e825711d5057e12b8906815f08ac0578257120102be27a86250be214dc32685e3046a08ac28083f9036e0cbc15e80af0c1623b40af84f119922dbc19283bd081913c60a484f0865f095c487425384a613d411585370c82173c32685c7065e0cd45de89f6866b08ac29b864d07ee0cd4151863b0baa3114208c0d717c50cbe50b890d13fa14041fc8c3b076a0de4646425389ea08ac214864104a60af4197896d051a0f743fd814b08150cbe27a86250be20cbc40489f316b62792197c50107f2182c47688f505d20ed44c8425389ea18942f885370c9a1904214822b04a6152c14683dd13f2241c1bd8c4a84a710a427a822b04a6202462f8a19029635146ab8a1484a70fe40db89ff121e141c36b423189ea077c1158225130608c415e85370b9e094c27a85370c9a10441978beb1149104627a842912da0a341ee8876846308ac38284f50a6e18ec2e7864d0baa14941188253930a229a118c4f5085212c4454889d06fa0f7467c41df844a077c435829d0fdd077e0ef822b04621584129841117860a742bb87f3053a1f9c214829d012e145466e85c90be2350c3f24253853a08ac255851f07de094c6a2851108b61fac28c87930ff9094e14e857707ee094c40187fd0e4220840a4846907861b3a2bbc29d0fb51586118829d03be08ac1f886b518021fac3f9851987ee0a7428c84290fce0dec3fa87b50a061582129c29d04a610a414e85150aee1c8c12a87c28aef1c542bb87b48a2b025c14e851902921c6c389837b19ba140c67242538e2e20143dc81490aed08c60ef82250a3208ac118841110de094c431441187de0f2c3a38397007a0bd416e869902260eba129c86707860dec214886110520ba42818ce884630894437822507e21ad4118822b10e21e7c41484b117ba194429c8cd3039908c61fb886683bf077c11286ad046208ac119829d04ae1efa119c897116a20c41be8be10b9e174c2eb865319f22f7418788b7057a21ea118c8a3053a20320efc09b0802094c11282310ba210a41fb822b0466077c14e8411015e14540a485bb0f761c64281860a8b770fdc28c850106fa182c30687130b9e2f8228ac3f70a2a1fec3dd830f0a062dbc305815e8a2b0fdc280860b02be2cdc5b7830f01661eda208c22b046612ac63385ba83bf08ac11983f70e0a14540ef80af0c1610440a387a50f4222ec3cc44118e5e104442c451584561c1411983f70a2a02bc305815f16de176c18788768c17321410d8479022e0b2c28b82a30766179665685288bb72cdc5b7830f016620aa118c253044a026c11885d18456174414e8c2e8ba30fdc44d89850ba617441de86530bca103c61f8d748463094c112840107e21ad411582330bb608c22b0cccd17b908c61f886b50b760fdc1158515053a15846a284bf0462095c3e1423187ee12c45b88239164e028411881648ac3057c2b08b37101602cc3e145bb845616ec2edc23703bf176c25881df0f62051c6a2873c8bb71c141fb85250c9a193c30185d11ab207443d289d70f3116ee1fb822b0a2a0a742dd84b10ac2351425f8b7104722c9c660803b0c8915860af8561166d16ee40587c317ca20122b0c5610e321eec2bbc5030a1d1586280850f01661c4a28ac3f704561c1428a8d45097e077c5a785250c9a194c2f685e719be116c28b83b30186103a28ac70502be2cdc208850f113a02cc41a450f896211a429284d3984a337a208c72701661cca119c23301750cd661d8bf11209094e11282528623095c3de42bd87e21ad2129c867053a1faa0dbcbdd0fad026e04d81b704a60af44a989bd06220fdc6928335116a13e429b850e866b0fdc187882712da0cd427b84f9116622243c688b686230af44a989bd17de0c44208836389ee269a188c9e106c60fdc09084f717ed0af64a982990fdd094e04d81b70802094c15e8311044a1ab4269851509f222d41878827149602bc45b45158a6e25b4287c64d1aaa)) (q (ReplayFast.packedGroup 6 0x12ec2ce855086bb066c62842db83f60d442bf857b0b0616ac2d085c1197e12ec2a682d305b6120c191831b15bd0c0622182d506ba0c02305c4a519f9176e30585da8f8f00ec054452b8a4e13ec29546f986d60a4c14c88388d671acc54880c716591ace06a8a708b7f16fc34a80970d1916fe04980950f450dae14b829d05221f1a189c32506d6121c2df854906250dae192836a848f091c59f46758df2025c35942a9855219d22aac5550f822bf2418c365082520b61bd8095070d20ae6418bfc904f13d451841b182ee06c2411cad1085e2b6a410ca7d14ed159e2b38d04903706f403681f090330a8429b481588b2315c24a454b861a152a3c7c17708f51a6e39b88ad028e1ea20a2c69b102a05143c7481182561082407c17f035520362138cd4901726bc43980990dd520264d3846713592016508845d1419200e39680990cf91ff604b88bc850f06e414347fb8a060aac14a8b7689a7134c65447f98946125a3f1c3ed18a9181e10386068fc30e9462b47df852a309a0ebc29303ad1f6e0098bd48faf147407e430f87ee31b206bc37b08520ba4218830f01ad1f5667083e707921f2e01e83948f8b0fbc1cd47c3897a12523dfc1c904fa06fa314c43f040218a236fc35d1a9d158e0dc892b061e24ba1edc17703590cce23c851681d3030c06880d31501038e08b80e307ce0e440748424824704fc0df40e381960f9c62680e30666045c21184250572100c0688a6b17b2299c1a880770246158c2e0836906460c9c6868a6886673134071805b0e2e03443df8ce114de34c436f8a67073e296c0858a5d06660f6c37047bf882a044c53680c514b50f6e1ed8a68839f073c0fa820c81d30b4428f833f01d1038e0718cab067e0f9c08b82d101d331841ba40e3822e0f9c2128391189a03a407180d10f7e042c52e47c181961efe08b85551a2d1ef61228b328f77128c06d47b98dc60fdc37047b7820a03ea3d9cc4901751ebe21e8d0f0ae617fc2374153887e054c17f440d86be0d5420647ad982206aa25ac4a703d90fee25a83fb0a49022e04580ba87eb0fd4207453186fe14c21b5c34f06d51e9e6668528853712c414d8cde8f2712cc65887570bda0a8c30a8cf68f1b1cfc654478582ee0942146c35305191e0e15982c88bf717ec328473f85461cfa3afc2151a4d1d5e6b88c251aad1d1e04283531811181e21485f10c0e1d1c21945b389ea33422a6c0850b650106020854c86af0d5c16d82fc8e9312540e14247848e091459c453b8a7614323a3cd59028206d40f6473f840e0b2a109c1fb04251c1e24f87068b9301a42e4462189261882398c4f517ed054e0c88152868f077462e4345868e14741a24727848a34ca392c4f7051e1d12391c21702b206ca390c4f50a6d1c7e04a8c8687c303641f0471d852a14da2aec37b012a0e1c2ae8bfc8c931924680471b838e07c238cc27104f21cc21d7c3f717e102de05b8307075d0aee0958c8484a7094c42982ba87c713ec1f14717825631aa34bc10101fa023466040ad807a02b22f1c6970bc6289a07cc10701f11c4e13c82650e7d075e0dc81d68e170a3c3cd4707897a125a382c37913611b6613288ca8daf04dc0e246d39602033405f8a808d5b0a7414887ca8c0b0a44141440b8432071c0f643e38a020f8a073c40b01ce28020cbc1970c0919d615388c48ce70b7431c4645878e245a31cc2270452007231bc22d0c3f08bc00e460b878a0f1c4d2460592520aac46a45e387f2286a2edcb0f135d14ae2958ab1145e0fdc51c45d9878632ca2e8c3f907ee1e122e7c5cf04ba09cc3a445cf91aa09843af419785520a9c46441938326065c0ca818b153d17261f88c688b8b0aac59f45bb8946147a271c4e3135513c64d783b91371138e1dc89b687bf141c1be830f07fa13c438383de87570ebc08983aa81b70fac28f409b81b6026a1f1c4ff1449049e40f814b1179026e04d83eb07c6049c27145778296220a2b0c2dd0611152e21484888a4311ac233877089e30ff4278451986f21e1228ac4b1198e3402278c37d17bd138e27180fc89d30ba44cf44e387d6147c1a08d02895f12ac28f448b904a052c461429b8bda0a6a242cc950c750c4628083110a490dbe2cf861e869312941b78bcd069110b61548c2b1ae11046174899688170dec1be89fa81c3117425781b68137038404d822b044a074613282711061026e070809b044a22e411580e1013610b2070c1d104e20744070822b0136095c49141df9a320b320e8c0e1044a21ba070c1d101c208ac11282f883a309c4070c1df03a2026c3fb83ef01c1077e11281de81c310a427a80e087bb170c1c343c185de0e6a19ac03f05ea0cbe00d8160862317141d041cd8962073217cc26510510aee13b83c0851b07e40428c0884a7214c42f423182aa056c00e41d18136074451b881b141228fc27b8225045622e448e829d0a0628b41bd828d188e0be20e8c09b1396026c0e884f50462208c214822b0f8a204c1bd85210bb218143278d5109160c3c41282bd0ffd08c60e88225045613d4118829d029608ce28d8589012e08f2118c09b09ea230441b84290a0622ac1bd83f70bf21764302864f07be122c18788c3057a220a0efc09b10e507662588469036d074604d8a03100e0744112889103b20a7450784f50a0628041fb8b9d0a960aec29b8a1108b6) (q (ReplayFast.packedGroup 6 0x21e412881706ca1ffa042c08515fe033453f4085817e031c535408381062cbc0638a92810703440618a8280e7067c165407181d21aca02bc29f02960a1c0dc8d4b01ca08f202ac4ad1509014610a82d0809f0a4c422404b894606f424d4045803a0bbc3e240418bc61492006c4b30c31002e120808f006a03dc03683ed0151002636980c901aa34f2003c10d01f100162318ccb1a6a277a001c2c7043900060018ae1000a0d3c56f835315ca000456e80070fc22b8a003c00315c200141a98ae502262b2c08480c5159d00160438acf000a2b640888152800b000c570800b00120034526800115ba001456580070752013a003c05715c500160038ad300062b8400580410402000456e824b000a01cc1ce8181009501060018ae10016000456e800715a6016402a807115be2b34170810b021a2b2c56c8173000900360438acf001a0154566810b018100360038ad3026e0032019c5c106d100360018ae100160024003816715a5002e03f80830265002621c8009149a000456e8085060d002621c800115ba001c5698009060e328c16e8adf15b60164012818900810026003813715a500060038ad300122b2c0888ad90402000c5708105159e020c0058a4d06a20004221800d15d100060c48000801b000c570800915960414567808302162b3402a800715a601140888ad90402044c572816d098e10e4261400b800e2b4c022800315c200245658105159e020c1a8810b159a01540888ad9040230a461985ab0016013412180330f662b6c1ce8c588017001c569859b00a22b440c08d32801300340018ae106a2001c569800b020604240838a4d159a2b9456c807f073e188a001c00715a605ac573818b000602d456b816b15ce0024526800715a62f245688727025e2b640888acb049206440b74003801229340018acf02a2054a0c8c085032105460038ad302222b64100810b159a002452680b515ae2f24568812f0ade16642b5856502d62b9c0018acf189a013412282c10b7a208c009801f055a2b543df8150832310e421f830715b902d60038009149a05ac2cd80b5040e06b20b5c009149a000c567800715a6064456b81f7010205aa0c8c1a909ba087c0c3c37717720dd20b5c009149a2f1c5688003159e001c56980c315960444085811302d62b645668ae5186601545ae835b030e2b720b5c00715a6044456c824502d5061e1af835915d22b7c17081c0826f080409b8ad8827704fc0e34137820e04440608ace800f001c5678087800604140434007816a0344526819b0342313456d80c31596044456c800715a104ce5678003149902d602880091499021e0ca8aca809734840254057820a034c567400981a22b3c0828008801b030c567400780062b3c16082a315ce0644217876b12a606741644003989a015c005805103362b4456d802b001a2b7416a800715ce208c043800315c20424572835b01920e7c57182fd083a16a42d282ed06460dca043c181000e2b9c0c88c2115a100360828acb00a2002c0838ad9033a061c56b400b800e2b9c56980510302003409d8ae3189a0424572800b15ba04dc026859b15aa005400f8ad1104604cc183830508720ea40fe8acb0ad615940a881cb15ae0924043400b80ae2b4c0288181000e2b9c21f8c4d15b60b540848ae506b60bfc2d78c0f0b5a2f4c124816f0016192a006cc4d15d202d40038ae715a601440c0859b001902d60038ae715a610f40288181098e13242658ae115ae068c56888231a1e15cc2ff80b515c610741bb40b58a1611c2006cad110461eba003c00d15ba041c0038ad8810b0054026400d80a2041c56c81a915ae04140c38aca800f0214569800700a1000e001800c810f021c0838ad8810f2f246898ae715a206440fc8add016a021a0fccd1315ce313456d835b05aa18a4028819d15a5021e6898ae717922b440c8808700a2155c0ce8c0f1a662b4a0c3c187032b031c5264187840e04242cd804d00a22b9400a8523060e2ba4224844f035905ce1ce8304810f021c56680c302062b3a09bc10715b20414100810315962b3412581730aae165c2c08c0f02d62b4409b8bc915ae061c15f8171055a10e413e84c3037e131c0e4820e82e7021c05ac39d009f34840264007978e2b440c087270ade2f4c1228103020a013c0ca8acc800b010c12580051852154c619800b02e500160028007016903060608aca832b021c565416d86a60db20a9c0c3159502160428ae90896068462740859a262b5c0268c4d15b6013c0188ad1010a2b4c0d08050810b060c18084430b5e303c687400385aa0d4400182fd009f041456581091a21000e01582d50b52169469683230b62150c0248a4d009e000c56b404980fe0122001c5ab06a2011c0428003020e30a40fc8ad8809f313456d82d506a22f245688823005606440a98ad3033a013c0258223002605ec21c82ff0e7216bc1388be8827704140648aca80af0414565400d989a2b6a001c05915be015c56a800315d2124c18e4009818e2b2a001c2db000606541094003832a0b6c21d81fb099a02141a88047148e084414c800305fe16bc2d585fd0bbe11bc25d863b0c0231c46144003801207ec0428351008e30a416a8adb001a000c00484cd03f6021416d8211039210ec1a880470a8230cc024816d149a2b4c019835d15a2072c56a813b0906) (ReplayFast.packedGroup 6 0xa643e445a582161eda2adc55b127516860a587f68b3b1e3c0d94375821a041c1ba8d0906821f5a2ccc4111379165e235845f0ed9109614f8608880b219c41686a486ab267c27483eb040210145cf8091076631ac212805b06c20d52202c20109d210122c8c25d0e81163e14b8c9289db176c1ec837105e6277c4cf84e90b1e272a04dcbcb0352026a275c3d10a25084e0a58212886309a4431437586ea34220ddc46705d2162c27584ed037610c22c7c3651735162e3688d5e8b0f21ac136876a8b03253c43382670ecd15ee12e88288aeb052c0d142f984e20be2290c52111890bf618682fc87cb01a42e480ff061a0f922b9c29305221e7a142c0d9105a324414245718522271a2b7cd1d129d15964ac826910e1075e0eb8cde8ab724cc23389388ab3095c474455784e220a22a9c4a900d207c22a8c5390c0e13422a6c8e708ce23a20ebc1d70be9152e12c88628a872fec4d2454182b208541208c23036514fe13288e08a5309c4435452585260a3c3e944e9935e13a44e9452392ae09a443743cd84ae212a1e0c3cd0781148612c883a81130bbc044450b8a161b644ad450b84ee097447445078f2a09c439c4195832a2952278c45d0f25134e0638b3287c30f843de8b34840709c44374075840601d2175c2d505d513362508bb68997206431644c9831e06245b442ad852a0ab225dc50109a512e61638070818301a4060433986722e7a25ac0a30f890cee27b833a89270f5c0384489884e117421844858aea1eac15086b088e31a7c14f87b088df130c24b44618ee6276423089d288db00fc5d5427f84fe0a0413e846984222e62231c13d08a9113e14982950d21112e091849a88831d2c13188c487eb0fd42674145828a1a6a21fc703147e1cec522440b9306102c450443d85660b320ebc57903ad10ee21d852108da274221dc9df08da11a43b9419b833630821aac2e90b710646577819115e20cac5a3435186a20d541a78ba0885722c40e58944884322dc134898a883f031c05f8a6488270564120418789ba061c631407580ea1b7a205c3fd11290fd6192848887c309245b243dd85221a3a10ec111020a0b3410e43cd873a19141de89ca87170ba41c58cec878319144dc43a38c06152a1cfc4ff07ee14a21b6c11b078615721b4c36509a90d9e09c816285e3034c0a9407780ce0bc4583406180ee01821b1c96f10e50d6651e83c314210d5e1ac835686bf0d7c3ae826d10b90d7e13982690e790d760cf8c1503d50d6e36681210dc50d6613982690e710d5e42b826d0eb50d4e6b18291053e1b2a193c46712660a5437243058d8e1abc36382951089083e27f820e83eb11740fa41cf8a02341a03cc079039d0c060e486f885ff0fb41e04151843212d2078c0f102a10bf624f87c285db129c20541df83be13c2173c9b107f226ea16dc53901c90b662538c66859313dc64342c5822a323a156c0d909090a9627b871e85170fac408414f829e151a143c2f3163909f62798d64849b0a84320424b87d231ea119c375083d084e2198587039508461088a4309722912108c4b109662902107c42b0972111a100c4f506c507f664f8107190907d6213828b0bf611120efc3bf078a26820d6c5d9192e2692044c3ed0729003e5868420801b00343da81ad04ae1e7a006c1ad0f3e0244288845b01121f4c00687f5178611cc38a87ef0fe2052465885f50b12003c0e5c2910479003628983b30f3e00341e583cf0fda08ac3e482910fd20fe428081cb18fe072c0ef400d8f3e02440068291001f08ac3e4400d8fce144c00683cd18fa1fa2006c7e70a260ecc22d81cb0fda0f4464384ef045609b43e487151a8a00343f88207001e0b2a044c1ad04d21e7a007c2910fde090c0e586610cc60a8c27f84b31ae21d5c326864f0ca205340a185ed0b2218342f785390862181414282d9088e13440fa8089001e303c2a241ad844606b43da8bc3040106b60d687f503fa1f9c11185130f6a0ecc113820119de1fb42888d45001a081c611880e835b083c0d687d2841f07f41118513044a0ecc3f483d10f921ed43f383790122083c64782a307ba02cc28381cb0b161734299824d0746098422087151a8a1fc2107c7e706f202440e58691052a321a0fec09101461a44289822518020ecc1e787c90fd21fb408d81fd0fd508061308714835b088c0d6411981b20a5408c82a517fa156414241fd97fa156c1fa41f9879e145a0e5c4f50fdd06f61fe83e0801b0e7422d84770cc619843f887ef001a1f4c21384ff0966134430a86170c26187464c85ef1766179c1738445088e35c41fd82fd04020a8c2d582cd1852045c1b38412801b00340d6c25d0f69003623b87f109ee116c006822319fd06a62508bc4834713e4119415f82be26b20d0c64d0b220a120cec4f70e89065655d8327157106465778b42805309cc13088ca804300840138029152d005e00980170151062e3b58d370ec5024e33a80950126222a0b9c321068905be5a98af503a62d520b6c3591985012602483510a7d05ae07e803501f5059e2b8835682a70a544154151806a01b209bc3f70fb104ce24f84a3044104be1528bb10b1e0b12081c01b037d03e6253860a8023005c008816081cb0d9426740cd894a2eda062c2f11a35030625481f2816b006400a80a6811f023c04a80970d6d023e37e8093111d))))) (q (q (q (ReplayFast.packedGroup 6 0x14f625886150c9a1e34268453b8e7a0a443a9420b9ad2082a299c10d01f9040608081e300dd123e0458d3e88e3123c34682930d450c9e238879885330a54193428b85320a2a293c527053e0a7433b45278cf20a843884521889e056c31c4507843a0b3427ec1150761113e120809f0c710dae227884705261eaa180c36b06021c2c3ce401180221f1a24cc01500d5123e15082950f3511c614e82a10d4103b628480ec88d7142428542c599c202d4162400f87fe003a212c4250d220a74352441188e2104415086b688cf0a8414e86a285330a3c14c87cc88cb0a840f7445f982206ca22ac27703b714240ed444f85220a743e64101806e00ec080444185ba123a208c235053a11c2207c0bf19b50f96138873c875f09c41bec2790e5d0dbe0c8876086c70acc17a42a798f2041c590428b8fba0a4c493427784ee0a9c145895285830b0420742a7854e117c145827712a90bc600d801502c10a2e159828b0596086c17843398b2e11943b542fd8e921262153c2a705e3088c17842f985662c8217ac12505990bc6173846b04e21cb2173c50904f2141a00ec0a500390b163ea82c485b31f2c1cb42c585ea02c2153c28b054e0ab61118d38854f116c10d83db0b3606c2145c28b0a12088c1388362813b0df41fe82ac803b027400e42a586f20a92145c271044621aa13ac2a707f2179212fc71304be09d43a042838b1e1b3414f884a83b70be40d0c2250089038e2a18992815f12c40724045808a03b4474893b0a16076c37580af1396270c06cc29505560ebc06c81a0815f274c49d82830dd6270c14a82ab01b230dc2ca855f01c602bc4dc40e399c20f24058809101c50a0e37589af13860a5427a850301b20dec61b85930b2a17e42ee842708520a0c63741db808a03b4474893b03b6272c4e9828b135e0fbc65289dd09ea0aac57b82d90fed0a2e15589c309ea140c1d783f706f619343d385d7084e10a40b4828393b20bf44ee41db8a16076c02240ed8a1603b4022424b897a1382076c1fd0b7903ae0948c84801f0f9c1e4800e81c703ac07180ec83b70fac0958c8f18f20454086824b19f5066e149872081830b9c1fb83fd1365011614189d311d224ec27a80450dd60a5419389c2808b0a0c474893b13be030414582c508b610ec002850b0b820fbc4e984f50146150425a8397048208a411383b3007e0114339899f16921154085852f033615a43e081db13950b1614188e90b820304051828312760a2c4e984b504820b94675428b91d20a4c14887f710e6028c20982610ee50a0e17c8265058a0a2c14184f3018223842a686bb04fa0ecc1e388df1a7e024417888dc858b099406082830a7e153413e80a307de0b12145c26511890a0e13280c1118a0a0c14883ef1052028c14582c587660e5a145c3ef01460e6c17288e10a9a340431685ed193610da060c0c105161564439428b81820ce406081d10aae0b141458355878a09f219cc54b11b10b1612c83628517030437a8573051615c4148886310d620a41b182ab06720b1443343398766073458542c586f613ec2c586490a7621841fb809100d21c5c434428b81821482126c4b10aa10306060824d11d224ec37582ab052a17ea126c0c104020934145855b0bea202427d835508ce27041bd83c506710a2e12680c1040209f414582c5078a268c36e832781b20c9a1aac5fd064f14f461b42c5849a180413e424d818209342ad8327052a1ba2126c0c1049a0a2c14a83c50db90a2e1e2892c849b030414184fd049a0aac22782950c921b7437287b90b162ee436d424d81820a0c27e850d0c5a167c3178201125a1afc497824d19b61f24048841308810a0e46282950d75030628580c10876156c2fa82ab051609944d789df1386177c1bd82930fee1814209836f0c990306285820101820b144d789d311d224ec4e1850305560dec31d8c2d0a662ecc61883f70852149c14189cb13ba12b40da812b092e12841aa42c58182142c145827c8183142c14580c113be23a449d89c305560a4c3fb860507ca1932145c3b30bb60736162828a818308042d784fd0a1a18b43158bb30bfe07342de8411018116be4708d010b5e18b2302c50319520ebc4ee87bb13950f964d7837b13a6167c2eb8c9919b60b94274809107c918061e288d8882316bc15581cd8bae167c4968939125e3264368837b19b60b94495809107e20f943e481cd18aa24da1f2c3f107c90306149860113461fac64c821502b2030420846018c021f9c1d782150ad22692300c59f0da20dec66d860d012210a420987f303521f922d7c5d70b3e236446288dd0b5e3264149837b19b60fc417287b501220f922ffc9d1126623844de84fb05560a4c1d78ca90fde27143dd89ce8bfb26344de45fb840224ec4e18c350dd517d62a688e08bbf08044d789d311d2270c281837b067116be46c88e70376235a154c2a911960aa41558924827f04fc0e245738b5e15cc41d45d989ea33522bdc57b109609b43aa45c984d21cb22bdc26904e61cb21e6c57b079a232a2e0c25710e5119623289cc8b7b099413c87408b731dcc13088e88653095c3a041918322031c0cac19506520c941958a5681ff310c07f45ab8b561cb22d8cac7018e2d322d7c291053a1f222d6c873077e21922bdc2690af516ae0a587148b43168443945a9809a06ba292c525124a) (ReplayFast.packedGroup 6 0xa9c23e819306950e3615a8d7e8697145c19c82f7878203042008ba6832714441eb40618002018462b8193054e057431c82df01620f3c22f85d70446301418d419380c200040ae863905be181c10c8c1b03ca0c741f68b0680f3064c03c876e82af19cc23140618c0e055c000845f043207940308cab05ee088c0bc844108c50bde000851107ae306c17b8371044605e42ab807103220b1c0848225066d0bde1f6834a80c3079410c800108be12042898061071a147a030cc1b000208640f2845f0902144c1e78377068a055c200822302f2155c28f8225071e018416381df83220cda030c5570aa9000600080610b360006000860680230bcc17b82df0942004424d418789461b52008c225037d00060088001043608540c38223044e08941208c5b002a077c6a28044830f110c0c381a0866f235c49583370b89110e0088351834a144219bc99707fa26520efc1bf098633120c3c011034a066419b851104a20f5425c40118c2e0044288830a8023077c5eb81df044e0004008849f0432110c1128513037e061a0efc2270022000424f8c7905a2089426b81bf092d061e383847e8023061c00881de830f1204008c51307a204a4008416f82f21162008c0110a2200042c7847d0482316c01a80150a260f442668337044a088c168816f095a061c18c8201032224ac36d87fb11ad004611280110a22077e0ef83d508760d42008c01117ae000455484810a260f4420d82230b7614bc631847d08b2315c24e4011866e16bc0ae8c5b0aa900060088001017f308c12040018022089c1118001017e086c0d98475101d02fe11280be8833144402240bf8832144405f4419844a106428980be8833106409483d0883300441118001066e0b4416682250482163c26c84d709ba181462d851f002a00d420c85131afa11fa20cc2a307660f441f4831f032224ac36d8993050a265a0a8c15105122c82008c59b00221064229c5170615106628883d4802300445eb841880231064000821b0432136419b8443002200220b9c17307e5110e1e8843f8836147a20cc23f066e15521efc4db08310d76221899883af1ed447081d7118900061ef800106ba138c22983d5087d114e288835d88a608941ae8456890f144c02244578002154427189b70b2e26aa21fc43f06a1114e000876f04c2088c472441583221dea201c19111e10cbe19782f687bf166c0304351866e16c2000c0ed00010d062608452866f088c2ab431b8982115a000c0010617089405fc2230089000600086170a22000405f847c84f72a6454e8487152902fe05f84c10482316c00a8223044e00040bc8d7c84931d043b2876707be1d820b7c13d1af905b60c7818916d62d8c2438b66817f144c1e880330002144c1e880bf059a106c28f81e5043d02fe163823f02221552054c9c90bf61ba203cc7710eca12ec3b540018002144203acaab040a2a82000c001034e0186120801f805e316a000cd45097e0604000830b06ba089400f80d1018e088c2ab86090a26090411383d10832003440781c5083a12ac1a0819f00e9007e15c800106ba08946a2830b097e060411a86090a26088c120822704520f4420a84190aae316c40781c5083a12ac19f83370682007c0cf832301ba0182000cd45097e0604000835d044a088c06880c70aae18242898241044e0f440068c5b101e071400a8035033e0c24094807582de2cac598807515d500062898d45097e060415c823500020f441ae822500f2088c12082270aae003462d880f038a005400f8035033e0c2409482cd017e05cc08680a902da045418d832b00c105b654d81d3155d02a655681d3152d01e60d2803382520b42000cd45097e060415c82f30ac200f417b832300320b7c1e8835d044602a4201822500d6155c1208103034a188c1a8800100f201ec019858280c318a4030858d04f620840618249151101862a385b5010602fc0b680c300c229cc0e98a7682db2a345438a8f05aa05b2314caad157a121c55c40bf949e030c5284079800218a405f8a7700f229e201ec03d007e0902314ca6100f2298a000ca4f017e0002311cac51582121c55743a393be274c25583450a0212c41d1853c8c3b12ac03583448c33166c02680a5048114fe177853e8c2f307c61082408c1711f4304c1a50c0f305c16546058a5e05e468582408c03041c2d745ff91c6117447041b9927e06e440045fd8372201a2fdc93911ce03644e045f9935a239c49c8af30fe917d640e84d4850b0a5414245df807a191c00c80a88baf117c24045c1997a0b8a2c7c58f04810d7610a8413044a05641ae8c5a8b5f087c1684597854a1b9a1c5c45d084e0e2a15fc2bf09a1126624c83448b2b0f641d5428d896214545da882f051a133a10bc4a7042e07b204ac095012e1a92230c14103db07b40f98baf0f59026e1f8809a86730ce423044678526119a144c28902750c4e1a78312825f0a3c09745938946206a2c7c03d18b5155e11480ba8aa3154415082930d9115463e782950d39117e20980a5044a08542ab85510b1e305422f435d806a00bc1ae81aa8b1f0854209815918ee02942a8806d06b9152e2a586388ab7071c2a9455782b2302c60a855182b201340d5454d8982116222fc15908be2de2076c223044a03b22a5c30308b108c600e82310481150e18183aa8a7f089c00e80c50c71)) (q (ReplayFast.packedGroup 6 0x1866a2821f00c102a60d9844d0355012610c80488087088c05481a10a2203cc02180bf08fa00042888c0106e20c0c22482f3044a03b408382cb18362aa410f87f903ca05cc28f40ed8b5e03a60ae8638817f02a40d080f301d2010e000851307521444600824118b600541838d45089a00041128c010482024428983b302020dc407680bf04c2239c02188d68203062c3b1874b0cfa0a540ce40f3834202a408081350c0e0004600815103ca03ca0a8c51108fa3014288813998c6116209ac10101d20682080c1a100021444054810108fa089c0b78607180204ac26083f30b7504ae6318510820330041208c5b002a089c1128d4519e608540df84c3198a12ac079c3f30a3d03ae3a587410cfa1da406c8766817f2a6c0c28aa481530c2c0008bc317d6300430382190452020c00a82f1195d020e10c8307009101e601e867280930874283810907610096012804880db0fac63083ff1a9100e624f84e48013166c05f4001800200242cd824080030024000809f00990026000806d01060fc405483d10256323c01c8001001201b403c808301520f4404f80f30ad203ac0f18351043d03ee08a837481d70004036808301520f441f880eb191d03ce647856902560fc462a844f044a006c0e3855301b6043407e821f0c7e0d0c19e8d450b82108a054c53f0969020e0008083015215a41f5812b0482040438b40a98002027c054808281d704ac29940a9991e15a409580db03ce04343eb4083800201b41e883ef014612d463b851f03d203fa03cc06d00020f5c09583eb191e0f540518039821a03ea019c9df133e0d944e5400980120004019803900f20af4179407980ea144463b853f08f2296419a403980020f541eb853f01460fbc09580fb057600e419a810d059d00e61f780a30e2e1f6c652822505da00e203ac3ef07e20bca004c0330012000425a83d1025615a464783df022a108a019c4530012000428f84d900430494168400980020fbc1f583d10042088c2ab8008804300041f5851d01e632dc20080c10222020a000c0010c320004010803300ea3294642821b0c2101d618585110616116c019802100021f8c03c8223044a144c2ab822707660f3c6798207033e030405484010106041c20080c100ea091c2fa88de80f31824019c021000200cc111824100f2127c6528cab027a0e3c28980eb08fe0d2a075c49f097a205203cc0330446089401084190902000412080a5044e08941118513027a0e441c785bb0a3e11f431c807918ae11240df849c80f30b8c2488458806700040108033194a01e4178849f09be089418c844a80f308643088c788067088c0d08511044600cc23e8c0505e235f42d7810718c60b2a019c0010446155c01084a3195612043f1851f0a260894602838f08020dc406080a9158600cc03ac0c108020cdc123804386ca237a019c1070aa9008601082250446090400080750002010c05883cf06150086021803301d60084019804300f200fc19a806b069101e602180010162010c0008223079e16f42dc403380420004021803307ce14fc25740338002010c0588021008600041f3839b00f20f3c1118135006600140a840338002055c02183e70736029409a8139004200cc18d8c570c3a147a019c1990065055e09a80010446010c1f3839b079e008403c843b02a3147c0ed89dd074626e209ac0010446010c1e7841d026a0b3209cc00100860f3c1118481034a0b2c09ac2b1008901e660d8c3880eb0e442434043808601d41118225090e000412083d7071e144428f84d90c0d01d6000804304820294010863900ea0e4c17784ae80eb089411184870446155c1eb80751a8a100403c40ed831e062426940758086000412080a500420e3c28f837700ea315c30e407587ae144423e8227044613040b74043808607f4021800109be00841788d5300ea0084178800107ae0e6411180a5122a011203ac0431786144c03a851080ff06444cd407580862fac01082f10612010c0108075000211b41d98401018204e417884df063e2fac26381610446029401b8557026a08941cd86d701da01fc26b861105a101fe03f8aa7032a2afc1ae8ac880ff062403f40ed8492105203fcb7d16f62e045bf8b8316ea0b5403f831280eb13743034043808601d4076800508f60bda076c0750086182c28b407587ae01d4074c3510c0d01e625f838d01822b240638b4e80eb0f5c67a8043804203b402185130782088c2ab89d30dd626e43fb89cb01d213d4232406d8a260c2a021c02107ae351402180618c020b2a021c02107ae351410f40218002117c0308223044a0544010847d0831008600080610482029411381510446117c01083e700860f3c2eb8179068100860008061048202940a8845f00f21474254804300420b4416580f1051207aa021c2230a260e5424081568043018411382230002117c0bc81510042315c2a6402180c205440008241072201e40f080a5095201b4113822308be05e41b88557044a07240c984c1004206443bc867f0e9a1dd43a184f5053100860b68185031e2a945298a7500ea2a8c0ca834f004201ec021853482db0f84201816d04f5064e1118557058e0304200808280f3089c112871b04820294036800b179501861538001032601840a0845f08fa07e419c8cab03ca0b2c1518c0300f1064e030800108be) (q (ReplayFast.packedGroup 6 0x12d400a800107a201fc11f80490a3a2d242d2808a80ff006c03f40bf88ee1142024c01b0091021604280a59786068204fc2e10a4100f6081803c8117043c1d840858986020e6a281a080f307c407b851e803f13d400f4071939a2744470842d12a501b60ce8cdb0b3101ae10089a9135a252c21688d8808b11ec0028468800f32ec003402199762f441dd89aa803f13dc52481b914090076060838d172d005e1648cdb0e09003625f838d001a2db45c281d315f100460bf81ae801f00241128001003e003c00082b7003a0ecc00881590826089c62d858f002a00d400b8117083a105c20d81050042147c5e58133064211ac0228cef1a8a05fc0ef401780da104a008c00f00020adc00e8071083a105c20d8017048205540ad806b020a142c6a28bc302fe130c03c8011010501e65e18d45003a33bc00082b700f23154041c2a9071a107c5a04079856e0aa419b841f010a2bb41958b3a802f01c400781a10bbe005c000801d1a8a05fc04180cd00f1020e00b8001003a35140bf8cef0836107415b8c19020a105c0418ca5066e0c740c840838002005c0bf8079844206ac0ad8c5a80e300740368229034233bc05d855480db00740d08cef0116000407c400f8002003c00fc5130a15003e00784130122000400e83e707920f3c1c8808b003e10745e5851f01e2128c235831d0322020c378401f80020f3c20983c900d9003e00f801d07ce00041ca853f001e0414084807900e2147c19984aa80e311ac15b819700e22cf40638ab280f3329411940718192035453d400f803a007c007848f00e1003e007801c80db11ac15b808b032e03ba00fc01d079e068200ec00108d60894004801d003e144c05f401f803a089400480d8803b007c0ac800901da089c2098001025a029400e80790a26089c0368543013d01e61128009000208a40d083cb017603ca00fc22500f2007c00480010a2611ac05fc5db056e04b40cb8ab301a22d5a00fc07907b2007c12080db000204b405f8554803f01e400f807907b203ac08040a9844202a403f4101802e000411f8221036611dc03f4079800201e407dcbc30a15020e49e88f313d204644b24079844a0024000807902b603cc31c8019017608fc0414079800204b41208229044e08c403c800900e2022c1d5830300fd01e60048241000201e4079c2b7025a03ca03cc07901150366000812d01b203e615b80f3855203be07780d1018629ea077cb29018e2a2a06cc001017f0f441d382b70552036409680be81b303bc12e892512a203644a740ef91be03cc46240ed82b2085c23a872281d72f0c1ec4061844a18e4081806081d313d460e40db834e144205fc7b906b62d6204fc0190176124a041c113010619cc1d4839881071a64285407f8442203a03cc3cb0a1501b623d817f0b51019e07782c880c300f431c404187c60102024c1bf08dd01160c8893d0de2278c2ae89e8807b0c5c6324037941a0f0c51c402183d607cc251813a80030024000400b8566323a000c2230001001e4e789d50eae276a000c00b0002001c647856901b601b407d40078016001c010812518f1008600580010342001c2888037004211f4181803c806f03a42274021801600042908159042a150400d8c77006d001e0038021001500de67981ab0b2a113423d400780160114024823f04360bc431c8037000e0bd2022c0490a5e0004112822700c205841bb846d006e019c03f8345008a144c1d4819100f101fe1128419009214bc112806100ce0bc455481c113e101e63b0826111ad019e20c813908f9018611281a508310126103800b000231dc1128241089e027c11381bf00c2086c024807905c20bd40888bdb024a045408683ad01f20f645e2851106e601bc22d800d06de01fc033814711c2269c579893280cf09840eb404984360122030c00b0482027c1128001008a1444030813d08fa04ac2a54061801631dc112844f04820114288845b044e06fc1038d4500c20b84261849d024a0b34151800d04020e3402184d10c2a184c29b8bb3052635c449a40618016000401ec1250079010e2fc89da807b0b3408884fc8017002c094843d001600041128cef0089002e111830b0086002c35a803d0432186c63c403d80022f0c35a8c0100c200f4033861b05a1019e000851117862fac26e8049010627bc24c406180022f0c1128beb094a112c65180490c0d00f601e832f0b1d002e185800118020184288804308fa002c03386090b1d002e5e581590952002c36a406786161444030847d00860894000851106ee02fc08384c30596069408481050482089c6038066817f144416882cd034a130c0888241044e301c08a8067837e0d144f883b080c3010c185800100c212a46a2851307663004112813d017e057401e8067048207c404881b506ee0d14186862108b20e9407682a3020e0404075813502a2055c203811b0d89055e08d86c282a309844634135826a0544203811b0dc1054610088d90dba0a644d14135826a1b8c14289ba826b098447b4101840203ac09a84c9152503b612080910002144c1d98c01059a045c076820101d6040409ac7b90fbe24c41fb892e8203132455a40ed81da24c44978407125903b615580ed0d7603ce46c836d11b903b648986bd121213d40a940bf8002351409e80611802316c31c854b0982090418b83470c0d) (ReplayFast.packedGroup 6 0x14c3cb827c80a709c402983c70026001c434405388aa01fc0c0801305723404319862b0a722ecc02d8291053e0a74371806b00e2014c377865d0cb61b0414680150dd9014e15c829f053a01c4148818100ba1ba468086350bce18ac5d986330a7218b42db84fb015e014c1fd883106d2039432f807a80bb085468086350bce18ac5d986330a7218b42db84fb03020ae402e8d2700a60fec418836901ca196403d40719a0218d42f3862b176618cc29c84fb000e060420886550cae1a4c1fd883106d2039408f870080d7004c03f805b053e1b8c68086350bce01c4370405b9a0218ac5d986330a7218b403f800703020ae427980b100b601ac335866d110203240e4828d002a21ba02dc0b11a0218d42f3862b176618cc29c862d0b6e13ec03f80070302004c15c84f3016e072410a80bb090601746938187060a033402d88311a9a0da41b283fb096e0cb4198808107ee083416b83150a9215f205bc007084902c6153807f000e03ac06a407f88aa09f203ac49f08ea092a038c63d1939017600380d8805b13cc286862d00fe1b44064401384e2076c111801301620174173827700e213ec13c80f9005a1cf43978d01016a18b4319886f0c0614e421480b70acd01c60ed822300260b9c05880df0059017613882e704ee00b406f84f304f203e4388867909963402016c71904f20f1439e81bb0e5d004e05881db0a12004c13881db044603c40ed822304ee00b4279862704fa157c1df80d3019e21dc355805d0f4900b60ed82770446037c016848504e20d54444402d83b6088c06f80b1005a10440388075037603ca016c1db0446037c01640b183b603bc11180b101da03c611580a281db03b407840f984f20efc39940f78bda3202078c27104ee03c2079c27100d503b613b80df01d902c60ed80ef04ee088c05880eb04e203c628485ad04f903be0948c7881db1c6427d82e701da01d42c583ae81db0d5438c40b183b6088c06d80df01d600b613b8271016209f2009c21518e60abc009859d0355004e10a802d009a061c0f58013038d03ae65380a281c7086c23a83da81bf0f2416240db856631ca06cc4110ebe0d4a06ac26504e20c9a00cc01904d5013e356804e81a30ee4152405f80be190a066c62d0c660b6c064c6a70e3a20f2063c29f052219ea025c2e5073500562c980150632012a05fc3ef0b7502ee2f6886f1a0a10a43018871016f12c41fa40b5894632aa058c3c510c502a61f780a101fd02960828250814711c4233829f07b9027e116817a81170e5c16c80b5016e029a042c1250f05020e1e28718809f013c3d4407f8d521c7441f407d8ae220ea03dc1fb182501e603c826f04b21d0203cc72d04c620a203ac3c500e301c414f829d0d2901c63d182a10d5101ae03586a680db13ec29e406b85420a7c3d04061877a1c3202fc0071755011612f85ce80870dec28c402785d22032012ca0305d227aa011c3cf0a25007e1fe8630800f088c003401d8c4e18942e585f1086a13bc21383891419006e18c849a8023109c223400f87660e52004c3cf0161001e0528225001e1484003801b19de0044000808300120aa400c80bb056e12fc051401b8106004425f800108d60adc0cb80448023003c2908015000e0fac00d800f0106148400a80070002090463b80110f76144c03083b30f760244292806c8023020c113847b0021006e11f815901fe01840374007844a003c290800101f6006c0428001001e01ac695808300ea040c00380230a7e0aa41c682b7003e2e6400e802480470214035800f000e020c0458001056e006c6958075096a040c00f80251a560e3400082b71a5612d400d807517320076021845d0bfe09744aa4007810a01ac695800f000e020c29f808b00020adc1c6801d07a206b45ca401d80020adc16f8d2b073a0b7400d8075020606045c28b91171e00740d281a7047e2e2455b8b1b004601f40b3401d8646037c11a818116da04c45e28343067e2be45c9807b004e017c0e9814e801b283c2fe8940800f003c25a808b00d6006c0428d2b00ea040c0418001056e007c012800101160074042806b1a56003c00d8075010611ec22d81030a4a00340a08006801b000415b800f00ea09040068c11015100961458070803b0214041806b1a56022c1698001056e06041bb801d073a00241c68ab7171e2e340128b92803b021400082b70802007203ac1590ab501ae041807505ba01e400784b50002006c042807f011601ac0ac801080d70714035407f80ea003c04f801b010a01fa03cc001001e01d416e84b5010a027c066807908f6002428982a9056e0f441d480a3871a2adc0638b4080f3006c03f4075801e01e403a80c905c501d603a82f30146104c257406b856e007c1b8838d017e14945c98b8d170a01ac03883bb064a158c3f240cd88ee0682008c009002102fe1548201017d032603c831c817f0adc292838d00d601c441383bb1719022e00082a880f3006c042807900ff125424e84a3037d01e60d085130342021405f82df001e12d41868001056e0ecc004807f02b2104c251807903da02440da82070552022c03680c901a203344708953138a24cc090812e81a324ac1478948819b0e2c17489550e4a24d2064c3711352038c2598b9280db080403586270b9601b2045c9c11392101c4d6407f8342021405f800f05be)))) (q (q (ReplayFast.packedGroup 6 0xee27a86410b0a189c2ee804700b6006417e837b061a33e201ac5db07b20162017c0270a22003c15982cb0172067c128401b9406046c37f401389d20a1a007c005004e13ac1e983b7001613d420085e3001e2d8407386270ba6004c4fd80c30a020e82009c0cb00cd003e09284eb07a60edc00380ab101610042f18b22800b009c1598005004e1444166810500e500161158027000a0acc64f40058026009c005804b009e0104003804f00360fb404583b308f6001415c84f50486084425f86270bce08bc06e8b51007623344138cbb05ca0c340a08d1b014e00d40178c69035e093c007403b947604745ff870e801f13d429b864d0c8217bc108800508f612fc003813f001e01245c38d1b006a00ec13f8afb16e6074c3e84041801613d429b864d0081013e00d804d045a0fb41eb808905b2187a00dc01b009d013615980b90f09012e1b180268093084425f8007030204fc02f852b170e2dcc140856d024e083c4a3404184220102009c7e3002500664588817029610aa007c2e5001d004e0098027001608ac1598c9f00360acc63984c30566001c024851d059a04141288175177e331400c849c8093130c17e80490631006e15987850172006a009c02700160acc009401b8802178c1b8803307820f5c5d14013802604940328085042a08ac00d401387de01bc27a8ca50c8217a4003800508f6004c10a8063009a06cc0a0804b012200b2037c7850216049404280fd02d60854037407380e6094202cc00508f62c92023c8ab145e250c40984270425009e04680271a8a2f0c003818109ea159405b838d017e148c320853709fe02a441385b30c622ddc0db84270bde1854326805903fe11142688083008e1d1a062c6150c9a020a00fc4b1003d02de22e80be804f02345e1802719de001c05b8c01018a159405f842708ba03244a8884b0786021c1bd856e819312cc27f8269161621a409081370add02de6a2808c804f02345e18007019202dc2888d4508b602fc2b2802710ca12cc27a801f10cd009e0138269019a13344af40cd896613d400f856e8193023400380b70a260f3c06240b7811a35145e1800709ea02dc05f40c58862252a05bc0b704d225644a88709129902de4328871016e21a205dc0bb10c102fe436826912a902ee1348948804f13d4013401f8a02007a05bc4f50e1102d6461845d1179016e5068a111122201c213845d00b5026627a851b0b1221cc49d87f70dd6052c04c81ca816311d40d840ad87f207d2054c4b319ad02861fc82c11875020e2598082810f03a411d82c881070afc6b84077891a2242038c08706ca15da036c4f50c4a19042f885c700e21224036407191860e14508406d941a0e1445e406b89661342034c4f5101a1fc439a886c80a7266417489a8801f0014007404f897e0dc4002847b042200cc5d2403d89ea2f44406823b117900b627a86250be232c400a88bc8027276427a86250be21684658400f89ea003c406881e801f13d439a880d1179002e15680010016003c01682ad0766073427a827101a6033c1e286a9110e054c115883e801f00b4156800b0766073427a8013045609c406980cf077e1aac44981531081002e01682ad001e09dc005803c805b0ab4000802c807f032c64e403d81e209f2016c02d04e20f1c434402d801e00b4138879e805b08ac13882771a0218d42f3862b176618b415682b9001e090c13e819b009e210c3328667061e327420683f7023e1924102854e803700f431b401589ea1022009c7d519c208bc053400f844634e4007800b002a004c38c8d39054e02b413b801b04060f14029401b802a004c00782770456006c1f485ba80371c641e2802c802734e41538015015a003c13b80b5040632ac25480130282337c2f6806c802b005469c400f9a7209dc0588215001e006c2548070803734e40588215001e020c00d82a7015a081c13b80711a020fc403486330a721354092836100d60d32007cd390162085400d83ef054e02b41038277017e080c21484b10a2a1ae400780f70c29006e69c80b1042a00fc00d808304ee02a413e403f89520794009401b9a720a9c0588215015a006c00983ed00ee028200dc20704ee1bcc30781dd007e0ecc116851502c6080c062801a815308ac054807c814308bc0508636816334e4057c2b3059500fe1cc803f06cd02a613780c680c7018c054404b8282012c21b402d89f609c4016407181063404316859f0bda1c6427d858b00e22fb411b837c815b09e41f240718e3201c4697843309de0e1c11c837c8143029c17f408d800e27d2040c1050f0901fe65d886e80d701a41f88cb500d603f203dc06909421b541f881250d2d0196050806480d70234056405d8d060a543a840539a0218ac5d984fb19521cfc28a4015842a305c63940138026088c00a4013802634e200ac01304be004c284800704a5004e029801300ba088c173401380a601ac02e8223002609e4397829f0cfd004e13c807f00ba09dc111806b00a6004c03d852701020a7c06382370d1600541b2829b0d1102061118679052a08ac394407f80ba088c03582a701e101ee39b829f0d0901ae13c801300a60174111806b04ee0f1c13e407190f209bc3bb406b84e21cda02ec0530b79016e0a580e880a7016c13b8053000e074202dc05b00a6017414f86e480bb001c435405b8026) (ReplayFast.packedGroup 6 0xa740d14005801a002c002826d10e50016006800500161dca006c00d0a260054111801d002e006c00c84a7087e31e200dccef0a2614442398223076600b400d826d10cd006e136879f10da21940be84ff07fa17ac2f985cd0b96103c1d04017801a144c1e78223003a09b44314015844600340128513079e0ecc6778005003600541af822b06c600b404783870b86175413688a9113a21240de86b6802b003467780250042006c2898511000a116c1d980270b02005c3dd801f0136005462080bb07fa035a00fc4f5002a1bd400f8c40802f0a0c00b4027801a009400d8363004d00b61bd837904da224a013c22b0a260ecc677801704da01f200dc00d0a260f3c67784f5003608ac1b180268043088c288845b0a260f3c1d98005005a0d8c010835f0b02051c00d86cf0176026c01081d90412051c27a83010e422eec30a80bb188206d402a84d0803709b400d402d8a260f3c1d98cef0456028c27a8027002f13d431385cb012a005a013c02704da221a013c26d0d5220fc04e8884804b088c00ec005003a003428983cf076633bc002822b09ea009402184f5004e031c02e87330cf20274394401d86c60072013c803059100963bf86810efa02743a7401590ca099c4a6400f84e62562006c223002a003417c8005001e15ea00dc273109d003e007800d000a08ac00d826d10e208ac28983b30a22116c012836300f9009627a86270c4a218c2e5802505d22184254824d10de06a42024025973e13bc2ec401b8ed21cb401784f50c4e172c3b18bbd0ecd003e111800d001e006c0168018803708ac0028c010a2211cc01680270036144c1d980250e561ccc394812104e900960028024805b14442398513076600146008c79022e2c841518031005a300463c811716420a8c13689830bca13fc28088988063009c3b485d10bc9009e27f85010f11003e006800f000a006c00c8d7b000a300427a80270e5a0a5c3aa40278c4e18ec01285e717661cac0508732801f009c002851108b6144c1d9822b001e09b44384027800a144422d8513076608ac0078027005b09b44344027800a144422d851307663004115800f004e00b4136807d10ca0fbc28083f90b76143c437402d980213d4016826d10c9009e27a8149031a009c01884a9160a102c2fa403198ce01f2013c02d10c9003e60084f5001e1e443c5853b0059003e3b48c010e5a13d400784a3004e00be148874a801f003c63380c6805b0fe428081ef187e30b2013c5370eca1dbc280853c801f13d431d800f1766045c16682a318761d92006c22300190086139826d0f3900360068015804209cc00a8020804b09a43aa4021800a00762e487548037006c139826d10a9006e39b82690eb10066139801584da212a007c0c10e6100360008363001e08ac002851108b6028c0578d130006003400e80150036006200ac0a30b56005200ec51109b2144c689801d1696155200ec0050439006e05581451a52051c0c7811b0b7e297a00cc26d00fd000e0018105043e09445f5809e802b32ec3b74013856602e4128400f801a127c1158511001e135c0918496801f00341688beb000a0acc116817b01490036057821f000b08ac00380050dea036c0028007045615ca002c027000a04a421e4005804e0d8c013800d05f2001c00680270436001407180b1006208b40b24005800a001c005800d1786202c01380ab001e004c2528ca71786001c00a845b098a138200ac80b00350036013800b000a003c00680db002a35142764015800e0054405801c802b001c288851308b60ecc00a808f0b7e024c01080e1029621ba00ac019002a0eec0af82e9056a06dc3f2400d800a001c055800f004e002c012880b001a072410a84a9006a0f642ed8177087206041218b15163207dc0b88c330afe0b0c588861b0a3d00360078005004e002c1158007004a0f6440580ab0bb6026400681c3162d00960038d450a2600b41158025011e16fc04980e10df500961d98024805b0854254851f0c360142012c4f50c4e190431d851b0b9616146188579002a336c4978867137e1fac02b86e0802b218c00a814b0fcd006627a819d119a2034505400f800a009c005800f06c60062009c5db07b2004a00cc2a71786001c4058bc30bb6329c03a821b000e13d432085850032006c22d803906c22fd408b8782803700b40208076801f009c00d8005001600bc00784ec803b13d432085e9003a049c245845d0912009403880a8801f009c00d8005001e00bc005800709ea189c2f3804d006600dc5008a030196033c64e4037806e025c05a40378ffa109c27a86270bce00f41c18381010e22c401f88aa8067009c002801b005e002c003807b0456016c0208037016a13d4320858500da10bc11e402f9a8a14440d4845b005e128c02880f5030e05045e880e9084e014a017c45b000e00bc15187210c9a01a40af8d7100a500be22d80070596081c390861500d2057c03580528037001400380ab004e002c017880b0036176c1ec803306e22c7a00ec4f5005a007440282e913d900de1ac845d006d006e003880b045602ac01d85db07b22c4400d8099042a1e0a01ac007101602ac01a404189ea19042c280190c4e172c66e8046807700ec159808080771284003880b0456130c06d84f500b60bf401d86270c820c3405a85dd0b0a00640b485751025)) (q (ReplayFast.packedGroup 5 0x1c0058872801f000c03c8018801b000c2c88754801327d40038012800b0014004800b84e2000c2ac4009800a0084000800303b621ca002c0210002000c00580051a8a3572002c02100161444007847d0002116c4358015000221b425980031052004430984d1040e17ac24482e51aae17842e18017003e02cc00288690ad21a945a2800910c50016015800110da12cc26784270cd20ef403080e5160a00141fc8c0d015a1a9417583110c9e0bec0d485a306fe17bc296800c802f21b425980031052004430984d1040e17ac6ab8141099e33bc4348b05004607543cf84a903d9002e0108003001e005c00f851318020ecc00e8d4504ae238c47088d9012e002c1c587b511ae0854254846109e10076001826d0651005e2888021001e116c000800304da095c33786710e82351447188e1002e35c41518c73003a13c200bc4b3084e141427c864d0c9e19442f685ef0a72355c222844709a2050c0a682fb002e1834298856a8043000c01083cc802312cc2818bb30bee00446b840238a0619045bb85ef0023091400840218006008400380290e81008612e8003000e00a43aa400f801e0004010400f8042001c007402190e2000c12b88e6801f003c3b8401f8042007c43240218006095c46d401f8006001c3b28001129a096c46d401589ea005200ec82902961ed200dc00310510066474877304aa21ca00bc1f703061512009c003008900161da83f906f2073c188864d0ca6167c2f380bd19b1000e0018007000a00046714003800600142c34003800600146a0400d8a0a34ec223400381b6000c0028528800700340018005002633bc00d4013801a0064002801b00060014115802306d60d8c00b80130f0e034434340178f0209b4444400d803e000c002800d19de22e4677801c801b001400f8021001a007445c400d800a00345e185111a8a005c012845b000a1084105853718fa215c06288b2804b169c4b5401f80060094677801e804b0014012836309090096002886b004200140128a2318fa2822012c0050a260ecc1b186f7134e0cec4da40218006001401189d28037006c3ca4003800a14a4001801f800a274a00ec005113d006e13688b8803300141ab4017912e09a44bb401589f221aa001c0051a8200140018d450b0d004e136886a8007004c5e182b30005004e0098cf480070b3400182ca8027005400b8511033e004a00bc513002a0f2c002822b06d60b2c151800d0c762ecc00b89bd073e273200bca351ae228ca00ac511002a067c15980a50599005628983b304560b2c1688117054600141b580c1138a2fdc27385e4801b13dc27c8888800b088c002400b8296) (q (ReplayFast.packedGroup 1 0x2f0c00440038006001a000c261001a0004005400d84da006a001c00303b5002e00180288013002400e872c8013000400640078012001c000800e800f) (ReplayFast.packedGroup 0 0x280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19182 : (runProg 6 (evenMask 217) (s19182,get4 s19182 0) p19182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h76 h79 h89 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19182 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5271 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R Z5766 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3801⟩,⟨⟨(R u7 Z342 7),Z5370,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z6760,Z1461,Z1461⟩,(R (R Z2718 u100 100) u114 114),Z4911⟩,⟨⟨(R Z704 u94 94),(R Z5473 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,Z7049,Z1791,Z1791⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z5030 u109 109) u114 114)⟩,⟨⟨Z970,(R Z5629 u109 109),Z970,Z970⟩,⟨Z2145,Z7624,Z2145,Z2145⟩,Z3550,(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5307,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5804 u114 114),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R Z2503 u128 128),Z3835⟩,⟨⟨Z484,(R Z5390 u109 109),Z484,Z484⟩,⟨(R u62 Z1520 62),Z6809,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2806 126),Z4937⟩,⟨⟨(R u12 Z777 12),Z5503,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z7164,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u63 Z3228 63),Z5069⟩,⟨⟨Z1006,(R (R Z5663 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2212,Z7822,Z2212,Z2212⟩,Z3620,Z5197⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5864,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2629,Z3876⟩,⟨⟨(R u12 Z551 12),Z5413,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 Z1612 28),Z6869,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),Z4968⟩,⟨⟨Z864,Z5549,Z864,Z864⟩,⟨Z1966,Z7264,Z1966,Z1966⟩,Z3353,(R (R Z5090 u36 36) u100 100)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5684 u36 36) u100 100) u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2254,Z3696,Z5218⟩⟩,⟨⟨⟨Z270,(R (R Z5352 u36 36) u100 100),Z270,Z270⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6736,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,Z2670,(R (R Z4205 u36 36) u100 100)⟩,⟨⟨Z653,(R (R (R Z5448 u36 36) u100 100) u114 114),Z653,Z653⟩,⟨(R u65 Z1698 65),Z6896,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2926 u128 128),(R (R (R Z4994 u36 36) u100 100) u109 109)⟩,⟨⟨(R Z913 u114 114),(R Z5602 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2030,Z7483,Z2030,Z2030⟩,Z3458,(R (R Z5127 u36 36) u100 100)⟩,⟨⟨Z1106,(R Z5711 u114 114),Z1106,Z1106⟩,(R (R Z2318 u46 46) u61 61),Z3758,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5277 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1195,(R Z5777 u114 114),Z1195,Z1195⟩,Z2463,Z3808⟩,⟨⟨(R u1 Z405 1),(R Z5376 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u89 Z1484 89),Z6780,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R (R Z2740 u54 54) u61 61),Z4917⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5481 u109 109),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),Z7073,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z3071,(R Z5036 u114 114)⟩,⟨⟨(R u28 Z978 28),(R Z5639 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2161 u46 46),Z7704,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3570,Z5160⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5315 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u89 Z1271 89) 121),(R (R Z5824 u109 109) u114 114),(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,(R u57 Z2512 57),Z3854⟩,⟨⟨(R Z488 u76 76),(R Z5394 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1560 63),Z6816,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2818 126),Z4942⟩,⟨⟨(R u79 Z794 79),Z5519,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,Z7193,Z1931,Z1931⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5074⟩,⟨⟨Z1015,(R (R Z5667 u36 36) u100 100),Z1015,Z1015⟩,⟨Z2224,Z7850,Z2224,Z2224⟩,Z3644,Z5201⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5337,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z1349 28),Z6457,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2645,Z3880⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5429,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1653 u92 92) u94 94),Z6882,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2884,Z4975⟩,⟨⟨Z879,(R (R Z5587 u36 36) u100 100),Z879,Z879⟩,⟨Z1974,Z7280,Z1974,Z1974⟩,Z3382,Z5100⟩,⟨⟨Z1076,(R (R Z5690 u36 36) u100 100),Z1076,Z1076⟩,Z2269,Z3712,(R (R Z5223 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5356 u36 36) u100 100),Z293,Z293⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6742,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2679,(R (R Z4267 u36 36) u100 100)⟩,⟨⟨Z663,(R (R Z5452 u36 36) u100 100),Z663,Z663⟩,⟨Z1729,Z6900,Z1729,Z1729⟩,(R u57 Z2936 57),(R (R Z4999 u36 36) u100 100)⟩,⟨⟨Z926,Z5610,Z926,Z926⟩,⟨(R Z2052 u36 36),Z7498,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3498,(R (R Z5131 u36 36) u100 100)⟩,⟨⟨Z1121,(R Z5730 u109 109),Z1121,Z1121⟩,(R u126 Z2388 126),Z3763,(R (R Z5249 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5289 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z5786,Z1205,Z1205⟩,(R (R Z2478 u46 46) u64 64),Z3825⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨(R u62 Z1507 62),Z6789,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2748,(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5486 u109 109),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1893,Z7078,Z1893,Z1893⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z5057⟩,⟨⟨(R u28 Z985 28),Z5648,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2177,Z7786,Z2177,Z2177⟩,Z3591,Z5175⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5321 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u89 Z1279 89) 121),(R Z5833 u109 109),(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,(R Z2581 u54 54),Z3861⟩,⟨⟨(R Z492 u76 76),Z5401,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u79 Z1582 79),Z6837,(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u63 Z2827 63),(R Z4946 u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z5525 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7201,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3319,Z5078⟩,⟨⟨(R Z1021 u92 92),(R (R (R Z5672 u36 36) u100 100) u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z2241 u105 105) u123 123),Z3651,Z5205⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),Z5343,(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6716,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R (R Z2660 u113 113) u123 123),Z3884⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5439,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6887,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R Z2900 u54 54) u64 64),Z4982⟩,⟨⟨Z887,(R (R Z5591 u36 36) u100 100),Z887,Z887⟩,⟨(R u7 Z1984 7),Z7397,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390,(R Z5107 u109 109)⟩,⟨⟨Z1081,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1081,Z1081⟩,(R (R Z2290 u76 76) u100 100),Z3719,Z5233⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5360 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6749,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R Z2690 u36 36),(R (R Z4323 u36 36) u100 100)⟩,⟨⟨Z689,Z5460,Z689,Z689⟩,⟨Z1756,Z6911,Z1756,Z1756⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),Z5010⟩,⟨⟨Z942,Z5614,Z942,Z942⟩,⟨(R (R Z2077 u100 100) u103 103),Z7565,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3505,(R (R Z5135 u36 36) u100 100)⟩,⟨⟨(R Z1127 u94 94),Z5750,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2394 126),Z3780,(R (R Z5253 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5300 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1223,(R Z5793 u109 109),Z1223,Z1223⟩,Z2491,Z3829⟩,⟨⟨Z459,Z5385,Z459,Z459⟩,⟨(R u62 Z1515 62),Z6800,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2769 u125 125),Z4930⟩,⟨⟨(R u12 Z770 12),(R Z5495 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z7124,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u62 Z3190 62),Z5064⟩,⟨⟨Z997,(R (R Z5658 u36 36) u100 100),Z997,Z997⟩,⟨(R (R Z2186 u105 105) u122 122),Z7796,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3610,Z5193⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1300 28),Z5845,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2613,Z3868⟩,⟨⟨(R u79 Z538 79),(R Z5406 u114 114),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1606,Z6857,Z1606,Z1606⟩,(R u63 Z2836 63),Z4950⟩,⟨⟨(R u89 (R u65 Z845 65) 89),(R (R Z5529 u36 36) u100 100),(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1954,Z7224,Z1954,Z1954⟩,Z3335,(R Z5082 u114 114)⟩,⟨⟨Z1032,(R (R Z5678 u36 36) u100 100),Z1032,Z1032⟩,(R u12 Z2246 12),Z3675,Z5212⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5347,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1398 28),Z6726,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2665 u113 113) u123 123),Z4065⟩,⟨⟨Z609,(R (R Z5444 u36 36) u100 100),Z609,Z609⟩,⟨(R u1 Z1668 1),Z6892,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2917,Z4989⟩,⟨⟨Z901,(R (R Z5595 u36 36) u100 100),Z901,Z901⟩,⟨(R u7 Z1992 7),Z7458,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3451,Z5120⟩,⟨⟨(R Z1101 u54 54),(R (R Z5700 u36 36) u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R (R Z2294 u76 76) u100 100),Z3737,(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5366,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6753,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2710,Z4905⟩,⟨⟨(R Z699 u94 94),(R Z5467 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7008,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u62 (R u57 Z2972 57) 62),Z5016⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5621,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z7602,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3534,(R Z5142 u114 114)⟩,⟨⟨(R u7 Z1137 7),Z5758,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u63 Z2407 63),Z3787,Z5258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5273,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),Z5772,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2454,Z3803⟩,⟨⟨(R u7 Z343 7),Z5371,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6761,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,Z2719,(R Z4913 u109 109)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5475 u114 114),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1805,Z7059,Z1805,Z1805⟩,(R u63 (R u57 Z3031 57) 63),(R Z5032 u109 109)⟩,⟨⟨Z971,(R Z5630 u109 109),Z971,Z971⟩,⟨Z2151,Z7631,Z2151,Z2151⟩,Z3551,Z5155⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5308,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z5805 u114 114),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,(R Z2504 u128 128),Z3837⟩,⟨⟨Z485,(R (R Z5391 u109 109) u114 114),Z485,Z485⟩,⟨Z1553,Z6812,Z1553,Z1553⟩,(R u126 Z2807 126),Z4938⟩,⟨⟨(R Z782 u15 15),Z5504,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1924,Z7167,Z1924,Z1924⟩,(R u63 Z3231 63),Z5070⟩,⟨⟨Z1008,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1008,Z1008⟩,⟨Z2213,Z7843,Z2213,Z2213⟩,Z3632,Z5198⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5332 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,Z2632,Z3877⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5415,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1623 28),Z6875,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4969⟩,⟨⟨Z873,(R Z5564 u109 109),Z873,Z873⟩,⟨Z1969,Z7266,Z1969,Z1969⟩,Z3359,Z5091⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u12 Z2255 12),Z3707,Z5219⟩⟩,⟨⟨⟨Z290,(R (R Z5353 u36 36) u100 100),Z290,Z290⟩,⟨(R u28 Z1403 28),Z6737,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2671,(R (R Z4207 u36 36) u100 100)⟩,⟨⟨Z654,(R (R Z5449 u36 36) u100 100),Z654,Z654⟩,⟨(R (R Z1706 u105 105) u113 113),Z6897,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2928 u128 128),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨(R Z914 u114 114),Z5604,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2038,Z7489,Z2038,Z2038⟩,Z3475,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨Z1114,Z5715,Z1114,Z1114⟩,(R (R Z2319 u46 46) u61 61),Z3759,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5282,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1197,Z5779,Z1197,Z1197⟩,Z2472,Z3818⟩,⟨⟨(R u65 Z415 65),Z5377,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u89 Z1490 89),Z6784,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R (R Z2741 u54 54) u61 61),Z4918⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5482 u109 109) u114 114),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7074,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u28 Z3091 28),Z5037⟩,⟨⟨(R u28 Z979 28),(R Z5640 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2162 u46 46),Z7731,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3572,Z5162⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5316,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u89 Z1274 89) 121),(R (R Z5825 u109 109) u114 114),(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,(R u57 Z2518 57),Z3858⟩,⟨⟨(R Z489 u76 76),(R Z5395 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u63 Z1566 63),Z6817,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2821 u114 114),Z4943⟩,⟨⟨Z800,(R (R Z5521 u36 36) u100 100),Z800,Z800⟩,⟨Z1937,Z7195,Z1937,Z1937⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5075⟩,⟨⟨(R Z1017 u92 92),(R (R Z5668 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R Z2236 u105 105) u123 123),Z3645,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z5340 u36 36) u100 100),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1358,Z6661,Z1358,Z1358⟩,Z2646,Z3881⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5431 u36 36) u100 100),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6884,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2885,Z4976⟩,⟨⟨Z882,(R (R Z5588 u36 36) u100 100),Z882,Z882⟩,⟨Z1975,Z7284,Z1975,Z1975⟩,Z3384,(R (R Z5103 u36 36) u100 100)⟩,⟨⟨Z1077,(R (R Z5691 u36 36) u100 100),Z1077,Z1077⟩,Z2271,Z3713,Z5228⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5357 u36 36) u100 100) u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1407 28),Z6743,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2681,Z4269⟩,⟨⟨(R Z675 u46 46),Z5455,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1734 u36 36),Z6902,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 Z2939 57),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨Z938,(R Z5611 u114 114),Z938,Z938⟩,⟨(R Z2053 u36 36),Z7500,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3500,(R (R (R Z5132 u36 36) u100 100) u114 114)⟩,⟨⟨(R Z1123 u94 94),Z5736,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2390 126),Z3775,(R (R (R Z5250 u36 36) u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5290 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1207,(R (R Z5790 u109 109) u114 114),Z1207,Z1207⟩,(R (R Z2480 u46 46) u64 64),Z3826⟩,⟨⟨(R u12 Z452 12),(R Z5382 u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u62 Z1509 62),Z6790,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2761,Z4926⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5488 u114 114),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1894,Z7079,Z1894,Z1894⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z5058⟩,⟨⟨(R u28 Z987 28),(R (R Z5653 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2180,Z7790,Z2180,Z2180⟩,Z3593,(R Z5178 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5323,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u89 Z1280 89) 121),(R Z5838 u114 114),(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,(R Z2582 u54 54),Z3862⟩,⟨⟨(R u12 Z503 12),(R Z5403 u114 114),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u79 Z1585 79),Z6852,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u63 Z2830 63),Z4947⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7202,Z1951,Z1951⟩,Z3325,Z5079⟩,⟨⟨(R Z1022 u92 92),(R (R Z5673 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2242,Z3663,Z5206⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5344 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1395 28),Z6718,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R Z2661 u113 113) u123 123),Z3885⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5440,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1659,Z6888,Z1659,Z1659⟩,(R (R Z2902 u54 54) u64 64),(R Z4983 u109 109)⟩,⟨⟨Z888,(R (R (R Z5592 u36 36) u100 100) u114 114),Z888,Z888⟩,⟨(R u7 Z1986 7),Z7398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425,Z5112⟩,⟨⟨Z1082,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1082,Z1082⟩,(R Z2291 u76 76),Z3722,(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5361 u36 36) u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6750,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2697,(R Z4437 u109 109)⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨(R (R Z1759 u100 100) u114 114),Z6912,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u62 (R u57 Z2966 57) 62),(R Z5013 u109 109)⟩,⟨⟨Z943,Z5615,Z943,Z943⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7566,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3506,(R (R Z5136 u36 36) u100 100)⟩,⟨⟨(R Z1128 u94 94),(R Z5753 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2396 u109 109),Z3782,(R (R Z5254 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5301 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1226,(R Z5794 u109 109),Z1226,Z1226⟩,Z2493,Z3830⟩,⟨⟨Z473,Z5386,Z473,Z473⟩,⟨(R u62 Z1516 62),Z6801,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2770 u113 113) u125 125),(R Z4931 u114 114)⟩,⟨⟨(R u12 Z771 12),(R Z5496 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7144,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z5065 u109 109)⟩,⟨⟨Z999,(R (R Z5659 u36 36) u100 100),Z999,Z999⟩,⟨(R (R Z2187 u105 105) u122 122),Z7808,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3611,Z5194⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5328 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1302 28),Z5848,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2619,Z3873⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5409,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1607 28),Z6858,(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2848,(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R Z5530 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1959,Z7257,Z1959,Z1959⟩,Z3337,Z5084⟩,⟨⟨Z1054,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1054,Z1054⟩,Z2248,Z3677,Z5213⟩⟩,⟨⟨⟨Z247,Z5348,Z247,Z247⟩,⟨(R u28 Z1399 28),Z6731,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2666,Z4077⟩,⟨⟨(R u79 Z628 79),(R (R Z5445 u36 36) u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2920,(R (R Z4991 u36 36) u100 100)⟩,⟨⟨Z904,(R (R Z5596 u36 36) u100 100),Z904,Z904⟩,⟨(R u7 Z1995 7),Z7463,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3452,(R Z5121 u114 114)⟩,⟨⟨(R Z1102 u54 54),(R (R Z5702 u36 36) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2310,Z3738,Z5240⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5367 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1416 28),Z6755,(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R (R Z2713 u100 100) u114 114),Z4907⟩,⟨⟨(R Z701 u94 94),Z5469,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1779,Z7036,Z1779,Z1779⟩,(R u63 (R u57 Z3019 57) 63),Z5017⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5622,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u57 Z2089 57),Z7609,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3545,Z5144⟩,⟨⟨(R u7 Z1139 7),Z5759,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2409 63),Z3789,Z5259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5274,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),(R Z5775 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2459,Z3805⟩,⟨⟨(R u7 Z344 7),Z5373,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6763,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,Z2731,Z4914⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5477,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7068,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u57 Z3032 57),(R Z5033 u109 109)⟩,⟨⟨(R u28 Z972 28),(R Z5632 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2157 u46 46),Z7659,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3566,(R Z5157 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5310,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5809,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,(R Z2506 u128 128),Z3839⟩,⟨⟨Z486,(R Z5392 u109 109),Z486,Z486⟩,⟨Z1554,Z6813,Z1554,Z1554⟩,(R u126 Z2812 126),(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u79 Z787 79),(R (R Z5509 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1925,Z7168,Z1925,Z1925⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5071⟩,⟨⟨Z1009,(R (R Z5665 u36 36) u100 100),Z1009,Z1009⟩,⟨Z2220,Z7848,Z2220,Z2220⟩,Z3633,Z5199⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1346 28),Z5869,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2634,Z3878⟩,⟨⟨(R u12 Z553 12),(R (R Z5419 u36 36) u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1630 u64 64),Z6877,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4971 u109 109)⟩,⟨⟨Z875,Z5570,Z875,Z875⟩,⟨Z1972,Z7267,Z1972,Z1972⟩,Z3372,(R Z5096 u114 114)⟩,⟨⟨(R Z1074 u69 69),(R (R (R Z5687 u36 36) u100 100) u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u12 Z2258 12),Z3708,Z5220⟩⟩,⟨⟨⟨Z291,(R (R Z5354 u36 36) u100 100),Z291,Z291⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6739,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2675,Z4257⟩,⟨⟨Z657,(R (R Z5450 u36 36) u100 100),Z657,Z657⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,(R Z2930 u128 128),(R (R (R Z4996 u36 36) u100 100) u114 114)⟩,⟨⟨(R Z915 u114 114),Z5606,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2044,Z7492,Z2044,Z2044⟩,Z3489,(R (R Z5129 u36 36) u100 100)⟩,⟨⟨Z1115,(R Z5717 u109 109),Z1115,Z1115⟩,(R (R Z2320 u46 46) u61 61),Z3760,(R (R Z5247 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5286 u109 109) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1203,Z5781,Z1203,Z1203⟩,(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨(R u65 Z418 65),Z5378,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6786,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z4921⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5484 u109 109),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1871,Z7075,Z1871,Z1871⟩,(R Z3092 u64 64),Z5038⟩,⟨⟨(R u28 Z981 28),(R Z5641 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2173,Z7775,Z2173,Z2173⟩,Z3583,(R Z5170 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5318,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u89 Z1276 89) 121),(R (R Z5826 u109 109) u114 114),(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,Z2563,Z3859⟩,⟨⟨(R Z490 u76 76),(R Z5397 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1574 u15 15),Z6821,(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2825,(R Z4944 u109 109)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5522 u36 36) u100 100),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7198,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3317,(R (R Z5076 u36 36) u100 100)⟩,⟨⟨(R Z1018 u92 92),(R (R Z5669 u36 36) u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R Z2238 u105 105) u123 123),Z3647,Z5203⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5341,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1367 u25 25),Z6713,(R Z1367 u25 25),(R Z1367 u25 25)⟩,Z2649,Z3882⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5433,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6885,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2888,(R (R Z4979 u36 36) u100 100)⟩,⟨⟨Z884,(R (R Z5589 u36 36) u100 100),Z884,Z884⟩,⟨Z1976,Z7288,Z1976,Z1976⟩,Z3385,Z5104⟩,⟨⟨Z1078,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1078,Z1078⟩,Z2274,Z3716,(R Z5229 u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5358 u36 36) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6744,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2684,Z4271⟩,⟨⟨(R Z677 u46 46),(R Z5456 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1735 u36 36),Z6908,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2940 57),Z5008⟩,⟨⟨Z940,Z5612,Z940,Z940⟩,⟨(R Z2055 u36 36),Z7538,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3501,(R (R Z5133 u36 36) u100 100)⟩,⟨⟨(R Z1124 u94 94),Z5744,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2391 126),Z3776,(R (R Z5251 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5292 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1219,(R Z5791 u109 109),Z1219,Z1219⟩,Z2485,Z3827⟩,⟨⟨(R u12 Z453 12),Z5383,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1510 62),Z6794,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2766 u113 113) u125 125),Z4927⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5490,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1897,Z7103,Z1897,Z1897⟩,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R Z5061 u36 36) u100 100)⟩,⟨⟨(R u28 Z988 28),(R (R Z5654 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z2183 u105 105) u122 122),Z7793,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3595,(R Z5181 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,(R Z5840 u114 114),Z1288,Z1288⟩,(R Z2585 u54 54),Z3863⟩,⟨⟨(R Z519 u15 15),(R Z5404 u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u79 Z1591 79),Z6853,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u63 Z2833 63),Z4948⟩,⟨⟨(R u65 Z840 65),(R (R Z5527 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,Z7206,Z1952,Z1952⟩,Z3326,(R Z5080 u109 109)⟩,⟨⟨Z1023,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1023,Z1023⟩,Z2243,Z3665,(R (R Z5210 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5345,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1396 28),Z6723,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2663 u113 113) u123 123),Z4053⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5441,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u1 Z1663 1),Z6889,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2904 u54 54) u64 64),Z4984⟩,⟨⟨Z892,(R (R Z5593 u36 36) u100 100),Z892,Z892⟩,⟨(R u7 Z1987 7),Z7411,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427,(R (R Z5115 u36 36) u100 100)⟩,⟨⟨Z1087,(R (R Z5698 u36 36) u100 100),Z1087,Z1087⟩,(R (R Z2292 u76 76) u100 100),Z3733,Z5236⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5363,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1412 28),Z6751,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2699,(R Z4439 u109 109)⟩,⟨⟨Z693,(R Z5465 u109 109),Z693,Z693⟩,⟨(R (R Z1761 u100 100) u114 114),Z6933,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u62 (R u57 Z2970 57) 62),Z5014⟩,⟨⟨Z945,(R Z5617 u109 109),Z945,Z945⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7575,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3527,(R Z5140 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z5754,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3783,(R (R Z5255 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5303,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5800,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,Z2498,Z3831⟩,⟨⟨Z476,Z5387,Z476,Z476⟩,⟨(R u62 Z1518 62),Z6805,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2771 u113 113) u125 125),Z4933⟩,⟨⟨Z774,(R Z5497 u114 114),Z774,Z774⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z7148,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u126 Z3207 126),Z5066⟩,⟨⟨Z1002,(R (R Z5660 u36 36) u100 100),Z1002,Z1002⟩,⟨Z2189,Z7809,Z2189,Z2189⟩,Z3613,Z5195⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5329,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1313 u25 25),Z5850,(R Z1313 u25 25),(R Z1313 u25 25)⟩,Z2620,Z3874⟩,⟨⟨(R u12 Z547 12),Z5410,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1609,Z6862,Z1609,Z1609⟩,Z2852,Z4959⟩,⟨⟨(R u89 (R u65 Z851 65) 89),Z5540,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1960,Z7261,Z1960,Z1960⟩,Z3341,Z5085⟩,⟨⟨Z1058,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z1058,Z1058⟩,(R u12 Z2249 12),Z3689,(R Z5214 u109 109)⟩⟩,⟨⟨⟨Z267,Z5349,Z267,Z267⟩,⟨(R u28 (R u12 Z1400 12) 28),Z6732,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,Z2667,Z4079⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5446 u36 36) u100 100) u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2923,(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z907,Z5598,Z907,Z907⟩,⟨(R u7 Z1996 7),Z7464,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3454,Z5124⟩,⟨⟨Z1103,(R (R Z5703 u36 36) u100 100),Z1103,Z1103⟩,Z2313,Z3739,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5368,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z6758,Z1447,Z1447⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4909 u36 36) u100 100)⟩,⟨⟨(R Z702 u94 94),Z5470,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1787 u36 36),Z7038,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z3022 57),Z5018⟩,⟨⟨(R Z967 u67 67),(R (R Z5626 u109 109) u114 114),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2095 57),Z7615,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3546,Z5148⟩,⟨⟨(R u7 Z1141 7),(R Z5764 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u63 Z2413 63),Z3799,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5275,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1182,(R Z5776 u114 114),Z1182,Z1182⟩,Z2461,Z3806⟩,⟨⟨(R u1 Z398 1),(R Z5374 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6764,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,Z2735,(R Z4915 u114 114)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5478,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7069,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u57 Z3034 57),(R Z5034 u109 109)⟩,⟨⟨(R u28 Z975 28),Z5636,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2159 u46 46),Z7687,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3568,(R Z5159 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u89 Z1270 89) 121),(R Z5821 u109 109),(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,(R u57 Z2509 57),Z3840⟩,⟨⟨(R Z487 u76 76),(R Z5393 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u63 Z1557 63),Z6815,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u126 Z2813 126),Z4941⟩,⟨⟨(R u79 Z788 79),(R Z5515 u114 114),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,Z7171,Z1928,Z1928⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5073⟩,⟨⟨Z1012,(R (R (R Z5666 u36 36) u100 100) u114 114),Z1012,Z1012⟩,⟨Z2222,Z7849,Z2222,Z2222⟩,Z3642,(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5334 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1347 28),Z6029,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2635,Z3879⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5424,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1640,Z6879,Z1640,Z1640⟩,Z2878,Z4972⟩,⟨⟨Z877,Z5582,Z877,Z877⟩,⟨Z1973,Z7278,Z1973,Z1973⟩,Z3375,Z5098⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5689 u36 36) u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u12 Z2261 12),Z3710,Z5222⟩⟩,⟨⟨⟨Z292,(R (R (R Z5355 u36 36) u100 100) u109 109),Z292,Z292⟩,⟨(R u28 Z1405 28),Z6741,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2677,Z4259⟩,⟨⟨Z658,(R (R Z5451 u36 36) u100 100),Z658,Z658⟩,⟨Z1720,Z6899,Z1720,Z1720⟩,(R u57 Z2933 57),(R (R Z4998 u36 36) u100 100)⟩,⟨⟨(R Z916 u114 114),(R Z5609 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2050,Z7495,Z2050,Z2050⟩,Z3491,(R (R (R Z5130 u36 36) u100 100) u109 109)⟩,⟨⟨Z1118,(R Z5719 u114 114),Z1118,Z1118⟩,(R u126 Z2386 126),Z3762,(R (R Z5248 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5288 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1204,Z5784,Z1204,Z1204⟩,(R (R Z2477 u46 46) u64 64),Z3824⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z5379,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨(R u62 Z1504 62),Z6787,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2744 u54 54) u61 61),Z4923⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5485 u109 109),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1879,Z7077,Z1879,Z1879⟩,(R (R (R Z3118 u122 122) u123 123) u128 128),Z5052⟩,⟨⟨(R u28 Z984 28),Z5647,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2175,Z7781,Z2175,Z2175⟩,Z3589,(R Z5172 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5319 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5830 u109 109),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,Z2576,Z3860⟩,⟨⟨Z491,Z5399,Z491,Z491⟩,⟨Z1580,Z6824,Z1580,Z1580⟩,Z2826,Z4945⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5524 u36 36) u100 100) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7199,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3318,Z5077⟩,⟨⟨(R Z1020 u92 92),(R (R Z5670 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R (R Z2239 u105 105) u123 123),Z3649,Z5204⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5342,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u89 Z1378 89),Z6714,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2658,Z3883⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5437 u114 114),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6886,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2899 u54 54) u64 64),Z4981⟩,⟨⟨Z885,(R (R (R Z5590 u36 36) u100 100) u109 109),Z885,Z885⟩,⟨(R u7 Z1981 7),Z7291,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388,Z5105⟩,⟨⟨Z1079,(R (R (R Z5694 u36 36) u100 100) u114 114),Z1079,Z1079⟩,Z2280,Z3718,Z5231⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5359 u36 36) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1409 28),Z6745,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2689 u36 36),(R (R Z4321 u36 36) u100 100)⟩,⟨⟨(R Z678 u46 46),(R Z5458 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1743,Z6909,Z1743,Z1743⟩,(R u57 Z2945 57),Z5009⟩,⟨⟨Z941,Z5613,Z941,Z941⟩,⟨Z2070,Z7554,Z2070,Z2070⟩,Z3503,(R (R Z5134 u36 36) u100 100)⟩,⟨⟨(R Z1126 u94 94),Z5745,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2393 126),Z3778,(R (R (R Z5252 u36 36) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1221,(R Z5792 u109 109),Z1221,Z1221⟩,Z2487,Z3828⟩,⟨⟨(R u12 Z456 12),(R Z5384 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u62 Z1513 62),Z6798,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2767 u113 113) u125 125),(R Z4929 u109 109)⟩,⟨⟨Z758,(R Z5494 u114 114),Z758,Z758⟩,⟨Z1903,Z7114,Z1903,Z1903⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),Z5063⟩,⟨⟨(R u28 Z990 28),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7795,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3609,Z5188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5325,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1299 28),(R Z5841 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2586 u54 54),Z3866⟩,⟨⟨Z535,(R Z5405 u114 114),Z535,Z535⟩,⟨(R (R Z1601 u87 87) u127 127),Z6855,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u63 Z2834 63),Z4949⟩,⟨⟨(R u65 Z843 65),(R (R Z5528 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1953,Z7212,Z1953,Z1953⟩,Z3331,Z5081⟩,⟨⟨Z1027,(R (R Z5676 u36 36) u100 100),Z1027,Z1027⟩,Z2245,Z3672,Z5211⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5346 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6725,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R Z2664 u123 123),Z4055⟩,⟨⟨Z599,(R (R Z5443 u36 36) u100 100),Z599,Z599⟩,⟨(R u1 Z1666 1),Z6890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2911,(R Z4985 u114 114)⟩,⟨⟨Z895,(R (R Z5594 u36 36) u100 100),Z895,Z895⟩,⟨(R u7 Z1990 7),Z7457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428,Z5117⟩,⟨⟨(R Z1098 u54 54),(R (R Z5699 u36 36) u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R (R Z2293 u76 76) u100 100),Z3735,Z5238⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5364,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6752,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2701,Z4904⟩,⟨⟨Z696,Z5466,Z696,Z696⟩,⟨(R (R Z1762 u100 100) u114 114),Z6937,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u62 (R u57 Z2971 57) 62),(R Z5015 u114 114)⟩,⟨⟨Z952,(R Z5619 u114 114),Z952,Z952⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7586,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3531,Z5141⟩,⟨⟨(R u7 Z1135 7),Z5757,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2404 63),Z3784,(R (R Z5256 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5305,Z35,Z35⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5803 u114 114),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,(R Z2501 u128 128),Z3833⟩,⟨⟨Z483,Z5388,Z483,Z483⟩,⟨(R u62 Z1519 62),Z6807,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u126 Z2800 126),Z4934⟩,⟨⟨(R u12 Z776 12),Z5499,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1922 u69 69) u109 109),Z7163,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5068⟩,⟨⟨Z1003,(R (R Z5661 u36 36) u100 100),Z1003,Z1003⟩,⟨Z2207,Z7812,Z2207,Z2207⟩,Z3614,(R (R Z5196 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1322 89),(R Z5858 u114 114),(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2623,Z3875⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5412,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u28 Z1611 28),Z6866,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨(R u89 (R u65 Z854 65) 89),(R Z5545 u114 114),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1962,Z7262,Z1962,Z1962⟩,Z3351,Z5089⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5683 u36 36) u100 100) u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u12 Z2252 12),Z3690,(R Z5216 u114 114)⟩⟩,⟨⟨⟨Z269,Z5350,Z269,Z269⟩,⟨(R u28 Z1401 28),Z6733,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2668,Z4105⟩,⟨⟨Z652,(R (R Z5447 u36 36) u100 100),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2925 u128 128),(R (R Z4993 u36 36) u100 100)⟩,⟨⟨(R Z912 u114 114),Z5599,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u7 Z1997 7),Z7465,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3456,Z5125⟩,⟨⟨Z1105,(R (R Z5705 u36 36) u100 100),Z1105,Z1105⟩,(R (R Z2316 u46 46) u61 61),Z3756,Z5243⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5369,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1455,Z6759,Z1455,Z1455⟩,(R (R Z2716 u100 100) u114 114),Z4910⟩,⟨⟨(R Z703 u94 94),Z5471,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),Z7048,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 (R u57 Z3029 57) 63),Z5019⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5628 u109 109),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2099 57),Z7620,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3547,(R Z5149 u109 109)⟩,⟨⟨(R u7 Z1143 7),(R Z5765 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u79 Z2434 79),Z3800,Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19182 ok19182)
