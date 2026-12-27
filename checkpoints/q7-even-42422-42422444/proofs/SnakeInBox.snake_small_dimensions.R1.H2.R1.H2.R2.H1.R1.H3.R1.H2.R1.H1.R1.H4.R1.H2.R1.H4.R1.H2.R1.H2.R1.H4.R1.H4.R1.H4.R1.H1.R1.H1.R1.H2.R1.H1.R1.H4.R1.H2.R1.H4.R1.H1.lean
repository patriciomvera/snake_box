import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s37563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 35736342749213) (lf 963886877550231636) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026937276495052932) (lf 8486529194683838267446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6376054863) (lf 7674566185375712411656) (lf 6376054863) (lf 6376054863))) (node (node (lf 1663115) (lf 3440987) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 1117019160485757030) (lf 11611234467) (lf 11611234467)) (node (lf 129207314768067) (lf 1035937872303718472) (lf 129207314768067) (lf 129207314768067)) (node (lf 843877) (lf 7305631306099873546252) (lf 843877) (lf 843877))) (node (node (lf 10403094675) (lf 819740903148535836) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8634058096983858167836) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 1080989262411497548) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 7453232291282698944544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972878685320413320) (lf 900825487650652224) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691372719) (lf 8486466138791496826924) (lf 106115691372719) (lf 106115691372719)) (node (lf 48934106603593) (lf 8855473103149164445786) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988264583256) (lf 891817192172601406) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 981902375571374166) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127008023109831) (lf 8855337980866691924032) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738600452128) (lf 7674593206973476683784) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 774704907278172292) (lf 3391845) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90673421238057828838834188) (lf 8486276978811053899804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 8634040106774604464200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 991305) (lf 6125039689778361270292) (lf 991305) (lf 991305))) (node (node (lf 14295408787) (lf 1035913685262712860) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 819749695282135084) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8412697198885266473044) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 8191102056431446442020) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143888236565) (lf 1035933476472012864) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 8855464070661142249516) (lf 141300197744825) (lf 141300197744825)) (node (lf 16711885015) (lf 8855473108646722584676) (lf 16711885015) (lf 16711885015)) (node (lf 210014640652382) (lf 999917876880851032) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 119856096346202) (lf 11611185285) (lf 11611185285)) (node (lf 4899528713) (lf 9150539929242110165056) (lf 4899528713) (lf 4899528713)) (node (lf 8634112179769926238370) (lf 855785093397463048) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695879) (lf 3539313) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 8486367050803601473564) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8855464086054305038408) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458493610) (lf 6494001593950499291158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279781031942) (lf 954857684640038923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974287310998) (lf 8855301941074556616748) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1761367) (lf 9150621005030519259220) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947))) (node (node (lf 88521223397517) (lf 109957605818379) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570601027) (lf 8043681236124437119030) (lf 5570601027) (lf 5570601027)) (node (lf 122610245066955) (lf 792721503199559712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 8781560015069509140550) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122439) (lf 3260753) (lf 1122439) (lf 1122439)) (node (lf 3288653861) (lf 128649974775819) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013061) (lf 1053947873035288640) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1035913683047907356) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 117654187327564) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726061) (lf 7969885235038023893014) (lf 15906726061) (lf 15906726061))) (node (node (lf 14563942551) (lf 864791188308672523) (lf 14563942551) (lf 14563942551)) (node (lf 12752076954) (lf 1026915279751970860) (lf 12752076954) (lf 12752076954)) (node (lf 135804250415303) (lf 8855464093750886432854) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 8191327237512327004198) (lf 8121147479) (lf 8121147479))) (node (node (lf 2080595991) (lf 117656804573260) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 8634031089679745056822) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321693) (lf 7969660047360073564168) (lf 6510321693) (lf 6510321693)) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3277089) (lf 548871) (lf 548871)) (node (lf 53328528777233) (lf 116557561462868) (lf 53328528777233) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 8855473083357955145782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 122610177982670) (lf 828752500516749320) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 42334217805837) (lf 3162463) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 1117021359509012586) (lf 15772016811) (lf 15772016811)) (node (lf 1053962173196812426) (lf 7896161336625625464904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121016393) (lf 8781397853597086302220) (lf 8121016393) (lf 8121016393))) (node (node (lf 14161240211) (lf 900805696441352220) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 1080949679992864796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107619411) (lf 1117019159478976588) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994799) (lf 7305703374689027883040) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404368998033204142090) (lf 105558217064459) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 864796144030826654) (lf 8412697176895033917484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315055288) (lf 999903583229689918) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1026938371845161046) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 981890277923455040) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913040483) (lf 828755799051681800) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 7084369465202851627036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 8412697192288196706376) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535475754) (lf 891813891221798932) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1220741) (lf 1080949679992307723) (lf 1220741) (lf 1220741)) (node (lf 11437512784544503480342) (lf 8412535047308448284716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632852) (lf 9150566961834990714964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 7674737337554715590692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025429) (lf 1080969472745799744) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115288670369) (lf 9150620983040286703660) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711885001) (lf 9150666049822886068324) (lf 16711885001) (lf 16711885001)) (node (lf 17249018097) (lf 8191246185913173721150) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1053962166686400523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 8486466149786613104704) (lf 5973286981) (lf 5973286981)) (node (lf 125909316706469) (lf 936849886690279432) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 7822320292945868685340) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 9150620998433449492552) (lf 14966972619) (lf 14966972619)) (node (lf 7584194667) (lf 828759098526138390) (lf 7584194667) (lf 7584194667))) (node (node (lf 12282224791) (lf 981879282806915083) (lf 12282224791) (lf 12282224791)) (node (lf 1515703) (lf 7896107278036934131756) (lf 1515703) (lf 1515703)) (node (lf 65426915254343) (lf 8412697199984778100822) (lf 65426915254343) (lf 65426915254343)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 121506572230797) (lf 1026930675532202056) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 8633977046484216512566) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867210) (lf 1071953476190060592) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7969930299621600002122) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 401447) (lf 136347495694347) (lf 401447) (lf 401447)) (node (lf 7969930299079227113608) (lf 8634103152771341254720) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805726941351) (lf 7674755336560062316552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1026940568519524428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080994218402152620) (lf 6125039693076896153626) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14563942549) (lf 963870381587218443) (lf 14563942549) (lf 14563942549)) (node (lf 4094009373) (lf 1116987273641558060) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 9150621006130030886998) (lf 118211661586583) (lf 118211661586583)) (node (lf 974903) (lf 855785096081817648) (lf 974903) (lf 974903))) (node (node (lf 6375858207) (lf 9060483148) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 8486466144289054965814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853205) (lf 828744803935240200) (lf 14832853205) (lf 14832853205)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 1035944469373550603) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113812943986883) (lf 900825483691229248) (lf 113812943986883) (lf 113812943986883)) (node (lf 122609909481630) (lf 8191093033839028895752) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 81000834017453136398098442) (lf 3342687) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 33538393350187) (lf 1117024657037197323) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551710733) (lf 8486457146985404858440) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584129097) (lf 909828289194442764) (lf 7584129097) (lf 7584129097))) (node (node (lf 10182981046450943836164) (lf 954848891969896476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416491669) (lf 8855464061865049227292) (lf 12416491669) (lf 12416491669)) (node (lf 14295916739) (lf 8043744303011894837332) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913600174) (lf 972878685319921696) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407060603027) (lf 963875879145439243) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221944865) (lf 9150566939844758159404) (lf 35738221944865) (lf 35738221944865)) (node (lf 66526963769417) (lf 1117018059967332448) (lf 66526963769417) (lf 66526963769417)) (node (lf 892989) (lf 936856486981271620) (lf 892989) (lf 892989)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1035945571368353878) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1116998268757835840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772459235) (lf 8781415865796572561416) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302673) (lf 3506539) (lf 1302673) (lf 1302673)) (node (lf 130304007577765) (lf 8486322014807327686684) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 9150566955237920948296) (lf 7449747535) (lf 7449747535)) (node (lf 131407546245347) (lf 7969885233938512265236) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 117108525670533) (lf 864785695515344940) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 864785691555921964) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237829) (lf 1080980466318442580) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919390896) (lf 828755801064947750) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537050976269) (lf 109960223096904) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194036617376) (lf 7379562420672666271798) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12765570287955625001034) (lf 9150666053121420951658) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 8191327250706466537534) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360931) (lf 1117012563415990362) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 981890278326222912) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909249589412) (lf 7305766411889671651336) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 8486403079600620503068) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 963886874261880908) (lf 16040845519) (lf 16040845519)) (node (lf 7584194661) (lf 999900282413105174) (lf 7584194661) (lf 7584194661))) (node (node (lf 118209782145171) (lf 1035922479140667403) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 8486403088396713525292) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 9150566962934502342742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 7305793449980110340134) (lf 1859795) (lf 1859795))) (node (node (lf 990879889489084564) (lf 1080973869248479239) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1026920777310109750) (lf 14161600707) (lf 14161600707)) (node (lf 999919527894007962) (lf 7305541231908302716936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8781623070961850581072) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 303113) (lf 1080989263955099748) (lf 303113) (lf 303113)) (node (lf 972891882211803272) (lf 9150620994035402981440) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720846502) (lf 5903633720499123699724) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 7583703085) (lf 8043744272225569259548) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595529) (lf 1117012562409111628) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211047) (lf 7305703371390492999706) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458889) (lf 100064618610742) (lf 12416458889) (lf 12416458889)) (node (lf 4362592311) (lf 8412670155297269645356) (lf 4362592311) (lf 4362592311)) (node (lf 9076798002144061571270) (lf 1026940568519573594) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 8781532981377116962864) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595743) (lf 125353654517836) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 8412697182392592056374) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (lf 3244315)))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 1080980466318344203) (lf 12953329823) (lf 12953329823)) (node (lf 127007486189767) (lf 900825485033406528) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332689952801) (lf 828753600028393480) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 7895981168451274506268) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132727140365) (lf 8043744296414825070664) (lf 51132727140365) (lf 51132727140365)) (node (lf 827465) (lf 7969903243938975268876) (lf 827465) (lf 827465))) (node (node (lf 1220755) (lf 981870486713761803) (lf 1220755) (lf 1220755)) (node (lf 1343636) (lf 9150638988642703196188) (lf 1343636) (lf 1343636)) (node (lf 14430134419) (lf 8634040113371674230868) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 8191210140623480274976) (lf 7584211025) (lf 7584211025))) (node (node (lf 14698143899) (lf 105559559241739) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 1080958476085887020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 136903762043093) (lf 1080992560946430048) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105565) (lf 999907981276201030) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 6778363941) (lf 1117010363385823243) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 8412670166292385923136) (lf 5436416071) (lf 5436416071)) (node (lf 15504007363) (lf 7674638242969750470664) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433739) (lf 3375473) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 7896071240443822080028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 1080973869248675912) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 6125039690877872898070) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47832447049751) (lf 94567060308012) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 864785692898099244) (lf 135802505322647) (lf 135802505322647)) (node (lf 990910679573217428) (lf 8855464092651374805076) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 974965) (lf 8191147093527231856678) (lf 974965) (lf 974965))) (node (node (lf 85837127663781805736280076) (lf 963880280748900424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027619828400288) (lf 9150449851752004452406) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12765570287405265141786) (lf 101164465954828) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 7969930296323065118788) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 3539277) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 125351037239307) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 8855419045659984740416) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 954848888547278876) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1035944469373550668) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 7305793441184017317910) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659209) (lf 1080958476085461003) (lf 10134659209) (lf 10134659209)) (node (lf 16711688377) (lf 954857684640301100) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 1080981565830070358) (lf 119311441748119) (lf 119311441748119)) (node (lf 958549) (lf 8781541983078813581350) (lf 958549) (lf 958549))) (node (node (lf 2214846491) (lf 1117002667811340360) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 8043735279319965663286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869901) (lf 828743704423596040) (lf 6241869901) (lf 6241869901)) (lf 3326223))) (node (node (node (lf 614411) (lf 3277145) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1117018061242564708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 963880277192048712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7453160222693544607756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 109960223064075) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 9150548916650155622428) (lf 106114751783085) (lf 106114751783085)) (node (lf 131955422773392) (lf 131948912312396) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449960495) (lf 6125057710773940551712) (lf 7449960495) (lf 7449960495))) (node (node (lf 972865490509791368) (lf 1035927976698888203) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228309023) (lf 9150539918246993887276) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061472918) (lf 8486529214475047567450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 7969930285327948841008) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095703) (lf 131948912148491) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276696404162) (lf 9150566945342316298294) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6510338135) (lf 6125039683181291503624) (lf 6510338135) (lf 6510338135)) (lf 3391773))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 90117) (lf 90117)) (node (lf 53328528793629) (lf 963886877818667092) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276696404100) (lf 8634103147273783115830) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 105784551419033653416149022) (lf 7969714090555602108424) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 1117019159478976523) (lf 129204227498147) (lf 129204227498147)) (node (lf 981897982089117834) (lf 1053952271081635912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121098343) (lf 7969732107153134878732) (lf 8121098343) (lf 8121098343))) (node (node (lf 14161191059) (lf 819740897712504843) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 8855419025868775440412) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107603027) (lf 1117018059967332428) (lf 6107603027) (lf 6107603027)) (node (lf 132507192058063) (lf 7969741125347505913888) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 900825483422728203) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 8855401020266358947884) (lf 106115691372703) (lf 106115691372703)) (node (lf 66526426882133) (lf 9150621008329054142554) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 909831590682116158) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 117656804655190) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 9150485886046581620800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 12986944728738332016672) (lf 7969741112153366380552) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (node (lf 90673421238059478307602444) (lf 8633850931400998748188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 8855401035659521736776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 6494001592850987663380) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 1035913683047514123) (lf 10537312389) (lf 10537312389)) (node (lf 11437260579116744491030) (lf 7822239236948668891180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 46734814781461) (lf 8486484175180238897236) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363537) (lf 8781397866791225835556) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 9150611975841031946284) (lf 106115691323553) (lf 106115691323553)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (node (lf 210014640652350) (lf 1071975470918910040) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1026940568519524363) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 8043744292016778559552) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 882806691161735176) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 8855301932278463594524) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 9150611991234194735176) (lf 14966989007) (lf 14966989007)) (node (lf 1062978719843958954) (lf 828753600967917590) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10671546515) (lf 963864887317676076) (lf 10671546515) (lf 10671546515)) (node (lf 1107986675685179542) (lf 9150449846254446313516) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106587207) (lf 8855491114249139077204) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 909828290939273254) (lf 974931) (lf 974931))) (node (node (lf 121506840682651) (lf 109960491696200) (lf 121506840682651) (lf 121506840682651)) (node (lf 6644342851) (lf 900819987475267638) (lf 6644342851) (lf 6644342851)) (node (lf 122610245066907) (lf 101166210785318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7969930297422576746566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 2617548809) (lf 131950455947360) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 1080969471202164800) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1080949679992700956) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1035945568885194828) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 7674755344256643710998) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416376969) (lf 900819990092513334) (lf 12416376969) (lf 12416376969)) (node (lf 1392794) (lf 1035922479140929580) (lf 1392794) (lf 1392794)) (node (lf 119311441649815) (lf 9150611998930776129622) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 855785095679164458) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112411) (lf 117653516156939) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 9150539923744552026166) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 8191020976244990836744) (lf 6241820749) (lf 6241820749)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3326241) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 1026937272333533268) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1004422578034032798) (lf 7305649318299359805448) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 80999653353768227677749252) (lf 3244383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 1117021358502264843) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921925) (lf 8043735289215570313288) (lf 44535388921925) (lf 44535388921925)) (node (lf 991335) (lf 7453250294686092181516) (lf 991335) (lf 991335))) (node (node (lf 945840594210685075) (lf 900805692213133323) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1080961229026328720) (lf 1116978477548699676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151123) (lf 1080992560946430028) (lf 5839151123) (lf 5839151123)) (node (lf 1080995317913796814) (lf 855785095008075808) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 87421711769747) (lf 954868683179196480) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 53332287332425) (lf 1035953265466703968) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905708208312) (lf 1071961177267748926) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1026938369496236043) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 105559559340096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181475939) (lf 7231889363602151653384) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 7379517370382741323804) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 8486484168583169130568) (lf 5436465227) (lf 5436465227)) (node (lf 13355938164705535279146) (lf 972878684514615316) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14295408773) (lf 1116978478555529244) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 8486322023603420708908) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 1026937269984690260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419117745) (lf 7969885242734605287460) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888187405) (lf 1080969471201902603) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 8855491092258906521644) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117012018962530504) (lf 8855491124144743727206) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018049) (lf 7674755366246876266558) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 3691307043) (lf 1080983766396960858) (lf 3691307043) (lf 3691307043)) (node (lf 48933166948361) (lf 8634040102376557953088) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307497435301) (lf 972878683709308936) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 7896107269240841109532) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 8855491107652069310536) (lf 16040714443) (lf 16040714443)) (node (lf 7315742821) (lf 855785094336987158) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429708439) (lf 94564442800139) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 8043681230626878980140) (lf 16711622839) (lf 16711622839)) (node (lf 48934106488855) (lf 8486484176279750525014) (lf 48934106488855) (lf 48934106488855)) (node (lf 13651122103079349665842) (lf 1071957877524906022) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 88521223348365) (lf 1035937874518523976) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8855337975369133785142) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867162) (lf 6124949611188743929864) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 8191291228506517274698) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3473749) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 319497) (lf 136348770959456) (lf 319497) (lf 319497)) (node (lf 936859236700815496) (lf 8855464081656258527296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 7969930263337716285448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 4362477615) (lf 954848889352650780) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461298487312) (lf 1035947767908483148) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999))) (node (node (lf 12416360585) (lf 981884780365135879) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 8855491115348650704982) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 936849889374634032) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829787) (lf 6443073547) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 8855401025763917086774) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (lf 3326231)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225552) (lf 1053958870097805396) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 118210990497987) (lf 7822320312737077985344) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690051105) (lf 8781388844198808289288) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 95117487743109) (lf 3375457) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 1117024658312331376) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 8634031099575349706824) (lf 51132727140421) (lf 51132727140421)) (node (lf 925797) (lf 972878683977744396) (lf 925797) (lf 925797))) (node (node (lf 1243039678052057092) (lf 954848888546885643) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1507492) (lf 9150611967044938924060) (lf 1507492) (lf 1507492)) (node (lf 14295916691) (lf 963886874932985940) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317645164718) (lf 1071957877122252832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14698127515) (lf 981890280943468608) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047702576) (lf 1026915279752134700) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12691792317210438565960) (lf 1053968763756265568) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 761917) (lf 972885284000301124) (lf 761917) (lf 761917)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 1017906985415508131) (lf 1053959967663112203) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 4899528773) (lf 7896161332227578953792) (lf 4899528773) (lf 4899528773)) (node (lf 15369789635) (lf 828759097586614280) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433745) (lf 3539307) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 9150404801462079504412) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1026930672914923592) (lf 5302214727) (lf 5302214727)) (node (lf 130307900137643) (lf 8191246162823429537812) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14295474325) (lf 864785690750451723) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 7822284272944942678060) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 1117009263874277460) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107209818288) (lf 7305676356389798494246) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85835946946058649289785356) (lf 954873081225707592) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231119024) (lf 7822284278442500816950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12765570287955625000986) (lf 720652914045222924) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1117012562409111563) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416009) (lf 8412697187890150195264) (lf 5436416009) (lf 5436416009)) (node (lf 1062975421309026468) (lf 8191210127429340741640) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 8633977032190565351452) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 981901273039798348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 1071957876451164182) (lf 7584194637) (lf 7584194637))) (node (node (lf 118209782210711) (lf 1053936877918584843) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581241) (lf 8633977040986658373676) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151126) (lf 1026938369496318038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510632146) (lf 7453376409769309945894) (lf 16510632146) (lf 16510632146))) (node (node (lf 990879889489084556) (lf 1080973870792310856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 1035927976699068470) (lf 15235342531) (lf 15235342531)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525)) (lf 3244303))) (node (node (node (lf 106507) (lf 3424599) (lf 106507) (lf 106507)) (node (lf 401417) (lf 1080989262411497483) (lf 401417) (lf 401417)) (node (lf 1663051) (lf 9150639008433912496192) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 828744804203675660) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 963856088607408156) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 125351037239372) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584210991) (lf 855785094605422618) (lf 7584210991) (lf 7584210991))) (node (node (lf 14564139169) (lf 100062001020939) (lf 14564139169) (lf 14564139169)) (node (lf 4362592303) (lf 8486457131592242069548) (lf 4362592303) (lf 4362592303)) (node (lf 8191327264458147414166) (lf 1035947767908532314) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 7674737344151785357360) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671579287) (lf 126450682920971) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 8486484158687564480566) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 1117009264881107028) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 8412616123096857378880) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 7231871349203642138632) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 702640716170477700) (lf 3514795) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90673421238059478307651620) (lf 8043555121041219354652) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 963880277863219272) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121098313) (lf 8191264172823892541452) (lf 8121098313) (lf 8121098313))) (node (node (lf 14295408787) (lf 981870490002604060) (lf 14295408787) (lf 14295408787)) (node (lf 12349374612) (lf 9150666010240467468316) (lf 12349374612) (lf 12349374612)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 7584210993) (lf 6494001601647080685604) (lf 7584210993) (lf 7584210993))) (node (node (lf 14698111123) (lf 1026926277217255488) (lf 14698111123) (lf 14698111123)) (node (lf 1441187618913386528) (lf 1116987273641721900) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14564384981) (lf 1117021358502264928) (lf 14564384981) (lf 14564384981)) (node (lf 1941725) (lf 1071965575314260038) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1117010364661170262) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 8486457142587358347328) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 7969786148149640167432) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695883) (lf 3408241) (lf 1695883) (lf 1695883)) (node (lf 1062944631225090188) (lf 8043645193033766928412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 1117002666804510792) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 828750302432985110) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256632915856606773254) (lf 94563100622859) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 8412580083304722071596) (lf 135801968320663) (lf 135801968320663)) (node (lf 972894631594852500) (lf 9150611997831264501844) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958563) (lf 8781442903887011250214) (lf 958563) (lf 958563))) (node (node (lf 85837127663780156267462668) (lf 981894678989979720) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 900819986133090358) (lf 1597507) (lf 1597507)) (node (lf 122610379350219) (lf 999876090942701580) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 8191327254005001420868) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 126452897726560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 9150566950839874437184) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 7969876220142187741192) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 981870486714155036) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1053958868151468108) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 7453367393773962166294) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416376981) (lf 1116987274648551468) (lf 12416376981) (lf 12416376981)) (node (lf 12819194011) (lf 963864884029259820) (lf 12819194011) (lf 12819194011)) (node (lf 122610110881991) (lf 1117010363385905238) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8781559997477323096102) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 1117002668079775816) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 954863183003811894) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 7231790284410349322248) (lf 6241869853) (lf 6241869853)) (lf 3178773))) (node (node (node (lf 1155211) (lf 3342681) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1053968763756265483) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99740291233317385788735498) (lf 981894675969966152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145509) (lf 7674521151578461880332) (lf 7584145509) (lf 7584145509))) (node (node (lf 3422740499) (lf 117656804573195) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 981870487116922908) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360086160) (lf 136347495694412) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 110620845065368920025317422) (lf 6494001599448057430048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972878685320429716) (lf 1080963973643681803) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953575607) (lf 8043744281021662281772) (lf 12953575607) (lf 12953575607)) (node (lf 9076798001593970114710) (lf 8634103167064992415834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 8191291214212866113584) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579351) (lf 136347495530503) (lf 14966579351) (lf 14966579351)) (node (lf 954873085387358340) (lf 1026920777310273590) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6510338127) (lf 6493974564656153624584) (lf 6510338127) (lf 6510338127)) (lf 3440925))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 981901276059746388) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 122610245099727) (lf 6125057697579801018376) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 1117019160754192486) (lf 15772000427) (lf 15772000427)) (node (lf 1053955576127045770) (lf 1080973869248512072) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584145481) (lf 6494001588452941152268) (lf 7584145481) (lf 7584145481))) (node (node (lf 10403111059) (lf 864776899422322716) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 9150566931048665137180) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933443) (lf 1053968763756265548) (lf 5704933443) (lf 5704933443)) (node (lf 132507192058031) (lf 8191102054232423186464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404098780955983101962) (lf 900825487919087680) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292335) (lf 9150548925446248644652) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348809) (lf 8855491117547673960538) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200477912) (lf 936853188446388286) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 117654187327499) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 954868679756578880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986944727638820388896) (lf 8191102041038283653128) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 8855211860285916020764) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 9150548940839411433544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076604459) (lf 828753600833699860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1286293) (lf 1053928081825431563) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 8634058127770183745620) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363505) (lf 828759099465662500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537319477275) (lf 1053947874981527616) (lf 33537319477275) (lf 33537319477275)) (node (lf 141300197744817) (lf 8634112148975479734316) (lf 141300197744817) (lf 141300197744817)) (node (lf 14564368585) (lf 8855491123045232099428) (lf 14564368585) (lf 14564368585)) (node (lf 210014640521278) (lf 1071978769453793374) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 1035947767908483083) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 963875879816708160) (lf 5436416069) (lf 5436416069)) (node (lf 6778560549) (lf 891813890416492552) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 9150449837458353291292) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8634112164368642523208) (lf 16040730831) (lf 16040730831)) (node (lf 1071985919098699946) (lf 7010510428015306260502) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12282159251) (lf 963864884028997643) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 900814488574951468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52232775721031) (lf 9150639019429028773972) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 936849888703545382) (lf 974899) (lf 974899))) (node (node (lf 86322065875085) (lf 1026930675263766600) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 8412616117599299239990) (lf 5033746499) (lf 5033746499)) (node (lf 122610245001371) (lf 101166881873968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8781587036667273412678) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 319525) (lf 131948912312331) (lf 319525) (lf 319525)) (node (lf 119310502109321) (lf 1116998268757999680) (lf 119310502109321) (lf 119310502109321)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1116978477548535836) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 1117010363385823308) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177901) (lf 7969930271034297679894) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805747849) (lf 954863185621057590) (lf 10805747849) (lf 10805747849)) (node (lf 4362575917) (lf 1053936877918847020) (lf 4362575917) (lf 4362575917)) (node (lf 135804250415255) (lf 8634112172065223917654) (lf 135804250415255) (lf 135804250415255)) (node (lf 974951) (lf 999900283755282474) (lf 974951) (lf 974951))) (node (node (lf 4228112407) (lf 119852807847947) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 8043744286519220420662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820701) (lf 6124994647185017716744) (lf 6241820701) (lf 6241820701)) (lf 3211543)))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 1026937269984591883) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 9150639002936354357302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610177982622) (lf 7674584199774221926408) (lf 122610177982622) (lf 122610177982622))) (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1117021359777448042) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 954873078608461896) (lf 44535388921869) (lf 44535388921869)) (node (lf 843849) (lf 7305703363693911605260) (lf 843849) (lf 843849))) (node (node (lf 1220629) (lf 85770967285788) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880016) (lf 8486529180390187106332) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 1117021358502264908) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 882806692772347936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671595675) (lf 954868679756480523) (lf 10671595675) (lf 10671595675)) (node (lf 35738356260897) (lf 8634058105779951190060) (lf 35738356260897) (lf 35738356260897)) (node (lf 66526963769429) (lf 1053967664244621408) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200232120) (lf 891820490707484740) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1035945571099918422) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1026926274868248640) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 7305676339897124077576) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 3441003) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 8043600157037493141532) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 8634058121173113978952) (lf 5436465223) (lf 5436465223)) (node (lf 13355929156955920744490) (lf 7305793440084505690132) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1745045) (lf 1116978477548142603) (lf 1745045) (lf 1745045)) (node (lf 135802505339063) (lf 9150404810258172526636) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 1035944469373648980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837136) (lf 7969903257133114802212) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 33537319477269) (lf 1116998269764829248) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197695649) (lf 9150638997438796218412) (lf 141300197695649) (lf 141300197695649)) (node (lf 1794139) (lf 9150639029324633423974) (lf 1794139) (lf 1794139)) (node (lf 17248952513) (lf 8191264200311683235902) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 1080983764853276683) (lf 3691372583) (lf 3691372583)) (node (lf 4899512329) (lf 8855401031261475225664) (lf 4899512329) (lf 4899512329)) (node (lf 129757741859012) (lf 999900281473581064) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1140957193) (lf 3408249) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 900805693824106524) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 9150639012831959007304) (lf 14966972615) (lf 14966972615)) (node (lf 7315742797) (lf 882806692101259286) (lf 7315742797) (lf 7315742797))) (node (node (lf 14429905047) (lf 1026915279751708683) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 900814489917128748) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 8634058128869695373398) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7305766428382346068006) (lf 2023651) (lf 2023651))) (node (node (lf 121506572181645) (lf 1035937872303685643) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 9150485880549023481910) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253801626) (lf 6493884492663606050824) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 8191327257303536304202) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13490069641) (lf 3490133) (lf 13490069641) (lf 13490069641)) (node (lf 3288637449) (lf 1035953265466703883) (lf 3288637449) (lf 3288637449)) (node (lf 972888033719779464) (lf 9150611986836148224064) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 8412670146501176623132) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 1053962166686400588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856929895) (lf 7674611231267590848538) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14563844233) (lf 981884783385329718) (lf 14563844233) (lf 14563844233)) (node (lf 35738356211759) (lf 8043735273822407524396) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609976533143) (lf 9150639020528540401750) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 999900284157935664) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829783) (lf 9328918604) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 9150548930943806783542) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (lf 3162395)))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 1053958868151468043) (lf 10805829789) (lf 10805829789)) (node (lf 127007083520195) (lf 7896107289032050409536) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332690018385) (lf 6272640657369000624136) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293082253) (lf 3408225) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538124898317) (lf 6715389547731715719196) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 8855392028460266979400) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121000009) (lf 999900281742016524) (lf 8121000009) (lf 8121000009))) (node (node (lf 1243039678521843716) (lf 963856091224653852) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1507476) (lf 8855473069064303984668) (lf 1507476) (lf 1507476)) (node (lf 14698602707) (lf 8412679184486756958292) (lf 14698602707) (lf 14698602707)) (node (lf 1076488969238724782) (lf 7453340377673756033056) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671579283) (lf 981890277923356683) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702560) (lf 1035922479141093420) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12691900407449987498056) (lf 1080990361923141728) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1711431637323710524) (lf 936857586492899398) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1080981567373705302) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8043735284817523802176) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789603) (lf 7305703361494888349704) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 792728653582860428) (lf 7379562406379015110684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1035937872303882312) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962059) (lf 7969930269934786052116) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408773) (lf 900814492534374444) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8486529211176512684116) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731607728) (lf 828759099599880230) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85837127537679366701088780) (lf 954873081494143048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 7896071254737473241142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12765570287955624935450) (lf 747674511809495052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1117012563684425818) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286921) (lf 8486484164185122619456) (lf 5973286921) (lf 5973286921)) (node (lf 129757741613220) (lf 7305793433487435923464) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 2214731785) (lf 3539321) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 8855337961075482624028) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 116554675683404) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 7305766419586253045782) (lf 7584194605) (lf 7584194605))) (node (node (lf 7896026205551422750854) (lf 1053936880133685292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 8855337969871575646252) (lf 16711688377) (lf 16711688377)) (node (lf 122610110882003) (lf 1035945568885276758) (lf 122610110882003) (lf 122610110882003)) (node (lf 991349) (lf 7674737338654227218470) (lf 991349) (lf 991349))) (node (node (lf 990878240020267148) (lf 1080973869248479243) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 1116992771199696950) (lf 14161633475) (lf 14161633475)) (node (lf 6510321755) (lf 6124985639985762959368) (lf 6510321755) (lf 6510321755)) (lf 3260687))) (node (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 9150666030031676768320) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108012517094375590) (lf 7231799293808627335180) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (node (lf 7583834161) (lf 8412679153700431380508) (lf 7583834161) (lf 7583834161)) (node (lf 131955422773448) (lf 126450683084876) (lf 131955422773448) (lf 131955422773448)) (node (lf 7449960551) (lf 972878684917268506) (lf 7449960551) (lf 7449960551))) (node (node (lf 14564139145) (lf 1026920777309929483) (lf 14564139145) (lf 14564139145)) (node (lf 4362592287) (lf 8634031084182186917932) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002144061571222) (lf 1080983764853325914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 7969885249331675054128) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095707) (lf 128649974611979) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 8634058111277509328950) (lf 125907571875973) (lf 125907571875973)) (node (lf 6510338139) (lf 7674539163777948139528) (lf 6510338139) (lf 6510338139)) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 1117009263874179083) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393151171) (lf 8486403099391829803072) (lf 118211393151171) (lf 118211393151171)) (node (lf 12986944728738600517712) (lf 7305658325498614562824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774698310208405636) (lf 3539297) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421184014633310388236) (lf 774704904257503260) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 8412679177889687191624) (lf 59928551661581) (lf 59928551661581)) (node (lf 991345) (lf 7969930265536739541004) (lf 991345) (lf 991345))) (node (node (lf 10537312403) (lf 85768349646859) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 9150548947436481200212) (lf 14698569875) (lf 14698569875)) (node (lf 62129856716849) (lf 828753601907441700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043492070650799079562) (lf 1026926274868150283) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 8486529189186280128556) (lf 106115691389105) (lf 106115691389105)) (node (lf 136903762043081) (lf 1117024657037197408) (lf 136903762043081) (lf 136903762043081)) (node (lf 17181802716) (lf 999910180299456586) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 119855827910746) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 8634031095177303195712) (lf 5973286983) (lf 5973286983)) (node (lf 15772442819) (lf 8191147077034557440008) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 864776896805077020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458690250) (lf 7305631311597431685142) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10256777031044682629126) (lf 94567328743468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096552431766) (lf 8486367059599694495788) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990909030104334484) (lf 8634112170965712289876) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958547) (lf 855785095410728998) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736230924) (lf 109957605818375) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350171) (lf 909811794976522266) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 7674755370644922777670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 126450683084811) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013063) (lf 1026926274868412480) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 8781532959386884407304) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 85768350040092) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1080980466318344268) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177963) (lf 7674728322658879438870) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563860629) (lf 1116987273641295883) (lf 14563860629) (lf 14563860629)) (node (lf 1556650) (lf 981879282807177260) (lf 1556650) (lf 1556650)) (node (lf 135804653084887) (lf 8486529212276024311894) (lf 135804653084887) (lf 135804653084887)) (node (lf 991351) (lf 7969930279830390702118) (lf 991351) (lf 991351))) (node (node (lf 4228128799) (lf 116557292929100) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8412670160794827784246) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321749) (lf 7305577260705321746440) (lf 6510321749) (lf 6510321749)) (lf 3195157))) (node (node (node (lf 1269899) (lf 3359067) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1080990361923141643) (lf 11745468587) (lf 11745468587)) (node (lf 120410416439491) (lf 109957605851208) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121016421) (lf 7453178237092054122508) (lf 8121016421) (lf 8121016421))) (node (node (lf 5570224147) (lf 126452897726475) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607919) (lf 8412697168098940895260) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422724240) (lf 1035953265466703948) (lf 131955422724240) (lf 131955422724240)) (node (lf 132507192090855) (lf 828753601639006240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 972878684649324680) (lf 1116992772206690358) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953575599) (lf 963864884700430380) (lf 12953575599) (lf 12953575599)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 1117028512710705334) (lf 8781623053369664536624) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966841503) (lf 136348502523980) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 1035927976699232310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338079) (lf 828750301493461000) (lf 6510338079) (lf 6510338079)) (lf 3473693))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 116557293027412) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 9150611981338590085174) (lf 56630687899719) (lf 56630687899719)) (node (lf 122610245099679) (lf 6493992579054663139336) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 42333143932933) (lf 3539291) (lf 42333143932933) (lf 42333143932933)) (node (lf 11745452195) (lf 1080992560946429963) (lf 11745452195) (lf 11745452195)) (node (lf 1053962173398212746) (lf 1117002666804346952) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 925799) (lf 828753600296828940) (lf 925799) (lf 925799))) (node (node (lf 14161207443) (lf 864776894657298443) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 1026906483659112476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 1080990361923141708) (lf 5704933395) (lf 5704933395)) (node (lf 131407411994831) (lf 828759099197227040) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590831888008332066826) (lf 105562176585792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 981879283209945132) (lf 12819292319) (lf 12819292319)) (node (lf 66526963769431) (lf 9150639022727563657306) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477880) (lf 972881985465417790) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 117657073090646) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 963875879145537600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 8781397851398063046664) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3506533) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 981894676372734024) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13355938164705535475786) (lf 8781442893991406600212) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14295474325) (lf 1080949681536499740) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 819749696624312364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 8855419056655101018196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 8781442902787499622436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15944730714125) (lf 1053947873035026443) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744801) (lf 8855473077860397006892) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711885013) (lf 9150639028225121796196) (lf 16711885013) (lf 16711885013)) (node (lf 210014103650366) (lf 7969885257028256448574) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 1053962168632688730) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 8412679173491640680512) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076771388835266596) (lf 909828288926007304) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 900805692481929244) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8855473093253559795784) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 981879285827190828) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 7822320301741961707564) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 9150666041026793046100) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091))) (node (node (lf 121506572230805) (lf 1026930672914726923) (lf 121506572230805) (lf 121506572230805)) (node (lf 13356277955) (lf 8486403093894271664182) (lf 13356277955) (lf 13356277955)) (node (lf 120410684874907) (lf 936845487368699952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8191327255104513048646) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 3288653833) (lf 136348502524000) (lf 3288653833) (lf 3288653833)) (node (lf 972891882211819716) (lf 8486529200181396406336) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805726941383) (lf 8781541966586139164680) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 7896161312436369653788) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 119853210615884) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 8191327228716233981974) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416458901) (lf 963870384875814966) (lf 12416458901) (lf 12416458901)) (node (lf 4362575901) (lf 1080958476085723180) (lf 4362575901) (lf 4362575901)) (node (lf 122609976631495) (lf 8855473100950141190230) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 7969876238833885413418) (lf 974935) (lf 974935))) (node (node (lf 6375596055) (lf 119856096297036) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 8412679167994082541622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 6493929528659879837704) (lf 6241755165) (lf 6241755165)) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 1035944471588290644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 122610177917086) (lf 7969732104954111623176) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1117024658043895920) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8412670170690432434248) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098341) (lf 882806691430170636) (lf 8121098341) (lf 8121098341))) (node (node (lf 1243008891726479364) (lf 85767007469579) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1080969475564863632) (lf 8634103132980131954716) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698586323) (lf 1117024657037197388) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 891813892027105312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361555) (lf 963875882433953856) (lf 10537361555) (lf 10537361555)) (node (lf 35738356162593) (lf 8855419034664868462636) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526426865737) (lf 1080989262411497568) (lf 66526426865737) (lf 66526426865737)) (node (lf 893021) (lf 909834889216999492) (lf 893021) (lf 893021)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 1035945568885194763) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1035933474257207360) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023779) (lf 7969759126551875895304) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 8412535038512355262492) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855419050058031251528) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164155175485482) (lf 7674737328758622568468) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10537312389) (lf 819749693805658123) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 7379562415175108132908) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1053958868151566420) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837104) (lf 7969930278730879074340) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 33537319477261) (lf 1116998268757737483) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197630113) (lf 9150666019036560490540) (lf 141300197630113) (lf 141300197630113)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889133760) (lf 8191291221909447508030) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 6912663591) (lf 1117012562409111559) (lf 6912663591) (lf 6912663591)) (node (lf 5973352521) (lf 9150548936441364922432) (lf 5973352521) (lf 5973352521)) (node (lf 129757741858980) (lf 1071957875511640072) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 2214731789) (lf 3424633) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 8412616103305648078876) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 9150666034429723279432) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 891813891356016662) (lf 7315742765) (lf 7315742765))) (node (node (lf 118208171532435) (lf 1026915282369413164) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184567) (lf 8412616112101741101100) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 8855419057754612645974) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 8191210143922015158310) (lf 2023635) (lf 2023635))) (node (node (lf 720662262378037388) (lf 1053952273028038728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 981884780365316150) (lf 13624729795) (lf 13624729795)) (node (lf 990912328639266970) (lf 828739306377019400) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 8191327260602071187536) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900799099506311300) (lf 3359063) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 401445) (lf 1053967664244621323) (lf 401445) (lf 401445)) (node (lf 972891882211819656) (lf 8855473088855513284672) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720846534) (lf 8191327221019652587528) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 4362477613) (lf 9150539909450900865052) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461164236816) (lf 1080983764853276748) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211051) (lf 828759098794573850) (lf 7584211051) (lf 7584211051))) (node (node (lf 14564139157) (lf 981884780365135883) (lf 14564139157) (lf 14564139157)) (node (lf 35738356211743) (lf 954857685445673004) (lf 35738356211743) (lf 35738356211743)) (node (lf 135804116066455) (lf 9150666042126304673878) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1071957878195994672) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819112095) (lf 125351037075467) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 981884780768084022) (lf 125908377182403) (lf 125908377182403)) (node (lf 121510666338460) (lf 7674521149379438624776) (lf 121510666338460) (lf 121510666338460)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 1080980467862077524) (lf 106113677910173) (lf 106113677910173)) (node (lf 118211393167559) (lf 8043681241621995257920) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690018337) (lf 6494001586253917896712) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 7379472334386467536924) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9150539933640156676168) (lf 44535388872717) (lf 44535388872717)) (node (lf 991333) (lf 7969876222341210996748) (lf 991333) (lf 991333))) (node (node (lf 10537312403) (lf 963856087935844363) (lf 10537312403) (lf 10537312403)) (node (lf 12349374612) (lf 9150620974244193681436) (lf 12349374612) (lf 12349374612)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 7674701306558673305632) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820755) (lf 105562176749632) (lf 120407194820755) (lf 120407194820755)) (node (lf 11806208975238779502624) (lf 1053936877919010860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 119311441764553) (lf 1117019159478976608) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105581) (lf 972886383511928902) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 3020201989) (lf 1117010364392734806) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852103) (lf 954868680561950784) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772475619) (lf 7453277314084833198088) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302667) (lf 3309935) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 7822284264148849655836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 1053952271081799752) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 828747003898052630) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 900814488306286603) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8043645201829859950636) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 8634103163766457532500) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011597390000) (lf 7969786164642314584102) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 85837127663781805736280084) (lf 963880280480464968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231053472) (lf 8043645207327418089526) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12765561280206010400794) (lf 792710508083281932) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3482023) (lf 7969903274725300846660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 125353386082400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614661) (lf 8634058116775067467840) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 7453367386077380771848) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 9150485866255372320796) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1026937269984591948) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693645) (lf 8191210135125922136086) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805764245) (lf 1080958477629521964) (lf 10805764245) (lf 10805764245)) (node (lf 2039993) (lf 9150485875051465343020) (lf 2039993) (lf 2039993)) (node (lf 119311441748167) (lf 1053959967663194198) (lf 119311441748167) (lf 119311441748167)) (node (lf 958565) (lf 7969885243834116915238) (lf 958565) (lf 958565))) (node (node (lf 990879889489035404) (lf 1080973871060746312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 7896161326730020814902) (lf 15235375299) (lf 15235375299)) (node (lf 6241869909) (lf 6493920521460625080328) (lf 6241869909) (lf 6241869909)) (lf 3293455))) (node (node (node (lf 352267) (lf 3178841) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 1117018059967332363) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 954873077803089992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720617126) (lf 7305586270103599759372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812111379) (lf 105562176487435) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 8486466129995403804700) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 114912791167120) (lf 128649974775884) (lf 114912791167120) (lf 114912791167120)) (node (lf 7449960527) (lf 7674755346455666966554) (lf 7449960527) (lf 7449960527))) (node (node (lf 828750302433935496) (lf 1035927978913873974) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4228309039) (lf 8855392013067104190508) (lf 4228309039) (lf 4228309039)) (node (lf 9076770979996205891734) (lf 1117012562409160794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 8781541988576371720240) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966579355) (lf 128652189450316) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690001999) (lf 6051252706886319079432) (lf 53332690001999) (lf 53332690001999)) (lf 3375389)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 1117009265149542484) (lf 12953329809) (lf 12953329809)) (node (lf 127008023044291) (lf 8633977051981774651456) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600517664) (lf 7453232278088559411208) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 774704907479523466) (lf 3375461) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 90673421238059478307651596) (lf 8412490002516081475612) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 8486466154184659615816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 925769) (lf 8191327223218675843084) (lf 925769) (lf 925769))) (node (node (lf 117108525670547) (lf 1026906483658555403) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 7379517379178834346028) (lf 34638307680279) (lf 34638307680279)) (node (lf 8043744303020015894674) (lf 981901273442500692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7583965233) (lf 7674593222366639472676) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286173) (lf 1026926277485690944) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 8634103141776224976940) (lf 106115691389089) (lf 106115691389089)) (node (lf 14564384969) (lf 8634112179761805312100) (lf 14564384969) (lf 14564384969)) (node (lf 7449862207) (lf 972891881070067792) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 119853210615819) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 8855392024062220468288) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442787) (lf 8781442887394336833544) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 8412580074508629049372) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 8634103157169387765832) (lf 14027448523) (lf 14027448523)) (node (lf 1071986469458690218) (lf 6493992586751244533782) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10256777044239291965446) (lf 954857688062918700) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974287311014) (lf 8633941012189639344172) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573102740) (lf 8855473099850629562452) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958515) (lf 882806693175001126) (lf 958515) (lf 958515))) (node (node (lf 88521223397525) (lf 109960223260744) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 121510733373595) (lf 936833392740794394) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 8191264204709729747014) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 128651921014880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 1035933474257371200) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1026906483658948636) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 1117009263874179148) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726117) (lf 7453376400973216923670) (lf 15906726117) (lf 15906726117))) (node (node (lf 12416458903) (lf 864791193073483830) (lf 12416458903) (lf 12416458903)) (node (lf 1556634) (lf 94564443062316) (lf 1556634) (lf 1556634)) (node (lf 122610110881943) (lf 8634103164865969160278) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 8781587019075087368230) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612447) (lf 116553870311435) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 8486457137089800208438) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321741) (lf 7674512142180183867400) (lf 6510321741) (lf 6510321741)) (lf 3227925))) (node (node (node (lf 1400971) (lf 3391835) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 1117019159478976519) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1026930672914759752) (lf 129207314800843) (lf 129207314800843)) (node (lf 6913040457) (lf 6125039685380314759180) (lf 6913040457) (lf 6913040457))) (node (node (lf 10134659219) (lf 774704900767711243) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 8486484144393913319452) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 1053967664244621388) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 7305658338692754096160) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972878685320429704) (lf 1116992771199516683) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575583) (lf 8412679162496524402732) (lf 12953575583) (lf 12953575583)) (node (lf 53332287348821) (lf 9150612001129799385178) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 882809992917844030) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 136347495530507) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1116992771199860790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087639) (lf 7305631303900850290696) (lf 6376087639) (lf 6376087639)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p37563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122212fc06504bd096e032825a84b3019412c425d80ca0972146c07f05191096033842482ab018c0aa409b80f6026a04cc07b0131027e03d809e80df01840374fe780fa3f9a0cec07d0339109e03384268853019c214442380ce108a8a2c771210140961e79024a027011c8094fdf80ca3f7a8a1c8070419450631e802e902f22fc40b513f8b3a44f63b987848857019c215513b8c1e184489cc5150b9d44de37082b8a26b1e641d9513382b20c52426c82310991fb646b87eca26303d409d512f80fa07dc88f512d820200ba895c1ed019144a61138248a24f106c2bb5125887242c23eac061008e01ba055c7d50155448e0b18344a24303c426080c8a23f03c426180c8a16f42dc04747e1916a1f8288ec71d09d1446e41c87ba890f020424347d18156211c3e851199076211e46c8846a22f01fc16a80c8a1530c0c064483d80b2445a3e9c0ab215204f23e7c0ab0f9e1f4c46b88c90f7620f488bc06b000e102288ac06505ae0322889c44709cd4326865821283c7078c03a90c8915722ac46f911191da1e82864c0f906424322887c0b50619121e25f8486a21b00c4047510b90b613a23ecc7d90155442602c813ca023186480851078f9e02aa882c3490681440e02c8037089a01aa880c61909d9425e0559097042543fe3f387f0a1fb0b6c38a4835919220d2421c823108542de85b80aaa02302ac27690110f9d43ee16d872ca1f3438c1cd50f781c60c1a87ac3ed2001429e11390a6a1e70164066808b00d643c63df87c8a1df175428485f30b65424e032909284ef01dc13b50ed86ca0bbc1cd50eb86920c52874c7e7100d439e43188230f99439607182af060d42f603d80e3055e42f2871c8cf10511ed63da8862a1c308d418c50df85ae095a86ec795119a237c46e50db86a60c523dcc7b910d9424e16b909289fb13f430f50d986a60c4a86bc8ed10ff237c43f50d585ea0e4a467c8d1119d1f5e3eb80aaa1a7043418a50d190ea226c479486791be219a867c125062943363b385f90f4923a647588e92111428e26280c8901b1344307427984f202ac851880ca197201c3dfc8c90f7d432602d80ab21520502863c54f1ac9431604084868f8f23643e350c39ff21e92860c75521123fe63ca8ff911d142fe7f4889ea17b013404c50bb91b2203285cc0ab011a42de3e788d70f8942d642187b581561ed43ec50b38fa602aa858c0ab08161f4c857c8c9107942b61e2854f081d42ae04084bf01911ece3d980aa8fcf23243f350a98fce23243e947b38f661f523f1c8d70fc5429e17180650656095a3f9c8b50fe51fa641c88028f671ecc3f4813aa14b078409d47ef91b21fba41cc8d71071428e46c87d090971fcc45a884aa14308340559097a12e200a84fc0b1060d42763f188d70f751f7646c87dca13723b484cc8df1155425e46b87cea12b01941719093844e095a848c34b0f0d22f603282e3044e09623dbc7b71179401e0249006a11f16643c4508d845e1d4a3dcc7b911a5422e0a68342a1131d743d250878436075a832c1ff07711dae3b584070aa118863ca862120ca2372842c34b0f11420e44c87b9105a0e52840c7a90f0941fe0a68576a0fb08ac017507b8c3e1d64280889710d214a283cc2f5174141de114804d049141d63b487a4a0e7049483450718a1a418240fc8eb103d41be0638610a0db07f41c4506b821a41a61ab8314a0cf1874433906591be2252831c50d0b3641862f681270a71417e28a859b0bd204b429c505d86a6416e09683148f031d543c050598ee616843d5905786aa1e22462c8c50e9521a64688868a0ab03bc1dc505390ca21f6475887ca0a303b4183486f91d621ba827c30505fa0322320c02900561902826c23105c20a32825c2dd0519412647488eb1171411e30e84fd919e234444b44f589ea02d427e50458c9a410e3cd8536a0831d642c085010a4d40fe00b802b07f540f61148362a0770d7c1b1903980fe08a416f828c8af30f3c2bc5037a06e39ac21c8e62a06f113c21e8e60a06b02c405a860ea067019c2128777084540c60038005000212b421b854b081204f4817c83f205b22d43f4502b83e2183a814c0bb018200ba813c79511462344470422b84561d4a812c067098e108a811c4d10191147e081851ea0431d343a88574a03f1eac3c6501d8ee21e2a1e6c3cb079a1d4a80dc5f50c41222646b8888a03302bc05e8220a02f130c27d501581860882809c06101d201ba808c8d710b5403e08c823b005d403616d87128af3020426384828ae715e43a78572a01702c430750098aea15cc3bb860d8982019c22b83c70849182630680c50c1140162609004a00f0184075846300dd401622f84faa0071e541c988dd11be209a800c247047e00ba7ffc5d908ea1b347fec5b11ff71e5443e8ff991d6236a450c8df11413fde14d8ff58f2a205c45f88e29fe71d3c0f981f506813fc62ec84750b6d3fbe2ea85b29fdb1e8c7f5c8cb1fd323ac4744fe7821206727f2c7510e9e19d433782e504ad346e68d8d310b06356268dc5870b1a346a7f1c7550ec61e025a0cc3f06ca2dda561c36706d22d02552cac306ca2a927f0c5110a2600ba7efc22d05ba097a7eec5d50be614242d84fdb8da6177c24f4fd99fb2161c2c48c189fb330542c88c449faf313c632858518453f5617986d505353f4e26e84e319f5) (ReplayFast.packedGroup 6 0x48c63a8864f0c9a01541e583faa45b143429c51f3a3e648b450885e313e548be46691f6a45b47cc099922b9246179c4f952298ef605341a0522794da48961218312a4470da40928922a4430a141b1521f94f6487637786aaa3e747cc52e521b8da627ca90cc6310d79485e1b591f983260d7a8fac371134547ce0968a110b1a04348f5810d23ea04b4508858d2422481c522807900e618742f891f9119a1fe442891f30f22128c4f951f380ea01cc8f951f9825a47e4508521589461ab4909c891109d48469038a4509fe14542948a2f241f219c2fc920d912a1872905c77b029a166c2ba504587e241128fad1f5025a2842904c1271245480e2fa85b4a3fb01d403c84ff0a1e16dc52251f5821a16348fa889510ce4264294852d0e8e480a8fac10d0b1a481c52291f523fa248c10589a3241214a42968501145e0f6c26a8445139a167c23384170d2e1a745368a7d0dc61eb432687370e5a18c417e8714a4131d7443688d30f01481e03a80792352140c440920590d214a2901c49513e548063568a7aa3fb18642c6875d032647f43c0449587b601e403b84df092a0f8c53e86ad14da1b8c8ffd17314f547f63ae88cb1fd21e948fdc36b06bd47d62c691f50c3d47ce0dd91f2a3f316348fbc75d0f0147d62fc8a2f0bea29142c6875d23ea23343c051f58a2a17c4086807500e61fe40da91f3924647c62f591ef8326172a8f6c7ad0f3947ae44a889710ce47a646785290e861e028f3c4df23cb1b4c25151e38c6a18cc01751bb8bc246ea8f0c89111b542a617d90a8a353175c8d450e3a1c60e528efc57d0f01477611a91db82660c628d6c6c723594766179829ea3af01d403c85ed0bd629148d48a10a3ab0a1435f51d386021cda8e8c8010f29473e318864ea39b0da44a891cb850a0d728e4c5a32101471e114828ca38b29ec8e18a6ca37b01e403991bca38701e403b91aaa383177c4f951bf84720a828dec4df094546ee03a807323730d9c8dbc20b037146d687791b3a35e22028d8c1ff076946be4678780a35b01e403b86e30dba29b453d91ab8c561ab28d4c5030b6d469e42a87fca34b01ec07080c8a3470f1c22c8422a343013c04d48df81de08820a0c05b0a9e237c817814091af00e402d80cf2342235c3f187c4a34306ac045519f8c6e1af28cec0d1091e00f4047519b806e10d42059199a23601aa8cbc6050a2a17222e1c5c31fcd465631b8710a327407c110519183ca0c8409d514f81a600f424b808ea2831b7c8a74fcb83fa18427dfc63f22813ef67df84af09723ef27dfcfcb095a3efa8c7c02b020610ac8c6c6610cce1d4a8c5c07b03a946262f6879ca30f0f4c1e88752a203012c8805185879a0fea8c1c4c1084922be45788810b610eae1d5879ca3030b6407683a3060d45fe28185b0a2c7038c8b1517d86161eb41da517b895e21128bcc06303f203228bbc031088e125c8bac06b21e20232899c04b0139058e0b19132a2e718c4326517185b60c1a895c063225545be021809aa2db1cac394879ca2d70b348595169818e13da8b1c04d22c5459e025809aa2cb0dfc064511f85b207f488f5163855e0272811c1fd20454586389871122bf18dc361515d8c36139a8adc3bd0811456637f80c8a2af03fc0aa5155841e02343e38804a2a70f341ff51518bc61e5219cc3390ea5408e1739022a29f18c4361514d8dba1b0a886c13b221a043a0c2c0f90309452e24b808ca293130421151478c36083a898c4c109ed44861e383faa1d3185c2a3820f21d204f2889c13d221b1f8c3ed510b908a442a884c2e70e2543fe09e90ff030d441e1e3842aa203072c070809aa1e70ef420550b790b6139a813d0270c8d42b6070809c8e97154443a874aa01f039404e4fdb8f2a20bc1ca42b3809a0acc04e4fd785ce0e227eac7a90f192b0e47088990c392a9607784f691d701cc85b48e78252403a472c0d72225238e257910083c70b3c0f148df896a42b246ec07321e523667ec8fd691af076c89848d180ce4482464c1db22112316039910c80d7016403546478eae191a0c2c0750309023e039808e830f01d40c3440b80be102a045c073011511e603c84788813017c204440f80be103a206c05f0819062603a81888283016c0a0413d80b604f209fc05b027d04ee02d813a88ef01e423b408d80e60232048c073012122fe26f8fda8a5b1d64296452b8eb214aa294c7590a5109ee03b827a88f701e423d45278eb2149a45bcac3154922d61b28fd4915f2344462487391a221ca410c8d11041228e46888a29137237c46e485191be2142409c8df10251fe646f87f88fbf23243ef484591ae441a418c8d7108920be418882e903720c440d48019062200244cc89b1131221644d888490eb226c43a486d913621b242bc89b10ad1ffe44d87fe915322fc4574855917e2152452c8bf11491ec647587b0912323ac45448239046224243dc82310f5218e4118862911f223c45b488d916a223243cc8b510f1202645a880880232364008483391b220ca3cac8e70f292386472879491bb23743ca48db91b61e52463c8e30f29230e47087948e97231c3a547b191861d2a008c7b10021429607c805b2149437e03290dea11f1dcc847504d80fe4132825c07f2095401607590048907020424140a180f6028204ec07b0139095e0328256890b020424244898102)) (q (ReplayFast.packedGroup 6 0x415e2508a450baa01e403a9203110621547768a1100e627cc36b92489f931b1c8d6925314f93bb603c8075094229142ea9203110621546df85ed02663bb277bc5370ea21932776c40300f201cc29f923707b629b44f986d709493a762be849515061d9c2a8842f0b5227326dfc4a1148a29742be8495150601d403c85d50bea480c440887f10d221cc44a861d0b4e16a42d08a11139a28bc28190410ece10bc2a844a1824a12826dec2df0711216628785368943125454184a114ba177450885a724b512862f584951506128453e87a90f3a1b1c37286e3235a254453688a9249e1d5c46344a18bd621643ce84a124952166363885924a6297242cc6c700f201dc4278855112248748ef8a7b14da1b843ab91ff12a112862f5807900ee297442c8951012e27cc36991bd109e224490e8a7b0326128242cc49515061eac4d18a5d00e601dc36a924f05e60a7c4088819103621f442b87950eae1d6453691fd1421128624a8a8309421ea4359c6dd0f39128653e807500f201cc4f986d309be128c42b84a111c236fc6de84bf01ca13e2250c495150601d403c80772442254404e836501ca268c7768ef70f561acc3ce4403892a2a0c03c8077139a100c08688590f52297453e84e3094228442ee858b24223a7444a8867213214a4296921d0a020f8453d8a2f14da18c47b3c7730ea53a7624a8a8310b229742508a110bba100c08689cd0b16481c52287a914fa138c90887ab13461e6403986250c3a082c2f885f91246172c2e48a2f038a1dcc74e8571097e3a661e784248943273424a8a8310b229743d48a7d09c61e6425085370a1e143490f8a45145e21fc2ea85f50b0a483242cc403021a273403a807900e6297442c85d320ae28442f685e913e6248c52284db2406220c44388551002128c3c881ba90b3128424a8a8310b2284429b874f0f09216652e885912a212844e6858b0f3a1b9c37289f309ea29b453e83df09ba3ee242ccfc914ba128474c8a1110b229b43ce91c1247d3a667e48a5d080604344e687591d3217747b388c707c222a48eb4fc9a446100a7dbc6e70f39216629b921f1106205c42c4e99a0ae125454186c70daa3a627b3c7590bba162c796d2610a59216636c807300ee46fa250c40313e6128442c85e724113a0e371873690b3100c4f984a11e5a14d41ed807900e6129442788591122200474183ef14da470c53d8f6712a21b847db4f67821a01d40398f669d070f6c039807913e6100c2508f2d094a2164400853500a60ff47418fb69ecf3d9c1b492089f6f1e7424a8a830f5629744d191bb24113d9e0dd92089e5b14d424a8a830d8e1b4c74cca7d1d2f1ea43ce44a193e6100c1ed810d139a01e40398a110bc63a5c25084db14b93a5e42988690a5a162c52e4e8380f201cc36391df24261292201c9cd24be284452e85dd1d063a5c91f83f987f2006c2014e979d06273492f8a1114ba162c82b8495150601cc74b92650f3a1ea453e84e309ea3a7274bc9cd24be284452e858b20ae125454180790f3a27cc3d484db09ea3f22741c9cd24be284474183dd13e53a0e4e6925f14222974741858b20ae1254541807300ee3a5c7b382ad0f3a1ea453e84e309ea3ee2741c9cd24be284452e858b0bba415c24a8a8300f201dc4a88f2d14da0f8436c8e831f6e3d9c74c879d0f521a4453e4e9980f201cc35989f314f6136c250921323853a0e74c8f2d14da273492f8a1114ba25442c5823900e63a0c02784029e5b273492f8a1114ba25442c585dd20ae48fc87092671e5a3a643265267892a2a0c03c80770c4e18c43ce8a7b0f561ea436786ad134629f4459881b11693a6602a89cd24be284452e858b00f201cc4f983fb09b60f2474c900f1f913cb603c80731d063cb432a9265809e498e1e483faa4c321b447051ffa49e231a8ebd1ff14d9415e52e85d30f321254541807900e649848eb892313e6136c1ee84a110a621644348801208246ec51789a30ee6415a930c5d300f201cc441885513e6136c1ee84a0a4bf01d403c807324b6291492f879b0ba627cc52e84db2406220c42a84a309421b3436b83db14f645cc536525fa4b6291429c850d243e28bc43f85ff112a497c52e85d50c3a136c4f951f5a3ea25e292fc58514b949762ea861ea4b717a42878538892b125434b8a6ca4b31b2c8e15257850a49560c98362917f0f6c45f89f2a4a746f44f9524987c6129290fc07500f213fc287850d148a28bc2dcc5ff0b714876364921ca3ff477c3ce51f38a1e14f224ac49514b9477e03c80770d8e1b8c36f921f14f912568ef88cd213221fc42891f323fa28442ee923f24920f6c4f984950d9a47fa24ac3db0bba48fc03c8073094619343138494a4a3090c18c524f86ca0da44d1892303260c540e8839f06bd49361a9831aa49349244f9524b83260752924d1f323be2334428887f23fa28442ee923f00f201cc25286cd0db629ec4a88631248f090c32751fd80ea01e403991c123fa480c52285e90a7a0f6c1f889cd13e6136c25051dfa3be27343ae8a5d0b221e02922c8511129490e36788db11221aaa920c14d0ef615ea91ec77b0681477e3ae91df247948fe03c80770d8e1b8c36f89f314fa29ec8de9213243948f652e91f30eba1e042c68587142228bc91dc3f12473143429d523787e214fa91ac371064d48ce46388a90d59) (q (ReplayFast.packedGroup 6 0x18441b59305260e101c8f78a22a60f47bc52d5305a3de26fa981c0671f3147be3ad874f0f4a23cc44c861d0ba617742ea85e1140a47bc488530180ca018c3ba8342a5ff0dc483a92fd87264bee41788f4a5f317ac0c981d0a5ef019c032844125eb09ac7aa4dfb9bf209a46fd4efb84d609cc77d52f3854a0c1a978c5eb0f393c7e6eb826b1d45383678f826b1c194bbe13382631e494bb6032806306851dae4b1897112ce1dac4b252eb80ce0194974c62f0ce91dae2ee85010ed618744378892a5cf006412b483d8f8220fc21d883ca5cb1ae435d866ea5c71d4411952e1877a10c420452dfa052109296ec0b501661c5296dc3c909054b668468256a5af145c39ac3d70ea51cc639887970e6943fe0f080f9034243fa96ac0df00dd1f5e3eb86faa5a721a441446b589961ad41eb8484a5a322a444152cf8db6127a966c50d25971dec3a952c983de470a455c6c90bea4b243a3874311561a9a964c5f50d920c3c95c45238e8e148c323489d8bba2272960c369258144ce3cd81d322660742963c62f0c994b1642b88a6a587193c326805524c54b0636d8089257f231c42a84a6a57b1dec2b852bb82420c6295cc5d50bea16c295bc3ed07ea00ba95ac6d906ca08e417782a2a41b0dc490652b3809e02828afc08100fe457a958ce191e7e10d47a052af9e623d0c3528f4aa55b1dc4955c7ab0f0d4aa61f8846c9d933b2479a83211ed14a9e43785529cf7020403e85eb0b9939d69538e7b091639d2953c48d091e3b72952c7710f0d4a8e8e2861ea5431b8c3ce49f18db627c294fc6eb0f454a7637e872ea537167c2ba4955927a020403f8954a53347ac30f49558dae1b344a7914112a94a0603d807f0dce4a0294bc79b05714a5603d807d0bda04cc0ea52938eee449a3ebc88f0fad4a468d788c2a1e302ec05b808100fa43c430885cca3d317743aa858d11c2230c43691e893e3020403f86cf0db227c2947c4750b614a362818528a513020403e85e925114a2e23a86aca513143c2e752878dca0ae2942c8a90d514a0e15c80b9015a0c32940c243057549fe8f086a8a2c34584360527d9ff21e8a4fbc8c70f6e1c824f8c9f7228227c293dd013077149e643688d31fc544e62fa85b2a1e3020403e9138918b00c403590f1118949de09281cea4c31dcc3c45205817202b41854ef5a40a230a755d2610a4d3a4e7558ef5034e3a4a93ac2dd045a096286fc0ed24e6089c86f877905ae0c1c1d1831502ae0d02939c2d724d149c6027809ca4df1b3c37a889b11da48aa936c75304620d8a935cfdd0b0e17cc43f88950c3d49a61138258a4cf03c427c525f81da0ea4183525381f21f4a927c6170c3639b2924c129063548fe07182a7013948ae3b287a2a44f03b4911c1ef0191487e07681f10191486e2678428a4231b7435e48e991d2232a906c36507290ca60318328a41314548f752078c56191a86ecfe306ca4372900c36505e6400a8ccd199081121ee86b85b28e8b165443d87c28653019c2b9432386461d1419451ff8062123404651fd8b5e11da8fac6a508f1477e3f987cb011906160f08184a3af0b6418351cd85b20e228e2c89911c1470e03f82df01911f4e02d87d284ef089413b51c180aa00ba8dfc63923631de43a951ad816a02cc388507b89761964205505783e604140aa4fc98ab63bb626684289d33131c74c4e9d8bce0da404484a7234e06ea6dfc6a915070dac53ec27506b90c3e44288f3110622a437786a70e821e82184c30f01660c2253dc37b06b92976268900c945f122c30e4a118f2625442fc88651fd21e824f9c7930bf222744bc836b2361268e1278f3c92f31e4c2bf907a92a314042bf8528913b140444e49238c3e23f644c88f2913b15fc866852910d223ba250c357076912563d5879c88071ea43c341b580e601d424a8a830942248c6df8403116622a440088f1113a0d9c1b489a312a21eac1aa8313062a04340da81ff076a0ee41b5837b05620c044bc88fd14fa1da453d88bf8dde1e8a44ec403113a22c2201c4030942248c3c883691dda25448ef86e12389100e201889d8ffe3a72201cdbf117e27cc508875908063bb4470440393e6284447984951506227452e84030f52486c53e440388061254541878d227e28bc866849515060d641a891f49d3b36fc2508923092a2a0c03a8073139929b64438801139b41ac0dd489d94ba1e446df84a112461254541807500e622748dd81b9134607fc3d583550b420ed4517836b219922762be8dbf092a2a0c3fd880110d221cc44e85a90b42273451785f90a02410474e861c93e7125454185a713e529163fc889493e7291445f840313e61b5c3668a6d14f618c41f8864c948b22fc6df8eed11c222fc40c807900ee1cec52292009ddb1284491849515060d9c1b488fd1346254453d83552386489a6dfc4a12455291647e807300ee1d5c53686310c9e08d412182a112a123f62508923092a2a0c47e807106ce0da44d1895106aa4734142831506260dfc1b1805104760404017819d0c7a120436148bf8942248c36391df14da27cc3ab91c30bce29ec47086e106d22542250ca5d1b7e12845228495150601d403c80770baa480c440888310d221544548eed1422140c7e4905714da46b43d48a7d243a29ec31888bf0c9946b624a8a83080644fc3c28a2f0e9a15fc32683db0a4d) (ReplayFast.packedGroup 6 0x37743c185a71d6a0ffc9758a0e9bbb01840338e611c8a018c6f68dd91cc605cc6ff8ddb0c321a845334ddb80ce01842a080c1017a18447324dd98a8e16142c4876b14cd098e033806104c637647078eaf1bb605bc6ee4eaf9c1e376403380611d5d3ad603380611d633aa472a84451cc1376e030843302de376a757d3311c893ab603380650eee19d26f5c06300c237ac2178dee9d5310e49a64e0f889a383a71dc297011d383e2208dd904c6019c7c6816f1d5937661318dd908820184216802100260fec29980c1015e4cac9a847b582e6075a275c7b509d53766033933f1bb23abc033806108a637726eccdd902de098a6f8c06700c61d443a6857a9bc31bc41b8922a9bb310b4010801307f6018413180670a6637642208ea89bbf0084009853107f519de33b8e4508963e3233bc43f0862390a228c7610f01098e99f84510cee019c9898ddf02ce098c9278f291e55098e2f88167065210b40308263262210fc21b85450862280429a8e5884c701946f8843b1eba0c441318f2e88a319dc03280611bc24cfc9898ddf08a23ac471d8e23062209847074eb19d6217c41948061086e1514511816726a93ac603380610be20ca40318e611cc637b430a934088a3019c7588f2b1d6a11441338f729d6b019c79582671ee93ac6032843f08763d741338f789bc3019c03093451d62377421e8de09d634d14220806708aa3ac26efc0671bbe3ad475884511d5d3ad621f843b1d69377e03380611bbe37729aac6171c014d1621680c1015e4d14989916d09f54c4e033931326aa10fc21d8f9ea6ab3e5c2288f94a68b4d1433b5353889a11547da5345885a019c0b39305268a380e220806700c240da6f8c5f10652018c0308e031cd637c430c854f14454d16759924f8be20ca4033806300c237fc731924f1bda4d062a38a22a627019c0308e451c9610dc7244f578dca1e727aac1db0425378e2eb928c8cef3d5c7aa86771bc611043b58061262605bc998c4331c854c4e533842d0a664c4c2d54f579eae3d5433b876b14ce0184503858f26824cc42198e5aa66310b4998534188823d5299ec77b06894c4e34493449eab19dc6f193131eae13543b58a6700ce0184503858f267a3d54795533d80ce01840b7933aa62719dc3b58a671bc610b47ab8a070b1e4c4c0b7933ca6271dac53393410d12296a7abc12d1bc53d567318f971e530c441318f289e57019c0328f5726263d52794cf2b08a23ca2759c45308aa3f0a6f1c6771bc6019c75980c1017a1dac53386890d2a296c52b90ff0c21378e220876b1bc601840328dd50cee299c32e93458d2a296c87f8a569bbf378421b8dde9bc701849908de28cef10b406080af00c2135c33b934526a313dc6ef534f907e42bc81690b3001604f29a6c4331cb14d2e317864ea6931d443a68576a68b19dc99f9344a68f24ac10589aca68b019c030903700c2135c0b78e48a683030405e80671f8e18443bb93068cef19dc9a084d7088205bc22a842d018202bc03384f71f8519de22084d7085a03040578067268919ce33b874d0ce54d1627b8eaea68710d47c8534189ae10b4220933ca67f10b4982533d80ce4c147ca44d780ce018421c84d72677114c72253378b92067287fc77725d513963ae87a089af114c26d876b09ae16444fe44d7887201840338e65266e135c27280c1017a398c0b781731bba37fc87f93398a82184287fc06100ce018c6f681db01ea019470e80c1017a1f4c16482cf1c5a394430785ad06b643fc6f9533780c2019c06080bd00f201d472f8df3266b17143075333878a11da929c1e124a54cc6010801307f54cbe2f4879c91f71f4c2cd88faa65b4c74722532b80ce018421c8ddca653219c44a93098bba187a981c06700c6018421c8deca603019c03084391bfd283e3468a5a8ed71dac9809309141e030405e85a10c214c069818a0f018202fc05e835726020e24994932d13020dc42d086111f114ca62d48a0ea61f07fc0bb530386aa1eac507876b0f0e1dc4987930926524cac981532d8b52258a995c0650cba3d22994c5a913954c9e371864ca64b00dc03583e710661ef2991c30107714c8606080bd0c214c7e2ea90c2a63b10ec2238f8c869f1dd41a792aaa613019c030843908a63992507d309141d4c662808526941f283c1ab8fa0941f4c741aa87ab0f121dc4930931b20ba4c64985930d0afe283a98ec06300c20d5c0bf817d024a406298dc77506964bb298cc06526123d2298bc2f50735466e1de919aa62b263c17a8a34a627019c0328061086e114470e5311a62215fc2c589b6a62326fc2c08a22a60f030405e806700c61844983860e941f283c1278964a61f030405e87730c214c364b8824f14b53e6633a91950ced1dae1ab876b2612018c033857300ca3e847cc8ed11e92152c3c587710eea4c2e516824f12cd4c2606080bd00ce018c308860f0ee64c1e28a8576a60b030405784f6a3df3e6432f8fa48ed70d5c2d085a70b5215f4980930723de1dac4bb51efa60e4c0405e80c10b4218442d385a90afa02fc98191ef07123e24984930b0eda101c982530b86e22602984c37113414c1e06080bf00ce01943b887870cea19dc3d49194a3df02f406085a10c224c0c2d385a90afa4aac3b891ef0f560ed40b49068a60b288c5168a010bba18744498fe90cb21e828f7c0bd0182)))) (q (q (ReplayFast.packedGroup 6 0x140c95c53b186e222729d7c02f275b14643a953a98a064ea48d453ab8d2e2afa9d4d0530a4d4e9e4178392a74b17fc6aa53a39b3617d46c353a18f321cda9cfc0dd2215224e43e8892a73b16342965157a2ae05fa9cdc62f27331dc433848e991d21e02357c62d0dea1aba9cbc2290ca54c2686688fd26114e568c88ccaa72704dc2a953918b1615fc65052d3a5a625429c7d21d0dde4e3645488f10f45438e8718fe2a7173fac7f153898de248aa9c3c3011c714e1610583aaa7070d3419e53818da21e529bfc6c91b514df62c5858d19854dee2c5858d1999478690e86c923c14de643390990a4e1d1c356537785c21cc2484c01d12114dd600e89b2a6e71d5c9b05371841606da9b7c5851a314db6170872ea6d711743395369841631d29b3c58b0b1a15fc652536583d608829b0c6cb26c14d8e448921ca6c318ac919535f8eba4a429aecdb10da2369a9adc2e10e214d662c39290a583179c96050e983be43a2705c4cb1c1520f606b883ca5ef03541074a118ece284274ec6db1d3905060f38140a31f133c8c743a981da0ea271dc6cb25ed37763708ddc807700ec71d4ea988823aa29a9c44126a522ae37788aa861f1b24187514b81a6452a913c2d9244d16e628485b8a407175490151bd8da646f28bbc0d322ed238e06d88e291bb00c446e501b8baa406a99fc5e9267d11de25584769c0307dc700535783ee3e72051c03901454c8e3d69322a40f1b2c903535586e241d24a8c5dd12a148262f5920891bf07c446f51cf8dc6473a90cc6df24314d4609290eaa5ab010c96a45c383ee170a826c6b72099431686284850a1e0f2429e534d8e8e16da9a2c4cd0ab6468a4a9d345129a1b7c4a953458dce1b84537534180ea01e427f850f0b6e28fa99fc1931e514cd61138256a6633fd414f532b90260a7a990c59f0ae54c4e16b825c8f9f1f3c001800d23310ea61d48220a623089c12d53038c621b7c3275157a2ae0602980c4d103fa183a927c5d7249d4bde1f19206a4bf497c97b86d30da233fa97bd25f1b4a1b5c685525f8d921b343658d00a49f17942f18adaa38b1dec3bc8426a3231bc43778cc4a2df1de4317866ea06f1a743438cc89d673acc81b515581d20c32889c363054a40ea759c4411d6542ee34f869d1985412e6a083e31a113dce06f916e9e5708a41244f298a1e172a76ec753079a39b631d802e9cd30f1c8a44e398f5a1cca23bc3bf091611da705c6b90909380e116904a80830104222864507cd380626493349beb1ea46f7c3570f0d37ae18386e506191c360fc83888e171c2c063870c9bbb0a1415b4dd385ae096247dc111140e161c50041118b1a160c511401d803a1104030811100c64cfc9818dee9087018c6f5843508763b723f2c13d0fca1f7408944d78bae140c2934407912a1892161c5d70a063d92131c7a11fd61e02088c01d04c63cac7018f29022210e416143aba38a1892161c42d260a05cc07a806500c239a47108e0109660f140ed82c3027a1fac421865d081d0b0e03085410a9e4c8473641119ee63ca47018f2b02e6098c07a801d021a10b406080af00ca01840108013260a0fec24184850a4214c42cd84071c4238040ed83ab1c72044416180d91ba6026c0e885c51cda12e42a788fa8757004c2168f7300420ff406084851c060fec2cd84070c621b7c29893051e523cac05f8061075637746e990e50c9d101e00e840713d227842a784d6880f019c03284069bbb004c2168f73004203042428e0307f6166c2908483260a3ca47958173003a098c033806500c204446ee840789b613745118a63080e296c3edc6fd0ce5044601c85ad01ea38040ed81ab02221f6c3f187ed1c1e061c73685c51be9377613180391e52380c795817301a64c040ed8e0b1bb93e762e2819c9ee73ca499f8eb49ecb219c2934f5d80c6019c2b980c1017a496c3074e03803a4cfc7014f2f8736189444c882c9e573ca4030801d267e10e47244f29888200721d3c3a70f393abe7d28f9d0d4a3d92732c06302f9383e0f3854f0279283e22684531f650076507933f25ee0072507c453003909de031806102ed0076030806700c637b41318e45141e00746ff81db01ea04f43f38807085a4c1473080db1c16083c0cf81ab04ee3742705c61909ad09de0308067015e004c04c828f04ee382c716427780c2019c0318ded03b603d409e87e52176019470e82c904ed382e05780130132019403380611c3a383c1538e0b04c238d2051c1ab0145383e057801305520262051c0cf011900760338061003a05cc731401d80c2019c216802100260074290852507f6395200ec06100ce018c2be810d017a007475780a31ba2383c6f9819d038205e2707c06100ce043475780a31ba202bc009809b00c2019c0318ded01ea078409e87e50fba1fbc060819f0222061c01f8e5525b6397c2d78e65018202f430740a380c2019c0318ded01ea028c6f981e12226383a051c03900c2019c0318ded01ea019470e80bf017a00740ce819f02221f6c3ef87e30f92464409e8e510146076c1ad808b1bfe38b4147829324be38d2757c57d00ce018c92d8a010ae617c43b58a070b22286a707c039034e04426eec1ab22a9376e247808c941f10b406080af09ee283a6ecc7270ce5283e03080671c8a018c6f68dd91cc605cc6ff842d0042004c7308ddb0c32) (q (ReplayFast.packedGroup 6 0x17b4099831523160c6411f8f1929f207fc00e89b102e6273c4df89d91376177c916847524d626daa85c5ed0a1e4cfc0c985cf099253c2376c62d0dda1aa2a84c7552521224e2ea861d112616d2a7ec5ed02660c5429f853d23160c642888513048e53f2a83c7970c99541623a94a2aa03018403380af01825402a81c0bf0519540627c846aa9ff07bc0e854fda00205cc057809d03ad53ee03e807f06c153e6017818f295953de05a860a9f5f2e448778b849e33462c0eb81d124e2063c057802e9e2f3c5c7d7861b1e313c5e30b86151e2d462e03e918aa9eb031c05a830aa9e70b54146504d86ba41343a954f187921212a77c6ef09c953b623a88aaa9d70d643c64b6596ca1b3436786c916cd53a626f84db195d539e26f84db1995539631686f51b7e48aaa62d4c50d9e1b245d754e3a9c61b343678b68a9c72eb436d8d0ca9c317b409385a50a7d537e5c686db19d9537623a9474a9b71b8c74b52fda5fa1e8a8f0c4750bb2478446388db04ea22a47f4835d06d6534aa6cc6750ce2535e2678422a9ab07f41af54778bea22ac5b39477174d528e2ea88db10fa231c45485f524064ae40c187470e861ab4861827529454fee28493fa853f2054414839307360dac0ff835d03ae09d4041829ea9a71bbc35387410f4553462d4901ca99f226ca66c8270735532e26f808909454ca62bf9328a9930bcc39054c787ae1932a62cdb10daa2eb25d5c5dd0baa34925b2cb651a161b6c5d54b658da61b545b246958d2a1a3c34d8cbe8d2b369434a8cca8133012c04c54c38bea430a9b8c6eb0e5d2c3e2f0937095472c3c36c8aa2a7e317d49f854c18bbe175467454bf86e24332a5ed4bd0bb2175467d54bd9aee177c67854bb97f20dc462d54b98bea4d52a5bc7790c761d4aa5acd7f0baa3642a59c5ff0bea356aa58d4b11aee176c58554b18baa178458254af9c060d72a52c7510e9e5292a56c36306be0b7c14654ab97f617545f854a989b61872a53ccf30bb235c2a52c2530cf1528e1b583609f67113c224843d1f6552862ff8d52a93f13f43c0549d87b614f28dbc089236d526e63285e11589526637192c6a92f1ddc3a954958d961b3c54f545b8d96516aa49c38506b95246a488ae50bbe2c2aa48c5e70bc233eaa47d4391b2d52362d28538a9170e5497d9074a9130dc47f190e31196184c7f49074a90f521c2ef85e115bd521e67985e7160d52162f4850f00aa014429e54838bea2204477920329034224a3fc18323f551f61b89002a8f70bbc80154798dea50e484d922aa87f1b8ca1f5397a72e0a329c3c6e5270d51de36694749bd737ac39853e3a7c615c2a3ad439213651baa39c6d91135223e28185011aa121064478840a8e3095c33c53978c6a4e5aa23c7a1288e1872a2fc6d707c63aaaa25c6f50eca517c476944b0f45517e43f90992352517c357546f8dea1d943d0546d8a063aaaa35c58d28d31d74a33c365252151961b288e0a8c7175c2f185dd19cd4b5e3bd92d6a8c3069c252545f84ea5162a2ec58d17f5516e3678b3aa8b3060c1b1541f8b521e32453d41f114d515e2fc87a0a8ab178c46350fba1f61cdaa29d2fd27b943f687e8736a8a317e4861513d8b4244f2984c5f92611513e2e387529d571d64755544d8ef605342ba529b8a2a1dec0a6929aa8970dac1ae54498eee106c2b852c5894a4b14323544789aa1bac3965445809a0282a21c6eb27b9510628085288e6b0f5439a543f8f521cb2a1ed34b0ce61cc48b79092a877160c2c68d52a85f1b2ca1754398c5a1bd4353543781121292a1ac0f1060d50ce4518e3aa8630dec1af4cff99fe1b6436b8b6499ff2e7c36d8cfea85f1b3c3668b60a85b3fd4150542b8112238442b84a495b350aca168ad90bbe2baaa16c5e10bce3352a15c5e30bba179456e5429809a026aa13c5e719bd50961058fdaa8470dc41ca4397900220bc105836706c60d740c1836b236e0e5c04182e90571508636686cb1a05507e436852ca83b0dac1c9541b841643e2a0cc4bf09961ccaa0bc51d0336172aa0ac4bf09094f1e36693c6a65317e49948950a82736442bf8d62a8230f8c98c540f8eee19baa06c5f92545502e1e784c7090950260ce8362a80f0dc45ec54058a0614046a454038b062bcaa00c38706b94ffe1ae81f503394ff60ab8572a7f717fc2d853f99146481a9fbc7670bfe430a9fac8fd0c394fce0628388a25b020429b8539079244b29f8c5f91a911a46347869119994fbe3ae91aea7db00744ec4981803a26029f5c20b21c70dc487153e9803a273a9acc76126b14f9e075806ea7cb1bd46bc53e38ea219ba9f0c517005d43e687c8780a3571b2c8d553df829a4c829eec76906e21e8a10ac21501914d3643688a6a46748cc39d873d0d5a4b442db523391b648cc43e934ca7b70f5c1e4864c846308c4114864ea3671d742c691b327654f6628c802ea7af16342c78cb6a7ab16342c78cb8a7a71d443a68570a7a307cc082819ca79f08d41ed8652a0a73f748298950a79b132c3884ffb9ff6361a9e5c18306bd4efe31793bea793082c0de4ffb9ff64eca9e3c62d24653dae7b58d42a78b1dcc2ce8570a78703c418653c1870e0d029dfc7710cdd3dae3788d3c9e0f3dac78386191ed94ef637786f5198d4eee10c84a0a7731bbc37a8d94a76f1bbc37a8d3ea76b161c2c88c88a767) (ReplayFast.packedGroup 6 0x3262621c69d195d224e14890730c5a32c44d8869f1126362245cc5170ea50a46839862d052222e435089b10d3a224c65c48b98d4226c4342952f0bea55649358c7729ba11d44559483192a233c3d686e329321e74a36903f177a51dc4e78fe2893f043486d42918c5a41cc4d8946329c6127c67d8b9b197634cc1ee875905223674449c7ad0dc61e746219396852311d426e86ef23c222e49678721109e0a449b1449fa9c6556493589b1093e337c64b95110306063c449449fa9c654440c1913910fe225424f87ad0dc61e74621c1c721b5127e2fa8c430b16127c30e84e31a1d310e64394ed199d2fd69a894b897cb4d445fa4b97a8fe44e2342c5f50bba1d742c691af110223bca4091388c5b41ccaac926b1362518c342951d172e34cc5b78d2f1a3e30dc66a875506ca11d48f088db1a6221f444886e30c5a4e5c6968183031e51dc2dc8d12972f1a14a8e89b128c641cc6218be51b36318467b8cb7172e4f5c1ee951898871d646538b8718a231ec6bb4be5936241cca31868517ca1d64a8e955924d654440c1818f188633ec6158b5f18f71d742c79466988711d41ee8ff12752220c2c789cf115251dca474be58eb2547460c8c7d169a55541b286e311b64e5c43e81831fe1292e8338d0c8d132da4618836511b63fa49aa935117a91a164d8946320e6556493595110306063c342952f14961a242fa8cdb16ea324c61e8d4509b60d943aa85911585292e6948c3519162db43aa859121ba4d445ec46898d12224c6128cdf16b21d542c89468912717d423a84db28ea224c4e7859128ee3502344cc1318ee2d1c64b847506ca1d54a514685936241cca88818f0306518caac926b0eb21a1437192310d124dec5258d8729be33b462b8cad2a362e3452384db20824374a7c8d4d25962fd2525c5031496219443e913894975564935852707b619349f494f88d13292ca6f89b120e61d64a318c7b0b161a246148cf128d22d72344d0731362518c52594df18f6162caac9511031e1a1437192310eb249ac1ee84db20821a24a3b95211aa2310c5bd90dd17c91a266858c5b0d1231526c2cfe929c9342e68588db1fd22244a728b8b1b0643749a88bf29a170d945c58689172131ee3ac8cb1169651ac60b4a4b936241ccaac9511031e1a140c1926b0a061b8ca3185f522722204442887f119e21a4479889528de55949188a4b190e32042c68fe32a422eea525c5f508ea292c317947725864d9c30485ab1f99292e8d98cc88d0b54440c194630d0a292c6c38cad0d363612525d37b0bea44e443f88950c3a539c6868c830d36342a342d4632a22060cab18b650eb231ec3428cf10d3633ba342d4630eb22d94a8881832ac631ec2c5926b07ba136c8208685149651dc34d8d50a8ef18bc3bb8ead0ea6145caad4a4b8c5e36245258c59171e353caad90dd0a2e46fc5fb4685a8c62d9463d94c928ee1a6c3428d82a8ef51dc1b28c5898f731ec5a58c17195e53a41b2955eaac7140c5b287590bea44e4440888510fe21a447088952ac655962c58527088a1872ab1d56308ea30441b28b44aac722ac8d98cceaaab2d9465b8c1918fa2d3465c836523c12d065a09554a9bb324c63b94dd192155861a58314aabf1bbc17989f6aabb21f42d94fff86ca3ffaaadc3fb20021942aacc12f241f091c18c50418b16483c820506787ba136c2c5906709ad511e3b385f9288d555e2d4835986b2407aa3bcb8f08ea51daaaad5051a4d554e02781d4aa7f137c3905511aa2252b481d8019005a0fec328553d8dde4f72a64cb6528c6236c448889b1176554ca9e953f29d255546c08b8b0dde5322aaac62d171e1a145a5555396ca2384442889b11da528c2fa913908ea51bc66c555186a21e2aaa7ce0306560d72a5ccd25187a52e45f04dbd86c636f41af554d8eca327aaa5c3f50ca155262f18cf8a87335d467c8d9508ea50e2aa3c2ef25fd534e1138674917322ec45c90991fd2487454194d2aa8b1bbc3b487a0a223226c8885543899212129cbc36306be0b7c9cb55418c5e54daa93c6e32a4554963bb9524a8db50c41bd952714f53fee1728256945f51b447088991b3634347fd85f5145d54fe59b862d18a954f65ae862d19d554ee11494f2aa7318bc32855378836503aa9ac48d0e4154cea88841b0eee19d470183629b7f1b8c9a5462da4de1bd43168dbeaa631b8c32a5525883619d2a31d4632a49127e28184750b160f7426d8527093e21544355047a08e1e02a97d52f0db61b345ba552f99b61b3c5ac552d8a063fba856c1d1215a0752a95c14d26793fc62818ff0a72f4e5c1469529803200b41fd55278462070ca7983b6aa4b54942ef85d519a5549666a85d91a3d548ea88903b0c9d548631791b0aa3f31dc2ef8c8ca9bf537c36686cf16b944e62819138aa3b547436686cf16bd547667b86db172d545e3459516a9f318d431994f8aa3733b41ee8cacaa330d94a3655178d423242a8ac2f10535544e5ff858b1799544631a94acaa1f17742eb8d76aa17542c61b550d85de0e4aa85c59118254ed65ed858f17853c662648610939f3c649b393b5139d4e762ee939ca753175c9d44f19aa1a542c78c5503aa0653e2a86cd131a661624646550b8b06163c64d54fd884619ca935c07d004a52b278cccbb0b02356a4e7cd1d0b0a325a4d8d07329fa542c1fb83f107de))) (q (ReplayFast.packedGroup 6 0xbbc97f935118192206839903b0326060c11a862b0bea175452385ed20c63ebc5a08699189e308c87794e111020f6c451864696831d5c1b28b411186221445185b3240e13fca4e54518b2e48b214fc133063240ec0c9823520e6514c6c38b9118b6291c2f682ef053e228c90383db28a1514e62d836517213ebe8318faf11021a644518b570c8e0f6ca7054518d3253846584b758eba064c1af903b06d60c640868781119a232c4338fe90a522dd484454078d2e17ea9b0c75d0eaa530c9b0538ba7164d529b0c755186a501ca284ced87120b9c17186728bf717ec83982911b2233b4937c89318d933b669d87591b4e2e8c36785dd06ca226c46d88ed112253946d18ced1afe54146814ced83260d7c1b590cd1ac614543bb8d2494bf064c01685eb2412145430284850b9d17ee44990730bf62e6c5238a5f0eae3194676950f21724d445ff50b986ca0dc4a3d4ceda0e617ec5cd8c6506ca291c0c9835f06c60dac13a823905de2e5e67683928bf7224c2fd4a898bea17747f4887d172e41d2527c5170c72525a453c3e3114e38ea2fdd073148e4d442fd4a478db21b2c5d645fb94be41cc54485fb17222d0c5968371148e2e622fdd07314be2a242ee87570bf62ee46068bf91682221489c8a478306291a2fdc5dd0eae17ec639837128a517ee54485dd0eae067c937835f06ba060c13a876928da0d941b8889b0f2a231c9b090c3147a2e64476881b114a01e42fe85fb046a293c9ee82a10536481c71d86f9217151b62ee8c5b2272220c45491ab08ea30c285cc0d1007a42e2937ca890bba1d5c1b58a3d046a40ec0c1818d07120b9c17187691732316c1b288c724de430c4528d830bf2481c3398d5107c2106c6584b998bba17d489c90d720e92a262ee81930bd60d7c1b1903b1b7a0dac13a831929aa043490485cd08e62a245cc875728a60d949b94a5f912641cc52f8d3296eb17c427f91f094bf2de4620836516ea1d5c52f8d290baa17d444d88ed26aa4d445f1546b821a2542a33d0e709cd519643e952ca8a7512c639545196da30d4a25c36528f5322e3ab8c8a96eb1b643658b74a88f09d414d543987c60f84642534da69a38eaa19c3e307c231f2a17c3710dde514a75fc2391d7d4fa6055888d0c054f5e20d8672a72f52bc19f538d869640729bdc7670a1217fc43d87a4a6cf11d49fd536386e22fba840c5a921014b3e0c181d09247248c3d2509b9fda426c3d352858f5242463ba9090a4db0434870526b8ee6167484051e189be0eaa8dac59d0f15353e2fa85f91a9d46ce0c7807d02663b7429e50f5824e169c29c4fffa71a3fb631586a89a4b49b4a564d1f8bd6064c8f885cf29aa3c62689cd150ece5142685c2f3266133fe2ee85d51a4133de463862b250933b641388130535336e264860a995b314c1b28b8899570d948014c8ba866230a63dc10d0a59318e43e90ee98c350bc67f4c5184722cda5fad18708552f962ba8577099a183a5d5c0b50c212e6644e8b8496831b3ca324a89913a313a148c29114bf064c523d03b147b049418c4a2f9fda1e02509c7612369281606284f693630bbc3ca900310360dac53e829a928f145c8004689818a13e2316c2f5165d0a464a386892ab249ac14889b1140a1b8c3169523003e008450389e9147a297c0c195030eba11d47f8944b1102296c8d7862f1d5a23ea502c9470d12281434e8d74940b251c3448a050d3a3662502c9470d1226c4502869d1a612816449894713621a24148869d0eba5474a31875519f22e64631836511b6230c43e8891235e3fc4a1c8d1b030654ca4a3c689052226c4a318947140a18b45098685148d28165b28a051a4a2e342c68a2f1126315a517c75521ba2f92502cb650eaa1a145ba8893187a0d9444d88ed17e9251e4d894630d1255649358291145e1b8c3169523003e00840c1950306ba0dac54494df140a1d742c689470f5a47b453d81c712da0c547f1839d11961cbc4c9cfe9253d251e4a3875528d2264a544c5f50d0a42244ee88ed08ea21fc9014a2f9362518c3448b65145e1a746938b8f0b1a2a244498c5895131d54a344a2f96ca26c4a3186890d0a224c2fa8755145e22aca77847511da2d646128365113528be5a08cdc8d131a2451790731b3528be344829120e62a24316868920e62a34544955929f226c46a28bab052228bc4498c72945f34346d884df0eb2361c5d694e306ca27dc51786eb0de215fc6d695371ad91a263448c5120e635da628c689052226c4a3194df20e633c45c88d2914a231443168d8898a31d6437784df13ee224c62d4c43821a0c624fbc2f306ca27da5a5c89511da511a344c689052254748398cfb14ce18b44d88d330eb22e6c6ce91e106ca292e4498c648d131a24449c353219d1a2614889b120e61a2466f8a1b08ea22ac3168d468d1341cc2fa82910eb2140c34488930c5a27f44d68fff12b51a263ac907329c617d42ea88ab08ea1a22449c5030eb231d45d78fff1a1d18b6935955929f21b8ca9393270c9e063c87a4291852218b444986a11959224e31682911362224c3508cb691271a143508c928c5b0a4483989b11a8a33346c38d9b0bba17d452542918c5a0a444498b4b0d42329a5a5c9b10d42322c2c685dd16961b3c3ae955924d6310c3d686e3272e063c3c088cd1196234c84c8fe911325394655944728ee) (q (ReplayFast.packedGroup 6 0x499402791410522025411e82af07f648c4abd91bf1fad050693286e3248e0a4431892190dfe1c04361864f21ee1e6486790e5046a013c18883fb24ea09d4932829124321bacab4804f07b64b541e383cb079a49c485692910eb602c4070835b0c1e205475981410efa15cc09b881118320ccc9ee837111de3c5c4108323049e32d2199cbbd178616345e64141863a4af419989cf1c7a050471182731e6d20562be95751023020c96a8e3d16462044a7c868b0d423072408c36505de0a6440a8811119e21a47f491f70f464f745f184d729752c8e71995710d162d42544ce3323ee232c591837116722ccc5448b3696472c9c59186851649491e02783fb0dc618cc9234e378e6e38dc39750f7aad243daabcd579200155ee39884f7018e1304339916f04ad43de39b90fb21ed55e608e8314a5df1b6c151426184c238249778f1caaef0bbc14c55718d4255c299dc439267555d6a9585aaaae72d5cab8c68d175155be32786330c6a0c64ab6c11d005d55ae5a6858d168d4d7e3aa935eaad3013c807556796ae2e6c2c58b788acb07ec0bf45598aca15643a94e33973617d45c8426184c238ca71bc4c509ed38d626184f69baf1c54398414184d209ac71b8e351bce375c32e80f5028138f671e8f3904e6389271ec26904d638f2ab2c2e504b128be3ae8a2e84c71d7413155638e86149aaaec5df2ab9557e7c2861b1e15557626d862484db17e46a8426184da098470c418b8316073aaadc77b275955562f68fe1005e047c29c54f9a8c653e4632533da602183c30481fb2679551e12182bc8f4f1e9c9158d830bea365a845c77b21150c6e092831aaa2749042d5550baa262f8a60ccc19184631042c58c649833542c2c7858d183154ce3b28c0aa9f3549ca7c4e339e6a4bbc71947cf80be1f3aa93cc5b0bea3192a91cbf917aa2f8c5e6906717fd546e08187529a271d7468955198ee219d210dc1f10c21085610d8214a9bf537c79a826b1c65544681b8cc70d16333aa87c5eb0b9154163458a5aaa071a2c4d054f99862316c62090671845532626d94c8a9df093c6cb54e9812a074aa73c51d0b95537e13494dd84e63862a5cc28524aa52e2a64c3dd0b163ee2a5cc6310dc20a1435f86c30996120c1e482430ca53f5e1b1835d031a3f5a8b2c37d22c952ae04a82ff0571529e009802100c2019c200846ca83b20bca0e835ca17f42fc3d04d199a32163c2c18ca09a33324c2c48d18a947304c2c48c32a9133fa49ee53a78eee19c29b0d1c706b94cfe00e8934a523064c2e751e98e9e14da8d9c0b301620e2286ec3c7084d1a9e31586a6a18b0bbc9d34d8d8ef219c26afc371072517ee1f185fa9a6f557446d4d138ece1da45f64cff908e217243dc7670bfe142443d87a094bf297c2eb85d919bd297e69485e319e117ee1f08c86853f140c2848d1c85230a4414f85fb16ea297c5ba829f052217ec656cd2b0bc633ca52fca5f294d2dd614f82910bf636345c986cf20e636443aa889326a2317485c8bfa8bf70a7c83982910bf6369c67f8b750baa17746bd8cad1a6d33fe2c6858719fe34da5bac29f052217ec5ba8cad1af641cc6d38133063240ec0c18a1319ff418c6af4cad8bda143c0c9933f0b9e132409990c496eb0a44839829f0bf6369c69b8cad052241cc14f85fb1b4e2dd469b4cad8d0a35ea39ec3db08d917ee449873d0bf6418c14f82911a2633fa2fdc5fb20c61cf22fdc73d0bf60a7c1488d1323661b3c9a88cad23d24374a6451b396e21a145c450dd8ec61d54948858d06e24d82689c1930a2a46ca39ed3510e7932b68f48cad06ca1a145b8473d8bf60a7c1488d1329461cf43c994ab0baa314ca5c8d488e7b344ca5185fb053e0a4409983192076060ca6e873d28b61b3c5948b7f17120dc49bd473da6b23524623873d17cd344e2fd829f0522537c68987930bba30e4a448bdc9a270a4414f85fb29be344c3678b710d0a2dd45c44d1385220a7c2fd94df0eaa344c8f494c90ec61e0494890dd119632b45448b70a9bf50ec68ac5871a2953265ee868517e147a661c868518a5344e2fd829f0522064c81d835f06320dac0868d132992537c2c38b7516e1344e3aa91e91a25537e14f829129920d942c38b7518714d663aa9358a9bb32b450994c9988e0d945bf45fb853e41cc14885fb02660c6481d8193296a35fc0c18ba30d9e49bc1b2873d1fdf4d44603473d8bea1da49aa837111da430c43f873d1fdd530e3d6904f077152e62c39488a18b17b486254078eee1d4c736c6391cd9297e52f9406a95f52dc01754a38a1e064c8d99406853f1a5c14f549d9c0619caa47c5ff28f546ce81d835f1a4a51b41968312968301541fe8a4b805a092214fc29f20e6366c52385fb02660c6481d8b41032635dc0c18235297a292a868d0d10aa52d060998319046a17b43158a670a1a14f41ed80550c8e227c7f4889129ca365c3bb91b2949717ec2f6813320e6366c5cd8a4729662d0452554818eee3b72a3dc8cd119621fc7f494810b6551de4338b4a91d31d7447453efa19a4fbc477546f8b0e16345b552a7a54e232aa36c19328da482252fc19314be52b2a36c6071b79501e2878d1e853f0a7ca034faf86ca551a14fc697053d284e2c38a12853f04cc18a8353053d22069038475113e21f42da429f853e17d48398133063222046398bad06ca) (ReplayFast.packedGroup 6 0x465433a4a5b94c6296c3498a5694b7296ca8c95a314cd5466317806700ca5462ad1c69d14c5475637091d494b7298c3438a5aab431a7434b8a6314ae567e371959d87e24b1aacdc54111f6286c2bf8a66a77719acab24b0f86ce2c3a948c7ab27753ef62f88fbca10f1b7484346a78d961a9a87ac5eb25213fb62f690f481a31b2c7f6403b81a200ea8dec5df2379419e2f59066aa471b9ca9148598bd221623d9c05b0f654d3e02d934ea333111c01b806a907b20f421d902d1192003c0029198a4a701d49295599808e41f2a39c75728e5565e30e88fd0f49565620d859f08dd0be617f82f90191564e17a9002ab23014c1fd50a381de428aac7c2db243d563610585e10c3d43f687e872cab1717d483a5589809e014c0e75353818603143884815a6a6205472d558782a20d0a820c5dd208156163a7810a9cc700bc08b818f0a32398aac1c0df0139560631983ef0c9955ee3a683408cd319a43a955798a0614aaa8fd51f0bba178c63e5577897e13daa85c7790ce94ed69da950a812f2c9c04b55738bbe4d62a91c635047a193a136d4b304da35daa87c1ef039d53e631a957ca5d700bc0c7835ea317145c1ec4e63828e042a45cc77b11712b0e2fc8ac28e4b0d7c0f78dbc8283089c845409782821b8c392857d012e52649a580551cc608fc099853923161d3c9758fe09cc7025c39289cf0eee1b8c9a5823f2932015431783fb2462107ca0786750e0a46fc12b40978e4a15f40a08097026648b4a7c93ed003a26fc2c389b682bf4dd400e858d137d025e39281411126025ca918c192ace04949a881d72a1607fc1b8920d104a3fa4a8793dd0be21bac0af8e631d324864148415f82be0c52a91cbcf0e49528e3458c1ca903528c2c1858f1829499628694808e4b1c944498141012e04cc0eb926529f31b8c0a08133231653e49d680972a46075aa7cc53d0ea253e2a91c3f723b608fcabc81732aa9545e212860f0af553e69d6853d0ca6144c80053ad87de144429e526583fe260499f93ed003a0d94871935112c5421e37e86be9c671ddc9d647258522421c9f687248f6b09d493247258282025c37194692ab21c94a4c934b0dfa08fca7392188e4b025c44981411c661ed4aac86e30f3a18c4392864c9e6f01f403f83628e4b1c941fd83c9078e0f2c8a09219252249d439194f905de3de47ba8f370cba10e46644e33aab238cca89c6e322e538ce5bc8b9b0bba0fec719848107964a42a7ed4fd1a66177c66f54fd8bba178c67d43ab8db6136c2ef83aaa5bb4b743985087a10e0a42a73c0812aed421e0a080970dc618c4326864f048e539c8a0921900fe0b8437586ff145e0dac1fd835f004206340648125210d539e31892c28f6b04943da90cea8d3063c08e81d4a753130c30852bd8bba177c612529d824a07528b8c0ad01720c1a862c0af017e0c1a84fc673274e4092833c19129cd402e28a92ca9f5b4e9ca7e4fab818e55ea78bd51325793c5616a82db0d7d1c9631886e30f3a1c94161d2c32431050616181c311260502502c0b114092dd696e872e86674b7471b42c3a6a21e6419985d316ea1e9c2f685eb11260b0a3d3c6e325390b0e31886e30e5e193437583db058630645e795230f4e559a5e7d5170b1a163c54442c385862f3ca9195730f4f1e9c60bc365218a23d25e7d1f72a2e233446588671fd2135c9ee86a117810b0ea7c91f72a2e23341618c169647030c84f496ba5ba45c2199c89306660b6459183068667224c2f585d316ea473c2f6835d00fe08a416a8307015e02d4ac0935106be063c017900b0776473c1ae82d5060e03c406590130c621a8c17486e328d2486437586fd246219343a983db078e1d6c4b5857d18323acc19983711e2e32ec544c68b196925ae544896b29f2548cab9836525f925ae03c95170f02098c46688cb1f7a219c7f484d70f4611ec60b81e9109a0dc44b54a8986be060c544952320ce3eac7d686191e292a263aa95170f02098c9d488cb1fd21e8c5448bcf182f1a8460b496b86e625ac3ec54698c621b8c9614bcf86e251a436d8bceab0318c4371957f80aa1932abec6e30c9d55ee05a8306a29700f48a550679a6635dc83393a8aaef0f24017431b86a60c6aabac24f1a5955c609e800b108955a618082bc812f224c04b50679a6633ec1ee8cba9f7b12d47de4e3396d22e445bc8e3320cd54361ea8482828354341af40978282025a9dad3b50b220cca4a3c9472595025e371864d012e18c41485523a9f2518ca5d837117fe17d4a91553386ca55daa86c1ef26a236f24a3d55b128d419e8338b5696474d448d942af86ca543204bd4b9012e0254371949900f6193432a86330c6a0aa41578363031e2c8aa87c7a520ea54caa7bc0b129ed499637586bea48f04940be523d829a422c91e90f785c60962872c2e70e293f5e26684249cc715f42b989ce9c7b120490c4b27848628f2591d029005e13dc05f8dd6902b10cc73141618bd60582408c14702f10c8e7c38fa10f3e3e8a0b0c51d03220584aa185ce82c317aca8785cb090a0644814414182820fbc2f686e3009e01ec191829124e218c405780b1016a204424186c3051604cc8ed90011fc20584aaa48118bda064c28785cb1b7a4b3430843238282090c8ed4161831e042c0b081d082831b8c932814126960c8c15482910dfa4862191c6e32696))))) (q (q (q (ReplayFast.packedGroup 6 0x289e2ef91e09407280c2c1858d144d280e5018587141127b628085830a51279e52089ed0baa279a520c5d90bbe2902b46c35716b53a8e13582731d455a2e370915ea4031b5490056898112129ab43c07b00fe4a1ab42c441141d5a0e05d80b7251216643054f1b84d609cc1388f1aa99f14242d953858416533a7bbc5e127093cee79d865d1eed5a061ab878cacff38543528e26acfb068c107512580be034c892567b8a2a1742b3cc6e51d2d59de08d81470b3605f2b3ac6cd0bce226a4cbc9970bc22412b39caef0bba2c2ab38c5e10bba2bb2b37d66d05020d72b36c02f03360d7ab35c63100560a148ea914106c6132c0cd8482acd301fc0409140accf0a146ee96658576038c04d566386260c54028964aacc30da42f0889aacbf132c884565d882e15dab2dc83910ed1bee37d840ca237446cadc519981ae4662b2cc8fb146d4df669d937d1b2159562c79654acaf32cc9be8c8eacab1644695565389e61cdab28c7050e5d0f9601f83e4ac9f1b84b26c6370d7d592e142828b04915926326864f00aa08fc3a983cd0a3a00baaf2d5e526261cbab23c6390ea5591684a8312a5b30b8c96c564385020d8ab20c04b014158fe184963d8dce58ee121934aac731b9c3275637aab600baac7c4d12b1d53560fb94d4ac6b1454a86563380b2016c02f8decac63143483fc77b20fd58be2fa84e4a1a31d9c86887a4abaf14043b390cd0bf215fc86855838bda575a021c0432b05403e026900ea4171434905562d80a614dab15c509251d1aa637786a8a89f513c1b150878c6e421ab14c5ed0a79589e37e919eac4b3e0432e8f3cac4713042145621ac4209bc1328f34ac433c941348f1cac3f4f7497d920c9f831d642f2889a9eb73f047a986591eb53f0632e865b1f815876b0e8da18d161a5c34e8da0ac3b586c6d486871b45586e34086931b5d586634c8da8ac2f0c441dc4035806a01aab0ac2e70e2138be717843d1c59584e12e825906624232440c5d91101584607c813cac1f03e40c3560d8992171496d560b89924b6ab04c1db0419581e2d6819c9cd3115c7345605878a12cc2055603806201aab00c6d50da22d3aaffc7630ec22efaafec10702a953c625f94f0abf7005c01583fca28f1b9c32642dd81b6451a116c22d05ba095aafccd8b1a6a16346d155f7898e0f3c21555f5a25257ce1a395f180a20c52af7c2db221e40328aec43722b9210632c840f0df7210437d55ed897a12c430e55b58dbe56d2af5c6e5056d5796172825cabc745941ae9117076557862f29508a7df05340bf525d8be649728dac4ab09d12d6e3b991b49643161c9f7493dabc200ba49cc939127a57ac5ad8b2116d21a5c34e86a116c2578c5b34b31a5f64f72590cb5b2bd657945908771255a40743c38b310f2e1ea41b88b6706121a4c34f82f516c22d147b4862f258e0c4c84a84590ce92d6e5ad8b670d3a0d5c5b44b5babd657b43b8877716d257bc5ad55edabd6579449c893d06ae2da434b86a116c22d146df949907e208fc1ed92b716b22da45908b5f0b1a17747f188cd10ce4c642938b5b09fe106c2cf81470aed57ae5b1868b0d1a1a1c5b48b4516ce57a61ab941f8f52507aaf2d5e516d20d2c3ba95ed16ce0c4caf4868716c557a63bc95e916b657ac5b395ed16d257be34b86a116c22d14a4c83db07e22d64ad285dd16bd57b61a58402abd71de449c893d0d3a1a4c34f8b6916c22d141a5823f0f0e1e5c9639521062a040c95b55e98ef257945b4834b0f161e1c2ce87a9168a1a7c5b355e78c72107c33a55e58d161a745b195e516cd05061a481412b8d57961a48939127a1a5c3508b612bc72d14a4c8dbf07da4004af0c1190629577e09685a50a750f5e3a885cb0b9e0f5caa155dd8bd63a5aaedc4c90905508e1b39422abb318dc33855d79fc214daa0cd4190dfe1af2aeac21907060ec2ae9c4810b91574628c8576ab9f0d1c18a4a2b848628aaae6c3470625572e18087ad076d572602a94e6ab8f0d2491e4cf78eae33daae2c6e523d956962c195a523ed570e6d395c18dae3432adfc28904fa0a4288ec0dd22394b8625c92e0ab7b12b42a592e0ab7701fc16e80c8ab7312cc1e28408ab6f03dc0ec8186a2eb112c2479174a5ef185c0ef92f687cb0ef4218852507c956d631886be9e5317a47944f4d80ca17e47a690ccab6718dc8ea55b18bf223a444e8a1a9e9b3d347a44a45948a187aad0d5a1068956be08889ad0ed61dccad6c5f9131d3b162ee93191d8a1892ad5c06700c6259c99089628a1703d42858552ab533e2c32f8f80ab4f11cc35e4f61803a26da773c06500c63d841908ee6ab430dac474538380ca018c9c155059eae0a42a46c5ed024e5232a4fc5a524b54c363758262a54f23a419092a708a13d3603183211da1083606a820d219601aa762c3db09aa11a2533c1110bf217d45104a5b803a295e2fc89b694470fc499349bf8bba1634a4f497180ca018c3a6834282230444533931b14b604445338df514ae265c4b88a5b0222299c00e89bf24d6288c3b580bf017a019c03280630ee20e2498683711e9a153c7624a578222299c00e9557137d04460889504940f0dac8e549e98dca1eb4180872e8223296c00e89bf0d2e568452b8a0721fe18bc993811114460f6c4f491f70bc6569646688672631568e3bc8344a32b1de49764a638ee2) (ReplayFast.packedGroup 6 0x454ab81c0e1013d558eab18780acb71bbc068440f8972153c20745938972185c2a284092cb6164ab80c4bf09055bfe22590cba5ee432cb4d51fd896a47f2b7ec1d300960742b7dc051009a07529f0c10327c152be8df94aeadf31b9499756f7a3c6451ab7ac10103394f9608081eb0339477e8c38426a267147428d9000a24f167c89350b58db61b5c5c44f2399e21b6c5c84f21a0f612ec85a4e51807a033c0d191df030d384637291329c1b00a400b82489c0b1b8414282ba99ef1b2c67b4d7ba7ca35ea6fbce511c4e09c4791426584ca37dc70286191c193816790826b1c210996702827104ca389430c8e20a5cb1b74b1390870af24b92b79c5a90eea1e2a9e0c1492781474e3d686e523a545663809158aa9718bcaa555f3abe65732b78c34924915bbe12096ed825e0c62b75c34924515ba61a48312883f18e420f866eadcf00bc08c90eaadcb0d2484556e384a6556c8e056e188364ba2b6fc62f128e36fa86fd5cd068e0ecc1da90df067d5b765d78b9b09be2da2b6dc797076535ce6a585f91ae55b666a78d7499b707dc66d56d7aaca1afab6ac30107655a9e03296a6ada703c480b56d18b3648b2b67c53506315b3608e9250a8570da436d942aa85b0da436d80890bce50b2376c6c90dd95b2e1f8853b0ea24c9ab64c74d0e9e4112b63c6eb2b69523e284948ea0c315f483056c5831e0d8c15481cead871b7c14592b722e55b061b882aead7f0a1484356bd8bda14e42309628ad7702740e745278a020f8c2f185269e33535478c56b986ca51cab5bc017023a42b2b5ac6e1050a1b0a1d0c32d07420e2209ac135290a0c62b39c241026a0c62a13d6730bca509a0f4c4af03d22112911c2e724455a9606c96a4ad671e640eb550f83ea543a8bdc0db22f547d61df91f4ad631c2c38984cb0d855abe0598256ad5b161c2c68c328b7b16f40ce569185aa5a42979c2d525e55aae116909305755aa6ae69312a11b423412c56a7844e4702b52c2c721655a8625681db086e152cb50800d1d095a8621b96a0ad47132c16d9476ad43076c2a59698a1e712b421790f28ca718c4329569f8992171424154b78ea2042a332c6650cda1d4a334c6630cd140460ef9010a94b5294a5b569d89620b4c859569b81aa01aab4cd34f08115a5e217915aad2b1c9c27d5693a05e04fa206c54f08195a46152830aad07133c215564983f20552895c0ed2255576631b8752aae301b40795011895e4042aa6c85f10b61f9cab8547780c203a4064543383ba0b144225411898a18428e0c3cd23814c1606e871f09d94bd62ef86db06ca4afa948cc5d0b1a30e28dac5610aae1d4a83dc3bd20f53f0e256861b086e13b27c6c6171aa93dde07a87b29e5f006404d48c5819a231278fc48b23693c6e34b8d689df7050c0854ef986ce17847974eb583320d7a754c3671eed3a8e3b886fd2bb13a163e9934f1cc3003c2044e099cc209ac1328e089cc33c741388e189cab4c4c11690869b9b0d8c0fa835c952f2a5c6e682691b952a5e13582731d091ad63d481e3152e1ad43c24dfb9df637ea728c26504d6384a703ce051bef3be41358df69c0b09c41328df88d6b130c2d086b49bff183c87880c89bab3c7c75182691ba937ce6ff8f1b1be637fc78d8e069bff09bc13882651c2d37ce1348e049bdb1b6c1504dd18dba3c54380872e952f1dcc26186b5940a18420f1c7a90dba078c3c287730e5a1bfc2b5d4d50c21078e36e86b522e6078c3d4872d0dfa1bfc37585f10b42184430481fd265e15aa425c7672a9915ae2be86dd0f52547c2b587650f4223b44338a97191a326c4259318952f1d943d088ed10ce2a5c9488dd09bbf1b5c5a24dd1982a304460d941118252a5e3b287a111e62264476958d152d15ae648856b19020f8c65e4a97952e57745674a979ba22a5caee8ac8952f140454b4dd1abba2b2a54bc8670a4e0f8c8398ac6909750cc659484386ca0d9c54b46b58dba1ea439686ff21f61cdc2d385a10c2202c40fe86b525220fe498192f3228115ae65a8c9f1922177428094770a4d078ea6a87a90dba1cb437e856b03c61cdc6f68df310961bfc4218ddf1bfe1dcc6e84dff8f521b7439686ff0c2137ce3d486dd0e5a1bf42b581e31d521ea436e87370e5a1bf42b581e31bda05d421984391f2137b675980e900de012421e843308723ee22b5cfc91dda15ac3c24ddf8b3218426e8c3f90c625924406484b802a009cb34968307fd078e36e87a90e6e078c4258a5781d2283e024806e9097283c0ba884a941f3ecc7da89bb888a3f0a425cf8d088a3e520f1c8430dba1ea439686ff21f61cdc79b921f0dfa3acc5078e611bfe111472a81e31d2d1ad635a8531a5860fe20f1c0db0d4614c452b89bb1cbe387425581e30b5a17ac2de83f91be64c0c0ec8055217a0fec6e883bb034611ec425818883c7183c304930103f607dc2a08e511bda078c6f94a0f8dba1ea439690fb0e6e1bf450784530f3a14c44dd92f494af16ecb054a2d847e4c0a4ddd273260626ec12f8019005a0ffa4ddc77504b200648a9484380ce018401080130dba1ea4088876b13761dc43b98a57260a3acc6ef83fd1d6a283c516854f108528b6516867f1451377e8b98ddf0f3926ee3b585f10222019c031801d14ae17d42bd851513755a3e2869496a3c31d54801431786920c5a520c4570cdd)) (q (ReplayFast.packedGroup 6 0x1c9cb4342e38a5e01b476c845f09e2089c02380611ba6526489486e5233a0b8c8539095066e3f2c18a90cf025a4eec393872b2f2219bc3ce8e7100fa1d442e885eea7775a1c9e080c8a33b089c6e992872126095c172919ca50f1de4882519d8a5e374ca4c8ed908be011c89480612d0e5e4476fc22d06b9374e2978227008e374c988927521ee0d249a8957b1ee64c9c94391289db314bc113804700c2119c9dd873124e6424c20a8f372dcd3af608d853a9d1b05648754e778a8a3b3a738c0811db65cca205c40b01a6036c738440b9d7a139c42f8861215e20242058e8d1db239dc8ce8ede9eeb1d4c770c51d1dc13b8e893851727b13b8628d802e9db70f548df4e798ea25d5a73ace751db639e424b8ee29d7b1f243e690af10c6102c2738ee10c363af2297c52f02ca5e2a784c2271de343dc967452f844e018479b979326225a8c80395651ba61cc4b0e92b702c60464232852e9d1b3dd47848ef11d1a186cb3e579380c2116c79b97152f22198c3bc82270692040abc8c779044e19bc31c9732af1f0d4c1d8578d86e20d9c7ed578ba1d65c52bc4cc6b0d2e31d2bc3c4b10e3a13b2297c34902f5147e297851eaf0b5ad426591d4af07363c2fc8d60a7a71b8431f82830d7d44de142913699f31d449e9940b0b912c265848ae30bc233e2bc0c19b2eff1474085577d8a8e5842911cc8119b20f8467e5135a26a0ee410f92229fd73f8c7f593dcaebb5d748104b4d8b1e16345a656afad5e01babbdc5e70bc62b225b5c5890b1e2daa7e8c5150ae93de67e8871b1ef145f606180b103f207b48be8b22aef30384a1441038ea60c5408191c09d0303540668e80a2334ccc88c95b8aeb71b9cbad9523256d5dde14295b4aeeb2c3c2f091d09dab15142a38ed4aee75dcc68186db17455dce36c86d716d1291e5238ba30d9e369abb8c4c509f55dbe07387d4aedb167c0bc576b8d162b42475c0d311d53aa62718ea8aed3132c2415767803a522c4b142b580f60ad2bb2c2f516355d8e3648fdaaeb75d6c326576182a2042abafc6970d42306abaecfd726915d6e8f182450ca95d66033846f1301522e1b8948a91d7123425588eaa84b1784a125757821639b2584c5df0bce2c22baac20b28455d4e7e088950eb20f7426d858b1e5a18940d592bea6d330ec37a8c3c9fbf051c9a44fcd8be223a2165c2cf05963cc274fcd9d26d22c6a737cfdf04be0b94ada460d88c218349a4412b9f9a3f3c74f8e6f091a231208dc11b025600bab3ec1d92cf95ce60779738a24f1ddc89356ff806e5bfaa08c1fd2821103625c840cad43036cb50573f83b604fa7e1c0db1f85515e3b394568d531b24354562b8bb258aab0dc6972c354476258911ca8331b74a0c4161805205828dcc5e123714cce2599332adf31694b9f569581e25a52b79c7ad2df15a8e1a896f2ad2f12b4b4b441f8eee107a83bc2a920ed58c604096a2ac4f0334b0155eb860257aaaf3c59b2c6156de3bb95e6a5c3151497041a1834256daaddc0652b7557561a695d4a477165c91d55698dca55a29f2c1bf27c945ce36f9172ab331b74b1340e581ca4682a65c0612b313ffe3658ffea67b134499e509b8d96426a645c6d7191550f62f094ca93ef1b544fb51b786ca46da962c6d72589058600b8160914f178c45351e78bbe479a89cc5d72271329e371943c993332642fc8ca6aea318547c24cdb8b8a336a83ec05120f959f6067967cac230784b084cff8a9e33fc127840e99ff09349a744b5896a122c30c847719fe2392ba7c1f5238516f60fb8101038e16f283dc43320f55d363a78342a65b4cb47ca574b8e9a477aba4c131023e39b28c9d19322ad5d1e09696d0a45b177c36b889a9df3082c77c508f8b3248b484755058bd65412acbc5f92b2d5d163729188ae8717e497d48fd8bf252fc47e958ca10b169c84256538f5a0c14371965289fb13f422851438ee24efc974934b05ca4cd23efc5010ec216342ee8781137e233446588d310ce21bc44c89ed2632154c285861d007e076c08780db0fbe450aba0c06d012a03ca883c471220e11ba97dc20b25f55cfe09583f30a754b3e93a835c9deb1d6477a528d87d614da2d9c503251a16cc08692ce84f3077c13c53e38eee106c9f14c7b87b631ea824c7a320921c82b9ec41b0eee14342b8573b86d21b544615739898a488aac9c3672b254bee9aa92fb28455b563d696d4aa2b1b54a8a41e383c643f2b9bd7371b5e1bd46d857378dde1bc46d65695898a5a522bbc7770aed5cd636586d9167d5cce1a4893d02520c527fac3690112179c7fa82a2ae6317ac0c990acae5f1d5c3ac8c8eae5b1b6cb3042e18d861af4170871284f301dc13c555faabe3e1ab95c62f292d5ca61458232a11b0d041a182e321195c9e116835d06c60b8c0fa8388ae4b0d2c189572386ae0c4ab90c35506255c7e442887f11c222540d6861ea45b1434916853700a60ff41e3815b0aed5c761b596ea8ca71b7c329571b846a4362b8cc1412b995c5e0ab83b0ae2b08b484a835ca61315fc984571386a216849304f2180be3c82b88c58708a1149e2bf8526ae1f3efc8a65439a87232541ef8cdca953177ca54570d8f5a1aca41ec4ad10795c2e0ed820e89431eac25051f586d20d9c59c4f2d8eb23cb225bc4b723e93b6e73a8edaae13461c2115707825e0474736570580a6) (q (ReplayFast.packedGroup 6 0x257c08687b884ef09dc2c68261130e4d44976875b137e260603390191e1e018c75d854f131509de2c6826104ee26044c39085219e262e17b806500c2406448a8efd1bfa0d9c13390f8930f16342ee806700c6167c9908e650be2043494c498184ee0bdc13081ff0416257c4b8c06300c2167c0bf495f80c6018448a8935824a05da13bc58d0bba018c03084510a0223344338529021a4c3c28085dd0b1a114446688670a524c6401f810d11a622642a080bd015e018c03089090c4a09dc8cc87bd0fba05dc110819f22ee043c07a80f71ce6070475b4909a10a26fa13bc06700c601846f4854f1c89098630e82f704c2257c13b812d04ee04349f6801d00ce0194031806126ea04440af85dd23d60494484820b2b1a3aec7878efd1bfa24d431284b903ce0ef44b180d719fd1ee622887b913d924d600e806500c60cf44b8836b13020d9449a91950626090c4e5867d1389260600e806700ca0e5441488cf2a161e043af89ca92bf02f40578931a19e0882130c2f70c3a09844989351203124c69f6806300c209dc0bf893126ea14cc09381111e1a082c484493192e2018c032974d003a04949658909136e0ca62f295a484c30074031806112be27144c0817f00c601840be8125003a258c0ff806300c205f4096861d27da1d8c17b890906ce098487c8931065217c4bb3426185d2007413082ef048624d24c0c98103fe18749f6801d12c61d8c17b857d0f02235441780bf017a0194030838906e2390479e82670731260613b8981025a4dd24c0c277021a18749f6801d12c61d8c2be8781119a219c9ce811092bf190c4af905b26e9257e00e8963017e02f403280630042004c29083ff1e7e3b3419083891efd24c6498858f0b122802498c9b70b0626ca30ed31b0c390986032806104c1187630e8b5b017a02bc03180610b52491c8c9461d817e02f41c482f7003a1874033806512c627141b895191261187603380650c3a00744b189d306e21ea43c38771126358944e5461d8e2e187400e867b1395187606080bf00ce01943b88f9885ef187417b80bf015e0194030830d29bd2416b25835c8c3b24144d080650c3a0bdc03094df218a58f434b899a920b195ca81861c91ef1634088481d8e4e11ba30ec9ad0f520bdcad7878685ef260417b861d103a167c4c7481d8c3a15f408885f90ed626b43aa881d2e22098c4828997119e1bac37786f12e7626944d095b31261187608880c1017a0194031861d131e18442fc876b135a2c842c3826306d63b9c378895f2b46268230ec06700c60ca49a493072b5e3ab434189a085ef0bdc4d4898102223ce44d68df1103a18744c7481d8222067c2fc87df131620742ef8986903b5c4446988990b0e17e41318b2105a6067c47b8057103a13f4af680db03ba428279cc11124d656b43b54df19302261c2ef84d50eba20744c5858d208e17c42fc898f065237c42308ead264e268433e899a903b1d744c0881d208e17c42fc898f0b2e0ca240ec58720c6263a17bc9a913020bdc4c7926b135a1d740888997103a135479c83290be2411c2c6898b025a3d7279cc59f130120764c0861d8b3e0184bac42f7817e02f41a4838912be1d9c2a089051302007447b80c100ca015c0888611132e17e43b589ad0eaa5c445908587119a234c773837906ee13f41318899041257b430e835d108a442c2d2816f103a5cb44c5831912620bdc28082a5254e3ce2873c21d29d142ee77090b185160d8a853c0532aa542163b0876312cd3fce10f83b89f9f3f3c6d1869919913f3e3468681198539960308e649def409490c45a387e2168c3c287970f323bda7e3c77521093ef63a6874f0b4641127d8c72d0e5e3ec4a1a4fbb8b4a5b2a7d8c0b3018e13dc87d4f1f8c6a089c3274b7da8de2df42c18b6e9e1301140374af395f617fc57946958e321c7c7be46918d2a369c3488db09dcb5bc40374e9b82d60c62746ce8d0d2e42ec3508cc09d1b3a34b0c8cce9d1b1a4c85d4e759afe17d46c8440d898e58d4812440b9b3a4f546984163808e089c0b1806f2d5e02cc934840b0ef202b403091872e65102e113804702c65abc03780b324d21de432b831d01d6032c05880ad20265dbc96a80611e3e198c784834926a23dd445587531fce3a34a7b83152e660d8c0818e7102da0eec7d491ad295a1c5c1478fb11f2e3a6c7de8c99081a17d47728e7508153a6e7e78e9b1f753ec67c989bb886626ea7d4d1732c953e9e7e384391f9d3c260b1804700de3c7c05992690cc6089cb57857d0ef202b4030834911561d4c80e8f089e3f089c02381632d5e01bc0599269015a0184bc84f099fc2273a746c04702c6089c74696ae881b079c2a7969308193a16742800d2d3139f603980791cf917062e084c92a193b7e03e8ff31eea5bd276cd0f706b93a6e879883b215e1f1c42f914f1e3e3a6a745c2ef05ea2eba6e9c7570eb234ea047c4ab091a139c873808e917301dc03980791d1522ae45c96368a5f14bc2a785471f4d14be7d4854b1f6105d66c88da91b4e22ac6bf416382c63c240ba92871dbd0cde03b82e380be12ec858417582ea089c0238061214e425417184151e6e24f2171cf372f2105d60ba852f05c601b43358467098a13e2171c2e302eb05b40ba831485c714bc113804700c23b6422f82e326924c9c894833702824c4219bcee3281e) (ReplayFast.packedGroup 6 0x19c03181110c1617cc1c483710a5e3b5a248c10f04c20c4401084910d2e282a248c5a5040a496c7ae81ff0222299c34b8a2929820e662c384fc8723538480c436f8d3a285a13bc06700c21694954420580c601842d2861c82730d5c50d410f85ee28f401080331222019403081112032082c7034033825a0c62010c021147a0dba010c36f024a098409c803f021e1d8c01982e9015e018c0308013003e04442ee858d0f02234c44c802104921b8c102809d02f25acc39b846122e60a42010c10f007e1d8c17b81110b1a1e044658fe900660ba429082430d2e00842cf94bf145108160ff81730c4a135413b4139821e0bdc019849105de255c121869714e1043e019836f040a043c08885dd05ee0ba4032806300c204940bc82ef1bf637cc2be838f12b60e44121850114ea517c4fe410f840a00cc174852104c20bdc0b982ef12b60086033806500c200840098df308da090c200403386de067c01f801d05ee030405f80bd00ca018c0308057024a0e642a0876f0bee05e42be81110bba0e243088371297e575cacb85f9113a101c72988ef0272036c7a7803310e6093408745f785ee07fc088840786e24c221ccc205007e0dbc1cc80c1017a019c0318a37264251b4307439985ee1d8c20381ff022216343c088d5105e0dc41cc44078ec60bdc092806300c205e42be859f0f0223544178d5f0ec60bdc2be8781119a219c1b2840712864be44f08a2124a2135c1f18a28880f1d8c17b857d0f02232c7f494bf0221043e03587bb0f7a1f74087800b0a1617dc422438f8b52167c51b436f807e019c031836f080e0e3c38d873d124e24542cf93491d5a1a0c490473d817e02bc186806100ce1cf42be82610ebe11bc03188f702f2237c990869d146923de032806102ce37ea3afc57d04c202fc057806500c601840ff817906220c346f9473d85ee0d9c3b1873d21f11c6e203836f007e160c7f188cd10ce04442ee931907b654021c7c40706de00fc13082f700c6018447b83670ebe179438d81ff071e05e4086831111f6160c93c89ec91f74c54033806326424d242f88ead21823684363864e8e3700fc20382f706de23dc1b3806700c623ec2c188fd072a20947f493dd20ea1c6c2f89321146923f61b882f691f70bdc1b390e28ebf0bdc13081730222082c3af48f785ea249a3afc2e900ca01846fd473d84160442248c2f505ed101e1b782f7040a2a3c17a836f007e098405f80af00ca01841868407062237ca203c0bf015e0c34203857d040a0bdc495836700ca018c030817903fe124451b873d1bce09ac760473d85ee07fc2a3948a89230bdc0338063264217c4a454451a13a5842203c06700c21144237846d09aa0f6c130806300c2044480c85dd02f20434296835710ce4d1c20344518eb2148417b85a912562a3c0889427268e27f4369978c86df114410289fd0e7a00fc17b836f11ee12421b7c03f08a21cf447b85e506de3f8c466886700ce01843af8c7b08d90dbe3b1871705ee15f4248836706dd124624889208ebf02f4057806300c21d7a39ec451007e23ec39e88fc8ebf08840bc473d8e2e1db439e875f06df0bdc2f2801d00ae15f47f18111119a234c46a820b137e1fe444c882f072a0e6c8dd862506de0db4257939e8ebf0bdc032811120321634105875e91fb081422889fc91f71144486473d85ee0d9c4864451807e098417b811108a20d9c1ab892b0b1a124434589208923019c03286730dd63faa228c5212032044401f826100c6018424888fb02f20434188835708a21cf4540858d11f91cf66df94a688a3019c030892b0e7a114247dc2f70afa16a42cf88fb1fc6232c7f488fd297e245247ec2f71fc62354417975491f724ac47e8a368923178c3ac803f04c20d5c47d857d0b3e05bc0b9868b0222004c057809b018202f4033806500c628dc9a3892b049e3ae477f8e7f1d42153c95181a71e0a1244774860b0b8a3c0247dc26106ae1484033806500c60184088901902f20434188846d294e55f41ed934908a228dc9a3857f0ebf093c78144518b1a49e49ce427780ce0184237420586ae098201fc2f702221d7c2a082770afa16a42d2897d12ca5c443b085dd0a02114446688cb11a6219c4378899263200fc47d89090aa656342858205221923ee2fc811084ef09dc031806102f20434228896500c2018c30ec12d02f111463af811104c215fc4a8886d11a6114430e475f84ee0bdc088801d00c601844b395ab0b3e17c40bc876b021a25f409689650bba16348f5958d024a240213bc11104c20074033806303fe05cc0b3827712ce56ac9a48f5d0be225943b5897d137e1d7c756897684ef09840b3817303fe044413b861d86ae25f213bc06700c25c442c388cd11a6219c44c925d12da496c762896484c309dc17b861d0222261c1308a0111f61d84b8888d3113225c449a891104162604ac6493580c6018449a8169062925c605e80af00c60184732898b02fd098613080bd015e167c4b88e6513170494110498784c202f4057806300c21694732817f024e088230ec27704c2187450d895f8b4a04b47324277a19e187408882f704ee257c130806300c224ac80c934706ce25c40bb8395146e0434969495f80ca018c1b5833d06e225f213bc27702211ee679e826b1c8109de17b826100c601842ee858d04ee07fc105897102ee)))) (q (q (ReplayFast.packedGroup 6 0xc547738c6b021a2c442f0905b1a7216348f58edf2b193b9e028877906f650c453d8341020208a49e889ad14cd3b8ea128c1a9dc3296c4d04edf8be217d4bc1929b1af93b762fc858704c53b5e36d8d009dab2c8457a4ecfa1d60d24766c7dd06253b1634e8d8e9d830dc4a5f958b041632746549209159d3af61b38fc0936726cca4b4e718a2e26a2297c52f1ce13aee568836916a13ae624096b49d6f137c6404ead926a0d72750d6ef2442063c39e4e918a1e51b468f4067832647e403381fd1b79326664c8e8f8bea17fc64d4e7f8bea4c7a73cc22d213d39ce2f18c869ce35dec63b4e6d8bc631fa732c235021a49322fbc5f72c023302731c7070e120322729c0b309ed3906077892684ef5d142f682769c2f0bbc7fa4e078692416a6ffc68b197937ee60d8cc3193a2d3c3b083652a1137c63b58538959b2b342f385e118f92b3656685df158d379e29e83190a261444120823b005d377e05990149b1b3634246848b1d1d36367c784971d2133fe1608f3098f70adc15d8a8f81c60c32540ccb50b0e327a53ac1f529fd29c60ce96f51c1a0c6204fc0e3013d004e0098ede94cf004c7ba4a5b80263b82528c0131cf122ae00988aa946f004c7384a3580263af2514c0131dc5288600991349437004c83e41038026040a08dc0130235285e009975a9417004cba44a0180265ce24fec0132e9d2786009973293bb004cb8749d980265b0a4e9c0132dbd272e0099132938b004cb7b49b780265b8a4d9c01327c126b60098e6c9353004ca0349a580265c1a4d0c013295d266e0099158932f004c855498f802647024c5c0132b91261e009966e9303004cb36497d8026478a4bbc0131bfd25c600993ae92db004cac142f980260be24b3c0132145259600995e2927b004c49e49638026563a4afc01325d5256e0098e62842b004c10a4957802649924a3c0132add250e00994e6927f004c4a3493580264592495c0132aa9249e00994c29243004c896491580263b72488c013256d243600992c89213004c88b49018026487a47ec013238523ee009922691f3004c85448f780264692473c0132045237e009911e9087004c897481f8026413a3eec01311cd1f4e00990008193004c064402f802600ba3b5c0131fc11d7e0098fe48e7b04548ea471b8be613f2341c6cb0da2332a32fc7610b0646ba2fdc843156a0da459745f78db21b445aa45b38db2377a2bdc6d70d96320a297c5e50bba2b32283d351159d06a636c86cb16a506962f981a91bc625e443281a528c906a60d4971f2a5914162c6956287af0284959804b0a790ebe05092b3009a194a1d6c1472f010e96050838f8096013418c4135826a04cc92b9730840b17ac102436f846a00ca102c013032608148f8812f21750cae64b85fb19850bde0098ee12ba600ba102c31903265bec91090ac82bf04543a9413983360f5a08ac0131f7d04462cd925a8183153c30c8c9a80cf5bbc03340bf84ea5b1a05ec12d24b502be841862480cf004c92a91f105023b82032c3670bb634da031c32b04590186009812f2ad9015e1298d8c804303c488a40138042004c1aa801300ae16a4010905900261dac52d811080af004c80f8020803f140477a401d9f2e3d1c32f8fa28027004c9f6801f002600840318061022200742a0959b0b565c449ba88cd0bba14044338529021a0d4c0be401d80263d8400f80130042019c0328063003a057c02b8963069a4e0cba6924106d63f3202bc11102be00841a98fe3119a219c3b193750bba007447c806700c6015c869852909fe141c28280af0be2411c4df88e904c612c406d837706f25a743e990af08123b3a057c01d00ce018c2bd87770d16272a00fd05d0041004e010801306f64e0a009c01f0b3e15f4010835312be004c2e987990f3604440579085062a04340b483b506d656c450089671fc623344658867103e14a429689e10e920f6c1f1832514524b1c98540af803e167c010835312be0e3c4be8111018202f430890d3143625444328fe91e99007e010835312be004c033806500c601840bf8e65003e0dbc99085bd05ee0d7a00fc02106a601940308f4704d6392a009c20512be004c010806500c2007c1d783ad29bd007e010835300260194030801f0f3a537c05f80af062a0ac40b481150615007e03280611c11004e01083530626004c032806129be00843d680af074a5a441ae4013804202fc0578013003e04e43ce44919bfa393430c8e4882730ee4158813906150e460b4817306290dbeacd965885ef0e8ca6f42778d660a42130c5dd0bea16ca102c353004104e69508248822b1b8ca53410f8dea3ffa042c5e923e500fe2d6848280731b843ce402184c20d24130801d004200e41ab89d88073008401c90c5003a1a5c34589c52c7a272a01cc01d0042258c17b80bf017a019c032806300c2004c00f8039267e37cc124868b139643fc3398389136e1bac1b88a2f1daa3eba01cc021003a01940308df304861a5c4e2402184c200fc010810f092204e43aa8311048600e41b783f10722081201cc0af017e0c1c00e82f700ca018c03080131f76277404e893f0db62a5c0888dd506ca0bbc01c80850112177c08a87e10f8201ac6f38e170642400a09cc02104c204e413b8491821e008401f826106220d5c2488a1b0b4a496c7ae8a3714a20bdc06080bf017a) (q (ReplayFast.packedGroup 6 0x4ba2570d6ad188a160c61b417daa3605f2540d51d0b1a54ba1c1d40315d50cee8fb935f119a3d94a97432395421b6c5704317862e1dfc09580970dc60e0c1919581211642ec19d875d150142ee286944d1fae41fa845c75d0afa166c540c7810d42234ca5188990d1632d464f90bb15a10cee350868b15010c8e1a48322867350a415c432382563cdc87b8145064625f412396f086470c5409586e30c9e1dfc18b83832462422c87b8243264e54a40a4814d1e6e056408183390676537c99390dd179e3eac308832305d21d743bf80970e4e3acc2fd94a30d1632d4a0d8ad0a1ef1dfc095831707061b8c8458097136e4c9c32795290282090c88f833d06d6448c80990070e621bac87b512382fe4604a6f511f84b2058c6ef817ea1171b8c84585aaa22f1eb41b5839d26e228ba1c1c31702560e0c82e9116946b560479b864d0ea218d451a5117828a1b8c1a687ad1e6e48c4af995cf12fa055c19c83b487070d34ae6823f070644361bd833ca2173cdc32a864f07ee25f287fc0ff063126de3a689b6a1f71f4c319893e95931a8456450f78efe273c51750f382321f4a868ca012645431611f89e094033cdc4f491d314025b524dbc343136e0d0285dc5f92b190e0e87b956524e60e0a855c635023542a6319975ca11748f478f908aa1470b5cb0949b79e3e43da18bc12b0dc652646df89b700aa18bc3bc8f37062e427e9189520a01702d40628220936f1de4095862f293236fc79b814d213e14342cd920b20162f940fe89b6a13f427c09550a18c5e3cdc49f49b7829a1de44db8344862f5604a6c8253062d427ea4c8dbf00aa1b8c79b9231207e268284ec36506ce2a7a787c50128bd3b7e2ee85df19b121662d2925b1e1e2162491c5010bf21774868889d1246043409b930e9a6b0fac49549bf94b61742095c12b0d2e390434589bf1a6a3574590971106d647e46bc85d5291d34d64df812b0d2e1a2c7208dff0efe1dec0a6859f20c64274afc88e906d64b3ca9549bf82563b7c34b8c670d1639043ae8dff161a1784105909f0ef605342cf909d137e34d428683492119427e7209085073240ba84ec5f10bea3f443458d78a10b1a5c72085f9205d420e34595f898cf1a2c6335015805a006c1244edf9dbe0dec80a507d8e5a1e6c2e4504f8bce335a823c697205e3904a439358a05f1a2c6ae5015869a1eb4b6a9014a04752846b850198d1633f280ac3472b9a573c800c3b52bea3efe0ab833c9f771dfc33e8f1a9c831a2c6c54dff8d2e1a846ff43838f5a5b6c39743818d2e3272095cfbb1dbe04ac1a68f370702131439387052baa259c493438182563b7c4f4834d1f763efc1c083831c8219ccafa95cc82f705ec0bf804527cd390679b84c11c8203227dfcedf025627a43bc8fbe9f773b7c095834d20020e041c18ff30e06474caf995cd22523eea7f9c7ad1e6e207c7f980c8a0031de40958edf23a63efe1a395cd2bea0cfa7d8c3050e6d2eae0588baa8257381c0954f99852250226a9c6971aa53b9e34b8b0694171a5c6b843878ea2282cb5e43178ed646c2095cedf02560e1c331831706d63e6476f812b070e198c18b836b1dce3eea7cccfbf1dce094c3bc8fb10cdd0c5e1a487791e6e441419f814904aa3d747df8f9902c6056418b4fbf84a610547df4f99828a3cdc235846f2d4e057418b4f5d89e213cc064413b8bba17e43aa88db11c2430c9518fe910de21b40ee813b28ad345634b8d488a17085406488f92e8104ee4f685012632142c2a88553027640bc83d4921a2460cfa331c6630d2e205668a8d2a8cc71a5ca1d43878ef2106c0a68f5c870b0e141c380c88257381c0954153a0022482095c1530ef23b7c80a870302563f2c30881fb220904ae0a990151dbe1c143bc87032e123e64334866304a60d249a887792e121dfc2d5866b1e6e4f0418a831313c228dc06481292e0a004c0b191290a3620541af8363051e3c5c19a9077025603bc0bf4f999e6e542c31d8f98a02b1de47dd82531f7e18e48c3866e9f7f3cdc4f04fbb8ef23cdc3398671230e18ec4f04fb19e6e3e6631c89e08af718ec7cc45778aee15ec65f4a0f941e05e27ccc7510c72046c29c4f178d423262335c6a10d2e32742c18c8e82a7054c78b95e70cd65b9278bc1531dbe166c7d8415382a63c5c2f8930d083e3c5c0a98f37202a1de47df86729e2f054c3bf8f3720323e64129866b1e2e145c4f04f998dd61dfc517836b2b463eec7cc5019883e3cdcb72901584a627822b8c06103ad054e79b857d1fca4054286857102a64cf42f4925b2016400409089ac8ae314343bc918d0ae140567f2857d1dbe3ec620f8f371f62405409089ad00ae00ba80ac50d07fa14ea7d8c50d2ce640043cd87991f6115de2bd86cd18fd054e33586630aee054c805880ca00358b429c4fe58efe1a8434b96569fc31d742ea85f5208d3f363cd87990e5d3efe2f8856d2b413eee3a885692a153e668c68f169f1f286c29e4f7f8e0610643394f7583fa03227b0c3eb005d3d762cf912727be4d2428a866f26025baa76fc6971dbd1f7e2fc87de9e9f1b6c7fa4f4d821a43aa79cc37b07693c3e1f5811a9e1b17942eb8afc9e0b094ca854f038306064c5098d7c9dbf4d4476f4f01823e00ba774c5df0bba335a513c6d3144d3b9e3758a2e9dbf3b143bf8f370d3a3a346d083490626) (ReplayFast.packedGroup 6 0x179c56a4ac981120da426f91e7258211cc23a83db1782021428785e90b9e04340c181ba93671a841db80570efe1d547ed86e3012e36fcac08235168a08fc20f85fb0cd626cc5d884232bfe1dfc04b8755159a2b24a8488db0dd652247ec4bb1963e2ec45558e1717752d168b78b450d9a2d4a8b7c6cf0db6320a7edc6a103520a4420f85fb1dc63b0277dc8db1fd24d541b886171fb53b8e3aa975f06e21a5c5678ee319653b0602b8697178906a60d48b4f0d9e32fa571cec115c617645814ec18bce176c6774eb18dca0d7415c82fb0711394eb428eb0994f4cec72484411f2931de0808dbc96d7046cb684b47832a3bea564c62f1f5a329c72982569367031c3818fab04ae1cc426086728b130da459d441fa0ba0ede1db963d083e1624350869d1929162634e841f0d422d544b3829100ae2f2c3b18ad50b120da49ea950892cf259c66586cf16a9259e36486d516a516262f285e315c5107e1db963d12ce0edc6df823529320f6c3bf80970eaa107c4d9866b15925204a978589168e385c63b45898eaa16245b5844f15ce4b0466849b3876e259c20f877f012e1d743c088d5105e26cc02b86a118262ef45a382ef1abd107e1db877f0cd6273c1db89670efe025c20f89b38d4217ea20fc3b70cd61d74a4c83db0efe025c3c086a1119a14bc20f886726322d243678ca08cd736fc11f8f371b7e526402a862f0eee19aa4b3c3b71b7e526479b86e300ae1eb411f89b312ce3b04381911786a6249c87d4fe586a624f2760c72d1cd219ca6fdc0c306fe4d824d9d0932ca2095a4b3c77700aa18bc79b823f0cd70f344b843b78efe3a341db866b00ae0edc4b386970d4232745e289b318360dc45908cb2936727a43758edd1965259e1db875d0efe1a5c3508c8f169e32fc3678967159e224c7368dfa92cf0da4af0441f8a5e54221dbcfe51366015c3bf8f370d2e1a847468bc5076e306c8fb83711fd6232c47486eb1fd217c420f8ec106ce259c5674ec1a1c63b046594967824a5bbc18c823b12b50ede3728f3713d2474c86883010f5a1c1488b83b70432259a4d9c9b322dd37564d6867093673f943bf8e8d00ae26cc84a84212b6e38341b587771e6e1a84493903b2ebe46cc0fa87d523ee28bc1c488d50dd60b6441786710ea226b450d804d05223752493c35306fe24d410f89269367015c79b90d923660c4c18c816b0232049409489ad135226cc28a91af04660a1c1838df2a35f08b41b181f5281145be8b7877f1d1a015c8d7975f06ba08b47959077238e014402382d505223f948fb86a111aa20bc6eac0570d2e2a5c6ea8bc5169e2b3c0d5920ca35f3cdc3d6835321f60ecc8498420a2df45bc18c44218e06108433950fb8f5a43ec1d9516f80ae3cdc08c8125025243641ae835f062626a4116816b0a2a3f9c5918df2a1f70ed410c881ea18b05a40b783b485af49d416b4ff9809a01440eb4dab8d3a1a2c63741458d1605146d586cd1a0d3b7e2ef8ff928ad33761bd83b096c71b543698b628ca3296c2e441458d921b4c682413b9dbe33d42f18d2c825704ac69885df19b904ae2ee954880af05140958f3700ae331c8b783492dd204ac1218057028a1a743458ba71a7e36543288163235a43146b3875d063a4d4458a836902761b6c68350438dce551a32fc68b174d19460a28057198e04ac79b865f0afa46b41f896c908e211b4260865121f62fd2328c6510caa1d4482151ad8d3a1a2c6ca858d1a7d197e0a28057198e04ac79b865f22df0fc476c823f048e1dacaef50fba476048487d4ed99e6e194418c8633215523be06180b10615197e02b81451f323b64b74869d0d16365469f83490eba1a2c34e812b0486537c86283091ace573c280865f0bf2043429488ef0f4a21941b5886f27260cf2862cf370ef60d0c0a890fa9db3015c93a96e9044e3b6216bc25905ae0ada7ccc69d0d1634fc2ee8d94998f1a843bf90370d16331a02bc12b1f32015c1f690a19e6e248686296e880af3e640a2812b00ae18bc32891730ef2058c9748671083258544904057825618bc32880571f323cdc235841521893e66095963d025618bc3bc81451e6e46b436f96e9214245bc06380c5238e08fc12390c514ce00ac7cc516f8ef25c248b750a182564284b74516fa2de4ba412a8710a35b04ac31787791e6e4d2c32683cd2189102e2c8840a80af04ac8e0862f028a3cdc27a91af0dbe13e48d6916f00ae10544f051c1898213148b75055a4ce415427c51af89ea18bc79b934b0c9a0fb486251a5a35a5dc28ced523023649427c7c01707ee3e3c88551958d163202662ccc50d9e2d427c7d5811e6e19343a8874d1f1d464e44d96750d9e24e27b2c60d0e613386318955a862f16342c18ce0828b3d940958145062d460693a96d6a2cb0a3416a9376a2b33cdc8ac41458dc63cdc1a49165048e08fc0a2932707da24f28b2c3490c9e5bc40a25159922244d64be864ca2670fc4a70512f8dfe4b6a896c6e31e6e1954a7c8910946b0fc42d28a34a1ef44b487b8587223d44b62c685830d163552891c59f2cb942ee8d080e325b904e61fa86e31e6e193c981875112fa183487e90bb0f3204e45f2511f8d1634b287bc68b1a2d42ee0618b231bad422e3aa858d0b060e0c7fa8ce0828b3cdc4db814512f93d9609583170dc64b1c1f68dbf1e6e4312575c45b02c6))) (q (ReplayFast.packedGroup 6 0x24ac8cb8b3e941713c406386e50e063dfc39882571e5e5aaa40ec8f9054a3732131c021076e3cdc6a682628cc70d741af827d032a0322131c0211c82319c331826315322f5c520908516422b8427e837104163fca131cc6700420edc02b8f37103a1bac38280c90cc629446a98a2f04c60dac2ff8eb51415294651782631dba0dac2fa8eb51a29207640e8d250dca3cdc04d82b9057a08b4140827d0ce6032420a802f0fba050c0ca8a512b0a19c240ecd251c823cdc47c8dcd05024bcc189831902de04640b5802f082a20746564e4186a643426b9d4d51b79353650b824302320c62633c3b700421b9479b8c6711f2032413e833898cf3cdc6338dcd08260a04692802f0232053a692c24102520c62682cecd0629053e28c814f032a042a656c673045a3732634c41b18cf052ca6a932098c317bc3ce4c0397ae290434b957320312f7e279821f060a55c25ebcfbb205d2f062798fb0974b5bd481d44e5847e456219dc33b09c92056a1d881495c31a5cb384abd9ae617d49d24aa392224c9a540c13328a119ae281928e8647015c1914021852200822c4cee9195914be5868369173913968278aec86472ff433e8bfa827342742c48abe804304e401083b7064615f4540905d1532139482e8a99025a31843358a410afa1d5446190471df6228c91c83db21c214ba54cc69718cd14be63087550a5e300c7f98ec1240e3fd41778c6695033cdc3718a232b0242acb65432382720edc1918a2307e21d44aef432380421d746308781119a1a2c34b8abc82730c8c2be8a9900420edc87b8a9d0dc62b6409c8bc10d161d5454088db1fd21e544178a9d076e015c5708ba515460dc477d82af17292a8e5518c5f2c5e315209cd5312afa44b43a8874d028e448c09c4323953200843ae8ad906462f063458b3996722a841b28ac096730d9c1b48b3c95332a643d68021076e2a7437192a10bde2ce45d2c247047e40ec0cd9158967353e4566912c95c32ff42c68bde959b066ca564a998d1600843ae8ad906461e443c088cd076e1a5c54c8abd8eaa29045ce966116190c8e9af868b06452a8e62f858d26d12a7634b877f21052a661a98a9886470c8c5d28acd1a092a663718f370626091c11f8bc122b1290634b8e409273018418c481f83fa07e42b94021852200820c5c23f0fa601840c546858e62424c339402180420edc342959f0cd51a1656c80208cd71a5ca43433b8bca178c56f4021876e0084371959f293236fc1ed83f5047e456440f866b067640ec0cd805712722b84342922e92730d9c1b28a95153a2a641b88b208d0b21fc43388510f220edc02b868506d247d449c8b3316724e72342cabd0d0a2ada19dc0570042207c33583b729320fd43718dbf047e456411a83db2b3e40ec0cd833b16fa2b8454082ef23c20dc48458bd70b0e2f6a40fc021076e36fca4c83f507da0d4c40f433b8eaa4d7c19d91f72a5e140c28088cd1a9a464c578481f847e3cdc49e46858d0a2aec40f87df1571207e3bb841b0a2a34940cc8ced06ba4134a4e457ba6c20c4a010c81f0eaa00845518ff3275613949af8efb1dcd139634b909c804300841db84e5006604b4771903b0af629c438281f526c1139640f8c6918c21d741db80570eaa226c9af88ed0afa198c3bb841b14821bac3d184e506d617c41af904d0ae614549e84a418eee19cca078e030ea24b641ae457b8b4a3cdc7e687310a7214fc2bd874f1481008640f8c6900ae0edc5918dbd14e20084771c12d293d31a61b483670d2e2cea010cb231f560ba41db875d00423b8c830866326be47dc46a882f1abe5cd4a2d8c6880430edc79b8727004231847ec50619e6e106caca80e928ee445438286729dc7015c2978c0312561b3c34b8ee2954752545514ff380ae1a5c557481f876e015c40f83531fe5207e40f90d89fe71eb418983b3212a0dfc1be8f7f1fe5207e17e8f372126471c7bf8f17103d3f6ea69875e9fb319cc20d86632a113e3e10c817e9e2f0dfc1ae47478e8e191a771cbfb0b1a4d7a760c0570d2e2f4259fc0570d2e2fc45fd84e5276616bc89c4b3996722cfc59b847528c2480a75dcf5d0e6133163bb96e09807015c34b8b2895133cdc28696f9224e051c4d4492b80ae1a5c5ee452f80ae1a5c60143b7876e331c1db877f12561a2c1db86a115124654bb58ec100ae1d545a8852f2e5a209c82e94a3041643b2297c52f178e331475d8cb519221d8c2c695089d833cdc6ff8e178486548cb1c95310c6649440298119005d2e9636d86cd17492f06015893c97770f6c91c4acd8eaa1e048c988cc92af051c854492b812e37fa19cc339056d107e2ee9508876f015c79b83b70d42107cb1e9673159a17b4099892b23b6379c748823b2bf6255c78b876b1d825d7c830938a959b107c1db86a12c7a3b0482e975f0aee3b8c1b38697159d24ae2f6877f1e6e5714746862f0dce548c7c796392b0219344af892b005e0e9c29996c49593038415c49b38dd658ba20fc3b70efe3cdc4d98e8d083e17b409991db275a091c3e9818f2159107e20f86a10bf626cc3bf83b700ae259c3aa8acd11c21ffc42b8ac90ec654242be8bbb11b204b492d8bc0978708fc3b54bc186e232648604bbb8efe26cc746862f2d1e0eda564cacd17922c7c5e58aab17762b245e14bb18bda04cc9d691db0a72144c3e94b45990a) (q (ReplayFast.packedGroup 6 0x8d4a234ced8c5e5a3a656ca65237624a25c1c2ef1705322e1788b34823f04c408f897c94eb063c53a8dbc928f55644a34c67a5025b3450b4a9586ce0d9454a4c038d9e59825ebcbd715b52fae94086e72b024672520c0cd1481198e011866297871dfc7464bb19e6e3a82102ce7b04092d966ff8fce81bb0374bc348a781b6229a41ec0d510792d3694a8bc290b34a2442c451f8bd6492a1e5c3cb0a3d05860158160963b01d473e4b098eaa374a573c07322490e5e2f0839695c31dcc8474aa98bce50aa540c05b2a99210625d884092cb3cdc4b24a41807a45d24ecc07f13b1036606c9432930f077c8bd4981a9f6260245bc6e12ccd229e256915c8a6f14dcab347938bc6322a3afc6db28791c6e2f091b68a7f53ec4c34537aad62d342c88b6e87070e0c2c6858715cd14465b883651871102e554836916390f6659a836915710ede3bf840a84af14dc29f85110235051638d8257028a098e1a99224828b095c0a28263076e197c1b4889316290ede02b83b70e363534317825704c63cdc449835321b20c5411f903b1bf604648ac8911005e34e4b7a8797082a0f6423e905512ca01b423542578e36051413183b70ebe1b9c79b963d048636ac32a836707ea095c58a465f8d3a197a3afc14504c60a4434e88b68d2b1a547bc471b84c61c6c34e8ae08e37098c3bf961d0d3a1c6c3af876304c60edc79b829118ce5bbc51e82350476290468a8ced0f0223344508e3b1a011d7e0a282630ebe41741a98c671a2a33b41898315046a04344538d008ebf1dfcbc4836717d51c6e34e82631b1e05143c983b700ae3cdc5408b11024a0a44b778319047629043af8d151a363c0c1b1907703aa073c2f581ff0e3635f2540c79300ae3cdc1b48367174231ac692905d06a6345467683151a0a3f8c086811916ca23344d4886713da346a520c76b29191d7e20d877712b61d7cb234a2f960e0da45c949c596e20da457641458d3a051240ec5ed150113f63779456883f28d42d2812d0f3648da12bd5232d9a24444e2414584c605145708263028a13f46a9881d04ad05160a28a2f04c6497c6568763083e418c68d95731a01107e6568d15083e33b20a2ca2f0ec60edc79b81451612354c1318a40961316945d84a419f3246b4a844a2f8ec6098c1db8755161229046018ee315c6497c44d88cd0f022a245174a4194822c2640e82570eaa05141318b151612178444d88cd0ec646b43c04bc38266476cb1482471785354eb1e82909a7304243e98b65805a0f443af4b098d16365240ec263076e0fc476c823f048e3cdc3b58b0900ae14ec2cb881d0afa0514a84453b87e214ec82286330235051613181452c7a2d92680c6971a01346e34b8d60922b165cb9e418182fe0604b2445c384760c6212bc69d076e34e4b1e8d4d00ae3cdc68d8777083655046628e0305ca095c014823f2a72245418c831302b64c842e183629a9b091caa54d1b80ae098c40e8d1b1a7258f45b28ad92a1134e634e8c0395b2098c57087631a2a300ca844d15995a1634676c6971a7132b634b8d8e98cf098c34b8da49807098c92f4b158d3a2c525f5c69716212f5e2ea8adc8647550466282e506452c563458b1489fb015c27e4ae180ae1a5c6024a2f8d2e28ba520c2631b4128be6c785871ac11d863b0876317cd20763b0876317d513f63458c088303060407f817e864713143884263876e3cdc010826306460e362f681331bce0fcc63383188647015c1db802104c60c8c3728ae123a624ac5178a991e6e0e3428695df2e8e42ec3cc873709fa00ca1c6cc030f260e3227ec2a5103a0314758438d94822f5c60190850b0e2c841c684fc870f0fc4a98432380420e1c79b83b704c632b43818033103a098c01083b7070e00cc1208f3704761dac37287370f320c8a656c6e51e6e1cb43cc96730066319e11d85138ed60c8a1c3c26300420edc79b8ae10bda0e1c0998de72d7a115c3a7851306325a9c33a4ae180420edc131967309e213cc3728f37006608ec40e833904fa3d7482d876b00660c445a38f612bbd1a16339936b0ce239a48f4450b87e6014429f43238b4a14e42d2928d0235098e1318021076e142c342892b153a015c8e98a3d15323cdc3ae80670f02232c7f483230dd61cc417d82a514a30d746e6838886473fac1914685804239043424a2f8d2e4064366868b1b3d1a161db8021125613c427984d50a16098c79b8a5106d6290454e80571e6e019c34b8a2f1fc235ea285c263076e015c28584f10e0610643428a3c8a17008463391d304c60edc79b8ae1016602c42854c6784c6224c1db84f300422b841314b3fa7e2408a570c0571e6e5bbc51e823b14a22b846768dbd082a063c0174ae1831a37340f782a924ed29461af835d031a56fc064432380ae0c8cb178bf30cfa2fc21c8c45f02c619ca131c3b704c613cc0108303016a02c405987310e2a474c495805707121b94049835d14a20aa40368a0b072203ca528c093057a0c4c18c80df02de282a049c24101260af2505c46f08e21054200426380420edc131892b9e6e3532131c05700420edc1318a0b153a00841db826300ae282c27891d3018a031c1c4892b06ba0d7c979828106320c4c0b581011a4a05bc814841108dd24ae27891d30dca1d743c088cb1fd2233443f8a990e6e1cc452087990dd6132c76e8feb17ae) (ReplayFast.packedGroup 6 0x535c36241038206196c32e8f9a82073d0432c8f4a8183040c06082198f5a0d4c64940c1820603041a983130d220d4c4e180470faa1e6405680eb175616ac4e78e8d22e608fc49e802b078e0bdc3e88fa70dd21a6c1364103a1b2040c86d811902520d4c06086dd092a087c10c8a010586266c01296690491125608190db023204a41a987ad01821b7499183b505861bfc25084950102249a250c07f124d12568a691410c7e0922161c66700fe3cac08a82c288773cac333410382064362185cf4108763d12081c30b1e6e03041a9821f04320c54028811902ae05a408a8359092a08fc8b981031c961c4490c828901921c1c934910d0ef912561858353062a05a41ac8e8c86170c2c2508f3701820d4c18a80510232045424a823f048645cc3e98e4b22820a244da88b90b56395a573cb5715ae325c3ac8f4e89430d4c66e8eae892b0c2c06083532cc60d7453d8ea086173cdc0608353062a014408c8115255a128424a837d136a598c52586e1049200b42138353255a12841be849501823cdc18a8051023204544da966314961b8418580b522122eac27a83f9217a0d3c989901f02ba0ef46e78e431c92391472784970cb2488a525d6b10d7d26d612186df22e60c2c72580b505c122e618a91bf0ef2004ca1847d199323e82388c6310dbe4b0c8a046678d7e1b040408114892b0d543d583b8866f3ee42298e5a85930aa41b140c1892a0d4c060831306a61eb44e140c186a60c4c86d8353092a1eb40608a0105920ecc17e857a859312541a980c1043e014450083a30f5a0b2489494de85931b8c71b40c186a612543d693230e22057424a87ad06a60ed41b59617217a0c14991903900a204341c585ab255a49cc3e889b51ad6210c19b921b11ce43942659633095222e41de80c11bfa37a47148dcf0922076c1648666818337e470e8de51c42030471243bd84d63d0477e8ec31e923d142a7883c866f50fc5258249005a109c6658ae705a239247228dfd1c9e37a47148e4301b619741de81db066d2b9e6fc8e1d1c36389c6e58de51c2a38841de84b10cb20b340ed8ae6999709ac7a08efd1e963cfc7a280d5096219648cd48438e4e55dc957826b1b491f4624a87ad2c2e0d4c956927325561d343a782fd217a0c141da9323207234640fa96f50fa2329c812921b1dda41f23e8d6f50b5a01f406484a90e4e210cb1189972c66332cac883bb0d4a1f44207c2d10d1a37f47228de91c9a373c207854f03b6033c9a747d19c4a38747138de51c3e196486346a584d622e42208ec71dfe3d647a98f331d02076c352847b059a1f42665d3271a8636646654d4384d611042268f509a3312541a993232075332e34c868d1b3d324e4e183128e230ed41bd8e568d2b01441158753143618cc1244667819e425a168c2c905a238c2190cf891da20c847a444958cce1a4424a8c930b560d4c189869120261f540a280b3016a03ac6d887110d291a461a98e2c8cdb34646b68d450b023332333d0d91a860d4c7668495062a014408c8691047e13d43368eb30cce437476c466d99961a7466646678c5e3acc72e866d0cce3b641e390291f593b660a28d0d1a8a53246cd46919a8612543484ecd9a8616aa525ca4b07fd350e24a8d429d830d4c6ab4eb586a6573cafa815d06853ac6849909507653abe1a9978f1d4316ac0c04495828a125272bc1811cae0ec2733d037199d397e152953a9cbb5c248c390289caf05fc8be91569c97262c1e4823f07fd38b63d5972113875dbc93d49b5936a270c44e89b89c3f59fc70f4e2b81aa084a6ccce2b08663662715ce2b1cba1a9472b4d999cbe399c3528e2c9b1b1d443a78fda9aaf3a8422984451c8510be996842f268639226a7c54f1f351ba66a786e8886b10d47c94d3d8bca175c582449586a612544e785ab1a7a355c6528cbb0dde17e47d18fa126a613443084d579a7a16ac4e786ef1f4646947e98f9e9a7b16ac4e78ccf1b3a35bc2fc8fa11756405c7cf8d2f89b6343a24ac353203e1eac1a984952b9e05a479c449586a64ab424a46e99ab217fcb6c44958e1612549dc87ab06a6436418a816902da0ee4727909304d63d2a24ac70b0f560d4c8348313021a04640b4816d218a0ee41b5837f06fa444c85e909306b6067424a869f23223d2c1358e4e892b1eac1dc86e91b321252374cca3113a325224ac7ab07721c2c69785bf092a0ac43744d2f9a5e3abcbc1867f28720fe469f8d671a0e36348204d2f9f925b4c653442fa63a10bc721470f85b61c3a65bc6931b612f865f0824f1a79324e6978ca1192615fc65b4d2f9a5e4e442c08d569a5f4dbc6974d43a0ba41643d58353203e0c5408690c506d6350c34f8d6a9b33489418580b501e210a46534d6b9942324c44e8cb6886b392c21a8f9693e714044f98ef49a8736646b5889d1a853a86724844d1f2139f69888312876f4f541db8c949cf717ac7db4aed8bbe17642f38afa95bb3c3469085db15d92a562ed85d915b9102e54a840a97bb51745ee407b80fe01ec9414e6983360d8a6ffc58d27d5374e3bb94991b7e18bc1e68055047e25c250bca17012d36ae1488ad894eb257c53a802e93cf4a244f34cd199aa161c6684da59c8e393c3528e2896bf178c5af4d8f81ae01aa6bdc1271e6e046c1408d5386c63734b7a4d39824a49441484d1580a23caa680c31306ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3392711cb0b15de15fc57c443b9c1a10ea263c46708da12fc2634e21a2e6051270fcd1916d21b4c5d74e1d9a660f8c67d4e1b963217846cd4e15850a354a6fcd35d0d964dfa6f4cd450bca2c626f2cb130bc23642447c88f0a55108658b85e71a110cae210832a9b9f1d5c8134dcb9ac634ec4a88d9084f709ec6874da588ea48ca66ec31919ba331a6cfcb7919be02245774d99ae021cb26b9c4df1df134f635f86c10c7a120a68cc6db0daa343a682d51b005d337691081c51c09331e45b804b1c09320e4cd86be93bb00bc24089dc97c313441704ba58dae1e525d0c6fd16c318dca9b4ae7a8425702569cc4106ca2de22bdd0b519d10ee61dc8b43077215ea501c0c3051a37324f8cccd190e11d465849d3838a459a4ddc1931ae608124aad1c714a121362f380892661210e63983671631086610c8baf0da22e8a420d21b2c461cb2407c6db15bd1f460cb85ca859b18fc16646e98aca455a166c115059a01fc33346b7a30e40a45fa46b3832617ac28d84810b9d1ac606393f28d4b145c7b346959a8a1bd46a04691a76e3daa33bc6d30da231fa263c0eb09f10ed61da84c71b51148e4638f2d1d56229429142cd8e16045435b86b101720b322d9d6572caa4df22bdc367154d15867d985608adf16cc63f86db169d15864dd8fb908723ed22accd331a8e137c66f44d38dde351a263c6d10dae343a21ed665056d1086210843d1a7511ee46193f908f512a669e8d290bb62bba23dcd451a1a3c3c6b6445593e2255221ec3dd07c2340a210c3df07c2337a20ecfd30fa1103e3cc878887730da41b28ac4876b1b4c3688d028763365c2fc8d68874717846734337833a36f2182cbad06d22c6217ecbaf06d22c6a17cca03143e29ac2bf8a3a85a33efc1d842cd8c7a199c8148712858711fc8cb427b87c6351a115c22b0daa1b4c3688b60845708ac76b8ba084571b5c36c8b66844b0dfc1af42198daa1b646d4402186a60082060c1632dc9008606082190041030601080c1044a38b418980470faa08fc056893d005639c4a888cc71b3108960108e2d1d1900864498020843f457c500402181820084090c37b2dd50086060905906a60c54090822b0042417427a835301824364028821f1d32046413d920529ea08944be91b5201a0cdc90c867684f70d4c060823b25be009c8c3841d05f215842b78f8e843f014408c8b65048653d4806827b1c96486410f867684f72d9427a91730d2108ae1a9831502420084060822b0c5e4364028823f048648144da422b8182417409082e900420d4c18990932b6e08ac68c826b9e6e3412115c3f9004213d47604225a9ea4054212412186a60c54090835321b24c44a6f421f89ea329a090c3530182046409483131e6e26b44da822729bd008606090590f5a0d4c060821f06020c1401095cd2b9e57cc3bd90df074604848c282250ef657349f7971913a63ad2112c02504925264ae341218ef61434966812104561a5412480bb0dc633b431884f721f900861a980c104f60084112841d062a04a408c9029062608a41ae422584f6087c3d6835300420ed482e82fd0602030411286050bde1acc2bd4225862a055c0b48572804309ec062821f01820c0479b835306260c540288021098e133c20e8119127a1f4c81e8a710dd2465a010c353043e030479b827b018a0c54189805105860464010860504d65bd408a911280430d4c10f830506023cdc13d80c5062a417418982c3046a59141d18225013e0ba4269899b0e060b340ae8eb300422b9c64342cd994e0ef40108c8715ae2f345ab8cc90112093c6e542c386a6087c0608f3704f6031418a831300a2591482e87ad0996046472582c3059a0d8cb7a85bf25422d92166c3011f5240e2161c777135a19e213dc21f060a3cdc1a9893521f509ae06284d10c0a5bd49089112844b087c18287ad06a603048988e35044a0e8c18a90c527f9089610f830509ee12a425f96951c6a1ca466e913109aa03041808f37013e0bf43d683530a820ed4b228313062a108411a8051021a417408c85ef058616b428a967b238e1a540c1874d04d615641dc83db2b220eec11282d12c661a92112ccdd0bde16b418284f7095212fcb4a8e3522620c0404f8717108609ec5f08225081e1d645698c83285a2d4a13dce1d1c4e3854166884084d733742f785ad021a0c1426a830107720f6cac883bb04f609ac168c84305a109ae13584551e8d09ee18284f7095212fcb4a913109aa0c04421827b05a32b4c6418e9d16a509ee71782251c4610f470e422585a2089413d880f109a11ec72343b9a64e2d9210fc3530f5a0ee410f83b303de030479b8927062a0c4c0b481571b3e2e942678730974b1eb42b9934909a21814a0c93871749367e8988e350ae5366634f868d1b5d35ae3858df69a87564418c4d199786330c56b8c8716ae1a6e3ab869a99bb45b427a4ccb86d2324e04492ee88930f1c81943379d66448419b84550892113c72c4a018c6e26d24e1c6dd0e6d26d671988b99ce200ba3f2d2db05c103d607a87e48183224c06044fb898213ea19bc337088a113473547d1999e321c26f8cba8e23025c1fc40c1a0ba0302374c79b0f5a3f3439682fd140a2342362c6fd2b3239e4843469b84723d3a185c30b1c311a467298677828a399a32cd3bd2729128630487d0886b19dc21a4495a04a) (ReplayFast.packedGroup 6 0x13b4273821306ce1b4c24982ed2005270e02f8079096642ca37fc9c31bad147e5c9820b167506560ca822489ab4b943bc8ed0842b1b647fb418d89e23e8208bd35105221b74adf81171e560144026851f008e015400d84d500fe1bfc10a96b3039e06347688f5d08e211ac396859f2d0508560b9821509e211c237fc117031757c4795411789aa08a403f829122e60fb408b900f09e613c4adf8f0d1eba24340c5411789aa0a448b9822900fe3c3414884d50dc601fc114917312220fb41ad81170dfe36643cc873722c623ec03081ce9b3345ccb5b8910822f1cb43cc81171ce11c46b7d8f2a89ab08a4388916509aa1c0416a873089ab08a4388916509aa1e6483980971e563fe43d6807f20a21cc437f82148e2313543cc9073012e3cac7fc8aa5018e12fc6cc91c689ab41cc14882770e2245cc7d4901520ee014428f84d51b3356645b244d58dba1ae46cc40d18dae0f8c71d823523a627a4af5956909aa1bac13a808301a2484c2534dc19b825c0c6db48b59fb622d27f0c75928a93f6e11a864e99af2334465887f1fd2335a730c7730f15094693a82512301383e2d38fed0e9e1e2a245c4ab0916239225cc7e31072153c25c8e611c1d322e0618c8a96ef2ddc17a82f116652dde5bb82ef187d322e058830c85630ac41844b839706322c6264b9785de2e5a7ecc0c7221d3f4e39a848285b30d7416c8a509f9f03b41864fc9816645a25c1c2f51705131626287129f7f3d0425c8f4881a70c54028823f01a624fa7dec2ef20f105d66e381749f77091c08c91349f73321c7dacad716ae3ece1778f4e823f0fc408f864c91ef23dc15e40d38ea218cc0694af18bea2bc27d8cca32bae32e2069c77b01a600ba564cac906713eb63bd95869ce739cc64b4fa7975e2c6c7a78d0e8cdb5d2c86e864c88f717d4654432b8eae190c72d832b1b9e11ec315866c9d7318f475c8e149f431b744cd872c9d531d5c9164d2f934a08ec5334cd18b52008245ec8bd2209148e3ab852297af1b4475441318bda04c4853962896bf365c2ef8d0896b31bbc3b3911095db4d343eb4a9596b22d7c5b7441d883a36746978cce87472bb41d14317862e33421d1cbd7152a0e8a7cfc14d224e28a4129974c9f331464bb04f978dc23b6c8cf4f939db6566245ec8bd06853e4606180c50e2934d62f18c368cf719ec09d42b580fe0ad24b6cd3512d93e3e5b28f798c6e1b125f0cbe10d793d9e0c7811703a1057e3b5815e9ea352ac49a4f0f850a2942771c3532da933ce41890b699af58bc79992b895bf2b7c1b18481033600ba62ecf371da2566423f911697f70a14ad9870914a12bc62fc8af097cf1bf44f44bdd86a6598a56fc28524423d446e6802b0339203e18a96631aa50cee76e90d90d2e09646168adf19e60cec02b8bd08677082c1b392fb21c617d42c6859119d2335c7718c7e84b3015c34b8edd0676521c86c880f04b22f9c3aa935f113615f440a88cd11da04b45ee935524b62cfa5f3cc472ae6317219dd0d91dba1a5c19d8138901f5ba4407499f88e609d4361480f8db605144cf8033101d2f765f3971117f5267e86c86db1dba1a5c59d833b9d3a051212cc145133e3c3cb74803321b23b7434b833b1d3a04e43aa935f0f2a2f7412c882f2d813c3e01996e90db6267c407ce9d0f221a5c76e8259101e3d9c9f58b2895332e8454e499f828a5ba486c8edd0d2e1dfc4cf8319023204a434e8115153231ac5d08ed68faf0f8c29544bd8c6e46c2100c7552f1a0dc48018201040e3c3c86082c7097a1f5a7b5c6dd01860b7c6414f6799e61b6c5c9480f901e2a7a482c24312092b9e3218ae69ec318fcb944bd795da2f5a54ac5d51529168e7de85a292471d9c4914685a74e1a127acc5e32ea53c861b39774831702dc0c540679e6e019a219c4331e413d4e06d9010924f3cdc49349578c5e255a17bcf3905ed39463b39596998f076472848b7850a22dc0278cc7002e02149ff92209ea35ad4bc28482823b047418c4f3980fa02042e6425984b22e4a328c9430ca1034e0a8908c811f034c0474f338dd6569a797c6db19dd3cb631886df0d8644bcada411f8ea2047cb1449b7936e193a787c7550eba49f2128c25114953c361fa83ed12bd013e45b804f1c093c0e2f384a49dff082c6084efb8eee25c2776c5e7286d3ab674c8318850f0a1c7564ee9a57625f2773d4f3073a0d7276ed30302893b6666f808916f13b5e3628e8c9da31bf48439599045a15e4339468981621a22766cd631afe369cb158d0296e30d0c0ae90ea84b316345b8422f845e25f405c82589d8f25f45334ec182ca11ba75ad6690fa6194a759c6692ac93abe2cd92389d430d9ca124e9d998e0c6272cce8b18ea3a2c72c4dc79a0635fc23a8da6972f0d945cb45598eb215646e34e99823204a4017429d85e20a72538c3631b9a29c2740cc3118e611d462d4e71adf642b22e1c5eb03225ada1f9d2950266379c1f983eb0b8600ba5acc5df0bba2d62735c6931b11399e69d86931a8d396ea1095c29cb30bc45a14e5785de506a729c6e501660bec16f83389c972de45c2857f173528861a98a209c8f0c0437280210486594c82191a10ca938967128cfa9c87504c69d4e378ea21af2718cb8501123392717c23f154538b66c88b13041631b2714c0f109ed2a8e4be8aa29c4f0bc47a74e258afe)) (q (ReplayFast.packedGroup 6 0x6f408680851d5e360c6b485f30b0a188a3afd05d11262c5c6cb85e117520da46a08759137236bc36a88c710aa1edc68482f10daa137c3af872108e6587437592192e6d26e66cb8d410eb2224c58b85e117520da43d683531a12434cb8d89b893a317d49d98f33222126e604486db0f2a3d3c40082e920ca06f2168c2e106f60b4453d49a3836e06ec0ff80892b962ea2168d5cf068e573493a8e5f05a1248e17788d79e9e342244bcba918e20bbc36786a305222c5c44b882710263af46a0836f162e0d9436782a30112342244bc291162e2ea463890ed0416365a439cf0f23960b9c5d8484b822e421a3f7cfa51a9e3b4a3e8cf891f0215147c3478780ae0b62382c7bf2c4d10c62a284308d8b17e49fa9456886310c4970883f10f216520d3c1a701ee01d402f84bb058e02ac3f9803f030d1a9603b916a8d075624b5d45318e3213a226bc8050fde201c3f380f92c22061c2a085ad0c110fde8b98f2a843b087406443b7822e55f2170ca7b1e6e0d1cb318a7b05161b7ca1880212b9e573408089111f750b0e2d08e6084030b0c0e88ccf1786051436f820115aa462401087ae858732e40e88ccf17860514981917300aa0f6c36f863104022b5464a83b70bba47dcad288cd067a219c26b8caf0bd60b0ca9492c3043e0b82100c1d1199e00846108367033e27544e883f700ae05143458bcb0d462d1410043f78a620fdc660453183a2333c1c08b550db63212130c22d2b69049e093906883a307448398ad483a332e413081d119821d5c4eb802106ae308410585311796416c7508c950d0617dc9848ecf067a18f435245319972082c2f081d119821d5cbc683f78dae3212130c3f717960dc413044a18a1217fc45743f786d60d3c610877506a248a41a08137092a0fdc82d8c9487ef32e419e85f90ece15fc28084a10aa647e44398ad5112e56320e8c3f703a20dac3ba835706821e2c24ac15d062907461fb877506ae07442d0878a83a30744130c021184107461fb8cb9067a4334479889911ea20bc2fc8775063a0d5c0e887891f8e15f464a82af2b1a4c247d8889d12462d5446b8ad525aa39ec3048e9483a332e419e90cd11e62264476887f10ce17e43cc8489192a15fc984889d2b1a07fc0868ad504c207440c98cae89130d5c82d43f787ee2f2a027d4b9009e194a1fbc76906ae275c010907320d20c4c82d8c2115aa04a408c8243192a0dc41b385e50fa625f45aa87590d4a0bbc7d7833d25fa400c2ff86eb12ce38f465742e58c5e1dc4a6c9335018e0b9421193be8703090c76e433d8702327c19e868119390cf6244922500422d241fb833d2e4e12521fbc381193e1a1c651928507ed12560108c1516920bbc2448381193e2efc8d9824f23ae3cd219ec38109120c4c11f8ef1062a12540108c1505de0d944258c9f13720d7c08087d3067a268c5df433d86ba0d7c18a8313067a4bf47b481f326a21bac72f8e3d2de912560108c1505de12241b88bbf062608d49a8905b159632243ac8f4f18f112261c08c9f06ae0fde3458ca487030fdc64e8381194a1224241c7711be90e061c083f793720fdc29883cb8ef218bc1a583130f0e08fc12395210f2e299c32683cb2ac10fde24a8ca32c7a0fdc5a482f1177e120c37583650daa326c3b483712c3e4bfc30c9048892b58f424186fd1b7e1c1401089548907008460a8495177e120c5a486c50ee21f446508df51946262e1b88c172a791f4624a8021182a120c5a486c5177e262c64e86d904720dc45cb8275210e1222362cca5028a18dc34e86c51945125624a853180ae329224ac531004226e41a592850fa22d245c183091316327411c8f25092a57c4124498b9dee4efa24ac637005a529411484948fa30d2c31b8779062a4f4c7cb972500a23412298cca10a62051465247a7846a5ba2298c021182a0d2c9428ca305ea1bbc7b783090d2658f464e44838906051465287712c7a32746fa84898d26328a241c6e10c6e593c73c919e87ef008460a43839f7a31ac1788b3a86630bbc5c7430781021b8c0a193db0662122424191732606031c05a80c509963cb47d08731054a1eb4183433186620d7c2df8e010dc64f6c04094170fa50cc637180812afa195419883f71dd10cc6371957d27b618d432a8d430caa0fd44c042318706388a0cbc7f91695054e74c958482871b8c7d49173079202040a1815313c105de7128cde82a71b8c5168fa88287020425f86e31f5218c4981917325b6050c4e587528287054c27986e31f5218c48b99303097e4b6c768874f02ee08fc22b87db0e9e118425f92db0102262c0cb85cb0f3237447ae81430ae656143be83111fa9065e0cb81051eba15cc6e887a90ef905de84982271cde262c3d390870f321f44add41538dc63ea48b99303097e4b6c76886310a623f2455284f70a1e3ca4075875302a6089c4c58101020a4cd4198817682a71b8c7d484bf22e64b6c31885310bd2054c6eb95b482a7054c3718fa922e602041e4823113c1054e3718fa922e60f2425f863126064b6c298850f1da23ca43a990330fb617a45b5877d0b4e08fc0a94b6b8dc63ea4981823f0dc63ea43189173097e4b6c29883c90bd202045b54fa9a82a53c4a634ed1897e45cc96d85c506bd375e39192a09b33366499386330c6250542354d99aa26502a0f1c6e30f52078a249c0db041e) (q (ReplayFast.packedGroup 6 0x3a470c80ed1dfa017c22285891e8a0a5c37988e310be10862228704852f386477e80730b123d1422289870f76589a06ec07300be16247a28445058e1c7406e8f5310be3bf43df80e70be5029607180df29bd00067a48001052e3d0c1e780a51d0e038c21040a59e92000414b8f43079e029470c80e90843108479a40a5852e3d0c2278f3501da0292227c3cf08430b1c1608f4b1c163cc2052c2971e8602942c48f45095e111406580b51dfa10843dd87c10f862224404886309ce13b424b85791e7e16b430185410de657dc8d18f4b231a3d1c2e392f7084b068c7754421888a589a14bc5891e8a12bc222829710be21743df88470f8e108479a80e301d217cc74344218b123d1416282c705823cf47a58f31089e3a1c246803b1e3a08a423c8f3f00aa09cc70c80e7084a108477e447988ee16bc3104425816a02b41e3845b005e109481986612a35113e06f94dc852f11142c48f450196139c2468e8701c64c1479a40018b123d147a484af00023a1c06f80e301c23cd40048e191dfa16247a284450196023e02c885f10b61efc4c3800300d500262228589260a3d12000c5891e8a3d242578445019602d403980011d86016c0f388450fb2216c41184e7092e123479f8f430af216b430185410a8e468c7a34001816a02cc05680011dfa039c895867a800301cc2c48f451e9212bc22280b3089e15042b18831130e016400080091c3203a479a879f1e8612340478479051e0a5c14986a31e3a471c798479f80b2386403690248ac711142c48f4501961eec42d84e7092e123479f8f43204a116cb018e18889f3d240ef80730b123d1425784450196113c42293e910b616b4273848d112d113e22280591c3201b44de44458b123d14222844f1e8d155e75284eb8cea3d0a222c42d0b123d1405a879f08a6111470c8f3f01d2037c07383c723464d1479a8e871dfa10942a085630aae3d2438f861903be3b0c02d84eb058e46347a544eb8b123d142578073019613ac9f4848d0b5a225e2bc8f428f3f16247a284391e811e16051876d82da3a9233dd4dd1e6919d60cf81a31dd604047ce46238c2e3d22310c35b1dd517ceb138e188b1303ac70c80f104e63cd2210c0a31d490e5e78f8ffa82c31ea4952412b8256058411a82390b124c0c2f9416182560e5c0b0946315b21e3c2108b9704ea49522f9c12b051e36aa2d8c76d06e21bc497e439791262b6209dc355255904ae09d8a950ba60e5c3d58fb70b1259e4349812a872f53f434b83810b1104eea31813b29fa2a5456c9257028904ee54a9463072e04ea210d21715b1058695e8d35185504ee09584210b121b9c0b092c70d0e04ea0b0c4210b12548c2e990f102560584488869f2a3d058656c819124420582210c12b0842174c8788ad90cf61dd4b92956100a234ba210c06715b10ec63388675099e4d6a1cbca950ba659e21bac7710f0908561219638810f0dd42d88243009e36b404386cd1a11021e2d8837524a204343118c71042a2c5c6cb80871a821d641b3942528fe3c821bacda31a12188c6388215162e365c10580871a8217943ac83670dae5094461978d06d621a460585272dd635a2043c6230b620a3c6388215162e0d9c53f8d090842365c10585f30dca225c1d88da30dae1e54a12880106d60dcc1ba835f2396060c1cb8dad237209d4043937319ee23ac3cf8620876316c412188970be6188c6388215162e365c10584211a1216c41b388b7070e36b466486cd09b65e343108c0b0be2482c1d848978b621d5c5f58da28be716c46d785f31a12365c26f86d30c4631c410a8b17041610842d88367144e5094bc686210afa0dac60585f1076217d48e592cd1b0617a467c45f38eae26e46d145b1842a10845d4862318e2085458b836705de342404486db0b6236bc18485f31a82225c41388131136324c6db82352c820c6244bc62318e25b047038c0a8be7188c63882ef042a2c5c1b3875928fa22d440e45b19752342436d85b11b46188c63882ef042a2c5c1b388971b5a18c42f98d410eb251f449188b58f4e302a2f9c6db042a2c5c044862318e20d9c5118d971992082c26d90ed104e20b43fc885111325a241ed85f2903b1b549008a831fed16c63118c7105de085458b87570472235a164c5ed0266379a10ac2152c3a34e410a8daf0c46365c63894b917520d9436a82f3059256d43758d0909be1c84a0e88c0859309d410a8daf29722ea436a862318e20d9431886df0f5e46243ce8d410ba61d644638817116908561648b5f0b620a1410a81172606368a2d8c5b116be365c1ae836306d6060c0c98d8326f635a440e8a171a8108563ab862318e209d41428ba906ca08e4177821493af3cb48b945b1812e2d92164ca850522275c5b282910b621e6408e8d9707e63504164836306ba060c0c9836b1b06285e5cc8a1685930a442d88799150a275c6d68a3d023a0fcc6d18d97046a41dc94e81830326360c2fa8d092096220208ec18f28d20b2408e45b185221b946d682771a82365c2ee862318e24bc46848d830bea140c23a85b1110a23cc9aa8a17a6a2302a4ebd6cd142d1d7e13e82b88c47275c6d1875f0c463b8cb0d46238ebe0084542837d06fe188c51649dd83362772516c9d72c36368a4ebc2630ebd27560108c671c8d26e63ac8beb1a81188e7ae91d2823f047c04b45f38bc2) (ReplayFast.packedGroup 6 0x3bf49b2872482f704b40378f472dca273a071c12d01be01bc0d08f3f1e8e386422589cf0256370c094811900424894b728c190a6e4ed41b892011e6e08044be932680df037c79f800100de038c0bd8f451e12062630485ad1c3246643dd883108ee3d0c264821b0aca1842071c06f0efe3d1c06f8f3f0002150493087a90f56405c7a28443034238648cc87bb0f8220e43f188792d2e16547a0861b0ada3bf476181f12c2208840df8eea80df1dfc0008f4900de49843b987a901c63c2470c40e39e923d1c071861509ea3d12071cf471e92150406f8f3f006e112c0718efd0b2a055c43b8ec31fa21f8c0c440e38c2e1d14b4d406f8efe3d1c06f8f3f000206ac77e861701c610c48a287a91e82109c2148789003603143ba806f22ad06ae0b281571c323b0c22585470679038e06f8f3f0002185c2188f41204a3d0c0718e19089632642d684b501ef44c47a240e381be3cfc0ac90051d863d142a384430679037e000805303563d0406f82971e8e03dc7a4854501c503de14b812d01be3d1c4e781ab1e820f6c095810d0be205ec7a28437067a03dc2a585490a86386476180d702ae07ec77e86e90c22186c3ba84c909a232344e087891e863d2c29587a9078a21940e88fe90de21bcc3d281dd05c505ee26193a9043607ec0bd429782da386409680df02d23bf40ae8ec30b5606ac7a083f9052e3d14185883d0a9e3d2416081d10e3e1c6479a8f4b05b613445318a5c85831b8ca1f86b50f52134495290fc852f000471a8f490a9e110419e40df83563d0409680010a82037c0b68e192b220fe41e48f4302d216840ae8efd1d8620f47a284f5012e459c743844101590a560b48efc81bf15047a382951c3206ac7a0843f025a0004ac883c91e86037cadc8e87107e44048d081c510123bf40cf8eeb25ee07647a482dd1c6a3d1214ac053000201ba108c7e92b71038e19e843f01c506ae029812d2241069e3e98312834300047844189ac224f947754187888e05b470c40e98e2e1a8c79b8f41000203244cd82bf1e96040c25d86fa81c701bc70c40df887e02b206ed6111dd502b688d96268157059477e40a7896212bc7a589631e91029624684e68147125ca33914a80bf16b423b403ba7ca16b42e284771e8500262ad80dd1e81001e30d90c92d35000605280ad016a000405980091dfa240479a800729b900260038e19006200247a38001088a16247a2861b2d361ef43e087c30f8e2024431967d1dd600ec79f805f091a0b0202fc4450b123d1406580b1014602342738ea5095613aa01dc0071c3200247a38031088a5a6c3e188630f7a1f1c2c48f450c36000405884972296122c0518556800f00247a38001088a16247a280cb0162037c0738e871dfa186c0038f3f092e00ec0cf81ab03463a9477586752dea01267a185ad095633cc23b403b81be3a1c2c48f45000e3cfc24b80091e8e039c77e861b088a032c8a587cb0f9a202443184e7014e0b72003c0071e8203a479a8001088a16247a280b5078e116c7eb84230ace463438f87310401001e06f8e8700e6039c77e80e91e6a00247a380010b123d14065803b1e7e001c2468f430792582cb4f85ad1dd6068c0ec80490342061c75280f901c50126256805f0c361fd43f987ed10c602ac4018fc305da0842003c5891e8a12b40738efd01be3a1c0048f4700021114453885f10ba42bc42387c701463a940248007081203de2a580e382b23b0a024c0df1d0e039c77e80a31d4a032c058808d052e067c0d185ad2dea3baa01dc0e71dfa037c74385891e8a125c453885f215e20d4ade83e51d8605647524009800200247a080e31d0e062401d8f3f0b123d1424b80e71dfa03a479a844500923d2c210911c8093017c2c48f45095a125c07b8f3d00924c0207bc0e71dfa03a479a807301b21f143c240498b123d1424b84450b5a012477585c51e8644642a08baa809316247a2849701ce3bf466380f70ed900ee0c480e71dfa03a479a80e31d0e01cc2c48f4500123d04256805f0002032c05a804908ca00ec2468f430792582cb4f83fb0b5a3bac29981d91d4a06840d387f31e9602ac14a8cfe807706240748f3501c63a1c2c48f4500123d04256844501960ff478e803b0f9a218c38f84e887fb062400083fd1755108642e87c70f090ff623280490aba15541e687530c920ff20c4c0ad016a000405980091e82038c0c48efd120219ea0c4ce871c3200c42c48f45084203743e487f110920622212ceeb058358347a141898b123d14a7b85ad052e12347a185c51dd6068c0ec8188852f032c05880a3011a4ccc2ab40e381be038c33d40dd8a82157c41e8ec2814b029474340098002156c0044091896214c2004cbab000300047a485891e8a186404840019e9200047a080a51d0e0024048cefd01da3cd407394dc8117055c761400980e6017c2c48f45095e111406581df00123d4c85984211c3203a438f8f34801303742c48f45095e022c70c80e91e6a0b141608f3d1e62002442e88470f8e02447a183c5091a47f431040918b123d1406580b30d720a5401d8f1d238e0a3c1ad842501210a5624b8e0b07923cfa045c1df01ba1bac2c48f45095e111406580b51b8600c421087c910be222c273848d0932126c24b8f431e7e0f2496d8e0b0b5a3cc416586030ece49f414a81af011503767a580dd1e6a)))) (q (q (ReplayFast.packedGroup 6 0x537a007c03b1e7e3d14004803102ae3b0c00784ad09563d047a1845b0102029ca6f400f800e3d2401880111e8e003c2a0854b1e82133410d400f8062001c7a48f45001210b400080351e82003c0f281e11e7a3bac08081bf27ca4d942de93570b5a0c4c1d38f43056644642468e86806b001c7a481f100763cfc0298f45001200041e3845b099a386479b80d701920afc9298eeb020206fc9b28287005d003e0088f471e8a00242169031001e1eec01a8d8f1c3100d60b2803180763cfc0088f471e8a00242168efd01b600c422d81591e823b0c2a584ad2d42076c15f800f1006216c7aa8fc3260a0e2c38b91551e69003e41c87e30812003c09e40319e8a3bf406d80071e9200ec79f8011001210b470c812501223a1cb13803102fe1f0c0fd88630cea3d0c25580a48063036cb1387bd0f821f1c40491ff2cfa1092003c0111e8e3d14004842d000e067c0188ec302b2386406b80411dfa4bdc40387bf2c4e00d47438f1d22c6537a020c08b0063001c0cf8f45095e00447a38615001210b40f385470082386401887e300b204f477e800521950106003819f1e8a00ec79f8009085a116c7a0806f0155001e7a284af00223d1c30a8009000e3bf40ab8ec300b20104018c547085a00c202cc54703ce1f8c444977d0c063bac2d693e48063035c257861510b621dc276869d0b29001e7a2801100763cfc00480071e8e3b0c2a381ff0c2a10b40bf845b1e8212e443b859510b61a74471400783be3d1406d80111e8e185401d8f3f001210b400081591c32016402f88e30e2e468474380730062589c00387bb071603dc4c3405f83be036c42f8861011e1efc4049627006a38ac74382eb1e3a42f479a403b80223d1c7a28009085a00ec7a48615095e023477e805f1d86056470c91992dfe1f0c0cf886300d6239202fc1df01b612bc30a854700be180c2d680991dd603e4bbe90e90fd6067c431806b09cd0266080809900d6067427381f510be2a0479e87e706ee04fa04cc19f038a028c743405f81b6223441188611016139c02f970a811b3d1401d8f49095e00447a3861502ae3b0c2a3808d03ce3bac9f285ad0c0605944458e190f7e4662046c03b1e9200447a38f4502ae3b0cbbe902d0f824664020c1651c3100ee0208efd02ca00440208efd02ae3b0c7a28e1923321eec3f1883100763bacb088541031101061ed80110012010476181fb02b211a426680498ada1842020cf4500223d1c30d80db001210b4046806b00823bac08081f726ae01240ce4041811a01047a280111e8e186cb3e8e87012300048b340419e8a02340358009008238640088f470c36036c216880510161f1c43184e709de12c425587171e963d0c38f8f352c62322c477828f229e3a1c85e90d8811b076c7a280111e8e067c16e88050f8e452c74381c509ae3baa020c137002207fc034817e80233d14004842d0afa167c0b4816d02ba3bf470c8ec3011a3d0422c8f3f23321eec41880911e920104775801129bd02468cc87c310c61f0440480db0c3212bcb8588e500bf067c0354041899a336c0fb8f4300be182a008d1990f7a20cc3dd87e31e6e00dc7a081db00b2036c0008dc300ea03e4b0890a50ede02444c388451e9212c42558f4b1e86239c8c783cf1e7a0c7c04c8011044600bc02881231e3a01ac020409987820f0c3a54091a3321eec3f190a50f86218c3e08809006e076c0008dc3057e02a40488f3d092618647a484cd1ee90246000836d059658240cf81a31d0e0a9c04c408d82d23bf40ae8ec303b605b470c80591e8a036c004859f085a04b40958dc3095a20f42a7854d1e92037c0298f3701223bac03a80fd0f921fc4859817b1e6a038c743803103462374046849b041a583c8ff83651ff905ee00096a5058a3d2c4738f3c81c705b407140fd9c321efcb138e8729be038e8b18e088123386402c8009085a336c0fb8f4301221efcb138e8729be38240e290bc81233cdc256800110be270c15f80c909a23d2c04886a5058e12347988f35247e3a1a06fc16d080a11ac004406f81b6186425c88032e1501ae000849722ce3a1a004c06f052a01bc0b68e1901be3cfc004806b089a038a035c0df1e7e00048b38e87092e01ac7a240e38012008463e8eff158d0026037816d1c32002406f8f3f033e038c7a280fd22ee3a1a07ec187033e07fc00081c5039a3bac07e807503b208040b680db0002386402c8037233208343dd87c10716202410784d9108a03de15f82ed061a3cd2071c1ff001201bc000816d1c32035407180f7039a13d407ece111d2d03de06f8f3f00de05b470c8037033e0004743806b011a1f243df962722624ac2071c0df1e7e01bc0b68e19006e067c0e28e8700d602343e487bf220501ae000848f140a3f244cb8f42801301bc06f8f3f025a16ac0b4816d1dfa38640718717001201bc0b680df1e7e00040c380f72561002601b80d50a82000403587bb0f8620e443180091e8a44c471a8f411f7e456a004c00911c63d22071c0df1e7e01bc096816d1c3200dc0b48efd01aa057476185ab0a8215f4095810d01c601ac3dd87bd0fc620ccb9f88c9001e03f4746864307d214a427a886d1e8a234c7f1841c81c701bc06f8f3f0002061c95884fb1e8901be7a3812d00de037c79f81a11c32112c07185b30002008460c817b024a1a5c65d8ad70416) (q (ReplayFast.packedGroup 6 0x2042004d3030012003c19195948013008c981968d0011008e981800f00461c2c01d4023a606008c007830929ea1c3cb548df6807700ec139826f1c2500ee71f82711e4d008eb46800f0dce548cb1c862f05ae3b7498197371ad5003e0078e9b001e0c4a008c00f2a6255f422d83f508ca4d2479b90ff12f9003e008800f008e3cdc71740119e6e00441f6800f0fa5004679b859f001e011c4be801108be1f4c263918a8023003c2cf846708261f4a007d68d02c6331400786490c9600ec021804508b6118c0a3806d2642008c5f0870b1eb61c2c0a2816304860c2493880108047051c0158023005200f2022c45b0056008c0148087028a051c9908be1007b5a7c26492db1d325dfa008d737002200f479d848d04d23a22021c04700830d4c01b403d9ebe19747e2403b8056008c01480471fca003c232845b08c6146401580230052051c036907f2642574401d815303ee5a7c4cd9218807700a401d83110486459428c8147021607dc1d6835d0d62183a007c00f0077011c01bc02b004600a449e40319d320c52008c6871a1d003e2cf81470a3200442ba802b0052011c01893270622003c1d68be48063090c0b18cc522e61c2c28c802300525a34188853b028a021cb9b8353061239647be8f711d4e14943438d468023004422f817122e6058c662968d0e9a5b24993864d0f361b9c188804303ae0d4c11a81450562021c72c85590d0e3e9a008d17302c63314b46816b028e4d2499392510e160d4c1848145010e3964b9b8f3a801f02dc0fb94b7005d002676e9736800f20dc3f081128003000418a40059d06404cabe4001824a00048b38007000a12fc040800f1e7e0024096812b021a370c74380111c3205b422f81591e8e3d04761854b02ca3bf40188f1d0c8a00dca988fd50676340c6b18d9116261274b1096350ae6082c0d181af11c21c9c46f929318da1ffc08189a2806f12fc00084f8806300040038005097e00c427c403598921a0462340318012001c0088e1908be3d040b68f4702b23b0c2a581651dfa00d479a872b0e4e00c41c881031e9215cc7c64035802238640ac8ec302ca3bf40ed8e87019e0024003845f1e8205b47a38073001e3cfc216803500621c8c7a582c7086500d60ed8f410a963d247df84b90c2e3a1440182eb042500c60088e1902ca3bf4003816d00123f5422f8f411e8e04b40ac8ec30a9601147438005097e003c216803122e61f6c0748a9d010e07dc3408eeb03462c4a018c081090e50542dd802d00563d5c5519014802300242168e872c4e1eec41c8069000e001425f800129be382427c8051000a02040078f3f000e00246cc87270e523d2c83d8f41079e502c3ee843a800b0014008815d1e8d00460078f3f000a056470c8037001210b40088e8700625a6c01a81cb1df900c60088e87000200140ac8e190f82202401881fb03da3d2477e92f7033e459a018c0111d0e00048b38007000a0564007857d001211b426080111d0e386479f819f03963bf4b7f80491e91004679b800502b2003c2be800908da386479f8f43077e001c2168a412c4e033424787bb118a4c94418828f0c86191478e805102ae3cac77e8f3103460a4c25b8eeb1e6a3d2c0f982db11a100167618f43002200147a34011800e0024216816d08ba38647a08011015a56e4743883f29be3824816803121790046003800908ba3d04259816d1c32016c03c800f1e7e15042a78f49098600440cf803b04363bf201dc4c31e6e016c00080d503b6440c3dd87ed108a0afc06481f7030a3baa008c0070986002422e8f41096605b403c842d000200d43dd88392c0a040ca088f3d02d23bf406c8f350e4e13e2002cec3000e00242be80050a82151c2a58f491e82130c22f821b02fd00167618f43001e3cfc0038009085a004422f8f412b7220ec41f87c7205a58447758005033e06fc0e28efd1d0e00f40678dda800b0024216800708be3d04adc883f205a5844775800f1e7e059477e81db027a001401d848f1ee63a1a01dc009085a56e441f8879107620cc0078f3f077e44641f385ad0d2e5bd42ca81f70c4500462be8ec31e86003c0038009085a000470c846d0982004401a87bb0fc65844775817f03d64d944b287ad09f100d670c962729be382485e8e868023003c79f8037001210b40cf8a411d0e072c0e28efd1dd61144b4d400f800e0024216812d00a6118423184571e8e38647a0800f1d86152c0088f43015a56e4743883f01ca40b4018c1c501b900467a08f471d86152c00094f1079212fc20084f9028603a40f7817e801f001c79b8053025a000407f800f29e20f2425f811509f210040a18f6b22f1003e004800702ae3bf422b8f4108c638642308f47085a3d0c00881f30062067c0e2800f1d0e3d2405684c3267100c60f980e51d0e02b42a0854527523d22008cf43025a002400381571dfa115c7a084631c3211847a3842d1dd600440728e87015a068c2a0854504623d24b5186e88023000400480071e6e055c77e8eeb03b2115c7a08f430966118c70c80d508c23d1c216819f001e3d2426181fb01920afc99c87ce801f151410892f6800f3d140088f47001e186c77e81571e6e3b0c0088f47000e00247a2800f0c363b0477e400780123d1401d8f3f001e00447a3861b1dfa00c40038f49099a00d42a0821a806312b40538f4108b6) (ReplayFast.packedGroup 6 0x996121972480d70d2c035425b821a27ca089c7710f0619b465340378dc6526401b811281a7034c317893e848b0d741af8315062608a493a819b00a23b8211ec5d90cd5028eb3480a2807b1da401e422f8d460512111c5e30fad086e2f683f283cb179c0f241e186ca0782109c6db1dd908461208904841f175c8bf420d8c763c120f9c5d72af107b64f3812a834b175c0d241eb8f3228820f3cf390ca1079636d968883c31b548ec41df848e38ba0eec6370599076e31786e72a4603744da41d9947a0cea0e8c84b147907367c78e8c82271b8ca4c804782260fbc02341cb915236120e2c799037f0ccc7e640b3837e07345e280b3169e0d940e581d1191e07144e3856f00ae330c3d48cb3014e5c4c19e41cd83b207341b881d12e5e323c0598b4f159e17942b7944a83b302cc7d78b4e83a3008460d81d1178a02cc0e2856f03b62b3c0ee8cc30f5232cc0ec92fb15c217e419e41dd83b62b3c059856f0042306c0e88bc506e21d547508cb283b702cc2b78c7f0042306c0e88bc506e21da45a78365024e330c3aa81cd1966177c86141d1838a015c66187a91f8d02ce05981be839b074465940b3839a2f140e286e513920e2c1b881db19860514b5f828519662c8419e8f0f2442373405980c70e020bec0bd8c8327a6377402687510e9a18f439e89dd020a545a0edc1cd071607140eb8c7f038a1ea40e68bc506e21b9465f81db159e57748c48ca9191e32cc23a958b21ae4eca0edc577038a59e40e68bc5196607661b88ea125f65cbc2f4847a83af21cc8e58e531e1d07360e69285038b07140df41d18bf20cf42f8920908f507160e28bc506e208040e88acf03ae323cb9785e50cee564a0ebcbc30912330a0e8cbc31986049cb978c8f038a2f141b882010d0e32f40e88b4f1cda48020e8cbc506e21da41c58bfb00ce32fc63f8ca92a7a11d4476938f10fe09d4a2c91a8838b07341008cb303960d2c0e2804506260c545a782f5021a4d445678367262e209c3fc8b0f03060d7c910911306d632fc6e29762839b015c66141cb9966177c63f41c59966082c28341bf8042306a0d5d4ef17fd068e187962a83431b349454189a85a267c554418787da4b1a0c2c08d010d05ee17d875e82e31b7431883b725e2275a051c0a3009d059615783652656209a06ac36901a9058e1a9800082a739f404641518eb251f20a4c7ab19a253aa0a1c3571fa904fe3d486dd0dfa3a8c72a872e827b0d5c80e411385ca4d2a07ece3115f103e63158dce81ef18c451140f1a3b60cea074c3f11c4103961f8917281c73c5454740df8eb2226a06ed57f0c9d036ea1a872c81b31d346f740d78eca4bf206ac5e70db6230a067cc8716ae2b5c611808905de36dc7da40cd8486013a029c01700363ad4029920e815b00a456640ab84520a34a79936c8153398cad940a78ece17e4280857f0eb2503400f8ac311c2444486181dd01b621d425882d31eee154a052c5c71fcd028e31896b5047a0914b358481005d02661ed8e20812309f41be8360811f140c66b408d849e0002002d0070009022e0448db680f71dd4aa8406fa5e60b62035c313048208ec91283150eea4a1408c806b085a16a4a688789028222f435b879702b2052403d8ecf131e0eec23493a900de49d41528001067e0b7cb3184c50d22393c1338f6e80df0c54189824102ae0d7403782e7098901be33386911f363e9478985931f4501ae3ba878b0eea0c540ae8313117a168479b83130476090418a81191dc218244d6928520e61dd472e8a371342004c3ba80230f1619bc0b4816d2d6a4694889849104e63c1a034c6eb25f9016e73e8000808f4b1c9a5914300aa448201bc4592285008e01b8d31008e120c69680230d0234aa011c02316de090c01b8d31008e55f43a68df4806f008c5b786931a561b9c121934b006d01661ab8000808f011c02c8d2a808f34cc011838116dd008e0118d31008e1a746994047804634c40238c37027600de3438d2c8047008c695803700b31a5c6994037804634ac0238c3702761a046964023808e30dc3d686e3006e0d3c5ed813b2aea57940114037808e30dc5048059004257341a395f3006e38ba02cc0591a66011c61b8c5d0289016688f8d32808f0164177805b1a661d540238bdb06ca017e095947c80b7016c698805f0dc61ea40238bdb07160a3c3b4803d0dd650fc3978b231f5603c448482d880bf0bbc0238bdb06ca04ac69587570db251f202dc12b0e2e01261ab8042808f012402392850091016636d8cd48093015c69940479a6204ac022c35100870bcc1b2838b051e0c4c18482351b8a207201ec36505de00ee1b892fc80470d54000400f801e0024a98957d1b7e1b8c1fa8023007638244db8151045d00ee01180092afa18d46df9531001e00ec6f99565065e3d9201dd68d1dba00246df80872afa1d44981800f214600ec05c80bb151a1c5437a8df6807700246df957d0ea2428c011968d1dba021c3b2800f260654c41fa86350e9a0e1c4be81510c1a0d141ce803b21ca23ec6fb86950dea1d646cd803d03fa099201ec36b11f2538c14894ad0772066c73f8d8680770024abe875100461d340a8912280470024abe86351b7e4c0c007825b1c1237cc01183011dcd008e00780092afa18d46df825b1be63824a9883f507da28f42cf892b22e22c8c4be8e990752))) (q (ReplayFast.packedGroup 6 0x27e48dd857f032d076e176807100f201dc16686cd0d96243c4f791bb0ffa076c45486af03690b3628a81fb0ee601e403b82cd0d5a189c3a942cd85da0ad40fd807900e622cc458880110ae32b48dd926b121e242c26d84a2842707ec176808d00f201cc03b8907134e262436685e7042626ac3d486e5265e26344cc82cd13221dcc28a926b0ea6260c31384db24290b3604682ed120e1b3437281fb0f52179c03c85f90afe51d40da963d1696267484c925884270234159899883f70bb449681fb0bce27fa0fdc08d135e084c54882ed125a01cc03b81fb12ba078440c87ff061507ee166832103f60c3a190c7570eb229dc5f58a1c861f02344d782ed125a0d9c8e8808d135e084c54882ed125a0d9c03a807303760434875897f05ea51f2166c2ed125a02344d78a53059a0c2e8dd8a68859b1fdc43e82cd14d1084e04689af05da24b453491bb0fee21f410982cd14a5084e176892d011a26bc53491bb0ffa22a440085e106ce01e403b89ff061629dc371821315161b3416b421393fe1ff442a8817011a26bc176892d06ce01e40398077014618c44ae86db05424f3c109430b85da24b404689af14d246ec4ff87ff0bc20d9c3ab86d711c10bee2f5819324aa5bbc08e828114b6097c87a92d71a3d0bae1b2807300ee0baa176d07305da4d444bf42ed811a41cc4d78a6906e20b8c52982ed12ba3ebc2f885f9241228e2176d073011a26bc1b882e314a60c7403342eb8daa342a172c37105c701d403c920321ae562a16ec37112dd0b6e8de893a85af1ab439d879485a744f451942cd80ea01e490141dd83ba5ad20aed7850dc20a147a8408d82ba02340a482cd00f201d4529905d143a46a444288f305a628e4090897f2b160dac1a990cf06ba0d7c86d822d27a25bd4a6a832085a702340ae814900f2294c82e8a1d093e414a166c15d011a05242fa8a52811b29a41aa813b069e39f40da808d12e505760a4815c858f17ac2f48912856b17842ef890e82bb05744968021056a0b1c53b94b90b86276492a42c782ba24b42f582b52e1a1a4c54842b594d227fc0ae892d15160acc54887ad2a090ace03c807300ee479c909921c82bb29a4159895d00f201cc03b89ff056a2a448f3884f11224874545869302b90ad6159895d056a178403c80732de6275450e8a7707c63c0c42988a301a21a0454596bf03690ad64ff86cd0dae2a2c0668a7685670acc36d89fe85670da42f0807500e601dc82e8a1d0eb21e54400881b0376399415041fb93fe1b3436b8a8b02bb028c53b40ff892a22f2069c057010e4a1402b808701a61dd4b92823b2ac20d2c77880fe81a7034c02b80872e4a55840288775069644a407fc34302ba1e2a069c057010e5c94ab080510eea0d2c1688f3704ca08fc06983091de20d0c07f815902ba3b1c4c786b72d4610d43048abd052a3db20fbc6db16c62e9a0bfc69704b2405409c948702fe2a7c5c9894f1676147c3ae86a1016607dc1c181fb2eaa0e54594836b06ba08a44f041fb8eaa209c4149675119e2e7c3459711173a2e845bf41f78d4202cc3aa839b21f2209c2c3967511362dfc5cf822b0d162e845ce417f8db6521c09c8259046a1d543ca882f03ee02247a7817f05d207ec177929126bd07ee19d9445025a5214894808524b62d042328a9683ef2afcb608057155d05fe3aa8175a85a09d453840b980fe020405c80bb22c1052e096814a829f2b94618820b19f5052e2cd9239004a14340ba814f018a052c2b984490ae905d692d9239004a40d40a781fb03e2283a0a7d25b1c0e418c01292392bf60cda0a3cad7179a308c97d8cba82170094010406d8dca0c045649322804b1434aef906307d60094370905d2e8e17a429a806d028e042caed814f201640aa0a7c5970a1a4a4c0bc845b26922f820a3d3d12441042e2868597289201b4ba385e9004a1b841f5902126420b2c2bc841704fe1c4c35e406d804a01b403e922080db0fac01297470bd2053c29a87990dc21434b7c8597005e051c0ba817908c6116c036810b0e5a15cc0fb899a82eb0fac28696f9004a5d1c2f4814f005e051c82e90630b2e402c96d82850dc2453469e8ac912c640820a7c6e10c7e0a0c1654025ae8e5b3c01283eb07e20f6c28696f920c6165c11a94fb06be0d7429f93d104520aac152827d1af605fc9498513029e0acc3cc875b0ee605140ba93212012105c37f961c82eb021c2f8860f101a130c399925f2e6e05d431490bf0c8d097eb21802e83f346cc19c417f9e6e0b1c0174025804a04b42cb881f20c6381c088817f26424f4482e8dbc82ff183c82e86b0804b165c22d802504be07bc0fc817f062205e212fc02508b60fac79b823b0a1a5be483185970a26046c01781472cee05e4085977907520d6c94b402588b6106c70382cd05a6009405c82b504be0e241ce8e0885a7418c1f5850d2df20b4c289811b005e1e6c0a3810b06b610f2169c50d2df2418c140843d0f365d1a166c45b0b2e07bc0fc861c85971afcbb486c2859314643328fac858f08a49ff903c858b24d41af42c18c6e103435c8678857f138c75b42b38052005c320897085631604a2042a79d1e32c214bcdc520050a5610082f10c590a4eb318e5e851b04ecb1f428786ae5342139c585158509c694a82c884df4ee46c941718f5a05c4148413fa50a04fa133c23b0579) (q (ReplayFast.packedGroup 6 0x8d40b289490ff2001c132829991fe46ec4a54265801601c4132422580f201d443f82132352089400580031dba0cec92b8a42844b01e403a887f042646a4005800300e20e0411d824114861d7414291cb24420dac4ee81fb14e5084e4098003141a3b7411a8165070225020b2c00700e601dc1b28dec826f1b2444d40e98d1606d2056c0030d1606d40568ba1028902b6001805700061a2c0a28f790369001e00180ad00ae000c003868b028a31740da40ad800602b405181db000e008406a8a7312f63f8c53280e90b1a286206ac69d000502b600388cd1196233c7f48137015a084c0b280d503b71a5c00140d580061d744f787ad21321d5406a8a6f0dba5c3497881db14b2247cb96894c81ab000c4f787ad0eaa01e403b86a30d9a1aac37589e9129a0354a82891e82cb233443f800300ea01e434b8a4323520592109c0030d2e29ca056c8cd119e000c3aa807100ee0e0476e8235015a25641098a4d044a27e4a16892904cb170c122c6b30fa50896532895900061d545438291180624a2109c00300f2520c53240ad80063b74123823f0702008403886e323da05c4b2981df013a02b40a281b381ee17ba056c02b0f5a01c40cd80ad1302089458e837d132e3e820cbc37b14f6397c1a683b2826f001c05188cd026e065c0018697036625d453788cb1fd20a14001876323960dac0fdc7a30d0e1bacb2781b48367000c1c08136832f426403c8077243904de09b88cd10a2065a09bc8cd10261b5486c8235026d065e16d894a82cb4174506413780e601dc14e40a380ae000a003c003000e1a744d5408d9dba000a003c003000e0512005c1450005001e001800b000e241c001877f00e218c476e8381012e08fc12383b71546170c4eb4007800e24cc001838100171a5c4ce40078006067c19d823513121d5403b942c8007002c0468007000624cc1b481fb00e601dc1ab80a30ffa205c189823505421b6c4c440a3800e0234001800b12660da403a80730146043409681bb0bca2632005c007000607ec1b3800b026e24bc4a591bb04161ffc4169317250a256209bc0030016001c09b820b129504de003836703f601d40399423104e41a43fc810d0365002e0fd800b046a5c8a005c00705de0d9c0398077053220643ff91bb001625cc40b882b2d81002e0038367000607ec176808d00e201d403980770eea002c38b82f303c20c2440b882b07260dac1a58eef06820cfc12293d08017002c11a972503f5002e003836705da01cc03b813705de0a6440c87ff1959001e04682ed120e000c47f807300ee0bbc003890306e2002c3c78164800f02341768907000623fc00389130eb204dc494812b05d504de94281fa80170bb40468907000623fc00389130eb20bac49482ef06ca01cc03b96c128fa209c36786d91026249448f8299046a473a003c48903f5000e003800303f6023403a80790016266451f85db032e008c10987fb0fee208443e85b90b6a16dc9a08a250be21d0c3a487730b32381c2ba8973026e48d2109c1fb000e002c046899900ea01cc1b38003147e176c4e64197947e176c046899906ce01d403c80732352221c40081bb021a028e83481fa8017001c176891c800f000c176808d00ea01e400389071232480c1728883120622a400181fb05da09941a5891f101e49644924007800607ec176808d00ea01e40038367132a480c44188a90016269c8e58e1506d6558417189608017023403c807724b21abc4ce963d0369001e2f0800303f6023403a807900e6001c4ca8a6d2405001e2f0800303f60bb403a807900ee46ec10587f70ffe21f44169203000e09941a58a43101e4dcc524400785ba0e52001c00b011a001c4d5800301461a4c4ce4007801602340fd8003000e1ea44c486e1265e263417689070bc201e403980a32d7e26740da83e30c524b1411a8e9c8017001c00181fb00160d9c2f091bb0fee20047f4819704260ad415980a314e50ad63ab8ba485671ea47ab96bf036a1d940edc2850dc2076a109c6e113f20a143d48f572d7e06d43b281dba442472c2df836b253e1b020cbc007001646ec3fe8855100217841b3800300f201cc8f3800d014627ba006c7572701002e003800305da01e4039890f001624a48f3884f1fd2472c1b581fb05da43349c48917036a1dcc28a95d880170bb4001890f0146247c36b8007056a1b840fd807900e61ea47ab96bf058e06d41f1867f094a242c428926b03b6245a003c08d1332000c17680a313d6296436b891d06ce179c3ab807500f201cc463879510aa200425281bb07b60f8c08680850045000e1768213032e0acc53082ed00f201dc90e88b3116222a4400885713d62474364800d0016000c03a807900e601dc1b385e71e063f848f293730376137400383e885670ad416986c905660b3448742d3924a27d48dd91a72379065e10981fb05da065c4928a8713ea179c3d496790dca17a45308a1523761fe416981db8afe2d2a0cbc19713d607ec176807900ee2994b3c86e50ba617a448e802306ce1d649b993c714b258ec0da419783f60bb415a81970f5227e449486cd0599065e17682b503f601e403b81db032e0b3448b8929121e17e4b3c86e528ea0b1c0da857f1696219c9bc852707b6526448f42cd80f201dc1b391bb0ffa200445482d6832f0bb415a86c70d9a4cbc48789df13c6) (ReplayFast.packedGroup 6 0x4d445f4805f0dc64bfcaee8abc80bf2e040b88af726a22fa40478d6706120d5c36a808f18920bbc0b88af706ca3714707805e82e3023c6248d55041643b441384891a2e1d64b968ce2811f05246aa905d01a6021c68b858d23ee06746ae8edd047e091c518877d02e2359436f8631011e299c6a54171810e345c2c691f7119a06746ae838117021d54601869d15ee05c46b3419d8d2e021a0bec0d317d1041e083819d1871041e083817d014e30ea0cec0ff0d2630fa083c107182603fc34f8c3e82830d5c952413d8c5e0984338410781fe30fc083813d1882050437586ef0de230f461d86312b6a08b49cc4141827a3104083968d18660504011879701fe30fca2b88f10f6e05f461d934b184a1b4c26f872104862dda0bec0ff0d0e30fa0a0c13d188216a407f8c3f06ea1a1c61d413d81fe1a7461f410781fe30fc61c81070d1e3102083c5a9020e04f461d41078d0230e204cc099031103fe0838c4101fe1a2c61d410781fe30ec942810680b3093c02c410781462eca07fc48301fe30e46df823529320f6c6208381166618bc3718755028a212c55b8189184903fe34b8c4081b7036c39740eba026295c32a40cf850a5e14b5a944f1fa5029e00383490025000e00180a68183000c219407b800607a203cc0031ea500c600187b2804f13447e540138c5e009c8b99327228e1de49cb8013066a4ba433884192c29004e317802706261de48a39173207654841a18253062a01441488012804f00c41fa87790c5e0834189864b004e4562018c77906262bac1f68f372a4218bc22c87d3020e05f2013d51b0629001e1a483130062009c03d823526a20d24003802100ae3a349128309288a033a018c0310692381c013807b046a4d44003802100ae2d946118c97244a1d647dc4031804e01ec11a9351000e008470380571846325c3ac8fb9000e4d4402b8ad71c0e325c0108c2306ce3cdc11a82431d9e02cc7c98ccd0f26321a013c079250a0d2401380eb044e030418a8e0700a23cdc01888ab0b5501e6003802701d603041008079212212243498797213e02ca075c34916e101e61a480c104aa089c0139351062a014408c8f3700620674b5393c1281201e41218e8c8183009c1a480fe804f0d2418a87750ef604b42d540078692009c00380c1086a10bc18990eb00a204b479b80eb0b564a1427a40ebadca0504113803113690306013800701d60c540b68560804f5ba4013805521d604b48a987750ef22d92013c0c121420f343ba802681831de41e690a0804f015c3468086800f001c79b83c713c20f1c01480191e6e0d2482d81a707fd001e06083d307a2006c0158027005a0d2445589a10852588c05a80071aad03061a480c0853326d4317824881834714060914923060b2479b8313062a286c02887510ad225c4113834281d703ac00340c19aae001c05a842301820c4a149cbff17da16145e640318c7200c2141d64d010d099628b8413278909661209248844b1ac47e542138b3e549420d8fdf135908460da83b283f72d0475741e1a36601ba0edc4292c46486c42080c7016a37aa0dac31305260d720d9c7990f190676113805114cd05960d992a08083005c020415f83be091c02041358662316208fd34d0a4d042e6bb938518b503a617882f5166d035611d825305064b8a056c7712101028e127805b86ae016a046c3550276016a03cc3f7238d01ae1558f2a808b0d3c61a812b0eea01ac1a58b6d080601146934077831e3e6203ac193052218c41db836280e71d648a84071a5a2068201cd3311fc2490c3db95348017042c0a540078faa3b92001c00300ae000c0038039119a01c435086971fc6002c34581b50c6e23b441386a327ba5b04375895323aa1afc49b894d045a33140728b7c80e303540018039119a25ec05689692e2225ca01cc0a3000600e4003838b00162fec0744039800600e411a8edd042628f412c403980e200e4409800300e6059410982251db901ce0058003000e0e2c4a0868b00ae47dc0da97270b06163c31b89452a4a24da038c813000601cc01982350d3a01c2039c00b000600cc11a8073109603a2039c8130ff2001c0398077023d00e6046803300ea00e404688cb1fd2204c3fc800700e601dc11a8079023f54cc14c800680f3002c36e8003026a047c08b906306ba0dac8448697167d01d603a8039011a204c3fc8007195a4774038407580722144409800700f201cc03b81e11296479c49d4071800e01cc03b953312b100e6046803300160a146e6808d2ce6472c038823b03b60c5403a85ed1762047401c82e70742057a03ac08d047601c4b39876b001648840018381050a1b8443f800707160674015819b03f61d4c31b81b5029619f4001838100ea01e451585b9148507ee005874d059506760ed831500160a146e696732442472c37080710e7a057c0ce82e707424cba0edc00b00e204cc75c811a823f000c3bf8071023d02360ed89df11963fa40ed808d04ca01e403a887f23522794005800300e208ec120875d050a08441b1836b13ba07ec4fc426580f201d443f91a90016000c19d925713c90236109808d1276089611a8813000e01cc03b9532842727bc409800700e64ad449d41db91963fa400180070eaa076c10985e3044a099476e894d06ca1b6c44d4265902608d40b2894d00f201d443f91a91026))))) (q (q (q (ReplayFast.packedGroup 6 0x1640a0934b0c5e03740348985006e58f411f8298806f00dc0a08059008e4b1a006d317105e0032034c0690716050401b813d2c7a41cc2fd413d828202ce01b835702c20714100406981660dc40348141006e12241ab812b02c2080417a829720060a34b9740b3816608040a0813d2c7a071209ec0b304022c7c01b848906ae04ac02140b3806e120c0a04069828200dc034813d0402001409f80b30d962f2209ec6d10daa02ccb1e8b1e80d31e441c58141006e1dc41b88769028605542fb8967052a01a409e4155806e001409f81a882870504b1e80370ee202cc3688df5040105060a08bc7004230741b8814301661d5c65a803702aa3a848398ad082ab050436b8c80828f1d5c36c944a828700840a08cb502860cf42fc8037178e30741ab8faf244a2d420a1c037028612240a08bc7006e1eac60e8371000a080465a8769025632443ac920116a20bd415f8c810da6564c8248ad1297219620a1d13d006d050601b8141000a1a1c10041418d0202ca06cc2e928f9016601b814104020014059814301b201643408c8081b305041008037250a050c00280b30eae0084363814701b2307485c8bc6828f050410081430dca03645a84059828e00dc2f185e702aa01640a180371922049c56841558282080401b9285177a049c5554147806e05041008021250a5c9a0a1c0370282120c1004141838a050401080072e4e1c5c3cd8797006e1b7c7db8c1f17922d4c01e86eb273619620a0c021000e1e6c3cb80370d2602cc7db8687028230745e3898b16a105063cb814081b31e6c01b86810d0e02cca6d8200806f03640a280370286036201bc0d90d3a08041c0800700423de401b40d9828e08040108c23000e2f3417a876906e21a1c043817715ae0d9ca17803b21aa3334375863703b656d413a815523aa2d5c5cb823501b1076e0a38007179a08040108c2306e205dc56b80b30eae1b447508cba82ef00846118147040205dc1b28b57147a090c0e2c693016505de0a38007179a08040108c230d0e021c3b482f5285e4bfc01d8ccd0be21bac31b82052e4e4e9c153415582aa051e003817719622f340e280b303b600846118371197617d4ac5814711da21cc51e88a110fe333411a920707b627c4138820f192d076e5e681c501661d5c5ab86d90042308c1b881771962321c2ec944a838b008465d81771962025c2fa814682ef071456b817716ae001c5e6802118465b044138813105e0d941778c870db601cc665836f192d07160bb8b57000e2f340108c232d82209c04b80b32d723a447394177990e1b944ed8021000e308c5e68cbb02ee2b5c1b39755104e3aa403c80b282ef001c010806682ab08043698c8682871a5c059411b820e15fc6274113862e05da06cc8251fd203649ee86eb1bc2021cb3486df0ca6593490c83c906320a2c74c40d9800e1a7c5e640d7876e275a03cd5230486494432786331d3100de00386e3006e1e6403c80d701b21d743c088d5105e0abc1b8868b0d422f1a06bcedd048e08fc79b857d179e560408d8df080f3001404b8edd028a45cc31886e307b608d43aa86a1165e2ad40c48c10806f035c03c803722e60f6c98182350d161d543188005012e1b8c59e80eb9582062461740d780f21b8c01b86311ba2036c37580d7007a036634586a116a1035e003875d000a025c205868b178e2ac45958bfd0b22395a03cc6e3006e18c46e880db0dd600140438079000a025c0038005077202ac5cd8aa7165a2cc4baa40ab800a0bbc01e80d715662ffc1b5820b06be43b40c188270ff21c6c5ea4079800a01e201bc005028a021c01b80798d1a308a01bc0370a4204ac3ac8005012e001c0a283b9010e001403c868d16ad01e600282ef00f2231c46d947d11523fa4a728c0c80f30014a7140378dc603640038145000a00dc0838be30d2a00f45bc4037800e1b8c3ce812d0632071405580ea800b4a1401b80050f52044c0a1943f09a201e489f86108287044c9428037000a1ea49d484c3227e01e2089d4d5000900de00286e3006e45142ad914281b3030c7c880da80f300140f186b50f521b8c27b8e2916e900160a492850f5244f400286e301b200dc03c896b01b60b5459180eba39a0d7203cc1430b4e1ea489e80372bd2076c371800501d6579406c8b23239a1c5c3188dd122e650d48289231207e1d4c0aa83570f72044cb198001077a0b3c7268dfd00f239220ebcaf115e5001637187a90e5e42441cb8df506ae1d34a0f864d000a537a01bc037228903663d480d9042902de05b80bb0c21069e33984d10ad50676a0b81e682fb066c4df41719862319446c8c4f01a7136c728408f810e06ac1278bb904162aca02fc08f1aba017c1c0808706ae4892047c08f0dae338a047c0d300be1a4c6b386e50eae023c6248be906e205c46b28145010e1ea40ce88ed10fe35540be8ea115ee57746a5827719c608f468b419d811e31245f4935502fb023c6248be906e2017c3498d670dca1d5c6aa8697157a3a8404395dd15ed05c602f86931ace023c0eb405f80be35740b886931acd05c60b88b8100be357436c8757011e31241b2928517d20bbca3e8ce30bbe35520b8c05f1e36357202fcb811aaa017c043875d0d3a359c37181711052233c3508781067a163451a8d1682e3023c62496c102f9017e5c0817115ee023c624836505de) (q (ReplayFast.packedGroup 6 0x3ebc340947d0be22bfc0eb89150255028e04680e90012034457e8ce902c22fc409d80a31af104ee09d8d7118a65d54ba192fb104a35242f88fe90b3a510c9f14161869e4a146298d7d05ea05849c68d710afa35ca0b0d2851afa1a1c6bc40d181a2058434986811b0105d63408c5482cb11bc2389107082210020b0c08d2cf212242f740d1811a03a43b880d123921b942f78e9681a302341d1813b009e034456d8c2919de339c105800c81a303a40468757009e1b5c06882b5105e058457d8d752b265a8c9b14161811a0344349808d01d22c0cbaa96a317ed034609d81e8811b0024046804f1afe1d5c0b08c5b296233c436b88c7114a059482e8d290d02021c7358be701a2361a0b2c08d19e200246bf8757160a2e4411c817482c302340048d7f0eae2c140b08b9104723ecc6784161871602340048d7f0d02021c0b0836b02ca52ea0b0c08d001235fc5828e6b0d02021cb5f8d870d961d5c7508d76826b1d9c2a387a481d300dc04680e900121a646bf40e9806e002407481350b1603d46b84135891200dc00486991a4103a61ab84890042001c01b800901d234840838ae9026a1d5c0b08d2717ae008a09acbd90146348a07ac699006d03a601b869909120084004804f15fa314c56e80e9041635c2074c02118a6001c5f88357006e522ca1185f1104e1fe4433906b056206f40db85291a92020c0c184ff0ee61684749857502ae3c42024c0e9026900260048045a5021b9c03c4009811a013c07a8205008a2e445828d89083e1b5417884a91a521d64461868710d2021c6788f4f046a0024a9c83db1886223a022c2050b4603d41069557008a5a8c0fe4045840a0114343828718a9011607482050b46083407a804f00922d7456d86d50089012607482052d1a168c07a804f0da6012448d8ae90eb251f43438aad07962bfa024c6d3008b168cb4680450eb251f4b518048808b01146888bd92e86008a106d24f19a6179c574420581ea08141008ae2840b0084003803701ea1a7c0fec309171e33bc5818bf718b20cc40fe808906e2042ca2542018d3e00da085c3a51b6d01260248b2481eb0234027800517222c146bb94b10216001c0108bf92976316c3b48faf2d825d0c2fe8827105220bc41088130ff22e441778cf11e460224b96807319964f2439f823701ea0c9a085c08d000a52c45828b91009e107c69487591e4608043d68c5b05de042a100c41f0bde4a820fecf2f171d023634b808c82cb0d7c9e89286811b051434e808d02c71a8401b408d8eaa023476e83810dbe18c411a816302ca2e3c581809919dd058e76e823507021d540b18b8f160631647d98cee82c73b7411a838109aa1d543458b8b15fe31547d98cea811b203c100803b06922fc2027c04f02c60d9c0fe8c53011a08061a9880e811b07f4027808d028a35fa0fec16306ce0da404686971722316c0fe90d11cd507f634b808d02c60d9c1a98c5a82c70234582804f0d2e2bf2046c08d0ee2058c0fe8df5160507f602781630d262bf20b1c149009e0d9c629816303d31a4c62c416389060236046814915fe0d9c62a408d809e02343408afc811b052402783670d02314a027c205009e058c54d8b0106ca2aec1708aad040207f458281e9049e0232100c163009e2a6c1028b0106ca2aec01081650d3a2c0a0b1c04f040a0da41b38b8d166e0b8436f8021164a08045c88edd2e2a058c0f480e5258e33145b683db06522dea0b1c24f02c505963d6816484030da41b38b370efe04ec10081e8809f08141c08243244a013c5808d8706ce0d5462b4205841a58f4106822f040a0d9c10a8c5b010e27543438d88842b4894002835518b21a1c62a4205845e081457f420d845e07f40f48201040b2c140028687160508061b4836717222cdc1a7808d049e2c920fec1fd06d20d9c5c8813b166d07f654d8b0506ca04ec55d41e997160da457f41e38af642d436c8b5c80770c740a281e30dba0cec01d8697185a05fc0f3d1cb050a46cc0f0833883c71a5c01d869d18d500ee3458371063a051434b877f03c600ec17481e725f623a47628d8b0c6e1bf48438f790e623f3411695370d0a06320f3c31d028a1a5c345803b06e2078c0f3975503d2362c84382ef172609fc78741e983d2051434b868b00761dfcb0e95b3070507a618e81450d2e0dc434581e303ce5d5476286fd1b15079e1b88763104a264c0f3403b863a0dc40f183670ec6357c97f803b0dd6079e41488cf1fc6209c18e837103c61a5c3bf87550d3a07a40f38b6519fa362c54e972d2e862e740128d5c83cf0c740f38f7883d317c42be877f2c3a3a349f1978283cf17c441488cf1fc615f49f186970efe421c59f818d10b208a419d41e38d2e1dfc58686370d3a3b5c5888ba11daa2c1a036c6e506c647b418082b903920d4c03641db8dca0d8c18c82b705760c0c4e941c587c622020d8c41f000d06be116964c835307f44fe8dbc831b20547214181818a02d40c640ed81da08820bbc4db07ba1e442ee81770a5a21ac4338855112a129c0d7862482ef136c3c881ad0362557492284a682ab0a1409e41438dbe4b1c0c389d91e1a01840a0c18f23661ac44868682827f1c940e7413d86ba0d8c1b58183173101c60389138816706041af406984723eca01bc007006d01663758fcc806f00840a080370165011e1ab82c2806f) (ReplayFast.packedGroup 6 0x59a436f823f0fa601842e182cb02823c32051c5ed0a1625b4016863f028501d603a80a281cb1a8401b86971532205206dc6df243256d423f828901ca036a090c1ef11f623da06fc69701d2009406f8bd120ba05fa06fd05d007502a66078c0d29da2f52039c581006d01b618e8072804f049c6368a79004e01b428a80a9180e010486d835321b204a4b8a89a9030902a60138127024231b2039c153010d01b6013812718da29e40908c071126010486d835321b2354c094971504520004017824f0339009e03680272ee501b6013807301522e8c5898369024e31b40368d630ece36446f285f921860dac5ee835c8153049c09f8c6c81170dac9e594ce80e7049c937406d80da009c0938c6d1126436c86c8d1514e101b60938c6d027e358c6c885f9004e2e8c0398b1306d237945238da70ece049c636911121861bbc1b580df1b51009e6b18767024e31b453c8d910bf2022c8e5828524420dac1bf806d03061e946d48cdd11da1a1c11d824110fe021c87795b301520024013870705fe066c0f582f6811736446b1812718da369c0a381551b5213f4476905d21b6219c045415580e6379453c81551b22358c0938c6d2de61eb469d818d21b60d4c12d4147824e31b40a388931625051e6b18d910012049c636905d06a634ec584818d21a237e40d28146824f062c58981af1b22067c0938d63219a23b443f81b726a239d41c588731d99067e0c58b13036e2e8c73a8faf1fdd062e0db819f1b2239d497d8c07069206f4538818b062506f60db8e750716364497d8c070692001c0cf8e2d14f243ac76782591c0e04340168d3b2652358c7cf95c6836f36440de8d63036e0dc46038073071638b47a693291c0e34ea0dec1b706e25c7460341b780e60e2c7168d9116260d9c53c8395104a3fa48668d6302aa3a8482f8b0882ab0ed472d97731d3a0a14910823b04822772039c89314f201cc033c2fb00cd01ce681889318da17ac5d1977306ca0bbc0c9925523f21c441b591db072634ec4178072827f41745844127a6a2301c8318d3b027e06bc6c8812720ea4bfc476887f024e301c1c5946d05de00245d1820f02aa371a09fc1af1b220e2c1b28ba320c634ec9a88125180e019c51e8009173204f40c19077027d06be1b88fee833b293c04341278be217e473a92091ac5037e3d680bf86a60842045c10d1b95016ea498c7a806b05d402d848300b605d4002803480b7016c62386931899016e626805b2c7a1a1c02f405b82ea016c83983d880b705d40458c4d017e022c626817500b6120c02f405b849e195c18e805b02e902fe9428bb48117022c3498c46811705d42448175000a31340458c4b0dde1b240838c271fc21edc343805f2c7a2e0ca9f8c448117037c45d8c2702ea001405f8ab92606090ca228127166a0c245c1808a824f05d40028c4d046a090c7138b34817f05d40028c4d0da6049c622810709be01cc981881b046a090c59a8b832a2a02fc39040df82ea00146268c270da6067455c8127020e04ac06f419d82ea001462686d31f8212240834175989e05140ba8b350d2e311c76e82350eaa1b7c318869d1c421a2c6138c4d07b6017c0c4884b157105d61c08697188d05868998162828f09b46d38da91ac652d45ac414384520b2a09dc2ef05ea2d9a08ec87303ce00ca074c1450efe073201ec371007a1ed45cb40e58c621b7c06e879922e61eb40ce819b29aa36f4670861081a71b7c1cb81ae815b0a14370808d86ba294435882e71a790026004907301a603a400480e5015a02340a2811d051e028c6298bf106e21b746b88b211a9204ec6bc90870dfa467c31b87772b7e0a2c2bc947082771a2c056411d823a02b4069808d028a21cc004411d81d202b40a280e50012028c5c440e98d2e02b2072c0ad028a02b434e80e92cd2023406980ad001231645fb80e5171e00f43758edd0d4256d4345823f006e050c6c040e9815a03a434b8d7c81d31a7405640e5870202b2068c3012b8a0a1489b81c906c502b6004889301a202b46bf8b91047233c436b875718b6514ca5e89b081a7224c00440d1801228f4004935101a101de4d689a500ed0346004889317f208ec11a80ad1afe33c40688d2907c60024b7786d714aa316c4398d87240e227c7f4889126aa5394043826d149e256a068c0092dde33c452a85ed20c6476c099811d1aa208ec6f8821b0afa00dc0108007297635dca5e80d2815b00245938009052202b46c482010c621b7c00480ad1b1233c452a80d1051603a40c392c701ca0fd47868d2914be3bec1b58d511aee137c2bf8e5081d302b46c480d78d0e021a068c6310dbe4504ada82cb030e597c1ae40ad80120a44051c63101ad02369a88008809f1bac378828280930f8401b400d87c61d1c111400981d20234aab808d0912013c05180d102c202340748175001204ec09581b70eae003459b8c51015a01247a78c28801b04ac1b8814716da2e1c1058407001a2dec9358b8e836f2c945db8bef05de51cc10594cc827704ec5f8417582c2028c004804f036e05d45c48c5315ba2fc469082ef0eb2078ca3e417582ea05840de868117e506f60db80d1037a17943408d22837b0dc405181470d022e2a0dbc4890119058604696a301d10346046800915fa2aec0688aad250a1a4c58140d181462a6c177800915fa1b643ab80e9009e))) (q (ReplayFast.packedGroup 6 0x22c9fb403b807602a2036c03b00d9009e01d8026809f00ec027408f8076023a055c03b015505c601d8170859700ec725411b8076046a164c03b1b3d0a4e01d8292829f00ec0a741ab807606aa07ec03b01f9021e01d8086858f00ec76c42bf80760caa15dc03b1cb50ade01d8e80856b00ec74542b38076399a158c03b1c390aae01d8de8854f00ec56942a180760ee214fc03b1a3109ee01d827a853b00ec57342998076387a14bc03b108509b601d826c852b00ec1da428d8076134a144c03b2935086601d8218850f00ec523428380760bf213fc03b1cb109de01d976484c300ec74f425b80765dca12cc03b2e6d095601d96dc84a700ec9d1424f80760a7a122c03b2a4d08f601d94c4846f00eca71422f807652ca115c03b2921089e01d8df8842b00ec535420f807628ea106c03b143d081601d8a9283fb00ec68e41f7807635ba0f5c03b1ab507a601d8c6483cf00ec63a41e38076337a0ecc03b17a9075e01d8b68839f00ec67241cd807634320e4c03b1861071e01d8d0e838700ec67d41bd807627ea0dbc03b15c906be01d8b0a835b00ec58d41a780762a9a0d2c03b1631067e01d8c72833b00ec6a24195807630320c6c03b1b35062e01d8a8c82ff00ec6b6417d80762ee20bcc03b17c5058e01d8b7882c300ec5d7415d80762e6a0aac03b1685054e01d8bac829b00ec6ce414580762ffa0a1c03b165904e601d8c0e81ef00ec56240f380762e12078c03b15f103ae01d8ab281d300ec57740d78076351a053c03b01ae009c053835321a232da06bc0a72c7a00ec05389d501ae36c2053c03b014e366a072d71b1c4d029e053837b069a4e5c3bc82d0814f00ec1488a8d181a029c01d835321b6010486c806d025237ec81d89a90a2a5bd2053c3530076029c82d8d44814f00ec6b685010afe00ec14883051c36436c08694e31de9028e8338008813b143c0044057822a057201dc03b028a015ca5c966900ea029c0728009013a1b7c0b18edd0afa028c8d640e5828a015c76e803b2972053204ec03b028a015c8fb88cd10ce02746f181610046232c7f488cf01ca520a04ec10d0139039623989b32431027604e80e5062a0d7c1cf80d081cb039401d409d80760274072c18f028a015c0b18edd0dbe483c272409d8b5a051402b8edd007652e403a86310dbe029c0e7804d013a02d43f28e2081a30c541a4872480af0394068805702c600ec0a280e901d6023636e89bb147a045c04640eb828a1b7401d8f372e1a43642f58e0d202a045c78b82cb06ba0d8c3a8874d06fa070c0e494cb1eba03cc4cd8e3881d3034401d814501d25c3486c811706ba0d8c1ce81c7062903a6068803b0f0e045c51e40d180ae00ec0a280e501a221ca072c0a71b41038e38889388077015c01d40df847e278406ec02b03be405204cd5cd2b9e1eb4800403b8d1600ea01ec6312cd2077c3d69653030237440ca80c8807700f401d8edd028a59a40b1815f014e026434e8d068133037401d8edd046a051431886df0eaa02640538b1481bb00ec1c080a70cbd00f601d8381014e1a2c06f803d0d3a2e9a01ec0df01ba00ec1c080a70d163b7411a875501c600f45608f4f185d00f60a286310dbe029c01e81f70daa341a071c0a70d3a302206fc03b0702029c3458b391dba08d40a286310dbe058c3aa932701ee04ac1ed80df01d626c407186db17a5038e09580a7028a00f4b6086db104e20a467a8cd910ce233c28240dd8d1600ec76e82350702051431886df02c6029c3aa80dd264e03dc1ed80e301bf037c59540e385de03aa06fcb3915422cf45ca8dff16e5037606e8ba705ea2cf206ec2ef05e231ba06dce9902f100ee3458697014e300401d80db1c82368206dc697290e029c0a2868b1b422e7467e8d8b0a5e1b6cab9935f00be037c07240a7814e015c074814501b6076420d863716c254946c6866881b7038c0788145014e015c06d80dd0d2e3b1406d80a70272038c2f681331ce2060c0a2805701ba050c5908a1306d6051e8fc800882871a5c34e8d608273036c053814500ae037411580e30d2e1d54a43815511361a744668ec52e22346a071c0db0d2e029c02b81450efe04ac0c691f7119a219c0ec80dd0456038c1c5935f02a6036c053814500ae076406e822b1126038e34b877f031a47dc095876101c6542428889bb280a002459f947a81c71a5c09c935e81bb1a5c62e884b007605fc5e840db828a56cc38482850c6e5ad4b5f968b00ae036c8e58a51048208ec0ae8ade81b7051486c80e281a71de406740a781b6051436f877f02c63b741c0959d258e029c06980dd00c21ebc63040dd9dba08fc0a2966902861b7c0b181871fc9034e0a181452cd21b7c0b181871dba08fc0178a01014e034c4e580dd231a39a435c81a702f903760b18145028659a436f81871dba08fc01780a701a64b1c06d867308b601040a296691dba272c1c0830929be0c440a340db828a1b7cb3486371b7e526484386fd2b32037411483c9005e062c05384d518ba036a0c5c6fd2eed0616020891082ab1a5c82e813882a71a5c51789c502aa0da40a98b7e82ab1a5c3ef8af482a717842fc8399035a27b20a6c2910b8659a412241478fa6436c0cd8b471b79050e1238edc81c71b8415b80e3057505060428008827f571c0a68a2882771724004412782760e4a030c3ed0c62) (q (ReplayFast.packedGroup 6 0x5be0b7817112ed08ee0e7906303c508860b48153032107f6080960683f3098cb0e407380e6007a0f2c69301ad076e0a1808903b107360a68fdd03ed07160a5813a8383021c34080268357082c6d941a9813a052c29c41a3834630243498c0083471a1c3408c04831312fc01f41118baa17640e140bb8c6204fc96596690dc655f432681a307da077c0b5835f06c602ec8d986b103c206a40c580091c163f3205dc7ad022202ec16240ab800a1b8c318864d07b655f411a80ab01ee041c0e487590311069605682ef1df1068e002819f832a021a0cec4732b32021a0cdc42d09cd00de21c80368333114c01b4197888200da0cac68d006d064e2d685ee8013172c00441918b9a00220c6c5cf0011062e2e88008830311fc004417f833200220bdc481001105de23e800882e31814004416f8c0e00220b5c19b001105a60c9800882cf146c00441658a3a00220a9c5eb0011052e2f48008827f145400441218ece1282006c6d70019047612384e4817702ec0c041118f5a2f02087c5dd13e5000e2ee800281ff178c57640ef8afe1b12076c4750bfe068a01cc5e30071039e2ec8da4810b02140e4403d83ae209c01e81c9029e43b201ec021007a4c0a070c1972b9902160e181b7010a060c79040bf8f5a008486c8bdf017e5c547bf893481a30da43ac81c905de26c4a3e82352dd20762054c1cf0eb2071c0eb973b10d2436ca3581c2812b58f4013408586be0dac068407f804200dc0f4808500ca01fc04a4085804207a404280a9004e011403386db029d02a604280210dae053a047c0592395021601081e901ee00dc03c80270eae02142fc86170c3200d40a783df2582019c005810702ee3d62042c079004e1d5c010828903d203dc01b814f09b60f7c9608067010a052c5038170810b00840f480f7006e30640838177015101fe0108079008a1b3c0334079804208041308007006e01e402282a100ce01fc07b808501fe3d640a740858042001c100826100f20114150806700fe0a2407b8037025a053c26d8089010a225406d94a9011e15f446c8bbb257d036e12285f9022200d2047c021000e08041308079008a0a84033807f025a00dc0a784db010a225407b808929522364b9383a519da023c6da408581ee019c0a7808905122144b3081e509460f6c0428eaf048a0adc30483af1b7501fe10582ef01d64bfcb6085f90bea184c41380f10012226c3ac905f01d101e63718215028a07a40d780790ed20dc41b3815d2d820bbc413882910262084115814f1136332c39f8235064a36fc0d54067834e082c0aa406388ce158401b405980fe381c070807f01b62fac013806500b239043728f370066018c138806706c608d41ed800904da060c9038881113e070c63181ce81c301fc02c8e410dca418c03140db80fe381c03f8e410dca0472056c4db006d01fe095805906d6390479b81db06c608d412182410476060c013807f00ce063c004802f01b602b4032937b0d02021c527800904da073c0e281fc81b74d4403fc0591c821b94031807f1aa643aa03fc1db0486009c11d82411e6e39a4770809280c70b640fc4059850a016472f803300fe018c70b802681a307240e18ea1036d018e14280591cbe0c4c32180630632056c0b5828100fe02543408037010e34945148e9902de10546ec815280b3016401b807f1c2e025634c802680b30344593802700b2024e340808680b3024c1ad80d1012a0b7c03f80db00b10256372809509e64e840e940db818a1c0c75d405986d60a1403280d1164e009c1ad807f04ea024c1c288fd147a31a41548d1303a601647ff40d19c820a14032828106b60b7c03f827501260dac372892b004e03442798f5d09e20e148bc972701c2021c06d8c690dd6344c7ff40dba6d619cc22f841501b503863b2810e81a31cc411582750dd633dc84d85f10e6e1e6406885cd0b960f5470540d1801217d41228367035d024e72081ef012647340f780931c824d4407640938126390406881ef0dca0d241c48725038205ea068c09303de3904372822101c2059c15c835b01a1024e07781ef1c821b94b4390cf1bbe088480580e101ce048415c826706b6090c18a87250126416c0b48007027e054e5058164824b1bac75d40ef83de39040778930815f09cc01b40a98456238444c92a32952053a053c1910011019603280a717d602a2053c1cd014e0194054814b02fe067c09281a5031a5d0c0574125831a0194054818b071a177c053819f006e001c2c284db032a0dc472840bd8d26009a057ce07032902a6054857d052206940a98065014e067c0e6818d015e001c0ca92fb017a094a054c291034a029c0cf8153039a179c0c6820b015200dc057c065014e067c20f802705de1a6a054c0a7033e0d9403283ab09b61d5c057802706e206c40ca406580ca08dc03286c7031601e415d4065833a029c0cf8065034a3af441380a9032a5d540c640a9833a1d640538065052e0aac0cf81a5063a0634750836b2dd6000c0bf40658152054c0328009033a1d64053819f024a47e41b5944a824b06742f181cc8153019400480a70316019a032c19d015216b4129818d0a061d64053819f024a0694032947f1d4104969a8818d0eb2029c0cf819506e23a845cc81a503060a4451e835f027a36f415481252a1d02a615d82370d8e062c03c408b8bfe) (ReplayFast.packedGroup 6 0xfc019970c807f023400781c1017618c40438f3700160a84981893f033e037401f92190dd602aa01fc3070d6200fa046c00f038218c405d8f37034e05742fa807702aa4bec0a1893f2dd101de010815f21b101d64f0814280e303d4013400f80ca3cdc115800b00ee0a840078a4f1ba6009c58482870c5601c418c831300ea3a6431d823304ea49fc37593a680eb553cb93407180ca3cdc0078dd3004e18ac1438a4f0eee01dc15082351c1a01c41ed8011027e532c07a841b0b3e11b2008d03b00ea280cb03400f80ee0a8479b800b010e02340cf8011001e40ec0ef80dd047e041408089e112aa377cbb6408d80ca08ac584828700fb231c0e588da80ef3cdc01087ad00ee009c04980210f5a01dc07083a5017d01de00592a10326003c81d816b03bd00ce00581930175009607c80648017009403b800a804b00cc03b8025025a07ea03bc077025a3abc3248025091214340ca9497010d01de09696d10f36166c012864f12ae442a03ac029207a08a46e69606804b107c54484890b2e41c4012807520ba0a8203ac36f0b2e41c42448027010e18a4012825b0a1a01c41ed95de80e308ac6e740619b9a581c1b14057802a1b7c00c40558046137c06b402f802a002400c86df052100664498015005e18c400d9351011a002400c8365147a079c10080610c990066038801900fa1d642eb808d003601540f386d511b621f401780150d0e021caac8a3d011608fc10f817480ab006c046829f00364d4402b8139001209fc038801900fa175c3ac80550119015e00d800904fe01c400c807d0bae054202aca3d046a2072017c009052100b670183b08037002403a40198bda3cdc00a9559169a476c0d8841f02660fbc11f802114e9005602b8071005a0244449808d004e1b643ab80092dda08d400a807d0a0601dc13f802f1fee09d41ae836306d6060c8018d370bea07a200ac02d025e0c54b768055071e006c00a80190bda095c0b9857080af00b400d80150032024444980090522009c046879b0dba02dcb76812f071e15c402b96fb00aa0c541178183019205cc12b40c98db21d5c127802f1a6d02de00482910f36015c00482910dba1e6c016801b002a00640488893011a009c36c87572dda0e3c2b8906304fe08d4b7d81ff030600bc3ca80b7105e140c1cd8106805f0d9401740b78f2a2384417881b110a22641cd82a30b6e07a40e4848d203500b600482911e6e0324038802d016d032651e80090522224c36e827f0122023401386d90eae3cac1ae836b1956009c017c69303cd00b6014802d0c7e00ba05bc249147902460958009052204440f68090805f00bc14586670d86132c01f405782d2015c8588f3701c60d8a051c03f22c10236449808c812305a404e81310bda05a402b90b11e0242b2046c009052202443d7935100120232048c00902aa05740488071231217d403e935102860dc45cc8183147a04f41af8dbd03c2045ca6a8689056a09547bd409180120a4436e86df0012009c349816080fb002403e8075852201d403bc077038101f606b807d01031a1c043407d80ee035c004816300e20a4401186370bea0bc403e8893054e041c18492ff03c605e426f8edb0ef21d4c0c485c11ef501f603b8009052218dc03880230bea04ac0b18f370d7a1b0c375827500fa224c153407d81ae0bc436a807d0e722c243d088ed10263f6c14d407d81ae0bc436a8ff7056608d44a3407780120744148407182d23cdc0a98009052201dc0388181044206342688e3680ef56fc1b1407182a600241488057216201c4b7e8f67005d01c60a98071044207c489d407180120a44038815300ae42c403b807d12be00bc8d983630146059435d92cb0ad501f6b7d96ec80ef03240f7835e80e3085c10e405782ce05ec0c6403b822a034c5254009807605a40b8803b02a605a4038809121ce05bc0048221031a02dc120400980ee0dac01d816902a601c404890e728622c9c0138057053a0194239808128164f34a3c8935010e05dc264800901461d3c3a8825f25ce19e203bc03b028d01c601d815302d21ebc3ce835f164e009c02b829d0076054c0b4836b00e20a0415681d303aa1c940f7807d0442063489d816702ca01da03ec06508e651e404387790e6a550c24280a300ef048c814407182d20d8a02bc03b02d2488201dc03b244200ec0b88b27004e019414e811100e200ec102814d038e17d423a9475010e015c09c836304ea0a048d588b1110a5bbc0e680771369015e0e384750bea2c9c013862b0eae1da402b874925720d7c442836b11e6562a038c03b164e009c03880650dde01f40e1847501da1a9c0f588ad20c6228c43482b1004638ec93681f280fb01943778b27004e17d41b1827523f6426a038d2210077094c01d814d164e02f202bc1c708ea22bc090850303ee418c06b403ba6a2094c0c7818300fa5bbc01d887300ae472a01dc5d50bea019401d807111da21fca9690ef048a08ea038cb27004e18ac2fa93552a8a562c0f381c706d60d740108275043601c406b425383063904088825303860724130935103b109861b88b9926f608ea129c253011e0192129cb27004e044402c862b048a220c4548a7d0341091623a920327f63fc40f59063004509060b381652dde097a004c1530122439c0b7818d1e3200220b7c13f02de00220b8c05906bd)))) (q (q (ReplayFast.packedGroup 6 0x1bbc0178025036e000c017822b005a1d640328011054204dc45d88ed0032003c13f87210402209c01281bd039e515c093931706e6081c00d402d83c600960328025020e000c146801102c60bcc01780e9058e08ac184810b00aa27da012c025000600bc3ac80650456004400782a1026e23b401688bf0ece4804079402d804a019400c8003005e1bbc115875900220a8409b88ed27ba3f84454836b06ba09fc18482751c0600b435480390c4e050c3bc83b0804b019400c8003005e1bbc3ac822b0022003c15080350ece49f41b5835d04ea3f8445486ef0eb2596c3768027010e58f40aa827f0071008e25e80d51401006e3b387a10c0201ec42d819a8007002400c801b04560a8400180271612008c01881c902aa03dc1f182390d022aa40ce80248063006400d82a10456000c58488e110da009c011803303ae00c411a800f01e614046218222806300641f18681010e009429180f517420b2a011c1e302c6041c03480e88007006c15080190006058c08380e90592008c177803b0416370404f8b231b720ea46d9400380360a8411580190eb2226c43888ed006207240f4800f006a1d9c280857f1dbe17e456190cd00063aac2a884e106ee0de4060403185421d6479b8031007708ac3ca881b1136209cb60944b21da0bbc1b5814f007603ac01ec3491a0100ee53e884c803300ec14c825b08aa006436d81630063057400d800f034e03cc2fc807702aa019c97d93291e9a050a00cc03b0532096c0e181d703c608dc31884550d8e00c42fa8019032600fc8f6932707da07247d7892103b100c601d823704b618c422a82990062054c04b957d03be029cb5b4031807608dc12d863105324c9c1ed803d10ce003c018403f8386001c01081d90392053c203800f039d00ee01d8e41001100ee0048263052900a60148010806f004401f403183c604ac0899319039d00ae0cb80371c9100a6170837b14f6573416883472b9e397c3bc97170681005e86c8009801208ac02280270eae0044372805929f600ac03286cb002e00a41ae835f04fa060c0bf8031035e07a401183670f2a200401d8319062604340dd808306920af406c8144807709d40328cf70dd61b2c11a8e5f004a3aec024403180b20d7c0bf818306ba09f413a802700ca53ec004822b00960134018810d063208d472f803b06ce33dc09282be8077041c01a811f039100c6013862b0d961d5c115803b1e4200d408d87670bf214044a8801f113a21944bc8a1110de1ec410182090dee1be42a9831f01f600c2026c05906be05aca7d813f1a4a26a40e0404b80b20d7c0b58065004e012c09f8059004e3494a7d89a90125012e00480e901ee03c402583192dd204349d880ea809708d408f81b6805304b4008805906ba0a0400b835f02d659cc0a5809d001600ac29e83191286397c0e2856b098613443984017802201641ae82750052060c02280270056019431580090456005c0308367036e0684458888526ce3fc402640178022016400b835d04ea00a40c18045004e00ac0328075004e1d5c36580091e9a021200bc0290306005c015806500220114b93804b00b501d636580e680b701641ae8275004e1b2c3ab80090456039c46d8cf710fa1bd40458087039e4f5c07a404b802201641ae82750052060c02280270056019431580090096016c030c22b03920684458888526ce3fc4030800b020d016e115836706e206bc9bd8b99009b018400580e8809703ac1b3817c807703a40838f21004500a60b88010802f004402c835f0dd600ac032801100b253ec0228027001208ac0c1803b2c0e00a400b810906ba09d467b86811d6621ec0438061042603d201dc0b1018a060c015801100b2002433196071f221bac015806500220164a7d8045004e0024115835d04ea0a0467b8d25117221ec030402b811e0046004801100ea48840158e0500760404028804a807700440159137050a01d4a4991cb0dc202e418a832d1fb2458439a8ece8057004403a802b00760c52025d221050a524ca0086e1017204540ee8a4b014a12f201dd221050a524c37080b90202012c01d402b802201d4910828529261b8405c8009009a005c015816b013602d4051404d850a472c19686e1019e0454026805a80eb01d48d9800900220a14370833900220a1416c4075a3960042030c03506ce03c202bc0450179004602280270d26011411380270eae002411581ad03ce0d9c46388a500220194703827b0f4e481a008c045044e0024013875703ce06b409c83711d420532007c00f00ae0a42007c00f002200fc040805385a204e41a9806c807f0044043800f1e6e08ac150827f061200b401f8681004e18c436f805300c224fc1288f611155018600580d70eb2079c0b0827f02720a7ca3e403f80220202016c08700ca08f412c870b1b9201f2008c0110c5e5cac719813f00c200b436f80530516087a016c00f002218bc719972b027e01843bb802c8023003c115800b004e2c2410c801105421a4c01f401180ea293c3bb8f3700221d4c31d8e9921b5004628c813f0022436203ac00f0432002c5848a4f0eee18dc7198753027e018413a966305160d4c79b822b054209fc046815528fa01d2046c22b05423fdc11a8eac807f05840f38033847226c2007c00f00661ddcacc8ba10c6e421c3a98007045a0b02019c00f0382) (q (ReplayFast.packedGroup 6 0xc0028011001e0084003835706260c540288489023200243ea816d01622eacb40878b00c636f43cc874f24c64cda004c00306ae0024015800306ae003c722400980060d5c007819703323e52002c00306ae0c4c18a80510042001c27a8fc90f5200142418a510012598c03581bf1d2d00468398002801f000c1ab80030586000c189831500a2008400397271e6e003c3b88429016a1f5403794de801f461c8ef970929ae031463b8dd480170c540ac815720ae02ca004c3130042001c0f081b48007000c0048beb001e005c001812d001200bc20f800b003217c41178013029602740a081a908e60f5c1ed8173002206bc0e1808915521b6c03c8db2802300440078017000604b40058009003208bc0d4817302820f6c017814b013a0f5c20f85f9039e03f407880ad03564bd2008c019000604b400880148033003c0048011005e0a841158003083e002c00c836b06be060c00d807f039207a407b88d9011229140dc401b801e00240178003083e06c4005837103b205140758293034900660078009005e000c00581b11a26107c3d288f511e620bc44c8019055e01fa00cc009005e0044150822b0006107c005839503d2236430f400f801200bc00181b10016003c00f4017a0b6000a00ac0db03d1002600a80190012008c0138757002208ac150801706d6006c28485ff279634da00dc01b0032004415080270eae002411587951036000c00580f301fa4ad200bc019002d0026008800904b5008e03880030b4a04b40d4401b8022002400a8011004e072400882a104561b5c001800b006a1d5c0f4801b0006169446d887d0022002c01a812d011606a200fc011034e05540ae92fb0285006e05680ae803300440044017802e096c00882a10456009c3ab80030016236c7f48019006a43340f440198456096c01387572895005e12d8011004e1d5c0aa81a71d420572009c09d0389004682e8002801f007c0ae400d818641ba001c00d0036019437780170eb2004c00180110032003c011802501e61d9c2fc911121b604345084025804600bc008800f001a006c03286ef002e1d64009801905e20094b3081b701e2137c0774025801a1bbc00c88bb11da1c8427e84df039d008e001802f001a005c3ac801102ba06bc07281c2803f17e4079401b805e005c3ac80130022003438b8003001e436411a801f0152008c00d8e2701e5006e00f800321b604341708013002200642808ef506d2006c0a140238022003471382ca8037007c00190db021a4364008800f001a0d4c79b802100320da40ae82cb003601b200fc00321b6043486c8011001e00341a982e11e6e004c010801901d603c411881af00da007c00dc10f003628443cb9663009d006e36f818721e5005e0018021005e03a40088163001a1c5c0f28081004e353405081e305920d4c86c8db9046a389a009c02f0455004602b800d80220c4c0068011000600847208f3701ba004c11f82471279004e006800300221eb410880270126000c3d680131d6200847bf89268027000c720801306f60262009c0030042390400995cf021a037c00187ad0032083410a82f9021e083a009c0031c82003a006c00306a60034017828304d600340178283244a009c18a810d062608d4014813900da035c75c8a4f00ca07dc28080ff038d00461a98002801b035c0e385e30eb20814001801911c221b4008800d029a004c00b80270a4e58740fb95f30045005e009800d0006090cae64013801a00440668139002607dc3b480d7038e178c3ac8019001a0044370814d11b621f4b0e86370eee274409f87528027003406b87590032071c2f188e110da000c280849f03f2088c04a400d800600440b0800d00a61b7c010820526964b1c11f8184801b000c06b87590032071c2f188e110da231c45280270472127c0064011838e019406b8011004e1e4c11a90d90005004606b87590032071c2f180030022004c0b0801b109a3fdc0d682350635004e121801680230ba4008836b0025006e13a835d06d60042009c00300420d4c02096db023a4362008c0030042019406b81c70bc61d6400c889b11da004431780130dd654dc0fb90cd0299004e06b81c70bc61d64001801924fa1d043b4927f027209d453d4011810e0964915400380120064001802f0456004406b81ad02c2079c1b38759056a51f4801879502720dac40d803c8023004c08382f5005e03a41b3822b000600440b180430036021c2d8834902f1006e00d802f0456000c009810701d20d9c0088163005a0c2417a8025046a2074163810a805b00640138b090065004e001801b005e08ac3ac801301ee09dc00882a1034e207434382350472021c01380258dbe4d2a009c01b005e000c00c80130eb208ac008803702aa0a84184827f006a1a1cb9d8795010e21a440d8025021a00b418c40258eb2236c43e808b0a0201cc00f852b07b600941b5835d06be09d40b58ff713b208e401340258eb2226c4768795103604d4012802d846a332c068402586260c64a9c815b1d7e009a009c759005e08ac00c80251e6e564c1b5835f0306006c1ae828b0006004413f802f045600641b3875928fa1e5440086870376021c0ed80072dd227841a480132029009608683670eb200bc11580030032004418c831504fe08d41a4881d20060dc40a1401b803600940e4401b80ca) (ReplayFast.packedGroup 4 0xd64005865704ba000400395a90e1a089400e40118006195c00885a90006002c00383591faa1c4c00b84c50d6213440094011800600442d480030016195c12e8001000e0d6400cc2250cb63e2a008c0030016195c12e8001001a3f5400b80110cb63e8c30b8fa48023000c1ac800b000e00647c580111e250066005865704ba196c00040139f125d447c3401183de0e22006c5a90005002e00180c700260044b2282e7000a16a4a688019001a002c081800308560f44afb81b302750076000801d23de151c73b400b8006004400295570b52030c00982df1b7a0064005800d062a04a4086816b09125344a0f82e7018e007c3c6401b800e006a00fc05f000e1e5c3cc866700421d3c09d95f7003d008602f800717ea007e3f7801b84de22743484019808e000a008c003000e00240088ddf1e160014a0f85a929a23e1c5ad80130186001c0068f890c2e005c2a385451d963e0482b95fd2bee062a00bc05f0d0e356200ac00329a20012009c0030186002418a8dbd20e607f2004c1490005001e0018009000e5344001800906d61dd4967833e801f5a8c0034009800600142d4800306260c54028836b06ba08a41af8101000a3cdc004891112fa541c3c6400980060dac1af8e6120ae40741ae81b51faa08b40d1800104d23b22002c003008e))) (q (ReplayFast.packedGroup 3 0x54006801300be001400580070002002424485a91f0e00442bf8f69020e0bd469f400180060054006801300160974000805d000a2ff4125824d2aae36540038c5f05ea3da49e195ef19163f641868fcf06120a947c28f8b0c22032c785828f1ec612c49dc82791f11004e0028b5b0005004600393c31f9e557a006c00500062d6c00186570016001c008800d06b23f5400987130d62134426787d08027000c00683590016195c12e8001000e006400186570022003400995f706b2002c003801d20ae1c347798f831f1216bc0c581910e9e103a00ec011001a002c32b825d0002196c00bced31f4a151c7d140138006) (q (ReplayFast.packedGroup 1 0x2c24480090b5253443868f370d620e24836871303ea0c4c18a8dcd207a043408c8e9904ca017c00b801b2cc624448b940018626000c002941f0006) (ReplayFast.packedGroup 0 0x183570006003c0018005283e000c0008005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37563 : (runProg 6 (evenMask 217) (s37563,get4 s37563 0) p37563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h84 h90 h93 h94 h102 h112 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z4554,Z761,Z761⟩,⟨(R Z1763 u102 102),Z5494,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2418 63),Z6788,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3737,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1054 93),Z4702,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1914,(R Z5658 u102 102),Z1914,Z1914⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6939,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4062,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5032,Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R Z5740 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2855,Z7417,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z598 76),Z4422,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1584,Z5280,Z1584,Z1584⟩,⟨Z2244,Z5829,Z2244,Z2244⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7734 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),Z4590,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1808,Z5595,Z1808,Z1808⟩,⟨(R Z2478 u64 64),Z6813,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z3776,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1946,Z5676,Z1946,Z1946⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7069,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨(R u90 Z476 90),Z4102,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1358,(R Z5211 u102 102),Z1358,Z1358⟩,⟨Z2136,Z5762,Z2136,Z2136⟩,⟨(R Z2902 u64 64),Z7498,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z653,Z4450,Z653,Z653⟩,⟨Z1639,Z5300,Z1639,Z1639⟩,⟨(R u76 Z2278 76),Z5854,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7763 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z907 90),(R Z4624 u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u52 Z1828 52),Z5615,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2556,(R Z6839 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z329 71),Z3832,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z4986,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5695,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2769 u125 125),Z7216,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z519,Z4215,Z519,Z519⟩,⟨(R Z1390 u89 89),Z5244,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2189,Z5781,Z2189,Z2189⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z680,(R Z4487 u112 112),Z680,Z680⟩,⟨(R u1 Z1668 1),Z5446,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2332,Z6305,Z2332,Z2332⟩,⟨Z3355,Z7822,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z971 20),(R Z4659 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1855,(R Z5634 u112 112),Z1855,Z1855⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5007 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2045,(R (R Z5718 u102 102) u112 112),Z2045,Z2045⟩,⟨(R u126 Z2807 126),Z7274,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4319,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5262 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2223,Z5804,Z2223,Z2223⟩,⟨(R u57 Z3021 57),Z7627,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4518 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5469,Z1726,Z1726⟩,⟨(R u62 Z2364 62),Z6744,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z773,(R Z4564 u112 112),Z773,Z773⟩,⟨Z1787,Z5500,Z1787,Z1787⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6796 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩⟩,⟨⟨Z267,Z3750,Z267,Z267⟩,⟨(R u93 Z1064 93),Z4714,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1922 u102 102),Z5663,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u52 Z2674 52),Z6970,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4074,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1230 u84 84),(R Z5039 u112 112),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5745 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2864,Z7437,Z2864,Z2864⟩⟩,⟨⟨(R Z623 u29 29),(R Z4427 u102 102),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1604 u127 127),Z5286,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨(R Z3120 u122 122),(R Z7738 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4598,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,(R Z5600 u102 102),Z1816,Z1816⟩,⟨(R u57 Z2509 57),(R Z6819 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3801,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R Z2741 u61 61),(R Z7130 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4111,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1366 u28 28),Z5216,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2159,Z5766,Z2159,Z2159⟩,⟨Z2920,Z7547,Z2920,Z2920⟩⟩,⟨⟨Z658,Z4458,Z658,Z658⟩,⟨Z1649,Z5305,Z1649,Z1649⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3301 126),Z7779,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),Z4635,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1832 52),Z5620,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2596,(R Z6843 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z333 71),Z3854,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),Z4992,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5700,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2774 62),(R Z7238 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4223,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5249,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2197,Z5790,Z2197,Z2197⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,Z4492,Z687,Z687⟩,⟨(R u65 Z1692 65),Z5450,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2342 u125 125),Z6529,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7833,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4667 u112 112),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1866,Z5639,Z1866,Z1866⟩,⟨Z2657,Z6869,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5013,Z1182,Z1182⟩,⟨Z2053,(R Z5726 u102 102),Z2053,Z2053⟩,⟨(R Z2821 u102 102),Z7294,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u76 Z585 76),Z4335,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1520 62),(R Z5266 u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7688 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4526 u102 102) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,Z5476,Z1736,Z1736⟩,⟨(R u126 Z2380 126),(R Z6754 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z782,Z4571,Z782,Z782⟩,⟨Z1792,(R Z5587 u102 102),Z1792,Z1792⟩,⟨(R (R Z2452 u112 112) u127 127),Z6803,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩⟩,⟨⟨Z271,Z3757,Z271,Z271⟩,⟨Z1078,Z4723,Z1078,Z1078⟩,⟨Z1934,Z5667,Z1934,Z1934⟩,⟨(R u52 Z2678 52),(R Z6995 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R Z462 u12 12),Z4082,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 Z1328 90),Z5044,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2117 121),Z5753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2875 u127 127),(R Z7449 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z632,Z4435,Z632,Z632⟩,⟨Z1620,Z5290,Z1620,Z1620⟩,⟨Z2259,(R Z5841 u112 112),Z2259,Z2259⟩,⟨(R u62 Z3192 62),(R Z7743 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4604,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z5606 u102 102),Z1820,Z1820⟩,⟨(R u121 Z2538 121),Z6828,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3808,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1115,Z4961,Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5685,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2746,Z7154,Z2746,Z2746⟩⟩,⟨⟨Z484,Z4202,Z484,Z484⟩,⟨Z1376,(R Z5236 u102 102),Z1376,Z1376⟩,⟨Z2173,(R Z5771 u112 112),Z2173,Z2173⟩,⟨(R Z2927 u116 116),(R Z7568 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z669,(R Z4470 u102 102),Z669,Z669⟩,⟨(R Z1653 u94 94),Z5431,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2316 u61 61),Z5869,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,Z7791,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z4642,Z954,Z954⟩,⟨Z1836,(R Z5625 u112 112),Z1836,Z1836⟩,⟨(R (R Z2610 u116 116) u122 122),Z6849,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z4997,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5708 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2783 62),(R Z7254 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z535,Z4235,Z535,Z535⟩,⟨(R u76 Z1430 76),Z5253,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2210,Z5794,Z2210,Z2210⟩,⟨(R u121 Z2961 121),Z7605,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4501,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5458 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2347 u125 125),Z6724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7845,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z194,Z3718,Z194,Z194⟩,⟨(R u52 (R u20 Z986 20) 52),Z4682,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R Z1870 u116 116),Z5645,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2661 u116 116),Z6902,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1195 20),Z5021,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2062,(R Z5730 u102 102),Z2062,Z2062⟩,⟨(R u63 Z2830 63),Z7346,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4342 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 Z1560 63),Z5271,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2236,(R Z5817 u112 112),Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z7711,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4532 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,Z5482,Z1752,Z1752⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z790 76),Z4579,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1797,(R Z5591 u112 112),Z1797,Z1797⟩,⟨Z2463,(R Z6808 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨Z1939,Z5672,Z1939,Z1939⟩,⟨(R u52 (R u20 Z2682 20) 52),Z7023,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4091,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5052,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u52 Z2884 52),Z7458,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4443 u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5295 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2271,(R Z5847 u112 112),Z2271,Z2271⟩,⟨(R u126 Z3202 126),(R Z7751 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z877 20),Z4615,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u52 Z1824 52),Z5611,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2547 121),Z6834,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3826,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),Z4982,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5690 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z7189,Z2761,Z2761⟩⟩,⟨⟨Z512,(R Z4210 u102 102),Z512,Z512⟩,⟨Z1386,(R Z5240 u112 112),Z1386,Z1386⟩,⟨(R Z2185 u122 122),Z5776,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2933 57),Z7585,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z676,Z4480,Z676,Z676⟩,⟨(R Z1658 u94 94),Z5441,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2321 u61 61),(R Z6061 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7808,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3679,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z4651 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,Z5629,Z1846,Z1846⟩,⟨(R u52 Z2619 52),Z6858,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5002 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z5712 u102 102),Z2038,Z2038⟩,⟨(R u62 Z2790 62),Z7265,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z574 76),Z4243,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u76 Z1439 76),(R Z5258 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2219,(R Z5799 u112 112),Z2219,Z2219⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7617,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4506,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z5465,Z1706,Z1706⟩,⟨(R u62 Z2356 62),(R Z6738 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4688,Z1046,Z1046⟩,⟨Z1894,(R Z5654 u102 102),Z1894,Z1894⟩,⟨Z2665,Z6911,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z3927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z5027,Z1210,Z1210⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5735 u102 102) u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z2840 63),Z7398,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4351,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1572 63),Z5275,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2240,Z5823,Z2240,Z2240⟩,⟨(R u121 Z3059 121),Z7723,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4543 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u102 102),Z5486,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 Z2407 63),Z6780,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z762,Z4556,Z762,Z762⟩,⟨(R Z1764 u102 102),Z5495,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2423,Z6789,Z2423,Z2423⟩⟩,⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1056,Z4703,Z1056,Z1056⟩,⟨(R Z1919 u102 102),(R Z5659 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 Z2671 52),Z6955,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4063,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,Z5033,Z1224,Z1224⟩,⟨(R u57 Z2089 57),(R Z5741 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2857,Z7419,Z2857,Z2857⟩⟩,⟨⟨Z599,Z4423,Z599,Z599⟩,⟨Z1585,Z5282,Z1585,Z1585⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z3107,(R Z7735 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z4594 u112 112),Z811,Z811⟩,⟨Z1813,Z5596,Z1813,Z1813⟩,⟨(R Z2479 u64 64),Z6814,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1102,Z4933,Z1102,Z1102⟩,⟨Z1948,Z5677,Z1948,Z1948⟩,⟨Z2719,Z7096,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z477 76),Z4103,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1362 u28 28),Z5212,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2145,Z5763,Z2145,Z2145⟩,⟨Z2912,Z7500,Z2912,Z2912⟩⟩,⟨⟨Z654,Z4451,Z654,Z654⟩,⟨Z1640,Z5301,Z1640,Z1640⟩,⟨Z2282,Z5855,Z2282,Z2282⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7765 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z908 90),Z4627,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1829,Z5617,Z1829,Z1829⟩,⟨Z2560,(R Z6840 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),Z4988,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5696,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2770 u125 125),(R Z7217 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z520 76),Z4218,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1391 u89 89),Z5245,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2191,Z5783,Z2191,Z2191⟩,⟨(R u57 Z2940 57),(R Z7591 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z682,(R Z4488 u112 112),Z682,Z682⟩,⟨(R u1 Z1669 1),(R Z5447 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2334,(R Z6409 u28 28),Z2334,Z2334⟩,⟨Z3359,Z7823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z973 20),(R Z4662 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1857,(R Z5635 u112 112),Z1857,Z1857⟩,⟨Z2652,Z6865,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5009 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z5720 u102 102),Z2047,Z2047⟩,⟨(R u126 Z2809 126),Z7278,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4322,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5263 u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R u57 Z3022 57),(R Z7643 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4519 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨(R u62 Z2365 62),Z6745,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,Z4566,Z774,Z774⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨(R Z2449 u112 112),Z6799,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z268,Z3753,Z268,Z268⟩,⟨(R u93 Z1067 93),Z4715,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1925,Z5664,Z1925,Z1925⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6976,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R Z436 u89 89),Z4075,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1231 u84 84),(R Z5040 u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2099 57),(R Z5747 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2872 u127 127),(R Z7444 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z626,Z4430,Z626,Z626⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨Z2253,(R Z5838 u112 112),Z2253,Z2253⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7740 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4599,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,(R (R Z5601 u102 102) u112 112),Z1817,Z1817⟩,⟨(R u57 Z2512 57),Z6821,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,Z4954,Z1109,Z1109⟩,⟨(R u7 Z1981 7),Z5682,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2743 u61 61),(R Z7133 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u76 Z481 76),Z4114,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,Z5217,Z1372,Z1372⟩,⟨Z2161,(R Z5768 u112 112),Z2161,Z2161⟩,⟨Z2924,Z7548,Z2924,Z2924⟩⟩,⟨⟨Z663,Z4459,Z663,Z663⟩,⟨Z1650,Z5307,Z1650,Z1650⟩,⟨(R Z2289 u112 112),Z5863,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 Z3303 126),Z7782,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z919 20),Z4638,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1833,Z5621,Z1833,Z1833⟩,⟨Z2605,(R Z6844 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨(R u7 Z1143 7),Z4993,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5702,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2777 62),(R Z7248 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4227 u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 Z1424 90),Z5250,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2198,Z5791,Z2198,Z2198⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7596 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z689,Z4494,Z689,Z689⟩,⟨(R u65 Z1694 65),Z5451,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2344 u125 125),Z6718,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7834,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3712,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4668 u112 112),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1867 u116 116),Z5640,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2658,Z6874,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u20 Z1187 20),(R Z5014 u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2054,(R Z5727 u102 102),Z2054,Z2054⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z586 76),Z4337,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,Z5268,Z1553,Z1553⟩,⟨Z2232,Z5811,Z2232,Z2232⟩,⟨(R u57 Z3032 57),(R Z7692 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4527 u102 102) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z5478,Z1740,Z1740⟩,⟨(R u126 Z2384 126),Z6756,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z4574,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1793,Z5588,Z1793,Z1793⟩,⟨Z2458,Z6805,Z2458,Z2458⟩⟩,⟨⟨Z285,Z3758,Z285,Z285⟩,⟨Z1079,Z4724,Z1079,Z1079⟩,⟨Z1935,Z5668,Z1935,Z1935⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6997 u28 28),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4083,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5045,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R Z5754 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2876 u127 127),(R Z7452 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u93 Z635 93),Z4438,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5292 u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2264 u12 12),(R Z5843 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3193 62),(R Z7744 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z859 u89 89),Z4607,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u52 Z1821 52),Z5608,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2541 121),(R Z6829 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3809,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z4964,Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5687 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2755,Z7155,Z2755,Z2755⟩⟩,⟨⟨(R u90 Z485 90),Z4203,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1377,Z5237,Z1377,Z1377⟩,⟨Z2177,(R Z5772 u112 112),Z2177,Z2177⟩,⟨Z2928,Z7571,Z2928,Z2928⟩⟩,⟨⟨Z673,Z4474,Z673,Z673⟩,⟨(R Z1654 u94 94),Z5433,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2318 u61 61),Z6041,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,Z7798,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4643,Z958,Z958⟩,⟨(R u52 Z1837 52),Z5626,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2611 u122 122),Z6853,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z4998,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,(R Z5709 u102 102),Z2024,Z2024⟩,⟨(R u62 Z2786 62),(R Z7256 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z538,Z4239,Z538,Z538⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5254,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2212,(R Z5796 u112 112),Z2212,Z2212⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7612,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z702 u94 94),Z4502,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5459 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2348,Z6726,Z2348,Z2348⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4683,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R Z2662 u116 116),(R Z6907 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1197,(R Z5022 u112 112),Z1197,Z1197⟩,⟨Z2075,(R (R Z5732 u102 102) u112 112),Z2075,Z2075⟩,⟨(R u63 Z2834 63),(R Z7353 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4343 u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u63 Z1562 63),Z5272,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2237,(R Z5818 u112 112),Z2237,Z2237⟩,⟨(R u121 Z3047 121),Z7713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4535 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,Z5483,Z1753,Z1753⟩,⟨Z2402,Z6772,Z2402,Z2402⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),Z4582,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨Z2472,Z6810,Z2472,Z2472⟩⟩,⟨⟨(R Z295 u102 102),Z3763,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1098,Z4929,Z1098,Z1098⟩,⟨Z1940,(R Z5673 u112 112),Z1940,Z1940⟩,⟨(R u52 Z2683 52),Z7024,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u76 Z470 76),Z4092,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5054,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2885 52),Z7490,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u93 Z644 93),Z4446,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5296 u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u76 Z2272 76),(R Z5848 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3207 126),(R Z7753 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z895 90),Z4616,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z6835,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3827,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1127 u94 94),Z4983,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5691 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,(R Z7192 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R Z514 u12 12),(R Z4211 u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,Z5241,Z1387,Z1387⟩,⟨(R Z2186 u122 122),Z5777,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2935 57),Z7587,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z677,Z4482,Z677,Z677⟩,⟨Z1659,(R Z5443 u102 102),Z1659,Z1659⟩,⟨Z2323,Z6089,Z2323,Z2323⟩,⟨Z3351,Z7812,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z4654 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,Z5630,Z1848,Z1848⟩,⟨(R u52 Z2620 52),Z6859,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3873,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5004 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5713 u102 102),Z2041,Z2041⟩,⟨(R u62 Z2792 62),Z7266,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z575 76),Z4246,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1487 93),(R Z5259 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2220,(R Z5800 u112 112),Z2220,Z2220⟩,⟨Z3018,Z7622,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z710 7),Z4508,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5466 u112 112),Z1712,Z1712⟩,⟨(R u62 Z2358 62),Z6740,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3732,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),Z4695,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1897,(R Z5655 u102 102),Z1897,Z1897⟩,⟨(R u52 Z2667 52),Z6912,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z401 1),Z3939,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,(R Z5029 u112 112),Z1212,Z1212⟩,⟨(R Z2081 u112 112),(R (R Z5736 u102 102) u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2848,Z7412,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z595 76),Z4359,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1580 93),Z5277,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨(R u121 Z3060 121),Z7724,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4545 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u102 102),(R Z5488 u112 112),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 Z2409 63),Z6782,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,Z4558,Z768,Z768⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2438,Z6793,Z2438,Z2438⟩⟩,⟨⟨Z263,Z3739,Z263,Z263⟩,⟨(R u93 Z1058 93),Z4704,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1920 u102 102),(R Z5660 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u52 Z2672 52),Z6960,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z424 65),Z4070,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,Z5034,Z1228,Z1228⟩,⟨(R u57 Z2091 57),(R Z5743 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2858,Z7420,Z2858,Z2858⟩⟩,⟨⟨(R Z620 u29 29),Z4424,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2247,Z5832,Z2247,Z2247⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7736 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4595 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5598 u102 102),Z1814,Z1814⟩,⟨(R Z2480 u64 64),Z6815,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3780,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z4934,Z1103,Z1103⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨Z2735,(R Z7097 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4107,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,Z5764,Z2151,Z2151⟩,⟨Z2913,(R Z7512 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z655,Z4454,Z655,Z655⟩,⟨Z1641,Z5303,Z1641,Z1641⟩,⟨(R u76 Z2283 76),Z5857,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7767 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,Z4631,Z909,Z909⟩,⟨(R u52 Z1830 52),(R Z5618 u112 112),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2576 52),(R Z6841 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z4989,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5698,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2771 u125 125),Z7218,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4219,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1393 u89 89),(R Z5247 u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2194,Z5784,Z2194,Z2194⟩,⟨(R u57 Z2941 57),(R Z7592 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z683,Z4490,Z683,Z683⟩,⟨(R u1 Z1672 1),Z5448,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2336,(R Z6493 u28 28),Z2336,Z2336⟩,⟨Z3372,Z7826,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4663 u112 112),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1859,(R Z5636 u112 112),Z1859,Z1859⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5010 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R Z5723 u102 102),Z2048,Z2048⟩,⟨(R u126 Z2813 126),Z7283,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4330,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1515 62),(R Z5264 u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2225,Z5807,Z2225,Z2225⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7649 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4523 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5473,Z1734,Z1734⟩,⟨(R u62 Z2367 62),Z6751,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),Z4567,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,Z5504,Z1790,Z1790⟩,⟨(R (R Z2450 u112 112) u127 127),Z6801,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩⟩,⟨⟨Z269,Z3754,Z269,Z269⟩,⟨Z1072,Z4716,Z1072,Z1072⟩,⟨Z1928,(R Z5665 u112 112),Z1928,Z1928⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6985,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z440,(R Z4078 u102 102),Z440,Z440⟩,⟨(R Z1233 u84 84),Z5042,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5748 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2873 u127 127),(R Z7445 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u93 Z628 93),Z4431,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1609,Z5288,Z1609,Z1609⟩,⟨Z2254,(R Z5839 u112 112),Z2254,Z2254⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7741 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5602 u102 102),Z1818,Z1818⟩,⟨(R u57 Z2518 57),Z6822,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,Z4958,Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z5683,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2744 u61 61),Z7145,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4115,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨Z2162,(R Z5769 u112 112),Z2162,Z2162⟩,⟨(R Z2925 u116 116),Z7553,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z664,Z4462,Z664,Z664⟩,⟨Z1651,Z5308,Z1651,Z1651⟩,⟨Z2295,Z5864,Z2295,Z2295⟩,⟨(R u126 Z3305 126),Z7784,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z922 20),Z4639,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u52 Z1834 52),Z5622,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6845 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z4995 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5703,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2780 62),(R Z7249 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4231,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1426 76),(R Z5251 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨(R u121 Z2955 121),Z7598,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z696,Z4495,Z696,Z696⟩,⟨(R u65 Z1695 65),Z5452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2345 u125 125),Z6720,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,Z7837,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3713,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z982 20),Z4675,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1868 u116 116),Z5641,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2659,Z6875,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,Z5015,Z1191,Z1191⟩,⟨Z2055,(R Z5728 u102 102),Z2055,Z2055⟩,⟨Z2826,Z7338,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z587 76),Z4338,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1558,Z5269,Z1558,Z1558⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨(R u57 Z3033 57),(R Z7694 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4528 u102 102) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5479,Z1741,Z1741⟩,⟨(R u126 Z2393 126),Z6757,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z4575,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1794,Z5589,Z1794,Z1794⟩,⟨Z2459,Z6806,Z2459,Z2459⟩⟩,⟨⟨Z287,Z3759,Z287,Z287⟩,⟨Z1084,Z4922,Z1084,Z1084⟩,⟨Z1936,Z5669,Z1936,Z1936⟩,⟨(R u52 Z2680 52),(R Z6998 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4086,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5048,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5755,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2877 u127 127),Z7455,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u93 Z637 93),Z4439,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5293 u112 112),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2267 u12 12),(R Z5844 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7749 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z4610,Z864,Z864⟩,⟨Z1822,Z5609,Z1822,Z1822⟩,⟨(R u121 Z2542 121),Z6832,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1123 u94 94),Z4979,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5688 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2757,Z7163,Z2757,Z2757⟩⟩,⟨⟨(R u90 Z486 90),Z4206,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2180,Z5774,Z2180,Z2180⟩,⟨(R Z2929 u116 116),(R Z7578 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z674,Z4476,Z674,Z674⟩,⟨(R Z1655 u94 94),Z5434,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2319 u61 61),Z6049,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,Z7799,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,Z4644,Z961,Z961⟩,⟨(R u52 Z1838 52),Z5627,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6856,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3864,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z4999,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R (R Z5710 u102 102) u112 112),Z2030,Z2030⟩,⟨(R u62 Z2787 62),Z7258,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z545,Z4240,Z545,Z545⟩,⟨(R u90 Z1433 90),Z5255,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2216,(R Z5797 u112 112),Z2216,Z2216⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7613,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4503,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5462 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2351 62),Z6735,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨Z1879,Z5650,Z1879,Z1879⟩,⟨(R Z2663 u116 116),Z6909,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1200 20),Z5023,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5733 u102 102) u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u63 Z2836 63),(R Z7358 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z592 76),Z4347,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u63 Z1563 63),Z5273,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2238,(R Z5820 u112 112),Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z7714,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4539 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,Z5484,Z1754,Z1754⟩,⟨(R u63 Z2404 63),Z6774,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z4583,Z798,Z798⟩,⟨Z1802,Z5593,Z1802,Z1802⟩,⟨(R Z2475 u64 64),Z6811,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z3764,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1099,(R Z4930 u112 112),Z1099,Z1099⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7027,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4095 u112 112),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z5759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2888,(R Z7491 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z647,Z4447,Z647,Z647⟩,⟨Z1637,Z5298,Z1637,Z1637⟩,⟨Z2276,(R Z5850 u112 112),Z2276,Z2276⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7756 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z4622 u112 112),Z897,Z897⟩,⟨(R u52 Z1826 52),Z5613,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2550 121),Z6836,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3829,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),(R Z4984 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2766 u125 125),Z7195,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4212 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1388 u89 89),Z5242,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2187 u122 122),Z5779,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2936 57),(R Z7588 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z678,(R Z4485 u112 112),Z678,Z678⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2325,Z6269,Z2325,Z2325⟩,⟨Z3352,Z7818,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z4655 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1849,(R Z5632 u112 112),Z1849,Z1849⟩,⟨(R u52 Z2623 52),Z6862,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5005 u102 102) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5714 u102 102),Z2042,Z2042⟩,⟨(R u126 Z2800 126),Z7267,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4247,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5260 u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2221,Z5802,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7623,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4514 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5467,Z1723,Z1723⟩,⟨(R u62 Z2360 62),Z6741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),Z4699,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1908,(R (R Z5656 u102 102) u112 112),Z1908,Z1908⟩,⟨(R u52 Z2668 52),Z6926,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z402 1),Z3955,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1217,Z5030,Z1217,Z1217⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5738 u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2852,(R Z7413 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z596 76),Z4362,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1581 93),(R Z5278 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨(R Z3069 u127 127),Z7729,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4546 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R Z5489 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2411 63),(R Z6783 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,(R Z4562 u112 112),Z772,Z772⟩,⟨Z1773,Z5497,Z1773,Z1773⟩,⟨Z2440,Z6795,Z2440,Z2440⟩⟩,⟨⟨Z265,Z3741,Z265,Z265⟩,⟨(R u93 Z1060 93),Z4711,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1921 u102 102),(R Z5661 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z6961 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4071,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5036 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),(R Z5744 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2863,(R Z7434 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z621,(R Z4426 u102 102),Z621,Z621⟩,⟨(R u93 Z1591 93),(R Z5285 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7737 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4596 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5599 u102 102),Z1815,Z1815⟩,⟨Z2507,Z6817,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1950,(R Z5680 u112 112),Z1950,Z1950⟩,⟨(R Z2740 u61 61),Z7127,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4110,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R Z5215 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2157,Z5765,Z2157,Z2157⟩,⟨Z2914,Z7521,Z2914,Z2914⟩⟩,⟨⟨Z657,Z4455,Z657,Z657⟩,⟨Z1642,Z5304,Z1642,Z1642⟩,⟨(R u76 Z2284 76),Z5858,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7778,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z910 90),Z4634,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨Z2585,(R Z6842 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3840,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z4991 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5699,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2772,Z7220,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z523 76),Z4222,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 Z1421 90),Z5248,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2196,Z5786,Z2196,Z2196⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z685,Z4491,Z685,Z685⟩,⟨(R u65 Z1689 65),Z5449,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2339,Z6513,Z2339,Z2339⟩,⟨Z3373,Z7827,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z976 20),(R Z4666 u112 112),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1865 u116 116),Z5638,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2656,Z6868,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5012,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R (R Z5725 u102 102) u112 112),Z2052,Z2052⟩,⟨(R u126 Z2816 126),Z7287,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4334,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 Z1516 62),(R Z5265 u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2226,Z5808,Z2226,Z2226⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7663,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4524 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨(R u62 Z2368 62),Z6753,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),Z4570,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,Z5506,Z1791,Z1791⟩,⟨(R (R Z2451 u112 112) u127 127),Z6802,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u52 Z2677 52),(R Z6993 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4079 u102 102),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),Z5043,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2115 121),(R Z5750 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2874,(R Z7446 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u93 Z631 93),Z4434,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1614,Z5289,Z1614,Z1614⟩,⟨Z2256,(R Z5840 u112 112),Z2256,Z2256⟩,⟨(R u62 Z3191 62),(R Z7742 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),Z4603,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5603 u102 102),Z1819,Z1819⟩,⟨(R u121 Z2535 121),Z6825,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3806,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z4960,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5684,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2745 u61 61),Z7153,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u90 Z483 90),Z4195,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,Z5235,Z1375,Z1375⟩,⟨Z2171,(R Z5770 u112 112),Z2171,Z2171⟩,⟨(R Z2926 u116 116),Z7557,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z666,Z4463,Z666,Z666⟩,⟨Z1652,Z5310,Z1652,Z1652⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨(R (R Z3315 u112 112) u127 127),Z7788,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),Z4641,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u52 Z1835 52),Z5623,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6847 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z4996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5705,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),(R Z7250 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z532,Z4232,Z532,Z532⟩,⟨Z1427,Z5252,Z1427,Z1427⟩,⟨Z2207,Z5793,Z2207,Z2207⟩,⟨(R u121 Z2956 121),Z7602,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4498,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5456 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2346 u125 125),(R Z6721 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7843,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3716,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 (R u20 Z983 20) 52),Z4679,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R Z1869 u116 116),Z5644,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2660 u116 116),Z6878,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1193 20),Z5019,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2056,(R Z5729 u102 102),Z2056,Z2056⟩,⟨(R u63 Z2827 63),(R Z7343 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z588 76),Z4339,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1559,(R Z5270 u112 112),Z1559,Z1559⟩,⟨Z2235,Z5814,Z2235,Z2235⟩,⟨(R u57 Z3034 57),(R Z7696 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4531 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z5481 u112 112),Z1746,Z1746⟩,⟨(R (R Z2396 u102 102) u112 112),Z6759,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z4578,Z787,Z787⟩,⟨Z1796,Z5590,Z1796,Z1796⟩,⟨Z2461,Z6807,Z2461,Z2461⟩⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,⟨Z1088,Z4925,Z1088,Z1088⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨(R u52 (R u20 Z2681 20) 52),Z7012,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u76 Z467 76),Z4087,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5049,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z7456,Z2878,Z2878⟩⟩,⟨⟨Z638,(R Z4442 u112 112),Z638,Z638⟩,⟨(R Z1630 u64 64),(R Z5294 u112 112),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2270,(R Z5845 u112 112),Z2270,Z2270⟩,⟨(R u126 Z3201 126),(R Z7750 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z876 20),Z4614,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1823,(R Z5610 u112 112),Z1823,Z1823⟩,⟨(R u121 Z2544 121),Z6833,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3824,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),Z4981,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5689 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,(R Z7178 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z493,Z4207,Z493,Z493⟩,⟨Z1385,Z5239,Z1385,Z1385⟩,⟨(R Z2183 u122 122),Z5775,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2930 u116 116),Z7584,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z675,Z4478,Z675,Z675⟩,⟨(R Z1656 u94 94),Z5435,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2320 u61 61),Z6057,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3335,Z7804,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R Z964 u84 84),(R Z4650 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1845,Z5628,Z1845,Z1845⟩,⟨Z2613,Z6857,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z5711 u102 102),Z2035,Z2035⟩,⟨(R u62 Z2789 62),Z7262,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z573 76),Z4242,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5256,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2217,(R Z5798 u112 112),Z2217,Z2217⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7614,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4504,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),Z5464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2354 62),Z6737,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),Z4687,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1893,(R Z5653 u102 102),Z1893,Z1893⟩,⟨(R Z2664 u116 116),Z6910,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,Z5024,Z1206,Z1206⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5734 u102 102) u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u63 Z2839 63),Z7383,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4350,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 Z1571 63),Z5274,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2239,(R Z5821 u112 112),Z2239,Z2239⟩,⟨(R u121 Z3058 121),Z7717,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4540 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨Z2406,Z6779,Z2406,Z2406⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),Z4584,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1805,Z5594,Z1805,Z1805⟩,⟨(R Z2477 u64 64),Z6812,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z3775,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1100,Z4931,Z1100,Z1100⟩,⟨Z1945,Z5675,Z1945,Z1945⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7031,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z473,Z4099,Z473,Z473⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨Z2131,(R Z5761 u112 112),Z2131,Z2131⟩,⟨(R u52 Z2897 52),Z7496,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z652,Z4448,Z652,Z652⟩,⟨Z1638,Z5299,Z1638,Z1638⟩,⟨(R u76 Z2277 76),Z5853,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3231 63),(R Z7759 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z899 90),(R Z4623 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1827,Z5614,Z1827,Z1827⟩,⟨(R u121 Z2551 121),Z6838,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3830,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z4985,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5694,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2767 u125 125),Z7204,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4214,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1389 u89 89),Z5243,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2188 u122 122),Z5780,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2937 57),(R Z7589 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z679,(R Z4486 u112 112),Z679,Z679⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2330,Z6273,Z2330,Z2330⟩,⟨Z3353,Z7820,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z4658 u112 112),Z969,Z969⟩,⟨Z1851,(R Z5633 u112 112),Z1851,Z1851⟩,⟨Z2632,Z6863,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5006 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z5715 u102 102),Z2044,Z2044⟩,⟨(R u126 Z2803 126),Z7272,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4318,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5261 u102 102) u112 112),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2222,Z5803,Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z7626,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4515 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z5468,Z1724,Z1724⟩,⟨(R u62 Z2362 62),Z6743,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3735,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z4701,Z1053,Z1053⟩,⟨Z1911,(R Z5657 u102 102),Z1911,Z1911⟩,⟨(R u52 Z2669 52),Z6933,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4055,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z5031,Z1222,Z1222⟩,⟨Z2083,(R Z5739 u102 102),Z2083,Z2083⟩,⟨Z2854,Z7416,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z597 76),Z4363,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1582 93),Z5279,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2243,Z5826,Z2243,Z2243⟩,⟨Z3071,(R Z7733 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z758,(R Z4547 u102 102),Z758,Z758⟩,⟨Z1762,(R Z5492 u112 112),Z1762,Z1762⟩,⟨(R u63 Z2413 63),Z6786,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37563 ok37563)
