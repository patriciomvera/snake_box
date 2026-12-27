import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s36856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 828750302701420570) (lf 90117)) (node (lf 15100813471) (lf 9371720694350722990108) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 9371999931821271629878) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 1103500669518282826) (lf 15369789637) (lf 15369789637))) (node (node (lf 614411) (lf 3187075) (lf 891803990382592038) (lf 614411)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 8634085149367948017748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 738665109840494600) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 936857579513495614) (lf 1543675923)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 9371999954911015813216) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942537) (lf 1008922873824018516) (lf 14563942537) (lf 14563942537)) (node (lf 1107986675685277862) (lf 8265123228703135580212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690034775) (lf 1103503964563554326) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 8191075026037589147668) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7231871362397781671968) (lf 1204359)) (node (lf 3422855203) (lf 8043600157037493141532) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182403) (lf 1053947873035206720) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 7674476113383164837896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11610988677) (lf 131950455947275) (lf 936849888971980842) (lf 11610988677)) (node (lf 1515685) (lf 7084360466799689891884) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 8781397851398063046664) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 29139004465171) (lf 1008905281637974068) (lf 8191291228506517274698) (lf 29139004465171)) (node (lf 132504104607919) (lf 8634112148975479734316) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070629994644) (lf 9150666050922397696102) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 206716307161176) (lf 828750301761896460) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698143899) (lf 126453166162006) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184565) (lf 9150611980239078457396) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202699612367) (lf 1103490771363348516) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 7969885240535582031904) (lf 2483134469)) (node (lf 55528357404707) (lf 9150449837458353291292) (lf 55528357404707) (lf 55528357404707)) (node (lf 126457663250566) (lf 9371954901322555981888) (lf 126457663250566) (lf 126457663250566)) (node (lf 58830516477995) (lf 8191020976244990836744) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302667) (lf 1008892087498440732) (lf 8191237171017337569328) (lf 1302667)) (node (lf 15771984035) (lf 8412535047308448284716) (lf 15771984035) (lf 15771984035)) (node (lf 14966972619) (lf 1080990361923141718) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 999900281473581064) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147925125) (lf 1144013270459334708) (lf 12147925125) (lf 12147925125)) (node (lf 3691405331) (lf 8486322028001467220020) (lf 3691405331) (lf 3691405331)) (node (lf 5973401685) (lf 1103489669972656136) (lf 5973401685) (lf 5973401685)) (node (lf 17114775790) (lf 7305703363693911605260) (lf 17114775790) (lf 17114775790))) (node (node (lf 87971467575436) (lf 1080987064931844192) (lf 87971467575436) (lf 87971467575436)) (node (lf 434221) (lf 8486367065097252634678) (lf 434221) (lf 434221)) (node (lf 123710025179345) (lf 134702523875376) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195179) (lf 8191246162823429537812) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3457393) (lf 7969885242734605287460) (lf 73735)) (node (lf 12148056197) (lf 1080949679992782876) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 981901273039814740) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 6051252706886319079432) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 810742499986800684) (lf 999906881764573252) (lf 5435957257)) (node (lf 130303739076749) (lf 8043735273822407524396) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 9371972930014716657754) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 8781541966586139164680) (lf 2007251) (lf 2007251))) (node (node (lf 10805764245) (lf 1008911878707740736) (lf 10805764245) (lf 10805764245)) (node (lf 1098979476296204436) (lf 8043735278220454035508) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909905995) (lf 1103500665357533196) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178761) (lf 7674737324360576057356) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 1080992560946429963) (lf 14966595743) (lf 14966595743)) (node (lf 106115221553312) (lf 1144014369366655030) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504023779) (lf 134706147819630) (lf 15504023779) (lf 15504023779)) (node (lf 3293509) (lf 891813891356016662) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 936849887898239002) (lf 286731)) (node (lf 15100813469) (lf 810733700605444124) (lf 15100813469) (lf 15100813469)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103512765085892696) (lf 1892455) (lf 1892455))) (node (node (lf 1663115) (lf 3383707) (lf 8191237165519779430438) (lf 1663115)) (node (lf 11208532105) (lf 9371972895929856196636) (lf 11208532105) (lf 11208532105)) (node (lf 15906463941) (lf 8634103163766457532500) (lf 15906463941) (lf 15906463941)) (node (lf 61030076833871) (lf 7969732104954111623176) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3422740499) (lf 819754091852234763) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 16040452267) (lf 8855419034664868462636) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 8634112179761805312100) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878685320429716) (lf 1035944471588290644) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1107986125593821334) (lf 8855419039062914973748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001951) (lf 1103478676466827296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7305649324896429572116) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3342687) (lf 7231916398394055458848) (lf 1335435)) (node (lf 6644097059) (lf 8633895967397272535068) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182341) (lf 8265123235300205346880) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 5534689829625983565832) (lf 16711999717) (lf 16711999717))) (node (node (lf 385041) (lf 810733698323546119) (lf 7969885246033140170794) (lf 385041)) (node (lf 1450121) (lf 8264952087519248678956) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 7231916385199915925512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182836931262867980292) (lf 1035926879402246196) (lf 8781650092559614853200) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 8855491092258906521644) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 9372063014101892137072) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130777) (lf 6125057699778824273932) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888236565) (lf 136348502523990) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581241) (lf 9150620987438333214772) (lf 1581241) (lf 1581241)) (node (lf 1144037465621479582) (lf 1103503965503078436) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277089) (lf 936849887495585812) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 7305658340891777351716) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 8265096193911231774748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294601) (lf 9150611986836148224064) (lf 4765294601) (lf 4765294601)) (node (lf 1630361895557480490) (lf 6124994647185017716744) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695879) (lf 1026906486007955484) (lf 7674755358550294872112) (lf 1695879)) (node (lf 3288703019) (lf 9371765739143089799212) (lf 3288703019) (lf 3288703019)) (node (lf 16040845519) (lf 1144042956669141078) (lf 16040845519) (lf 16040845519)) (node (lf 16175177937) (lf 909801896486092808) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 100061329932299) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 1103500665089097736) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1053967664244621323) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 954863182332723254) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062288) (lf 1103492971191943216) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 828747003898052630) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3391859) (lf 828759099599880230) (lf 1122439)) (node (lf 125906229502117) (lf 8412697168098940895260) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328513094792527882) (lf 1053958868151484500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974509) (lf 720650711330979848) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 954857684640038919) (lf 972886383511928902) (lf 9731940489)) (node (lf 1062946280693858444) (lf 8634031084182186917932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 9150639022727563657306) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 7969930263337716285448) (lf 2023603) (lf 2023603))) (node (node (lf 10805764233) (lf 1035933474257108999) (lf 10805764233) (lf 10805764233)) (node (lf 34638307581975) (lf 8634031088580233429044) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1103478675661520916) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 5903633724897170210836) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 6641602571436743295004) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 8486511180285328752694) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772475619) (lf 134704133701694) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 1071957876451164182) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 6125057710773940551712) (lf 548899)) (node (lf 12953329809) (lf 8486313007608072929308) (lf 12953329809) (lf 12953329809)) (node (lf 6778560579) (lf 8634031095177303195712) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219110) (lf 5682227753418909384712) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 7969885243834116915238) (lf 9887652990688889487364)) (node (lf 1450151) (lf 9371981903129110954012) (lf 1450151) (lf 1450151)) (node (lf 14027366541) (lf 8634112170965712289876) (lf 14027366541) (lf 14027366541)) (node (lf 110621361578709332299202606) (lf 828753600028393480) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 864790093830291508) (lf 7969930296323065118788) (lf 12013707411)) (node (lf 62126769446957) (lf 8486511174787770613804) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 8855491123045232099428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114800375) (lf 8781316788803793485836) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1080980466318344199) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8486511179185817124916) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 1103496268653133856) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 7231871355800711905300) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3490145) (lf 891813892027105312) (lf 1597603)) (node (lf 11476983971) (lf 7822284264148849655836) (lf 11476983971) (lf 11476983971)) (node (lf 6912794691) (lf 8855419045659984740416) (lf 6912794691) (lf 6912794691)) (node (lf 2040039) (lf 6493920521460625080328) (lf 2040039) (lf 2040039))) (node (node (lf 647199) (lf 819740903148535836) (lf 936849889374634032) (lf 647199)) (node (lf 10994466657705893576714) (lf 8855247897879028072492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 1080987063388209238) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 7969786148149640167432) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312403) (lf 1053941277911760948) (lf 10537312403) (lf 10537312403)) (node (lf 16174817457) (lf 9372026947921477763116) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 1103466580228128776) (lf 52232641372183) (lf 52232641372183)) (node (lf 1999084) (lf 7231871351402665394188) (lf 1999084) (lf 1999084))) (node (node (lf 18143888187405) (lf 1053962166686400523) (lf 18143888187405) (lf 18143888187405)) (node (lf 12013887643) (lf 9371999930721760002100) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 134701314981926) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 891794094777942036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 891813892295540772) (lf 13221568645)) (node (lf 12148056227) (lf 8855392004271011168284) (lf 12148056227) (lf 12148056227)) (node (lf 5973352517) (lf 9150620994035402981440) (lf 5973352517) (lf 5973352517)) (node (lf 131407411962027) (lf 7305586267904576503816) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 1053928083772227612) (lf 108863999754302) (lf 7600842271574581133446)) (node (lf 3288703013) (lf 8265006130714777223212) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192783) (lf 8412724223781565628506) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 7453367386077380771848) (lf 974947) (lf 974947))) (node (node (lf 47832446984211) (lf 1053942377691824182) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 1103469879031496716) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 972878683977744396) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 1144039658134208523) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719620923834398) (lf 9150539923744552026166) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709555343520) (lf 1103512762401538096) (lf 123709555343520) (lf 123709555343520)) (node (lf 3522871) (lf 7305649325995941199894) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3252619) (lf 101166210334758) (lf 1122313)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 8412697198885266473044) (lf 13893198019) (lf 13893198019)) (node (lf 1941677) (lf 7674566185375712411656) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 94563771711499) (lf 972888582535184458) (lf 10805715081)) (node (lf 4228259887) (lf 981879282807259180) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 8781623031379431981064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860617) (lf 1080969471201902603) (lf 14563860617) (lf 14563860617)) (node (lf 11437512784544503578646) (lf 981883680853770292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 1103490770289606676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293649) (lf 774704903586414620) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 8486529194683838267446) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1103500669115629636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457353) (lf 8191237156723686408214) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 7231862355198526914592) (lf 1204357)) (node (lf 8265006124671624773776) (lf 9371756723147742019612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021381) (lf 981890277923536960) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911047) (lf 828739306377019400) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537279629) (lf 123154362793995) (lf 8191291208715307974694) (lf 10537279629)) (node (lf 12416589989) (lf 9150666010240467468316) (lf 12416589989) (lf 12416589989)) (node (lf 114362766885004) (lf 8855491114249139077204) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192090799) (lf 7453232278088559411208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 98961818288135) (lf 8191291226307494019142) (lf 14161207443)) (node (lf 106114751783085) (lf 9371954890327439704108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 9372026978707803340900) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783927) (lf 828747003226963980) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671595675) (lf 123154631229526) (lf 10671595675) (lf 10671595675)) (node (lf 16711622839) (lf 9371954894725486215220) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 1103478676735262756) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 828759098391920660) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 7305793446681575456800) (lf 1409359877)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 8486511185782886891584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549855972) (lf 7305577260705321746440) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187975) (lf 85770967367708) (lf 891809487940730928) (lf 1187975)) (node (lf 11611234467) (lf 7822239236948668891180) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 1080989262411497558) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 891813890416492552) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 1080962874132037643) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 819754093999734836) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1103475376321282056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 8191102043237306908684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223397517) (lf 1035951068658057312) (lf 88521223397517) (lf 88521223397517)) (node (lf 11946770586) (lf 7822284278442500816950) (lf 11946770586) (lf 11946770586)) (node (lf 53332287299617) (lf 1103500667102363686) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260711) (lf 8191237155624174780436) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 1071957877390688292) (lf 11074183301)) (node (lf 125906229436579) (lf 1008892084881113116) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061658427460) (lf 9371999937318829768768) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1071986469458690218) (lf 5903651732698609958920) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 1116978478555529244) (lf 130854232637502) (lf 3288473613)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 9371954915616207143002) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 7453376393276635529224) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279781031942) (lf 105562176667712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296319140) (lf 8855301945472603127860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885013) (lf 134702523580428) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 936825693676224524) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 4362592305) (lf 1035927976699150390) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 134703731900490) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 7674593214670058078230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3449251) (lf 936849888703545382) (lf 1138699)) (node (lf 10847144907794593103878) (lf 8634085118581622439964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246211) (lf 9150566961834990714964) (lf 15772246211) (lf 15772246211)) (node (lf 62129856929871) (lf 6125057697579801018376) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 999917876880851032) (lf 14027071633)) (node (lf 7449468971) (lf 1053936877918928940) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 8855473106447699329120) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 6051198665889813790732) (lf 2007221) (lf 2007221))) (node (node (lf 14563942549) (lf 116554004594695) (lf 14563942549) (lf 14563942549)) (node (lf 101717107859607) (lf 1053941275965440052) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 134702523662358) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162383) (lf 7305604288900155785236) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516209168) (lf 8486276978811053899804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13356277955) (lf 8855473083357955145782) (lf 13356277955) (lf 13356277955)) (node (lf 195719848542244) (lf 1103496271203270726) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 828753601236353050) (lf 155653)) (node (lf 123708011454623) (lf 6715425576528734748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 1103503968053215306) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155211) (lf 3219847) (lf 7305793449980110340134) (lf 1155211)) (node (lf 127005875298467) (lf 8634103132980131954716) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415749) (lf 8855446078252865290324) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574799) (lf 7231862342004387381256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 972886377069330494) (lf 1812111379)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 666609714825691148) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139169) (lf 1008922871206674443) (lf 14564139169) (lf 14564139169)) (node (lf 1107986675685277846) (lf 8412697181293080428596) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825498701915) (lf 1103490770692259866) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 6125057704176870785044) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7305658338692754096160) (lf 1335431)) (node (lf 6644080675) (lf 8264961085922410414108) (lf 6644080675) (lf 6644080675)) (node (lf 15369674949) (lf 1080969471202082880) (lf 15369674949) (lf 15369674949)) (node (lf 131407143297191) (lf 7969624018563054534664) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 136348502523915) (lf 972878685991010346) (lf 11611119757)) (node (lf 1351817) (lf 7822230229749414133804) (lf 1351817) (lf 1351817)) (node (lf 5436465227) (lf 9372062998708729348180) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994799) (lf 7305676339897124077576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801122323) (lf 1008905281906409524) (lf 8191327257303536304202) (lf 46732801122323)) (node (lf 12953460909) (lf 8855473077860397006892) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721043) (lf 9372063008604333998182) (lf 52232775721043) (lf 52232775721043)) (node (lf 25233924214) (lf 7231844329804901122060) (lf 25233924214) (lf 25233924214))) (node (node (lf 14698111123) (lf 128649974693899) (lf 14698111123) (lf 14698111123)) (node (lf 1515701) (lf 9371972909123995729972) (lf 1515701) (lf 1515701)) (node (lf 140202699612319) (lf 1103492970386636836) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178785) (lf 101165002375188) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 8191246169420499304480) (lf 4630618117)) (node (lf 55528894275619) (lf 9371810766343270563868) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 8486529200181396406336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 8781316786604770230280) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 7674737344151785357360) (lf 1695883)) (node (lf 8633859947400709554314) (lf 8633895976193365557292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 1144040757645852758) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 1071957875511640072) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14295408773) (lf 1144013269854748683) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 8633895980591412068404) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1103490769484300296) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114775774) (lf 7674638245168773726220) (lf 17114775774) (lf 17114775774))) (node (node (lf 86321998758028) (lf 1117015861950873696) (lf 86321998758028) (lf 86321998758028)) (node (lf 434205) (lf 8633941017687197483062) (lf 434205) (lf 434205)) (node (lf 123710025179297) (lf 134701986070576) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3482023) (lf 8191246171619522560036) (lf 188423)) (node (lf 15369412773) (lf 1116978477548617756) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1008922871206690900) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941739) (lf 6125039683181291503624) (lf 1941739) (lf 1941739))) (node (node (lf 3288604689) (lf 810742494416699403) (lf 1071964475802632260) (lf 3288604689)) (node (lf 1062946280693907620) (lf 8265096202707324796972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 9150621008329054142554) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 7674755336560062316552) (lf 2007219) (lf 2007219))) (node (node (lf 10134659209) (lf 1008911876090232843) (lf 10134659209) (lf 10134659209)) (node (lf 1499191) (lf 8265096207105371308084) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1103503963892465676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7969885229540465754124) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 1117021359509012586) (lf 10671579287) (lf 10671579287)) (node (lf 12953518256) (lf 8412697182392592056374) (lf 12953518256) (lf 12953518256)) (node (lf 15772459235) (lf 134703328297022) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 936849887629803542) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 972878684917268506) (lf 548875)) (node (lf 106113677893777) (lf 8043591149838238384156) (lf 106113677893777) (lf 106113677893777)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1103512765488545886) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155085) (lf 3408255) (lf 8781532975879558823974) (lf 1155085)) (node (lf 1368229) (lf 8634112140179386712092) (lf 1368229) (lf 1368229)) (node (lf 13624713357) (lf 8855464092651374805076) (lf 13624713357) (lf 13624713357)) (node (lf 61030076833839) (lf 8781388844198808289288) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 864790088797028359) (lf 7969885260326791331908) (lf 5570224147)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 8855473108646722584676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 972878684649324680) (lf 1035944469373550603) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115288719541) (lf 9150566944242804670516) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701903) (lf 134702523744288) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 7674584206371291693076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3375457) (lf 7305703374689027883040) (lf 1597579)) (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 8412697187890150195264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 5903624711100845686792) (lf 1892581) (lf 1892581))) (node (node (lf 647185) (lf 810733703893778460) (lf 101166881423408) (lf 647185)) (node (lf 1515657) (lf 8412526040109193527340) (lf 1515657) (lf 1515657)) (node (lf 5302214727) (lf 1144034160575987798) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452463) (lf 7305703361494888349704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 1035926877187244043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607917) (lf 9150638997438796218412) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 1103458883646619656) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 7305649320498383061004) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888236557) (lf 1026940568519524363) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 9371981916323250487348) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 1103512761596231716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326241) (lf 972878684514615316) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352519) (lf 9371972915721065496640) (lf 5973352519) (lf 5973352519)) (node (lf 13355938164155175485482) (lf 6493929528659879837704) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433759) (lf 1026906483658555403) (lf 7969930285327948841008) (lf 1433759)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1117024657037197398) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 936823494652968968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283269) (lf 1008906381149601846) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499315) (lf 7822284277342989189172) (lf 1499315) (lf 1499315)) (node (lf 6510288981) (lf 1103503963624030216) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 891813890684928012) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1080989263955099748) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 8486457137089800208438) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062240) (lf 1103496269726875696) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244337) (lf 7231844335302459260950) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3424627) (lf 7231916401692590342182) (lf 1237127)) (node (lf 125905692565637) (lf 8486484144393913319452) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519692063694858) (lf 1080980466318360660) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177901) (lf 7231844327605877866504) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 954857688062918700) (lf 999907981276201030) (lf 10805715085)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 9371999951612480929882) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 8191291192222633558024) (lf 1859795) (lf 1859795))) (node (node (lf 12416458903) (lf 1035933474257109003) (lf 12416458903) (lf 12416458903)) (node (lf 65424633159703) (lf 8855392017465150701620) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 134702523645972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 6051207677487115059220) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749213) (lf 6715389547731715719196) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 8634085132875273601078) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 134704670638142) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 6493992592248802672672) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 8633886960198017777692) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 8855392024062220468288) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400238163494748198) (lf 5903588682303826657288) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887652997285959254020) (lf 100064618266635) (lf 8191246172719034187814) (lf 9887652997285959254020)) (node (lf 12416508041) (lf 8855491083462813499420) (lf 12416508041) (lf 12416508041)) (node (lf 15906513037) (lf 8855473099850629562452) (lf 15906513037) (lf 15906513037)) (node (lf 110621361574202983892762670) (lf 747672309095251976) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 8191291225207982391364) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8634085127377715462188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 9150639028225121796196) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 7231799293808627335180) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 1080980467862077524) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 8634085131775761973300) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 1103500666699710496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7305658332095684329492) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 936849888300892192) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 864776896133988380) (lf 12013854883) (lf 12013854883)) (node (lf 5839118407) (lf 9150566950839874437184) (lf 5839118407) (lf 5839118407)) (node (lf 1974501) (lf 828743704423596040) (lf 1974501) (lf 1974501))) (node (node (lf 647215) (lf 864776899422322716) (lf 972878686393663536) (lf 647215)) (node (lf 90068884478223274941366282) (lf 9150395803058917769260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 8781442887394336833544) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12147925139) (lf 1053941275965161483) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 9372062976718496792620) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907479) (lf 1103469878763061256) (lf 65427317907479) (lf 65427317907479)) (node (lf 2089087) (lf 7305658327697637818380) (lf 2089087) (lf 2089087))) (node (node (lf 2214830101) (lf 1117012563415990362) (lf 2214830101) (lf 2214830101)) (node (lf 1458346) (lf 9150666023434607001652) (lf 1458346) (lf 1458346)) (node (lf 53332690018385) (lf 1103489671985922086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 936830091722735636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 936849888569327652) (lf 10000375941)) (node (lf 15369281699) (lf 9150539909450900865052) (lf 15369281699) (lf 15369281699)) (node (lf 5436383241) (lf 9371981922920320254016) (lf 5436383241) (lf 5436383241)) (node (lf 131407411765419) (lf 7674521149379438624776) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 1053928081825431563) (lf 114361557975102) (lf 1187857)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096337) (lf 8634085152666482901082) (lf 7584096337) (lf 7584096337)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 954868679756480519) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 8412580087702768582708) (lf 3557187621) (lf 3557187621)) (node (lf 12691900407449987498068) (lf 1103472078054785036) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3318163) (lf 999900281742016524) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 1053968763756265483) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 981884780365398070) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 16443179070) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 7674584207470803320854) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 882806693175001126) (lf 1188959098322862084)) (node (lf 30239724199971) (lf 9371927859933582409756) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698537163) (lf 8486484175180238897236) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 7969714090555602108424) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 981879282806915083) (lf 972891881070067792) (lf 11879456905)) (node (lf 7449485359) (lf 1008900880974135340) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 8855464099248444571744) (lf 5704933395) (lf 5704933395)) (node (lf 2040053) (lf 5534689831825006821388) (lf 2040053) (lf 2040053))) (node (node (lf 14564139159) (lf 1116998269764829248) (lf 14564139159) (lf 14564139159)) (node (lf 11437512780695877238806) (lf 1008905279020646452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 1103496267847827476) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808796176) (lf 8043555121041219354652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5570617411) (lf 8634103147273783115830) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 1103503967650562116) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 7453376400973216923670) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7674584212968361459744) (lf 1335429)) (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1008911876090413120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 7231754255613330292744) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021453) (lf 125353386082315) (lf 8781587019075087368230) (lf 11611021453)) (node (lf 11879620745) (lf 9372026939125384740892) (lf 11879620745) (lf 11879620745)) (node (lf 129756332376204) (lf 9150639019429028773972) (lf 129756332376204) (lf 129756332376204)) (node (lf 140203907735783) (lf 7674593206973476683784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 98965106901044) (lf 8781587036667273412678) (lf 12013756563)) (node (lf 132503030849709) (lf 8634103141776224976940) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109332) (lf 9372063007504822370404) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 6051252709085342334988) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 125351037157387) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 8486529193584326639668) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 134702523777060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162395) (lf 7231916391796985692180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 7674728328156437577760) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8486367050803601473564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 8634085138372831739968) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 7453151213295266594824) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 981870486713761799) (lf 7305793455477668479024) (lf 1302673)) (node (lf 15772000427) (lf 819749695953223724) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 1117018059967332438) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 909828288926007304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312389) (lf 1116991671687872519) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 8043600170231632674868) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1103478674856214536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563509310) (lf 828755799320117260) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86322065875085) (lf 1035951066443415563) (lf 86322065875085) (lf 86322065875085)) (node (lf 532533) (lf 864791189785149494) (lf 532533) (lf 532533)) (node (lf 1585320401457315920) (lf 1103503965637296166) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 891802890870964260) (lf 13221666949)) (node (lf 12148121765) (lf 1026906483659030556) (lf 12148121765) (lf 12148121765)) (node (lf 1477229060987322376) (lf 9150666030031676768320) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1071986469458493610) (lf 828747002958528520) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 1116978477548142603) (lf 891820490707484740) (lf 5435957261)) (node (lf 130304007577771) (lf 9150449846254446313516) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716473473078771728) (lf 8634103167064992415834) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1666396739890462770) (lf 7674737322161552801800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12282159251) (lf 105558888153099) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 9150449850652492824628) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950553) (lf 134699570151436) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 7305793435686459179020) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 4362592289) (lf 1053942375477067830) (lf 4362592289) (lf 4362592289)) (node (lf 6778806307) (lf 134704134553680) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7305703369191469744150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3473785) (lf 972878685722574886) (lf 106507)) (node (lf 10847144912193109417990) (lf 8855446047466539712540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772377291) (lf 9371927890719907987540) (lf 15772377291) (lf 15772377291)) (node (lf 62129856929839) (lf 6272631650169745866760) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 1071975470918910040) (lf 14027202705)) (node (lf 4228243495) (lf 1080958476085805100) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 14563844233) (lf 116557292945492) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669463) (lf 1080962874132316212) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 1103489670912180246) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535))) (node (node (lf 10805829789) (lf 8633850931400998748188) (lf 10805829789) (lf 10805829789)) (node (lf 13624713411) (lf 9150620988537844842550) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1103500669249847366) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 8781541974282720559126) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 891813891624452122) (lf 286725)) (node (lf 10805813393) (lf 7084360458003596869660) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 9372026953419035902006) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1103500669920936016) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3416479) (lf 7674728331454972461094) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8855464061865049227292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513099) (lf 9150593983432754987092) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574767) (lf 7305649318299359805448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422724115) (lf 1116987274648551468) (lf 972891874627551294) (lf 3422724115)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 981901281160872082) (lf 9372026976508780085344) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302433935496) (lf 1008922874092453972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 8486484157588052852788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001999) (lf 1103472079396962336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 6493992585651732906004) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3211615) (lf 7674593220167616217120) (lf 1597575)) (node (lf 2886000675) (lf 8412535038512355262492) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1116998268757917760) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 8190984947447971807240) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 774704906874748956) (lf 7969876238833885413418) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 810742496698466348) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1026940568519524438) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485263) (lf 828759097586614280) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 1026919680147488820) (lf 8191327260602071187536) (lf 46732801187861)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587159) (lf 9150666053121420951658) (lf 48934106587159) (lf 48934106587159)) (node (lf 206716307161176) (lf 7453205258689818394636) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043492070650799079562) (lf 131950455947350) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 8634112153373526245428) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479630) (lf 1103496268921569316) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211553) (lf 882806691967041556) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 7674755349754201849888) (lf 2483200005)) (node (lf 55528894341157) (lf 954848888681562140) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399685) (lf 8634103152771341254720) (lf 5436399685) (lf 5436399685)) (node (lf 1630363545429098538) (lf 5903633718300100444168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 1008892087766876188) (lf 7969885249331675054128) (lf 1302663)) (node (lf 1417261) (lf 8855256905078282829868) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1080992560946430038) (lf 14966972615) (lf 14966972615)) (node (lf 16175194321) (lf 882780298319216648) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295670933) (lf 864791188308672523) (lf 14295670933) (lf 14295670933)) (node (lf 1482931) (lf 8855256909476329340980) (lf 1482931) (lf 1482931)) (node (lf 6510288983) (lf 1103492968507588616) (lf 6510288983) (lf 6510288983)) (node (lf 17114710238) (lf 8191147079233580695564) (lf 17114710238) (lf 17114710238))) (node (node (lf 87971467526284) (lf 1144037459715145824) (lf 87971467526284) (lf 87971467526284)) (node (lf 368669) (lf 8855301946572114755638) (lf 368669) (lf 368669)) (node (lf 123710025113761) (lf 1103489672657010736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 7969930269934786052116) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3506545) (lf 7969930278730879074340) (lf 319495)) (node (lf 15369281669) (lf 1144000075715493916) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1026937269984608340) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 6493974564656153624584) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 864785695515344940) (lf 909835988728627270) (lf 5436088337)) (node (lf 1062946280693907596) (lf 8412670155297269645356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206673) (lf 9371981937213971415130) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 7969903241739952013320) (lf 2023651) (lf 2023651))) (node (node (lf 12416376981) (lf 1026926274868150283) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680279) (lf 8412670159695316156468) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1103464382010146836) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 8191246158425383026700) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 1144042957273284714) (lf 14966579355) (lf 14966579355)) (node (lf 12953518240) (lf 8634058111277509328950) (lf 12953518240) (lf 12953518240)) (node (lf 15369789635) (lf 134703462531134) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 972878684648833046) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 999900282681540634) (lf 286739)) (node (lf 123705863938193) (lf 8264952078723155656732) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 7453376409769309945894) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 8855473069064303984668) (lf 12416589991) (lf 12416589991)) (node (lf 15906463885) (lf 9150611997831264501844) (lf 15906463885) (lf 15906463885)) (node (lf 69826438324303) (lf 6272640657369000624136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 864790093561856052) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 9150621013826612281444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878685320429704) (lf 1053958870097805396) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12416639157) (lf 9371927873127721943092) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 1103489671583268896) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293461) (lf 6494001592850987663380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3408225) (lf 7674638256163890004000) (lf 1335443)) (node (lf 12013838499) (lf 9150404801462079504412) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8486484164185122619456) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 6051198663690790535176) (lf 16712081639) (lf 16712081639))) (node (node (lf 385031) (lf 810733698323546123) (lf 882806693846089776) (lf 385031)) (node (lf 828759099600830600) (lf 8486313016404165951532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 1026943867054456918) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017742) (lf 7453277314084833198088) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645083369476) (lf 1035926879670681652) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030833297) (lf 9371999926323713490988) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 1103463281693196296) (lf 52232641470487) (lf 52232641470487)) (node (lf 1121531563521802424) (lf 7674584201973245181964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 8855491096656953032756) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 1103478676869480486) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178789) (lf 999900282278887444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7674638258362913259556) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 8486457122796149047324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436399625) (lf 8634112159970596012096) (lf 5436399625) (lf 5436399625)) (node (lf 131407546245291) (lf 828744803935240200) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695903) (lf 1035913683047514123) (lf 8781650074967428808752) (lf 1695903)) (node (lf 3020251173) (lf 864785692227010604) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 1144046255204073558) (lf 6510223439) (lf 6510223439)) (node (lf 16174948529) (lf 972852292208803848) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230220957683957892) (lf 1035927976698888203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 864790090273521716) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 1103512759717183496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 1080989262411497483) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 8634031089679745056822) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709957996704) (lf 1103500667773452336) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 7305631311597431685142) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3473779) (lf 7305703377987562766374) (lf 1368199)) (node (lf 125906229436549) (lf 8634058096983858167836) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519691862294538) (lf 1117009263874195540) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941733) (lf 7305631303900850290696) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 954857684640038923) (lf 1071965575314260038) (lf 11879456909)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 9150666044325327929434) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8781587002582412951560) (lf 1859763) (lf 1859763))) (node (node (lf 14563942551) (lf 1053947873035026443) (lf 14563942551) (lf 14563942551)) (node (lf 11437260579116744491030) (lf 9150539922645040398388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558295504352788506) (lf 134700107022356) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 7084324429206577840156) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1103490773510832196) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 828752502127362080) (lf 1106053)) (node (lf 15101075617) (lf 8855247889082935050268) (lf 15101075617) (lf 15101075617)) (node (lf 6778691653) (lf 9150539929242110165056) (lf 6778691653) (lf 6778691653)) (node (lf 15504007367) (lf 6124949611188743929864) (lf 15504007367) (lf 15504007367))) (node (node (lf 9731940485) (lf 105562176487435) (lf 7674755353052736733222) (lf 9731940485)) (node (lf 1515687) (lf 9150638988642703196188) (lf 1515687) (lf 1515687)) (node (lf 15906414733) (lf 9150621005030519259220) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090855) (lf 7231871349203642138632) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 954862082686615563) (lf 8191327254005001420868) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8855446056262632734764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 9371999957110039068772) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 7305586270103599759372) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 1117009264881107028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 8855446060660679245876) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424395685918) (lf 1103503965234642976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 7674593213570546450452) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3375461) (lf 972878685319921696) (lf 1089541)) (node (lf 15235080355) (lf 8043645193033766928412) (lf 15235080355) (lf 15235080355)) (node (lf 6912860231) (lf 9371927879724791709760) (lf 6912860231) (lf 6912860231)) (node (lf 2040037) (lf 666607515802435592) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 999900284157935664) (lf 81605370723245044590002182)) (node (lf 10994736874783047434250) (lf 9371756731943835041836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 1144037459110920278) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 101164197068808) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295408787) (lf 1053941278180196404) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607889) (lf 7084369478396991160372) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 1103472077786349576) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438225983) (lf 7453232280287582666764) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946329101) (lf 1144034161180262490) (lf 1946329101) (lf 1946329101)) (node (lf 1458330) (lf 9372026952319524274228) (lf 1458330) (lf 1458330)) (node (lf 53332690018337) (lf 1103490771497566246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 972878685588357156) (lf 11074117765)) (node (lf 99517413499043) (lf 9371900838335818137628) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973254153) (lf 8855491103254022799424) (lf 5973254153) (lf 5973254153)) (node (lf 129207851638955) (lf 7969669054559328321544) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 1080949679992307719) (lf 118759604551742) (lf 1140957193)) (node (lf 3288702989) (lf 8486367059599694495788) (lf 3288702989) (lf 3288702989)) (node (lf 6510223377) (lf 8855446081551400173658) (lf 6510223377) (lf 6510223377)) (node (lf 974899) (lf 7969876220142187741192) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 954868683179196480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187605) (lf 8486367063997741006900) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930389) (lf 1103473177566429196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 1071957875780075532) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 1080990361923141643) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719070564040734) (lf 1008906378532274230) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 828753600967917590) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122437) (lf 3408249) (lf 891813892429758502) (lf 1122437)) (node (lf 56628540203047) (lf 8412724189696705167388) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772278987) (lf 8634058127770183745620) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929895) (lf 8191075019440519381000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940553) (lf 1008900880973791239) (lf 999913478834339920) (lf 14026940553)) (node (lf 3154468903) (lf 1026915279752052780) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150612004428334268512) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 5682263784414951669772) (lf 2007269) (lf 2007269))) (node (node (lf 10805747849) (lf 1116998268757737483) (lf 10805747849) (lf 10805747849)) (node (lf 11437512784544503480342) (lf 1026919677798563892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489244874) (lf 1103472078725873686) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293453) (lf 7674521155976508391444) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164884652048) (lf 8264916049926136627228) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644359235) (lf 8855464076158700388406) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 1103512763743715396) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7674737329858134196246) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 6494001599448057430048) (lf 1597573)) (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1026926274868330560) (lf 14295802051) (lf 14295802051)) (node (lf 16577781959) (lf 7305541231908302716936) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 126452897726475) (lf 882806693443436586) (lf 95118293049477)) (node (lf 1450149) (lf 9372062967922403770396) (lf 1450149) (lf 1450149)) (node (lf 129755929673868) (lf 9371999948313946046548) (lf 129755929673868) (lf 129755929673868)) (node (lf 140203907735759) (lf 7969741112153366380552) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161240211) (lf 98965375336500) (lf 8191327255104513048646) (lf 14161240211)) (node (lf 12953460911) (lf 9150611975841031946284) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 9150639029324633423974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050661371723958) (lf 6125039685380314759180) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120407060603027) (lf 125353654517846) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526453) (lf 8634103146174271488052) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 134701180764196) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195163) (lf 7305703368091958116372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 7969876233336327274528) (lf 4630585349)) (node (lf 1351717) (lf 8633941003393546321948) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8855446067257749012544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 7674512142180183867400) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433745) (lf 981870486713761803) (lf 7674728336952530599984) (lf 1433745)) (node (lf 11745452195) (lf 8043600165833586163756) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 1144039658134208598) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713616) (lf 936849886690279432) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12147990677) (lf 1116991672695062580) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 8264961099116549947444) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 134702523547656) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 828759097855049740) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223348365) (lf 1053965467167572064) (lf 88521223348365) (lf 88521223348365)) (node (lf 532525) (lf 8265006136212335362102) (lf 532525) (lf 532525)) (node (lf 1585320401457315872) (lf 1103512761730449446) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 7674737328758622568468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 11611185285) (lf 1035913683047989276) (lf 11611185285) (lf 11611185285)) (node (lf 1477229061658427400) (lf 9372026958916594040896) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1062978719843958954) (lf 7305604282303086018568) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 1144000076319801372) (lf 936856486981271620) (lf 2214731785)) (node (lf 95119232770189) (lf 9371810775139363586092) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206735) (lf 8855464095949909688410) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 981890277923356683) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 9371810779537410097204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354476007636) (lf 1103490769752735756) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 7969876222341210996748) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 1144040757645852683) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1080963973643943990) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 134704671424600) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 7674638250666331865110) (lf 3178821) (lf 3178821)))) (node (node (node (lf 221195) (lf 3506553) (lf 999900283486847014) (lf 221195)) (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8412724220483030745172) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574823) (lf 6493992579054663139336) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7674638256168252833928) (lf 1035922479140667403) (lf 1071978769453793374) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1116987273641639980) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 9371981940512506298464) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139157) (lf 116554004594699) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 1116991671688151092) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 1103490770423824406) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 8855211860285916020764) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 8855491097756464660534) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1103503967784779846) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293515) (lf 7969930271034297679894) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155659) (lf 3375445) (lf 909828290133966874) (lf 155659)) (node (lf 12953329821) (lf 7822230220953321111580) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 954868679890862144) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1103503968992739416) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1400971) (lf 3359103) (lf 7969876236634862157862) (lf 1400971)) (node (lf 12416508069) (lf 9150611967044938924060) (lf 12416508069) (lf 12416508069)) (node (lf 14027415693) (lf 9371954912317672259668) (lf 14027415693) (lf 14027415693)) (node (lf 69826438324327) (lf 7674584199774221926408) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1071971067906097214) (lf 1812127763)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 9372063005305799114848) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 972865490509791368) (lf 1026937269984591883) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1107986675685179542) (lf 8634058110177997701172) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825498701911) (lf 1103473178908606496) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 828752501322055700) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3318163) (lf 828759099197227040) (lf 1204363)) (node (lf 3422871587) (lf 8486322014807327686684) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 1144019866924793920) (lf 15369543813) (lf 15369543813)) (node (lf 16175128805) (lf 8781280757807751200776) (lf 16175128805) (lf 16175128805))) (node (node (lf 253969) (lf 774704900767711243) (lf 7674737340853250474026) (lf 253969)) (node (lf 1515697) (lf 8043591158634331406380) (lf 1515697) (lf 1515697)) (node (lf 6376005711) (lf 1080983764853276758) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485231) (lf 792708305369038856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801122309) (lf 1026919677798285323) (lf 8781623070961850581072) (lf 46732801122309)) (node (lf 16174686381) (lf 9371981911925203976236) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 9372063010803357253738) (lf 52232775721031) (lf 52232775721031)) (node (lf 25233924184) (lf 7674566187574735667212) (lf 25233924184) (lf 25233924184))) (node (node (lf 1286173) (lf 131950724382806) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 8855473082258443518004) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 1103500666968145956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 891813891221798932) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 828753601907441700) (lf 4630683653)) (node (lf 55528357404677) (lf 8043735265026314502172) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973270597) (lf 8855464081656258527296) (lf 5973270597) (lf 5973270597)) (node (lf 1630363545428901930) (lf 6051207670890045292552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433735) (lf 1026906483658555399) (lf 8191246178216592326704) (lf 1433735)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1117021358502264918) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 891787497708175368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670533) (lf 100064618528822) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1103496267042521096) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271902) (lf 101164465504268) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302559) (lf 1035953265466703883) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 9371810780636921724982) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622460577) (lf 1103490772168654896) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 8191291198819703324692) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3359091) (lf 828755801064947750) (lf 581639)) (node (lf 99517413499013) (lf 8265123215508996046876) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500754599946) (lf 1035944469373567060) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 828750301493461000) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 936857586492899398) (lf 5436219409)) (node (lf 1062944631225090188) (lf 8486457131592242069548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948497) (lf 8855491117547673960538) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 8781559980984648679432) (lf 2023635) (lf 2023635))) (node (node (lf 14563860629) (lf 1026926277485690944) (lf 14563860629) (lf 14563860629)) (node (lf 30239992635415) (lf 8486457135990288580660) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 1103473178103300116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 8191327223218675843084) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1117024658043895920) (lf 14966579351) (lf 14966579351)) (node (lf 12953452704) (lf 9150566945342316298294) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 134703730999358) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 999900282413105174) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 8191246166121964421146) (lf 548883)) (node (lf 123708011454621) (lf 8412526031313100505116) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704818755) (lf 8486457142587358347328) (lf 5704818755) (lf 5704818755)) (node (lf 13208400242012121219142) (lf 5534653800828964536328) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 7674737338654227218470) (lf 9887580933094851559428)) (node (lf 11879637129) (lf 9150620974244193681436) (lf 11879637129) (lf 11879637129)) (node (lf 15906513093) (lf 9371972926716181774420) (lf 15906513093) (lf 15906513093)) (node (lf 110620845065368920025317422) (lf 6494001586253917896712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 864790088797028363) (lf 7969903274725300846660) (lf 10403094675)) (node (lf 62126769446959) (lf 8412724198492798189612) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531270608053633044) (lf 9371981942711529554020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320413320) (lf 1053958868151468043) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416639157) (lf 8412724202890844700724) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1103490771094913056) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 828753600833699860) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3440993) (lf 882806692772347936) (lf 1597587)) (node (lf 15235063971) (lf 9371765730346996776988) (lf 15235063971) (lf 15235063971)) (node (lf 5839052867) (lf 8634058116775067467840) (lf 5839052867) (lf 5839052867)) (node (lf 1974503) (lf 6124985639985762959368) (lf 1974503) (lf 1974503))) (node (node (lf 385055) (lf 810733704162213916) (lf 891813893100847152) (lf 385055)) (node (lf 1400875) (lf 8633886968994110799916) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1035951066443415638) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017710) (lf 7674638242969750470664) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371454885892) (lf 1053941275965161479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460881) (lf 9150666019036560490540) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 828753600296828940) (lf 2007277) (lf 2007277))) (node (node (lf 1946378261) (lf 1053962168632688730) (lf 1946378261) (lf 1946378261)) (node (lf 2039993) (lf 9150639001836842729524) (lf 2039993) (lf 2039993)) (node (lf 1144036915530023070) (lf 134702523793446) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195173) (lf 1071957876316946452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 882806693040783396) (lf 11074084997)) (node (lf 11611185315) (lf 8634031075386093895708) (lf 11611185315) (lf 11611185315)) (node (lf 5973270537) (lf 8855473088855513284672) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962059) (lf 7231799291609604079624) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 1053928081825431559) (lf 107764488110142) (lf 1695919)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 1144050653250650198) (lf 7583965263) (lf 7583965263)) (node (lf 1085498367919390896) (lf 7305793433487435923464) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 1053942377423388726) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 8043645206227906461748) (lf 1466515) (lf 1466515)) (node (lf 8120901717) (lf 1103463281961631756) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 936849886958714892) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 8855392018564662329398) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976446263456) (lf 1103503966308384816) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359031) (lf 7674566193072293806102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3506547) (lf 7674638259462424887334) (lf 1630343)) (node (lf 8412526040113556504708) (lf 8855419025868775440412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1144030862041071700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 7453205256490795139080) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 94567060389932) (lf 936859785516154954) (lf 14026940557)) (node (lf 3288719399) (lf 9371900847131911159852) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9372026973210245202010) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8191327221019652587528) (lf 1728691) (lf 1728691))) (node (node (lf 12416376969) (lf 1080969472745799744) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503578662) (lf 9371900851529957670964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 1103489670777962516) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195149) (lf 6493929535256949604372) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293661) (lf 7822194192156302082076) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103496271069052996) (lf 15772442787) (lf 15772442787)) (node (lf 3408201) (lf 7969876227838769135638) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 738678303980027936) (lf 1138821)) (node (lf 123708011454609) (lf 9150395794262824747036) (lf 123708011454609) (lf 123708011454609)) (node (lf 5704818693) (lf 9371900858127027437632) (lf 5704818693) (lf 5704818693)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 9060401163) (lf 7969930279830390702118) (lf 95118293082253)) (node (lf 1368201) (lf 9371999917527620468764) (lf 1368201) (lf 1368201)) (node (lf 129756332376260) (lf 9371981933915436531796) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203907735787) (lf 7305658325498614562824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 954862086377865268) (lf 7969930297422576746566) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 9150593961442522431532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 9150666049822886068324) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 7674521151578461880332) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368998033136959498) (lf 123154362794070) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1515703) (lf 9150593965840568942644) (lf 1515703) (lf 1515703)) (node (lf 123710025195727) (lf 1103473179177041956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 8781397857995132813332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3391845) (lf 891800691847708704) (lf 872488965)) (node (lf 12013887651) (lf 8265006121918684200988) (lf 12013887651) (lf 12013887651)) (node (lf 6912925767) (lf 8412724209487914467392) (lf 6912925767) (lf 6912925767)) (node (lf 2040049) (lf 7231790284410349322248) (lf 2040049) (lf 2040049))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1071957878195994672) (lf 1187979)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 1035953265466703958) (lf 14027448523) (lf 14027448523)) (node (lf 9372022478413690945710) (lf 882806691161735176) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108525670547) (lf 1080962875676033076) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 7822239241346715402292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 1103473177297993736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 7674593209172499939340) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88521223397525) (lf 1026943869403299936) (lf 88521223397525) (lf 88521223397525)) (node (lf 1392794) (lf 9372062981116543303732) (lf 1392794) (lf 1392794)) (node (lf 53332689952801) (lf 1103496269055787046) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 999900283352629284) (lf 13221601413)) (node (lf 125905692565667) (lf 981870486714236956) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352457) (lf 9150639008433912496192) (lf 5973352457) (lf 5973352457)) (node (lf 1071986469458690250) (lf 8191029983444245594120) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 1080949681536499740) (lf 122058139484222) (lf 2214731789)) (node (lf 97318390292645) (lf 8633941012189639344172) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 9150593986731289870426) (lf 7583965201) (lf 7583965201)) (node (lf 811091) (lf 8191237149027105013768) (lf 811091) (lf 811091))) (node (node (lf 10256777044239291965446) (lf 954868679756480523) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557072917) (lf 8633941016587685855284) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 1103478675124649996) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 891789696731430924) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1026920777310191670) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 134703463465030) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 7305658333195195957270) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1187977) (lf 3424633) (lf 909828290939273254) (lf 1187977)) (node (lf 10846928735012479320070) (lf 8486511165991677591580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 8855419056655101018196) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574827) (lf 8781370829800298774536) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11879587985) (lf 1008900880973791243) (lf 1071971072872398928) (lf 11879587985)) (node (lf 4228243499) (lf 1035922479141011500) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 9371972933313251541088) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 5903624713299868942348) (lf 2007253) (lf 2007253))) (node (node (lf 12416458901) (lf 1144019866924613643) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957911) (lf 1035926877187522612) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244826) (lf 1103478675795738646) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326221) (lf 828747003763834900) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516225552) (lf 8412490002516081475612) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570650179) (lf 8634112154473037873206) (lf 5570650179) (lf 5570650179)) (node (lf 195719848542276) (lf 1103492972668338246) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 7969885235038023893014) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 828753601639006240) (lf 1138823)) (node (lf 2885984291) (lf 819740899860201500) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1035933474257289280) (lf 15369543875) (lf 15369543875)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246853) (lf 128651921014795) (lf 891813892698193962) (lf 10537246853)) (node (lf 12416491657) (lf 6715425585324827770924) (lf 12416491657) (lf 12416491657)) (node (lf 129756332327052) (lf 9150666041026793046100) (lf 129756332327052) (lf 129756332327052)) (node (lf 140203907735727) (lf 8191102041038283653128) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 981883680853491723) (lf 8781623065464292442182) (lf 1220629)) (node (lf 16174686383) (lf 9371972904725949218860) (lf 16174686383) (lf 16174686383)) (node (lf 1098995421161226388) (lf 9371999958209550696550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 6493974566855176880140) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 126450683002891) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 8855464075059188760628) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 1103489671851704356) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244315) (lf 7453277320681902964756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 8191237162221244547104) (lf 1409392645)) (node (lf 29140078338083) (lf 8855301932278463594524) (lf 29140078338083) (lf 29140078338083)) (node (lf 126457193447558) (lf 9150593972437638709312) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030076604459) (lf 7969660047360073564168) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 1008892084880637959) (lf 7969876242132420296752) (lf 1695889)) (node (lf 15772016811) (lf 8264961094718503436332) (lf 15772016811) (lf 15772016811)) (node (lf 13893198023) (lf 1053968763756265558) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 972878683709308936) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14295474325) (lf 1116991671687872523) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 8412535051706494795828) (lf 3691405347) (lf 3691405347)) (node (lf 53332287348821) (lf 134699301715976) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204243271902) (lf 7231916387398939181068) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 87971467575444) (lf 1053965465221333003) (lf 87971467575444) (lf 87971467575444)) (node (lf 532509) (lf 8412580088802280210486) (lf 532509) (lf 532509)) (node (lf 1585320401054597152) (lf 134702523826218) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162411) (lf 7969885233938512265236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3441009) (lf 7674737337554715590692) (lf 1105927)) (node (lf 15369347237) (lf 1053928081825906716) (lf 15369347237) (lf 15369347237)) (node (lf 1477229061658411016) (lf 9372062987713613070400) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175177963) (lf 7969687068957837836296) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 810742494416699399) (lf 972885284000301124) (lf 3288473609)) (node (lf 97318390243469) (lf 954857684774584364) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 9150612001129799385178) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 819742003734659206) (lf 1008911876090232839) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098977826827436180) (lf 954862082821095476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 1103496267310956556) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7453376395475658784780) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 1080992562489983082) (lf 10805829783) (lf 10805829783)) (node (lf 4362477601) (lf 1116992771199778870) (lf 4362477601) (lf 4362477601)) (node (lf 7181459491) (lf 134705074077790) (lf 7181459491) (lf 7181459491)) (node (lf 3195205) (lf 882806692101259286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 352267) (lf 3539321) (lf 1071957877524906022) (lf 352267)) (node (lf 12282355879) (lf 9371954881531346681884) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 828752500516749320) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 1053936877918584839) (lf 891820483057057854) (lf 1204243)) (node (lf 7449600047) (lf 1144008871808516140) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 9150639026026098540640) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458889) (lf 1008922871206674439) (lf 12416458889) (lf 12416458889)) (node (lf 828762948696850582) (lf 1144013269855027252) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826911) (lf 1103500666028621846) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7674566191972782178324) (lf 3260687) (lf 3260687))) (node (node (lf 12953329823) (lf 9150359765465805717532) (lf 12953329823) (lf 12953329823)) (node (lf 15235326147) (lf 9150639002936354357302) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 1103496271471706186) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 8781587010278994346006) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p36856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45be200916ea26701b4899529f8f4e07ca94ec66d0e6149169228072a53701f408181a903254a662f68032a433037c90c529789261cc23e4c2f101c60f7418947bf8f7e0ad23e0c7c90f8145ae33884968ef317148b540b5816a129c2db877911021e8c40081f70622136a94ac5c709d5110e0378442a52703e427552918f261f52947c5c3251b07842d6528b8cca0b92944c6970e891f6641387d8a50f1b9c3a152858b0e2bc23ffc7db0ffd4a0e3b6879b91021e6a8ecd1d904f948d603d80d905a6010404647bb802648d43dd52818202054a93fc08503ca49d293ec02f003210aa93dc2d301b2475213cc06504f102d607384a701691dfe3bf80b4a4f301941b491f4a4ef03ec25c80d0a4eb03ec939c4bb01a149c69078090863b0c74068526f863e03423c5c8550f1549b61ee81f2a4d703bc0e2526980fe48723f1c7e30ec11f963ce87e4a4cf0e5c1c052658c1e21064348840a47b48f40fb446f87e211ba8fad1f50169475e17a91d68fef220c3fb432d865a03428fbc0b523ee0552240c0890901498e036830301a1092612483bb0625498625d85aea3cf0da48f3525f806e024292ec7650f851e0e3c180b4a4b71cd41ea525980c20552237c63f08dd495e3bc80b4a4ab0cc41f34885a3b209e2434c88510d21b6a3bac7750f7549460309250a4a71d943e55251807601ca927c0dd05de479a926c06123a148061ee8316a3cf018490088270f7609dc006800523cd480603087690f2e48028fad1f504f5492e39a83d28faf21543eb52498f261e7a8f7c013016a47bc3a547c5904e1f12923c0cf09d51fb63ed87eca41f483c05a477b8ef602d2922d21f03e5490e3b28770a48313d42c08568a47f160467b42b180fe0ac291ec7930f4d48ee40287db0eed1dd6413877485bf1bf42c187d080ab020c07682df00a948e610381bea46f08542e847578eae201291ac8270ea148ce1f1817707cd1d6e3ad880ea4631bf4391522f91162076442881c90ef21e443b47818f0202d28bbc81710662242404c88510111efe3df9177062548b610783e6a457138c36752298e0e161c39d48879112221c8e05227897a0342912c4c90b55012e074804a90c302ec060886085670acc05a91ef0f81488e44087bea4430894306827c8f6f21c43db521f8f4e1d964388764a433019490c521d80c602d48fb8158a4370fec24f5219807201ca3b7c8830edd474e8e98314a42f17e48f0c6db23c220d202ac0550149485644187c0a3eb47d43db5213841e0fa2903c065240d48460e481ab016a023c907c77911021db2906c0d905a60c52025c08300960292905cb27164719dc5914757816a1d5c3c1477d8efa02d23f3c8710fcd48263dd88270fd5481e1128278a40b0fc42988438a407041c3e6520180e6000c0a951ff811a0c4c8fec76f0f93220c3e451fb811247e625b80d08f9b1f3405a479390e21e4a8fbc79323eb21c43be47cd8efe45cc0a947538ea61f323c7c8810f1d478e031803b01ba474603980b523a21d823d0c8550f4145e68bc83128f67478c3d951f383a2054a8f8c8810f651e76441879c8fc722043f151ef91061dea8f6c7a303e947ae07191e983e602d48e887a28f2b1e5442a87b8a3cf054c03991e58f1e478e44087608f0f220c3c351e19112219a8efc0e323a947763a987baa3b7222c424c885109147663dd80b50ea61e028ebc22504ed475618991d3816a1f1c8e8c8810ef1473e14e83e890c3014c05247598eb221828e6c6fd0ebe1ce28e5c4cb092d4726131917aa28b1bf48a251c78d361d023e8c55109a6461a3aec75d0fa108d611982350de1471640787250eb71d6c43e475f8ebe221a8e1c6ff0e41470637e873aa37b1be48de475f8ebe21cc39251bf8e1610dc29b51bd86860d6a8ddc0cf0b5946e638a86f3072a1cb28dbc6fd0e4908b61168032a36b202c28651b38e121cea8d8c13d074d1f3e44487ce874f1bcc1a283a706b546be4048885105946b60f4813f037d46ae1d191a6a353153439251a78dee0d140a2835aa34b151421b911ea3471bcc1d5872c90d721ac36d51a189ce1b3a405c8791015467e3888740a33b201c40dc8891035466e40d888910e5466629b8807102322244085197876a0edc1a682c2a32b0cd419080d0a32700b401785f0a32308e418482c2a31f1b7c398518d860e0b0a8c5c66308f6125a8c4c7370d7a221c444885aa30f1c848c2c5bb230721dc43c882ea30315048bfc4ef0a1545f604484bf080212028bdc6f9073a0d628bcc7b322ef22043e35175817602fc2d347d391021f4a21dc06f087545ce42a8794887b10f430a861d0de145c61a28358845f030c0648032845b08b411786f0a2df01bc25f843aa2db1c442d2516b897645a60f085a6a2cf128c26d51658de61c4439651638b8a458625d84eaa2bf032c10c515d8e221c5c31c515b860a1ad22d4c06f07f210f22d2c5a9019a16928acc4b909d5455e0f085c5097616aa8aac4b90875454e1368259006545463708730a29f1c8c2fc914d90ea20de4428836a2971b848a4c6710e61451e37786e703c60e0a8a2c7230e72450e43991419112221a89fc6e70dc20e6c2ad872ca27b04740d2513b8e061c9289ccc13077a2baa89bc4fd09fe00ca89ac3110d8544ce1188307050944c62c0912f89ea159a896c5490aa2306a895c43708b1) (ReplayFast.packedGroup 6 0x4dbe134835ea6db09a4995c34506bd24ae051932a919b0f041e2892b119a4dae1a2931ca6cf19344ee86fd26ce1c929b4c84d0c914d9e2a4899ea6cb108c3035363878a0f04466813d12554d6e37c892b07864d6c46653618df21cc29afc2bb0771274e4e986478cee191a9aec5e30cad4d6e0cf9359876a4d5e3718730a6ab0f244b55353841e0f929a8c47b0ae94d3e4048587269b20b42dd534b833e15da2b5c5830ad54d1603e808109da13ec9a251b5a36a207a9a4c6650e614d1e43a8724a53b1bd494e533b828e147a2f2c5e70bca00ca99ac54d0a1a142c08f840d2657071424f81e9099616fa98fc4fb0ae9193698f8821109a193499a873113a61bd4995464da63e2084426881f10ee19b44e3932913a64cec326432d810201fc323431b86360cb29a2c56d1359083634f80d083fb08340fe80d0a68705241af5341827e146a99dc6fb0e221c8c4ec531fa6764c7c4d6533d84c60d6298fd31f137616649a085750e861b7499e5341a63e26ec2cc9286a67f1b8493d533d8df61c444ec931f1376166423d89d3267a212c43b8731090a172429e8720a67b4ca494e89c6a67701f4040856d09ea267a99cc9ad261a262a99bc2bb0cb14c7e98f807d01024cdc4e987310df21bdc37186f51256262c4e383c32652233442783b51046067c98689aca66f4c7c99ac7310df21b8c49583c111fa4cce15d83b2a6630d141d9532f86561b3a98fd31f0cd22752996c22b05854cae99489c68c9b199447e83c112560d143a0864d07654ca6040807f261d4c7e35c931f0ce2198c47e83c112560d143a1874107660c2426486b0a64f1924992c721264721dc425532186460f8a98fd31b133e1c444ec86fb0dd201f41da931f135a067c46683c50ce223f298fc54726314c760cf83b4a6371b743985319a4824c5e40f931590ee1c92989c4bb09d20342988c08100fe199c32f89c713a64c3e2eb8648a61b13c42b647eb80ca1fac3f391dd26171df4984c00904f14c1e04084af10a14c1604180eb01a121064208610a437486c24052d781f24b5a939c1e101f249ca981c1b101190f3e17883dd079d4c062f48656a5ff1e043ec83cea1774bf4862845521754bf6224844f217d4bee042859d0b32034401081a4a5f319c424e52f78ae244f2965c08d259607d2922c3dd039a4912962c1d706d2054a961c661258904be3c487b10e9a4b0c09752f58d8e13aa94cc5ef25314bce2af85a6a5e312ec2d652ef8c121102976c6f70e61101620284030de14bae1b4810123ae1e540a952e990aa207c2b352e78d3a1cfa972c58103e94b8e1ab8128a5c3087492887b304ed4b7e1a18358a5bb0fe48aa52db8cc619728f6c78f23d9196e34b865a8d971b2c39852d981aa00dc03952d78b8a086296ac10703254b4e3348730821b04340af48678eb2219a968c02f08754b3e0fa92cd811e4b2e3b787a4a593488421552c7898a1102962c5e30cb94b0e209824ca5831e243b852bfa56e13aa90fd21f03e94af61fc92bb898a10ea95cc15522e61d3a95bc6c90e614ad61fc843aa56719b424b52b18de61cc2957c1550f1e1e12956c53102b14aae42891eca553103c09552a78a1204aa952c78b0e9d0ad611282b485c30b843985223892a1cc215ad22305694a0625c8442a4f7198c39852778c0a10aa938c8170db50e1e1c3876ca4bf1d9403952598c0a495e1fc842a8f7f01fc163821f0f7d493e8f28072a4430ffc1fe86f0a4230b14052520580e647948f95201906216ea8ffc0d900820b4c8ff43878f36064a1bfc37f0dd20e1a05ac0e701691efe17687bea3ff01ec8ff51f580f649ea8f1c07b24e122160328884911301948fa488381ae484221ec06f087922060e591e290f30bc4900446f810211ba438c067244121be256920490db072c940486b80de49da431c1cb24b121660e5924e90af01ec92f407380c201ca0c9c07d032509de0328276812301ec048409380f6024a0cac07d0329065e03e8196811b01ec0464469810211a221cc067087109f6032827c84f7019413d415980c605620aac06302a9055e031815682a7018c0a944678102119a235c08108d511b6040846c811f01ec04742b580fe0ad242ac87910d5210e43c8842902b21e440a483990f220e23a6c8710e991ec643887b08f1321c43c448519102495a3a4c8810e9120ce44088508feb22043fa4831906620c2411c8331045205e4198816901f20cc40747f390661fca426c8631099211643188448fe3218c3f8483b90c620ea3aac8890ea9211e4448846907f222441f47db8fb62162414c7db105120663ed8818900b1f6c4024827904e215a3d4c8550f511d2e441874a8fbf220c3ef47af91061eba36dc86f0db5219e43686da8eab219c36d40138eaa004a3a8c75100251d3e3a780128e9b1d34009474b8e96004a3a4c7490025491606e806124894a8e0e982f7079d475e03291d6a3e7041c03191f2a537072494d5191810e46428c6c087231945560379154a54303d48ac516381f2458a1aec6f906b90d7e37c835e850b01b414242c3810e0b0a28dc6f70a35057e035815e814b020c05246078dea181a290c6f70a41147637b851c8a331bdc28c451f8dee147a1adc6f906b50d8637c836086b31be41ac472d8de61cb289ec0852279069604281a4887f01bc21f444180de11028b8c6f922e1)) (q (ReplayFast.packedGroup 6 0x3ed2a48c06f00d238e42228e36a91f0d141ad548d8c6e2692a45c44d08a6436aa42c025002a180c215548380de01a4777844d223951eea3d83af290909d6928876104ea2142a3dd471075e520c225947aa91301bc03680690896115c74b5471875e51c2a43c06f00d23bc43068edca20b01ac7fe8369220951c6a38806929063b04a38948300de43e422790eaa90703240629482a90b032406290f929071cb438885aca90309f43ca8158a8ff032405c866909d551f6875860d21f951ee03790eaa8f31ceca3bd201112151d600a80230cda19c4137496b8cde09a44b58358a8e315641d780c90172009400a863709d651c4a39c635085551c60348ebd00de51be873946d88924372a35d435269949c63859271237d51a627791bf0b7620444155467819202e4a055465864e0b0a1e7c1cd079d47968f28156a8c70bbc3f5546185de2212a2fc34b0769517610e945b85fa09e2a2cc01d004a00ac01891370a39515e1178442a8ab131c22154538e321d02a28c2f301b21df2a27c563032d496e0ed82ff24b551360e8810702b1512e17a827c823304640af54498df245224d3c21709ca1732141c7010df60a0c65385990e850a0e38086fb0e061bfc6608bdd0e861d042cf859d0d561a841a5855f134e26941d982830769511e42688208507034427282830586026c3389446850703440168283034a0e241c081fd013205940e25447a436126aa22c39107c9510e0358069042a061aa20c875106e17daa1fc7170e7d0e6638a83990e5950f620a943b8bae17daa1cc38f237950de38c8742a717160c9c586d70da6190c8ed8736a717160c9c5942ca86b152ca19c41526ed50c642e86c2a85f11ec24e49d38cee175c4e9864282730d2409c835ea85b160c2b3542b8cea177432154298ce2028c17254278aae4c42a12c3e3061a1afaa11d0e31d86508622490eca83f3a44839941d889241d2a0dd06720ee18fc83f54199072217aa0bc083010e19bc13482e6a82b096c1b054138ab21cb28e3c717238d50461f891eea8171b1427552c38112021c96180830056005c331940a8cb7197c32d540f8db65036407850a9eef3dec7bb81ab1e01501e3349406a81710ac24e540381060214a015409895e1a444138780a80f022404184e3093550162eb85f8a807083c0e0540189e214329ffc089010a13ec2bd53fd8afe15a243fc83b0bed1d7604380830eb9196e04480870cb51d7619182e486e31c0c1b887250eba21fa9fdc29b07d14fe6275849aa7ef160c2b453f5840e0f929f9c083010a4fc610481c0a7df215444653ed8d2e1b3a9f5c6d10dae14da11bc23704721bc29f4c07f05da1e029f3c065043a1d229f2c081095a21429f1c2fb03b61df29f0c0d901c6384a9efc14106c14f769ee85b30b7240fa9eed1150b6e40f29edc63b05854f6638287388913122439853d781ee4f560f080d0a7a7437c22990f2a7a33ea42298fa4a79f131c22053cd877a31129e5cc5b077a2cba443c88710e54f2659593c7877a315a9e2c4f10ad14f0e8a68722a7832ccc9dfc3bd18bd4ee69dc8c32a77b2bb41de8c148bfb175c2fe53bb98220ef457453b9877a2c2a9dbd3230c894ed635f93b38eb221ea9d8cb4307762f0a36ad22f0ad10dd607c80eb1e150db61b686d506e93e5e17782f31f2d4ebe01b808ea75b158c23353ab8c7e11a29d4c7a10ee6023a96ac1d125a947f602091fca74f497c3b853a581aa00dc96b81a7011d4a9e02392a6a747037c03953a18202041c77a539f8e961d8a8fbc06323ed49260e881932492055292ed25d05614e7611282b0a737017401953998bd64e5e38d86f08f830bb418987c105614e563368606a3fb0b4c04891fd06294e4e35d8316a723078c08a815e929b12fc4a6538f8c8a4e3615783b2a717208c4488821109a19dc32193898da21cda346c34b076516462c8868d0e6d4e1e05181c4a70b08541f2538383d216f29c0c5d50bf14dfe277853f0a194df641f8834a42f175490b49dd8b7a2766418889093ab156c2e549bb86460fa24d6c13d06b5267e12d8358931704f447ec3a306b523361cf835a8c9b23f446689ad13aa2764326855b1375193632689dd0a7a27544ec807d0102160c2b5881f103a202c40a882d0b7615644c5899f09e2460438384450a6d4d9e27d8518a6c70d141da48cd93aa276437988cd0e614d6e37992d2a6ab197c398534589921ad24a6c401088523f647e9363129944fe3378730a2471bcc8a448fd91fa19c489149d38bee271e41c884a929b27544ec86f3129a1cc24b5c6ed0c0d25364a6898b010201f44b5930d135a233633888cc92d725344b5898a919b233447e496b904221344b5841513a6271a891c9d5256227624b5c96b103d3d9e1d7872c92d7202c8c0899e929b4c444d6864d13ba020403d85210a364d144cf88230e0e163c448896b0e7625342d2912309163d9a4a6c6e713aa276439689d513b219344ee913f075a4d544a6496b8c9a277438386e713aa27642a289bb227e1cb44a683ad12d60f2439d53398b0616f2988c4fb0a3527564ea887526cd275642489d52622207403e80810e621bdc9ad9338a6f70d141dc49d593aa4de638f8638a6ef202441b85f70dae142a9bac58f0add4dce27d851e93ab4d9c43a884913a74dc432689dd010201fc333866113a627529b8c6f50e61) (q (ReplayFast.packedGroup 6 0x8a4113875487e7183417e877d0fce10e400783f507e648741b583671c6b1c844e7c75510e5265671f844b1c791a6e0348e4100d638a471982b50d3638ac0c18e3f089614ac71e85c5132d1a6e0348e4100d634b40f481870d3617042ab8e3d2956524234dc53d00d601a471481cb00da38bc7208d2d056a0324062805f28e222644cb85ad0b4e270c2ae84370a5e14d421984fb1372147c38b869b1c7a03943908875106e1804378833910d238d411482fb06d24762300c40d0ba618042fb89b68d371ccc03580691c52072c0368e2f019202e402f84eb0d721a6c24184911c8638ec70682fd01ae502215ac0c9018a02e4037806d00d601a402f85b10f160ad4a3889cf132a38f471c8e331c52390471f84eb030638ac0e5855d0b4e157c27d851f0906124471d8e0d010212ac1f8846701ae1b34a3387ff1c623e5c3c1506380d601a471481cb019202e4275806d1c5e01bc71c805f0d9a519c7188e431f2e038c259860d20c610e4005800f23ed418e3f487e722e61df40038154932b273c2d882b500de01a44ca8eb902fa3b724e7c5b120c52656a3889cf28e21e2c15a80c9017201b403489951d7a3a44275946726123b0a4cac17d132a0ad403482a11d11265615a899500d251cc0be9104a8e70ad4a38878b139e01a477494639a92424a882c1791ccd265606480b9056a441427586cd132a05f411e806d00d20ab28c2c2d323c5265606480b9056a441427594670f1651c48c294630aa2152c4ca546380da01a47788e9d261318343179462a30b01ac03481e9031a1e2ca38813f0752461420693090aa21c9c22f87f38fe621f2984c8d903de25ca8c2c0c9018a01a428c84fb0b4e3bbc2238ed6a20b1e2ca388069220a51cc774510580d21e2c429c17d1d790ad6429930902fa0ad2441c07d11050ad63c582b5089e461488254af8fee1ed2a56c2fb23cd441615a844f10a61e2c06480b900da52b42759065a12e0a8483282a72196037c177910525c152b615a94710c5e275c21b89a8856b4c24a3882b5139f15442a58995028a04fc49e83c311b10ad64299309295a1e2ca3880c9017201bc88b84eb28ce1b3488f90c5230a275c150863320c20ad4344c17720810ad601d806f00da424445180df05fa01ac7fb888100e61a241d1876113c60ad44e782bb215152b63c59471019202e40379473222e520e31784eaa8c746144eb53098f16032405c806f26123ef4275806f1f7a35c495b530990a61e2c224844f1ade424c7d94f8b85423e2a7d9d2771f8a01b47ca82ef01be01ac7ba81831efe072c8f38fb2a4ef0a9c7d05185a30a1c9a6b7c025002a1bdc37a842b1add431e01b91d090a71e2c06480b910a63ea46b592be90a7214c0bc878b20c637748799093a8fe1cc2831d47128e5214e0358069031a51c42ae851700d201bc3c5946f28ce508c06480b909d61b3435c80c500da01ac02f906321b643848398fdf205e12cc30685ad05fa03740e587330d22214c3ed87b726121e0a831c06f00da01ac02f8449007a41d47f09031215e0bf406e81cb00e61d843b18769260e1dbc3a990e5062e121c0f7808f1e953ec6012801524ed272ea31800b08711e2ea38806f00d224dc3c58eb908ae522c87489cb1f4e3de628b855c93971e2c037893700d63f84036907509aa04044e587610f1e4b1486849df8256141c2ae49cb80d201bc75c803900e51e2e49b806f00d61e2c4e58ff88f17135449b88a113be133406480c500de1e2c7e085a70abe3ec40078003020e3de42b98fbb08ce497c3fc4fb180de3ec492882a11f113ec6036806f1f261d843c792c51f61410e01b900fa74e023a3c5d47109aa24dc45089df29061574283818308a603140378021007204044e59043221a144c9608f650f16069c0d4900f091615d40d2478b80da01bc849803902561e2c3b392512432418c14c90c6a58306c496049cb914251c4269893713be520c2ae86f708a6115c06480c50b4e13ec28f84231395520e2298457019203140378dfb2906442c2d393112957521439849df9142115c0be84d3126e01bc2298dfb28e24a744e5c7310cd2277c4f389cb0bae510439354a98dfa1cdaa4fc47b0cad2286a3888a128e715442a289a89143134c49b806900de22840368e9700d6394426684d500be3b740be81831c7239b408081cb28e61f341b48ec6a8e701b403780691d2e0bec76348a180d201bc6a192d31141258633880a3093d24de269947108961114a4f89e70e4e21d44048937132646044d24937889a112c034893728e63afa49bc4d3293e0ea41d18961077624daa53c21d28c15296a38855ca93f1114226844b28e203240628069293e3b5475b8ed7294a169c27d817d0a3d52960348445089a112c2ae8ed4a9470fc423354a189e2142c403881b253615a2a4fc025002a5274319842aa93b19a497649cf920a24f412289cea9270da43e64e119c22384c0d68e589c2306c40d48e10a8f709142ff54738dee4b4c226844500d23adc28b853d09a651c44f3872710fa20c4035806927060612960c08f258204aaa38d47128f61cac2ac806f00d2009400a94931d7251cca45549380d2009400a844d088a524a4b7d48b1d7125864b084d312dd526e2ea9270a9330d2c1c249df8cd2198c4ef54978baa17daa4ac4ef237d524ea398eb6a92301bca48844d08a6) (ReplayFast.packedGroup 6 0x1bc9658fbe9f8b032405c806f09d63f14a438dfb256d521e7e29473819202e427584491eba4adaa04c4b100be07642988897221b037c177885123ee1d840018072a2071d840394fc59f8a15142a483af138540e681c8e3f80de01a48818e3f056a5024a398177221a149c7e2510d80de01ac034910ca8e701a4a315409856a38fc2bf92cb82ee172a71fc06f00d238e46968e3f088e390471b4fc5819202e427589970d721544a4689a8932b01bc4ca8fc51f7e115c7de4fc5889e11347e2499580de01a44ca8e38a21f16d4738510d9ca239b429485b5132d43fe0378069054e229487f91039d723afc69e84471c823ada87fc8a5207301bc81c90e91bae115472090daa0732294224844f1eba390486f48a580de229481c844f214b11348795039a1d2264e22b90e690a737ec22a8dec8d3737e42298dec89ef01ac0348e731dd239542db8531132d0ad634d8853056a113422784f713260a9c87949938892113c7ae8e410d130a9c86f44f790a60ad427b86890d3611242278f5d132640e27aec9bd1be1264e2278449018e01b4035805f00461cc424791151fde421c97e85c5090a037c177903d221e072c3388663092612ac1618f5d1326429281cc44f089a4b2c87942b589ee1a2434d885300de0ad481c84572596439a81cc06f259643a215ac8530d3601bc81c8689221a171482080dd21d20ad48ec910b007a01cc035806f1fee171482081cb01ba1d9c3d481f7054e43141ee9102a0731a2434d8853221a17140358069031a214c22a86890d3644342e2806f23b240e487f82a7217543fe037806b1fd601b4841885906d243fa4c9c037218125564aa831113254e9e06f806f00da4124799803b22330b4c9d38856a21b01bc88e8dfd08aa115c8868e4122314fae0eb91e690a71a6c34484f710a62294965c1770ba13b464439230914b01bc0348eb91d7e112c75e48538d121a6c429806b00d21714452818c9d130b4c8e94e7b8cd61cc2452c6890d36214c2e2806b00d247641509409114a39547398e891daa072c02482a71d62038c73d87309d070bbc10e82d323c6024421a87710f6e09e273dc06d00d23a74177806f1dba031c02f8023090a19c433184931dca0b0c71184ab27d5229615a86890d36214c8ec940905421714063806f00d601a40118e831ca239b47428ecf039601241538eab01c61cc4338866309260b0c70e8e7b25960e8c0d388a49d0717140358069088e393c73581cb054e3aa4071873100d201b474a82ef1d06031c02f8023090a19c433184931da20b0c70d84ab1cf601048f1540980de01a46a48d43088e35029f5ce7b23c5476624791bf937a1cc2746c06d00d20bbc1768e8c914b23841e188a49cf70b2c1698e7aa20b26944ac831111dd26f601280150dee1bd4215485380d201bc76f8eef088e3b5c2258eeb1a96390234dc68909ee01a44de869b0b82214a860c2cb23c5214e0be8ec08d3713dc34489bd0d3601a4429844502fa155c69e94ab1d6d214e4de806910a613da7bcc19f28bd1a6e4de869b09ed26f634484f7137a3de27dbc4850e6126f62248453081a01bc4de85c11f6d26f603789bc9ef31a2427b806f004a00547bc85c102fa155c860842b290a4dc2860d48b21b9418681c844d20753ede0be90ea9ef3155c7bc4fb3854e43027bcc9c102fa43824e0c025002a4a742154981a1ba17048704689856a1a244c089c1137126064c0947109ee3de427b868913023ecc06480b900d23edc75b844529063af27dbc98102fa13da7d9c025002a3ecc28b8fb89f67113406480b900de18bc27589bd82fa51ba4c0cfb71301180637b806f00da21d441b86010c4a1bc43508339137a21a42eb8423136d270621b899693031a2415a94711386032405c806d00d226042a78fb31d3a270476a8445082a3ba483089b693830ad4a3889c31302153c20689c0a0c313aca338627290e26e27d9c2b528e2270c4c0854f0d1211244c089c19f661c9a344c2b528e2270c06480b900de01a43448fb71302153ca528edd2216114c20a911720c226da34dc06f00d205f475c4689856a13dc34d8fb7099651c44e1889900de01ac0348025002a2604215854f0aba3e5c76e90e91fee0a846b78633054e270486284cf05de2204344469b856a13dc01280151f6e10ac06480b928e21a6c830c63309d53ede15a84f7027e0514490c8c10786248234dc9c300de439c0be869a9f2f01bc03690912912423a6b7d06108ae417a34dcf97222d13de15a869b00de01a471c8d6f1f7a3e9c22b8fbf0e563edc4e1889908a60384a48806d1f26017c8828423132e13dc4db510580de01a471c84571f7e3f06395855c9f6f1a6c03780691c7235bc7de84571f7e52446b893089f6721d4404851089ef1c04390887510e620dc40893eb0a6e17ec27b84f9007608749cf92509adf01a4037869b1f8201ac88282b50d36132c06480b928e2270c27586330c5e26dc4dc8d6f1f2f15244cb4d6fa8e2270c37f872110f621cc3f8881108b2103420a89810a3e13b48df89968d371a6c2248f971f6635bc8494fb3889e11347d98fa89f2f1a6c2248d6f089e11347cb91d91f6e3f14984c557295547660358069220b17042e281869f7318ac2154f979ade3f1c7dc8e41891e1cc271dc07b010238342458e3a8fcf01a40368e2f05de0fd61538e30844f)))) (q (q (ReplayFast.packedGroup 6 0x3242ca80b904ea13ac1f980691c6f34f495b427587e609d403780691c6e3ae475b84451d7938de13a83f31c6d38f603780691cd639c42228e6c9c6f4bf471e48ef888a3a6a44fcea9088a3aba2cac3f304ea13dc15a806f00d2227c2ca88ef1c6e060c7364e3780d23a0c2e38e371c770a9c7324e379d06171c3958e370e620bbc034806b1c8a0fd4258857f00be124c4e5848527c2182473787eb10dd23be2ca83f304ea13dc03780691d723adc73384450b8e3af22cac89f0b620fcc13a82b500de01a40e788ef1a7a3ae475b84b1088a0fb475e85951c764a5c70c4e3b80d2017c03d80d70f060bec75a459580d201bc75c806b1c9a14c425880c9018e1fb441484390b2a182430687331c763b0a477c89f07e609d427b82b51c6e23bc03780691d9e3a1c70e804301ae073c0f4857f1cf21732743c1e90afe4a5c2e64e85a52e387273cc731059f031c037806900be008c3388663090a0b0c76c8ea3095a0bd48f182cb059e3aac14c8e8491df0ad42bf81e907e639e42e6806925fa124c4778e0c9d0705f471e4e7989ee0fcc71b87309c8701ac0348e4f088a394a71ec069292238f271bc06902fa34b2718d3b30d7923be27b855b09ee09d41f9806911de05f471b48ef856a13dc13a83f3113e0a840e78e2f0a6201a415388ef02fa38c2477c3ed088a035c03d84b1039e07a42d8857f0192031c034805f05de1e0c3f6882908721654304860d0e66272c17488ef05a63a1c7458e3b8d8a1ad24e5c72f0b9a4adc4e54e2f80d601a402f8e4f1c1e010c06b82a1054e391c7418e4a913f0fcc13a84f7056a01bc036806b00d23a5c7488e491d2a12c40ec84451d36171c731806900da34dc063805f00461cc415082a70ce2198c2498e791d1e0b0c70a804901c63a348c243f389ee01bc03683f3113e41d40be8f92913f0fcc27b806f113e38bc6eb87309c5f01bc0be8d710e6121661b48858934b487c039489f934a114c1f984f7056a38bc97e806f00d63dcc7de8485113e3e747dd8f7d010212b415094aa9c5f269401e845307e609d427b82b5018e01bc035805f004651bc7f08485113e076487290310ce2198c04084ad01ba0b0c84f82f523a138b61698090913f171ca3f489b9146226c39388750cc62124994889e939719b431c49a580de09d41f990db09ee05f47da47e390f61c9a1f9c44d08920ad4258827509ee032405c806f00da01a402f87e303b214c4716946f20e60fcc27594670d9a508c856860d01be272c88643f380da41cc29881d9096214f402f84e30b8e40bc2ad80dd134a225ca0489a907e61c9c9d986c09c5b0ad427b827508921f8c036817d1f220a9ca048f9a8fcf0a9c85e47e380d63f7c0be8f7089af171c8174275a15213dc0be827487eb01ac03481cf03b2391213ac2b51f1213dc85483f509ae38b4298840d0a7a1cac13a845f0fe221ec39389a884eb13dc85482b51f120fd426b8e2d0a620764258806d054e09d43f1849109163e547d08e2f1f851f8e036805f1e163bec77f84831e1202048864275896238b40ec82a70a6201b402f807b01aa1f9c24182a11c763e347c287e324a209d48f24e3b81aa00dc03d806d00be44340398f830ec60b4c3b780908fc7017c7cf8f8510de1f8c92847e78fce3e82716c06b1eea12442e38ef31ed2073c71682a71edd38b603580691c52035401b806d1eda017c74182a11ed5135e1fa8f89137a0ad403584d70a62424c7ba44d787ea0ad47c484b1215226f4036806b09ae424c7ba8f9503b238b4785848b1f860a9c7d08e2f8102017c8864e2d937a424c93b87e781aa00dc0368f9500be3a0c7c544d780d226f47208e3c87eb0ad47c484b1215213dc0358069089a38a429891d907ea16dc0c18e2a87eb01a471d86051c5a1f9c0358e2903b2017c26b875701ce0fd23abc75709b5135e26b806900da38bc10e87e700d638a40ec805f0f0620a42ca88850e661ae406480c700d2182433e86b51c8547667c4844d215201a43f384f70e560ad40358e290a6207640368e2f0962476435c84d70c72182415087eb1c5a10e410e800b110947664de92d313493e2685484f7056a01bc8ec94871f7a3e242db81831ef93e2603780691c723e74395806b1ee6076425380e100da3e4c02f94890efa1e0c3b287b7100a52c426d86b90c7218241508279043a3e22a58c60524a23e22a55c8811f11523610e82769f3b01b40378f9305de0a9c7ce548980de01ec0408f0709163eeaa43d0a925fb05f427b510f8cfa183a87fc67d07924f62854c9bd1c8213dc03780691382145c7198fa7089a3ea27e2ce3f1d72115486d4e3f889e111c75b49958e021c9227bc2b50afe43fc71f88a5132a3f14854910f0b9205dc27b510fa15215fc034844b0a4e17244cb8177221d42a603780690afe01ac76d8edd1ca216cc29485c9132d3f16452857f00de01ac7e290a908ae3fd429483af02ee26a42e78551132d42a60378f970afe01ac88b90c51fee129c17782a11ade17240bb90410b6e22644404fc580da01ac227844d212e3ff4a0490ca9c7f01ac71f8fc50892113c7ae90a91c823fba854c2b51f8a43fc71f8449089e42a48ec92cba8124bf2854c06d23b2421a7e2ce3f00de01ac7e28d7d1fee11547208feaa0730b2c8544fc59c7e0ad481c8fc50afe4b2c29483a9074625641dd891aa597) (ReplayFast.packedGroup 6 0x148411384930d9219b4338866305860854882885311f223ac20a85412215214e03789550a8240e47b142b5a8fe089e037818310a61cc2082c10508ae11548844105a216114c88b405580de01548188105054e40aa0f5c1d72959041613a806f00d601547e6810100da408c00992190ec21e3c962903680ab09d4009803900de01b403580dd044e01540f582b5015e02c40e581cd1fc23f5c7fa8fdb08a6115c34d92191fd63fdc3b087630ece1dac39591f10f0e1ebc3d4880503f2226c283812b001a041413b83710aae270a44dc06b00de01b47eb8025002a3ec42158fd10be6087426d831104950ad6009827501ba00e4037806d00d6226c873908f1fea430c08092190ec21d8c4d2878f0f0e16c4431812b056a141c7e091169137004c13a80dd00721a6c4d241eb80aa004c06e8275007201bc03581eb0d360a9c44d8fe08d3716c471541eb844e01bc15390e680ab089c009827501ba02e4037806d00d600540d381b103d6423c7fa8f6103960294162869b00aa0b6482f90a724a2087417a925c8d3701ac0378ff500da423c46091e7220107ae13a81b1034e004c06e806f017201b4035805f002a114c34d8fe11fae3c547f580a509160b141538ff31fb6230404084a324321d843b488510ea607ac189469b834e09d40098453036201bc05c806d002a1a6c83a8f3321060294153848b092a41b484680810946272c4db904921020bc444049cb854e0a84171469b839609d40d3801303620374037869b1e960a9c46091e71ead1a6e1138013139602e400a80a50ce201bc245869b0e61272e05c8015014a19c48df8496918301bc17782fb2171226e0e589a48fe738ac4604227844e072c035806f039e3fe413a8069023e1fcc2e081868fe701ac0378d7d2125089e009827501ba00e4113947f0fe6226c39848a3a486486244dc11f00de01ac37a89bd1afa37b46ae81c5020206c4960841511911fcea3f806f09221cc437b86f31bda11542ae8dfa844f004c13a80dd0072089c242d25f0f4d089e2d8801301ba07d403782750026089c0d8806b1e2a04040368f331e96037401c87f3091e3d6c22a8f630b821cac4e58485054218ac7af80731e56226c1f793e70ec11fce0378d5d0e61089e0d481a700de03140108491044e06943f98ded252d1fce243806f08aa4a5c3708dfb0b8215d2113c06f1b064a5a009c06f00d209d40358d431d7239440808013044e39b40e581550f261e9c45187f31db6387406b8e849c3b16c4034806f00d639440e58d4303ea06c474247f38b6201a4037806b1ca2072c08081550f261e9c6a180b9002a03940fa81a703621fcc70e48a380d201bc0358e5104ea3ae400982271cda072c08081550f261e9c4518edb01ca38ac0fa81a7036238a470e4e2b8b6e1e2a714c0e500d201bc0358e51039604040aa87970ea645cc0368e970172017c00a80a5058a38ac7518e2905b2134c2678eab11320bbc3bf4e2b80d201bc0358e51039604040aa8791242a01b474b82f52739228e06480b9114613aa714c0b9002a0294162806d00de01a474b82d91d560bbc0718314845306c411449b78172005416e80a4914701a40378d43256d103e03f82250e950b3e01f822981ae023a113c06900de089c0c18edc844f08a4283806f00d214247679485044d08a6034806f00d614f408f80c5004208a41678e1d081e39740d281b9030d103e034806f023e08a41678e1d1a8602e400a840f0fe74524052440f80d201bc0358e51020207440aa87910f0e0b3c70e81a70256011c7678495044f01a40378226859f01a4037806b1ca204041678e5d03a24abc20742cf807e01a4037806b1ca204040368e97018a00840d281a702561e143c792c51d8d08a629e931112f5004e13a806900de3ae41678edb00263b7422882291d9d103e01f81ad02550dae3c4879e845301b403780691d2e01ac72882a71d560bbc11481d71d8d08a6034806f1db6350c08f80c700be008c39882a7290a3aac28d80e72296198c244849505863b6470e8ea3094600fc86040138a7a01a403780131d72155c2ad818304ea01a403780131cda0b3c6a180b9002a1734398857f290a3b3c11481a70362387433880a4845309d4023806900de0b3c76d80e500d639440e580130b6204040368e9700be07d43d387890f2604ac43684ef081e0d9c1b585371026205c434887d04521c9c451874c8b2b06c496744f780d201ac0c342cf84ea01a4037806b002613dc736811f059e061a299c03f0a5b035c96042cf84ea01a40378eb900d201bc2e08edf00d639440e5806d1d2e350c1538eab01c64a5c3988e1d007e0b3a27bc06900de01ac72885c50b8e3b7c2948edc87e71bac28f401380d201bc009947f044f350c398401380d201bc75c83af00d201bc76d82751d7201ac72882b51dba060c73684f70b6e2264253852d0a6603940e5810100da3a5c08f855d13860fcc20680470e4221cc11380130a3e1bac2ca86390c120a9ca308eaa8b2b19b415086068027226402f86b9002618cc4db40138822136c402801289ef01bc034806b1ca20ad476e8275023e03240628edf28e21e2c2d3855d138613ec380851f081a0fce39087f308b50ad629485450a9251c44e1427580de01a415a84f707e6165413a8e791c5205f471c4e2980d601a40c1817d1c5238ac29890629cf3)) (q (ReplayFast.packedGroup 6 0x214e06480b9137a4afa3f3c07b01023cd2347c0c9017213ac036805f1e62519c366807b0452422c835876d09660bcc42844d7819202e4275806d092236cc95b440f802609d401c82b500aa060c20784d701ba1a3c3f38073089a112403690850202032406287610f1e1fd40828863213210bc219848b0b4e42542af84668fcf0374224844d0072017c41982a100e61f9c02f8833089a00e408087610f1e218c217848b054e4324826808127cd20ce0e580dd0202486417787610eca1e3c8f88863086e10cc985468f85421a3a046c0dd00720232347c1010d1e0374226806d1e6e3cb492887610f1e4b147ac468f8e56037401c8101036201cc3b1878713bd023603981b10396037401c87630ece1dbc3d4808d077a07ca057c07b015d135e224844d00720404037806d00be418481284d71e4e01ec06a82a1203602be10e80af24a210bc9cf44d789ae0a8480d44d780da409401c805f043a122c1539045205a02041f8939f243102be10e807b01aa49443b0878f23e24f9c0aa8431015e09e2207c5570b6211242268183081e0a9c26b468992f610dc4c444f7923610dc49444d7807202e40368025002a40b485e906f01ba072c2158fb10be64134928821d134a1d8c0d381b10f5e3d0c908824a881f155c0c182a101be00e4039876123e21e3c080806d138211342249085207641741778863043a10dc13c42b580aa004c03682b5089e11348328275023e01ac034818709ae103c2e282b500261124227806d210e445434492ca89af004c15a844f08923d74720440f8026015426b840f0a6213da207c01309ae0ad42278275089a00e40808055023e031405c806d00d601a4a3881870d1e425c1d489730432069c15390cb2432103c3b1468f889e51ca26bc013056a113c2248f5d019202e495f8013056a11342278449222209d408f80c9018a009400a84d7086e14c429a91250e42169c43e9311106210ac2dd862b1371135e13a82b500261134227811f00d601a44cb8727030e21f40f488310b7d0ad613a82b5002614ac02a811f09ae1a3ca21820912b20efc45c468f932e154427bc3af1351135e08f84f6856b09d408f806b00d2061c02a801304ea01a415a8ee9088a129476a84d710661a3c42981d71d99214e080806900be1f3403d80811c46122c772483380d201b474e83691d9920a6153805489af01b40348e9d05de135a347c06901ce135e1538eb0856b01a40098275056a518a207c787077604a215ac101018a01a401085b10b8a3bbc0ec84b10a6204143cc8209105222e42c9855f034a397c0d685631c46121c772405580d201540358e4d00260ad4298806900d639340368e9106fe3ad41b48946856b0ad402a80690026103c75e88a500da01ac76085c3126e23ac034806b1c9a01b474883691d69103e00980690d1e015471f8ebf056a171c06480b91c6e13aa139c03f00f604040e5822901ae1dc43b687930e9a2144139815280ab015406f80d500261134224840f216242b444d8f3c881f015406e80d50026112422780c90172103c36684eb1066124426b90de90673c842e38f50881f01bc009844d28de015406a8f4f1bb6488a02ac275007201cc02a8833081e26f4244440f84ea004c226806b1fc6040403690790ec61e1c3b0803900be43bc04083f127ce103c82990a11f62141c095812d034e0d444db9475093520ce02a868f856a26f406480b9112601a413a811f00d6062a15ac275023e01ac0348184820b0764298815480ab1d843c78013089a1124227827500d6437c86e8fdf020201542e38981205e14c44314055802611240369073089a43743b487530ec220cc8f880c9018e02e40378069004613aca3386b90d9a508c85684b30c1a0bcc18a92070d1e0b149ed909c8027032405c806f002601540828dd7056a214ca4590e71127171c95f4853820a004c13a806b00de3f84080803900aa0ad442990e701c223042e188929183004c082806f04ea00e402a806b1fc20ad442990e701c204044608893a1d60764253806b00de3f84036907500be0dfc86882fb06d2224c3e648c1820a01bc0098275007201540358fe1056a214c873806d20ea15fc3c588c106d223ae1bf894a918301bc868485380d601bc7f080c9018a02e402f85c7113613aca338f4b09061ae436690ed00f603548728073215e0bcc25787610ec61da4428876f0ea6076418b90eb07ae4e9215ac27500d60414034811f03150416009806f054e041442982b5218a115c861806f11363d0406a806f00d63f6c036906d0542412c46092e106d242e215ac853020a015413a8013007201bc012801501be23ac08082b511363e5c17792190ec21d8c3b491f10f0e1ebc3a982a11ade087413c860911f210ac2f982d1049523e605c80150a0e108c09581a7014a0b1418a86b9075e18e215ac8eb01be00e403788f91f2e48643b087630f1e1dbc15082b51ec2115c7b148f98906037c4de803900e61d843b1878f0ede0a849d382ef056a23e44aad2b722c50ad671682b491f301bc02f8f651ebe07649f248eb81be00e4037806b1fee115c7fa80730ec61dbc44d8f1501220b4c1508fd0913726f494b485383060152364c1d902a50ad6037806b1fa2416c08092c4844f0bbc06f93ea820b0154009827500de089c0c18104844f0a9c037811f018e008c0c190bb056a) (q (ReplayFast.packedGroup 6 0x88434d80e5039612940c1811f03661fcc0fa93870f5602bc40286b909b509ce07281cb0d1e07dc1df81f48443060c0348025002a0884215855704e610cc4498ee31ce20f3c0718828879f0404034882903960fc4255808101920314034805f05de227c1e785310fee14b477548938306088401280150856155c139843302020324062806900be124470f8e13010212ac1f8889b0396385c07182ef113e0f3c29887f71c4a14b69798466886701b40348e9b09223852139c015004a10ac283810100da01a401f82730a5a398a139c08b019202e4034805f04e639c473784eb095610cc1538e6527c222940eb8e6888670bbc17e8e650d8e39da110c18300da01a402f843304423a6c1398e70844310cc4de840d0306108c110803f0a7a040403680691182398c74c80d711252306045806900be09cc7328e6f27c20bbc25588a503b239d42e094a4914b017c139807b020201a43e683691cd109ce01f807b0202072c06b8273045110ce0c1810101920314036806900be10cc2488e1f1c26385404084ab07e2072c44d8e1701c60bbc44f83cf0a621fdc7128467113b1704979489b937a088636582208867060c0348e71086620a61538eae886701a477184ab010201b474d89bd02020bbc44f8531261251c4211855c885f20a421942738ee21dbc3c983cf02aa02cc21782728867088c24582b50906023402a8183002601a40128015086601ec7108e130d3622642ab842b112e10dc315889c8867088c24582b50906023402a8183002609d408f80c500d200842198e711cca384c25280e7106607640e88e751cb215cc0e281a4906700fc034806d1cc60bbc02f91e305a623aa219c22309160ad4241808d00aa060c13a810100260314036806900be00840e582cf1c42385470b84a501ca1a6c177889f0d1e14c40fa8e25034e3844207c57303490b3e0e5808d04ea0404009806d00d2017c01f81b101ae0b3c2ca876f0d360f3c74d82ef1d5d088e04682b500aa060c13a8101002601b4034805f1052088c20788a51182072c44d848708663a547548e1b05de038c0d882cf0ede0f3a219c48703960404034805f07da011c219857f28e220cc05980ab09660f3c3b7822928ce389a419c48700d220cc6958fb69067072c036806900be06c406b827310663a3c17994671d4110ce02383ed00da01a402f88f90a6210cc71282731d3d23e60e5810100da01a40aa87910ede08a470a8e171c4a0bbc258889e91df1bdc2ae489b8306103c46081010b62170447783ed008e072c0348487113602ac25885951c49226e036806900be226c74782731c2d226e0e5810100da01a407185951c2a226c71248ef839601b40348e951d523b5c17780e30a6212c48fb48c180d234cc7db48a580260ad40468223081e20a402a818304ea0404036806900be229425583f111823a547358ea91d8a0bbc0e580e329252306080806d00d2017c02388c11cc639a496287910e960874475c2a11cc12306023810100da01a402f88c11d4e3a3c96287910e9608741508e7c9183072c0238101023e0324062806d00d2017c07188c11d261cac1ee82f1113e1a3c29881f71d3e16c42ae93730b4d230607181cb020201a402f82ef0efa1f343a68369043a0a8474048a580da01a402f8e6f1d323ab476481cb01c60bbc1ee83690d1e07dc3e685b10966519c773489f8396038c8fb489b83b214c407182ef23ed225637b88538de61572207c40f010201a424384931a8a1cc2207c08100f601a46958fb71c3d0f3e3c8840f0ef5088e009808d044601a4414889f05de0ad402a81831c7a038c0e582750202017c44d83cf0d3607dc34783a911290f3e11181831c7a040442992c506d21e5c3ec83ce913701a404688290026227c15a8055030638f41ee889b088a3b123e2c2b10f8a4fa244dc1831c7a0f74429c0691d9520ce08088510f0a277a347c7a70f461e4c428840f88660552111c06d00d223bc74a4221a29202be06380b907520cda046c2b500aa060c00982750892103c04680af092208841539028844301b424890211b1a040406480b924321d843c78105207e170495f40af811a09d401c82b500aa060c03680af1e3a0a8406a9011054e446480e40af80aa0a9c046840f056a01540c1801304ea088405780d501be3c7a057c4830306088c01c810100be3c7c05782a12025088e01c810124321d841118f25054202041f893e71e35088e08092190ec21e3c962803900be02bc150901684430234009844904ea00e415a80550306040402f8f2301aa02bc1509018811b103c009844904ea0ad402a80c90172017c1108833044613ac04686cd019202e424884eb1b8a4ada046c0c9017213ac02f88330892214c366808d1e7d135e0d890428447072c06e8039020216c42e084d70b2a088c08282a71e89135e06e8491249e04147d9422181ba103c009844904ea00e415a810100da135c2e085570ab60884111810509224222111c0dd249d088615a85c10b62072c13a8101002601b41108f31211206c48f6810484430ad42e085b1039614f413a8101002601b402f84830fce3ec42ca8f351e723ca425583f10a6204144d487910f321c9c3fb874b0fda21d42338223044221bc2b086ff10d1135e0e580dd0072135c429868e912708a496084ab07e21dc43b687930f361fd408294a108cd) (ReplayFast.packedGroup 6 0x127c07b8e2c92371bd43798925126224f448989410bae1bf448d86490a864c92716c05d05d138ae1e183bb146d38a650683bf16a1389e98d87429c4b0eec61d4e2384be181a710c39306fd387e43a91b69c3b271c2fc45fd882a17f270dc8091092142c36b86489c2f097c1744e1596a60efc5074e139c260f0c1dd8a309c27281c1df8b4a9c23284c459c3bf16ad22ae45988aa9c1f15146324d938e8a1d0c38b85949b07203c9bf4d7f864627126bdc7110e8523be477847308ee02240d182b90026277c0198d7b01f609741744d7b893e0174490c32505d123be23984770112122c24380a1013623bc49089df856e068406848ef91de277a6b7c1e907cd277e04481a3057200cc45bc8b70786244a477c2d90346053447748b387860eec45948ef8e62271447749cb87760f0c51e49c587520f8a477c6f30342086447789c5139638124eaca150c8e28624e2c53d138a16cc2dc93dd0a123e024e2c9c5222616d481d49cfa36e44ec5a449cb9b2616dc70346b78c5e1ada4e2c5091f8e16d47bf48ab91560efc48649c383ce057a057c0d7015d2706382910e937b01eca2849b981ce4e4a4dbc06527c526960f292fa9347075c97544f78e0213da110c6650441265e0208e2c931319dc9c5498183aa513a4bdc20913a925ce06d808e92b3041c924494b807e4c0a4a3c4f526e921e6071887888df12ac237487185f221c2437c06710dd09d60f28274881f0794207412f81da04ba114c03f0451250e1d69412926f0f248d9492983c24b5a436c06310d9215e06a8856920f19849ae4903827a50e247cc1e525ed1946328919091ef067c2bb86ef077123ae26486af86120342347c6af0d1d23061dd83c111cd229604089a3226226c2451c6e90765228618683e691370f0c4694899913223ec3308900913319bc33289c8912f21dc3914893841e1732419c6e9076920a6191922c8d5f19b43578671078223ea357c6af0ce219a43f9c3c112051ec61a583808d5f198c1e0867112024ca42eb884b109e212443b883910622174a1e85f7077623b420688e70d5e241c1d587490a7a155447b84d30f1716fc36181e9061a0fa2357c7230e0223c2347c68f0ce2238c3368663124e1abc49947758aaa1cb23a4c5190dce1cb2357d3290bae212c16888390bf11ab698b91308d1f1a3c33489388d1f198c499868f0c9a1ab4994862b124d1ab6347864d0cc624cc424885d0d7e19cc33b869b12851a3e3318933010219d4347942a8d371c5c3a0468f9092217435f46898d864ecc39346178f6601ca301c03924891806086818e8b2b130c18486530d6114ee112944a8a5b01640a644f78a8613bc29d443387860f14559442f8e161c043838d2287eb17fca0c86be879f1e540ab42cf843a0bec13b40c58dfa031215ac61928a908c6118918c84eb13042b985aa84e7198c2f684790cad092e01c93a284471ab406786ae84430aec171412f85b202e602b80a4811b01f408381d123dd022e023812e80d31bfc2ea94410e4501564e78722802b1834a2d4013802a022c0098055089e01ac2268ffd08923fbc2478d7f0e61015603580691a5e395422584471ca63904727401580d601a404580550026005404680b90306391205cc4490446032405c92bf089a01ac0c18fce811b0054035808b00aa004c13a806d011a00e4224844d044608848498fd91e2e0a9c11488a31fb908862248223019202e495f844904460882046c275011601ac034824b1c1e06c40f48015023e07143f9808d1ca5092e034808b00d634bc0098015011a08869118220811b01a40358d2f21250056045801304ea00540468449044600e42e085c70b6201ac3989297091e3f2c7f88f1301ba073c2ca422380d626f46bd408d802a01ac034808b00aa004c69787310b8e170403580691cae0fd4722806d1c92123c2498e2e802b01ac034808b00aa004c13a822104460054729405f8ee21ec412540158b6201ac0348025002a060c2ab8e4508563ec42f98e4700be0a9c725405f80d201ac0368e49043a011425282ef04e647c4046805e84e701a4035806d1c92087402280e5017200543b687a30f5a2004114824b09b6383c1628311014a069c0fc405f80be47c413c8609086e1a2444b87490746048c27b42238026022c110805504ea00e4226872b00d601b47ec89bd05423f4c10e82a71fba037c17787310cd2180c31c84950c123c5c13c87751c5908860358e43089211347f641b389e2142a062c75f0e6d02be01f8594811b10c413c408b84ea004c15a8055030602342178223044202bc06d808b00f612942658069054e06cc1678e65018a076441941b3a90a126a062c2750026015415a808d044610bc110855711420312057c08d044601b403480af1c2a26f491140af84460ad40578557138102be009827500aa0ad40468223085e08842528183020201a40578e6f010203143c584d503b214c48fb82ef1c75031615a822300aa060c04680130e56157428980690a7a03240628997138610dc29885350a5e1c844dc8e750b5a1c5c30040af84ea004c02a82b5011a088c21782210d36265c21b85310a6a14bca38855d002609d402a82b5011a088c21782210a7a1a6c28989b91132040402f80af04e651c44e1872100d20bec17782fd1da23acc4e286170c0102be13a801300aa0ad40468223085e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4ea82b71dbe389c2b58ee308e226347738e1088e34dc4051846109e23c5c72b84e308e225842e4840d0a7a142c215880700b6206c0e1819126193c5e27880a308c23c5c79386fd0a9e3c6a793c0a31a023c962a68f150e4d3c5e27892b108c233fc6938583285a207c40e880b105a3c5c791c5bd0a1a07a408f93869e2f14fc6634ee3856e3b7c2b589af1dce388e1dd8c2e96c312dc2728ee28ad74dc42b5492b9e2e258425b84810812388a2b5c2b7055e11842b58b6112563c8c792884903f621745b28b6b1d2a2dba792c6490bae2e8c3238b9e9e472e0c5c48b8d1e3f191c789ce951dcb211c42d41fb89e2028c04484611096213c4058823261a06440e1811f0a1e10344b084b7090200940fd4e958cee274c35e8e6f881a132c4b04e558e120f2439c492b814611845c38b6917624ac45d7892b0dfa4fc40c88e549c37022410789a7038217340cc91f896c315ac6c949138e061c8a0fdc1c101f207ec068456b856e0abc2308e271cde3b7c70d8b6516c22dbc48985d71dce19245a5884b109e213441c8823111e15ac5b184e312c21034a1d456b8b0615ac49b819128be2cda70dd2b108c23b9427189610b92103429e8e1b1d2a21d48db89c717413b9695880a308c23b942788e4f1e263bbc5c785d70c92213c41185671e3b163c5b94f1397462e642eb86491096213c4058f129c9f2e845db8e4f172d3b96958846117062e2c5c08b8d1d8b175c2a68ec50c913b7e04484c3090200941fd8ee512c139be5ce8b8716d23b7c7374f1b8e4a21d4404881d0a1a4c3408f819103850326064848092572e1c4958b689e2f022420f84270066066c09881c29e2b21d443e88091e2720c499a4eef89e239e440f881d101620b499a4eeb9046224439b4eb3881a2582737c461256224ac735c4e31cdd24ae5d78bb1172639ac2a68e791d66103440e811f105a24aa773c08906564cbc7238ee589ce4d64771c19901a13b7e051846109861acc9588e57082a39aa76cc7310dba1cfa18dc31b0d9d01562ee86ff00a93b5e38c87469d9b203c41e4ec78e2e18924ead37113a93ab650883bf16a93aae74c806d80da22324efc4f10bba1c144ef884b109e215441183391da13aa61c18e9783c604540d24e8d87922d0a728c4f11096213c40588231d5127569588e51056e01ac2308d931d5a2752740c3c30776290254eca17077e2d6a529ce8d1171275615787310dc627547408eab153a0f0c5298eaf14a92a7654e83c30a9e3b1c74b4a9d878629c454e86771c16163c5314eab9d563b341e18a509d9b0abc1e18a9b150a29bc37e85d709e21924425884f10aa208c19d930d14563b2e0c8945e9d5b130c3594eab87862a62740ce811d560f0c54b8a831d5a46dc764d43310e93ab62a18a5e9d570f0c54a49d59d9227545b78b6b1d5e2db24eacecb1d56285c50c8ead13a93aae7668eab1d2a191c42788231da33a849864eab97063aac2a18b709d9b2e2c5db84f10c8e213c41185670b1e2df2765cb89176a2e7c27885d70c92213c41185670b1e2dea764cbb1175e2e1c5098b690dfa13c4764872110ea202440e8ea89d93150c5bc4ec78c8e3b1637e93249d6739e4278854d23693abe3238ead8dfa225e44b884a9d57175c324884b109e21dc4058823236e1c845c686d31d534c340d7850c9c9f393c73c4ea790ee1c9a751c8750e4d3a1e26586bc916f3a1c45b4ea183220ed2708c3bb1821272e4e58e109d3f212474ec85d0d793a6e3958e669c2f0c8c70b4e998e0a19f439b4e97938e2a2274acba3138e2dba749c3c3152d32466488c989d1f315433e8c4c9d1b0f0c1dd8a3e9d174f447194c918cfa3242743c3c30776290a742c1ff1d070eb41f24e818786293a73ec6770d0e33e2649c6770d0e324a73ac6770d0e2e9a728ce751ca139e6278942c9ca713c4a1686fd1ca539de2858537088a16ea73ac4c309be39be19386ce938f175c4e3943c9cd72e1c5c98baf176213c42a6942d1cd346742854e65a6364b9a731d37710e9398602e842a9ca339449ac4e5f8786286a72cc3bf14193946193806b1ca2396272ed3d31d7d396624082e9005e06940ee81e3003a053415182a10309395e271921a9ca301ac240802f034a07740c883fb08123924157846105ba121c9ca8e511c4e17344e583c3077638ac51a8a431472393c2b54e55a61a394e8cd87229ca30abc7088e131ca60efc5058e51141d394e5a78b531ca34c34727c5d726d22082724c32b1c8e12040178e4926b1392e37183b49c9306940ee83e69c8f137c26186ce80d738e40354e458a9a1442721c601031938f62df8e3ba3061c9a4e3c9c70c9138e60cf914b0aed38de33a8c96910f221c3924e2d886e183a4efc5dd0d0e192a492c6770189246e8db87210e022dfa477c12526fd237620a918080d701ac46b48d986460ba246bd1510aed234633b91cc917328541df8b58916f28641df8b5c916309ac303406b80d623ba036c877246101ae2398477011201ac45582b903462492035c7310dba1d0c1d8891b08e60abc0448461134e277c035806d071238b437a86f3116e0f0c46888c911ba235c46c88b91162175c32386fd09de0cec717c855109538b627182150b99250633e93d8927b0774068491b88e611dc157808908c2068c15c87310dba1d0c48d892593be00cc272809b0b9a) (ReplayFast.packedGroup 6 0x3e861e08ace9f3f0ef45594f9d877a2aa27cdcb4f077a2a9a7cbcf9707760f0456e4f97956a3e561de8b5c9c8f50a415b8e469e630ce41d94e1f80d6387c7984f9180620b0a70fc3c31c3d3e360c883b6934f02244d38731019e033437191970766069401682c29ca32c2c73c8b16934f120400e8e57134e029270fc8c908c2387c03583c508662ad47288f2d0c5a2ab270fc06b1f220f1455a84150a9e387a728c3c5154e213c72888230a7a3c5c7c64f9386720ee27c8c06b078a4dc45554f8d954e39e455448c98cd223227c5caa3078a281a7c4c3bd16b53e161a5868d0e2a0e5411883809f07161c39b4f81878a28427bfc715072a0e027bec3c5141d3dd60d092870aed389e41f88729193389c4644f398baa1bfc8a74e7786761c343aa48c99cee232403588d71e713dbe2ee86871c5939de1e18e769e370cc41f14e7780d6232478d49c79062205c407870709de161c73b48c9a6e223244e3806b11ae3dba7b9cadb07822d6a7b7cf6f07824ac44ff4f6fa562285a7afc3c1175d23de1dd8a0e9193271c03588f71192235c78948c9938e11cc0448f6f1ee6138c2e488d70a7a3db427185cd147223247af4f7391ee271c03588d71ee60f044fa854d1ed93b9e773868c9ee7235c7774f7187822b4a7b7c3bb11ed3db63938f6b90ea20dca1e48f7938e23dc46b8a129ed30ef45ab48f7938e3dac27185c90a7a3da423088f69ed7235c7b48461141a153447b4f6991ae283a773c2af1dcd23de47b943c9ecb0ef455548f7906a20ec423887b261e0abc47b91b714313d8e11887b09ebf1cc44d386e31ebd3d8619886ce9ebf080c8ca80d11eba1b3a4e3c06b0786271a795c4e30b99271e76289c71e553d7618483b2938f1cc437189c69eb720e4a1e49c788c24e344e34f59976e1a1c5d44f57866649ba7a2c28124cd3d0e388873e93db0f044f64f4193d20ef45024f3f8dfe1c8a79ccf27140d3cde57483c116d13cd61e089fe9e67150c4f84f3187863b12796c5dd0d0e190a795c3c515553a361df8e8c9e530f045744f27878227ba791c3bb1e3f0f045654f1b878a2a8a789c3c113f53bbe1e089f69dbf1c6c3d84ec5878a2aba74ac3c115ad3a361e28aa09d0313bc5194e6b8776283270fd3771c3d38961e18a4c9c470eec51d4e1b8a06068c2bb4e1799ea14fc65d4e1186964e62686ce8d1761337637783b491af067c46b4cd984be0b8a451c8a30e85334e0d2834f076501ae0358c7098eb02841724c718e622a7637183b29137226c49949e5896e17224efc4b709d527563898624936b3a0454e49b3890212dc24f49af8b7a460c390498d8b0e3292495c425267523664258839287515ae26985be88e320749a640c981463c92035c9d500d60abc230856b08e226bc49588d90192364c0fd83bb1d5e305a0fdc3bb1825032646c892b135e15ac15b82af1b264dc405180c908c231d40fd930f131a191c708498d88c24c3c66989b30dfa3b7c29e82091a19236649589af056e028c06482af08c2364c70d898d1c2e028c15789b513be23644c486471e2631f246ccc8f0bae4c3c425883911b1277e1578c8b19064c3c4278823226231aa4dacc7718f63c7c638498d8146032470d89b5014611844c681fb261e26cc3238cf70a9a081c4f249b399e63bbc68c498d814626344d986fd0c8e212c424887710ba3a548d48cd09367338466c85d70a9a1924425884f10ee202c41887210da64cd24c6ccef19ba3b1466a492b935e15ac15b80a3019224ac4c683bb256230524c6c4611b264ac470d8ca3193e31e44c48c84925724ac4d989af0ad60adc1578461131a31d40fd89df0c8e0eec9878c469c230eec6254cd38776317263ac3bb186230ac78f8c34931b0adc15784611af626340fd86490bae2d861dd8c48936726bc15b80a3055e364c70b89b293cb13c405193870382047c0c8850d233a4c324d9d2b108c226cc0fd86490bae345c3238d1a93674ac42308cdf19da3c7c67849af8ad626cc4d78e110ad626cc4d782b701460324044846113ca364c63a8e25041207045b085cc98eb3bbc73549e58ad626cc71189af856e028c0648d931c3626bc64c8c75193a0b7c64049af8146385c4d749b58146385a4d7c0a3135e26d466989e49a1b02240e08b610b9d24ae15c80a31256032601280c899a7028c230820703820644986881f10ee153c8db49e593ca386c68049b589e23c924d7c0a3135e336c6758e1b0dfa334c2a6872110ea3c5441b86d711b317e411e88d8936715ac6c989b513664ac464d49b3856e343495889b29cd70eec62c4d0d89e2028c23092b113c6349c70d8e6b19fd26d69588ce893670eec62b447180d627542b582b7055e11849b88e2708e2391c4d989b51a1a3c6c79183bb18193c8e15785d70c920eec425884f1072208c7918c0b09c6258420685f69e4744c46034f1b8dfa028c230854f1dbd3c5e27185c89dbf13c478d4d0d9a1a0eec60b4d0d88c207ec4efc3bb0c92175c62549b59c8e4ac44da89df077630524efc46103f6277c98792b10c5e3432735c5831cf2207c40e880b105a152c79149b58776317a4d9c2b71c8e3b7c9b889b3136a39ac1dd8c089cd71bf473582af08c20eec6148c2b0a9a3b9e2eb93269c8f3b7c1958ee71c8e009424049b5936a3b9c771c3bb186926ce95889b31dce26361dd8c3288e3)) (q (ReplayFast.packedGroup 6 0x486618083b2a42b02fc2d652118cee1c2439b5207855e1912901c87b108a1842812c191204947b61a091e7867e1f0e95281288563087c3a687c30561479611590869f270abc7c9509f8ace427c2b6474f87524fd20c9c1930f421d3a8ecc39127e9473633b86bca37f1a742d351b58dea17849cb51a989e24fda8ced3b70e45466e7ca8b5a9e473c8c7eccfd9169546461e08ae2a31b1544605401f876a0edc00f834d2171461637f8baaa307460c5cb854b16d9460e2a8854f16c540b6060902ca227020c04480b701864fe2853c5a521f1007e042801f214d318e631854b0aa2444a8bed09307654456011823b057a0342631cc630a9e445288cc207037e4e440c450b9a1724262631cc630a923212486c0850769238647083bd121944562a08cb2a227151463645e78bce094c303510f9762160c5c3510d8aa215145be51059716151c5b850858e221d0c8cf84c90b4e03048424471a4821604238509f8322427a880c5dd0cea1912864c7030e022ce2861c3bd153d430655283bd169942f626085aca17742ec5c6858116fd42ee2c3858316e142e606382c2a1532ac41de8b58a14f0ed41db80872125427e2bf8832a13b021404383b6a133424c019909783360ed284acb0b24822bf2849c34d069e00ca847c0850106070a80cc71920320eca846c7030e022eea841c3b7076a021c3749082906720cc3a149b393661272845c4b70901422624e80ef09d5421e18082c2a10b07948165083a32e0edc840c3090e8141be2d3906d89921d02835c3b30ca21bc2832c6772951418e1e08b16a0c316042389130a0bf018c901505d9c6246da82dc5dd0d0e4e3a7c6c6d30c8a15a41578f8ca09b161c2a394772951412e10583e6a0931bf433e91889c9f04fc727504587822c22821c58718313d1638d8f44a07f0e4c3d8503b89da146281cd3b5246140de33e86bc8ccf199c9b8502d8196465a3e2c4d31c6248c22c8c2af076d0f3633b87092462451443a887b10e60f2c1e688490eb2450432386430d7e1af42c885df01ce1f12815c3c107762b42814c1910ad93fe638a834b076608c47fc502583d206fa811c2af0d193d8e7b1868ca04310dc4e0501d8a6e364e40a881e85bf0f0416f48a39b26228a80dc6fd0e06300216fcb2905be2cb280cc23124cd405e0db81a4a027014c0524e9587763a52808c96113953b167e98ec514253ff61e08af0931b160c4c64ff987361ec27fbc3c924512d6e7cf8b5a9feb163c2c18cb29f033e045564ff3878a28627f8c13f0a3d3fbe04f8425093d3fb61e08ad49fd7154470f85f880d752740354fd78b1e32b2794c6ed076539962198a169c8f0f044fc4e1fa29a1c824d3c0e3294d23261e18a38912f1bdc73d406b9c3e01ac5b48fd71e5101ae31b806a8d6f0f0457744098de60d2c38a86f080d718cc0358e1f1192269c7238fdb0cd2399420484c30d6e0c246384409919219a47238e651c3e45f42308e49096e120439884090dc61b741d982310c4a225a7dec2c3076539263348f609c8f19a4724832b0cd2391a4d3c66900d6399470f88c908c22db45b78b651fae269c5518b630aa23ef27edc3c115d92b9e27a8ade912f0f04577889715cd3cb6335932e80d7387c7ed8f2d0cd20f040358aca9e5b0eec7ed48978dfa225c7964fdda78650ea356c5470d593f6e70f8b4b1fae3f661de8aa29f230eec7b4cf69155d39964648e649e831054777d43d281a20f2746c4ef195127b64f68e8c9ccb3f5c73249ed87760f0c4f64ed987863bba732c7451146130c34f8f910901387e4648e1f1fae399424080311db21a7c16188a29db3387c3348ed89ccb387c3348e649d1b3a347a04fd78cd201aa70fc6691c3d3f4e1e08fcb878627ea789c3bb159d3b465aa83bd1559393e10381c49c3f4ac470f8e4f1da201ac2718fcb1fa6224c7894fd389c6272c10485cc9f97284c55788931ed13b4672788c900d611847e68fcf1da23f4c7e58cfe9fa7394c7e84ed19da23f3a7e8c3c116253f3e58383c1170d3f365d883c116593f2e7298fb187822caa768cbaf1ca62e4a727c6371c9d269e2718893134d393e4648e4f09c6387c0358ed10b9a0eec10489a713d93e561dd8fb09da301ac7278e1f1192118427185cd0b9214f47688a171f962aca768cf951f9a46dc43a8731103a1b8c7684fcd954e282c10783bd169d3e5655a8a19041e3e527e5c3bd041e2d6a7e1c3fb1cc13e761e089f29eb70f0450c4ee79f3a2d42728c6870e0a1cda727d371119211840358f5b1c9e3b9c7988fb309e23f0c1e08e509f87175c4108823109a4c3c1e082af0d1a2b1c19d87090db53ece1e08b0a9e630f0458e4ee788c21bf47988fb309e23f0c1e08ee70a862bca773c5d71dce2afc7e3c33b1c693ece7d98fc187822c027d9c54d0dfa3dac3924f319dbe394c1e08b0e9dbf0f04581428185023b7a727cf5b08c23ecc5d08b8b172e393c2eb84f11cf20abc40f868d168e1c2479888549f6711847d98fc11f862aa42a78fbc9f8713c42eb86fd1cf2207c4108855109a0ce49c6930e9f832e04553854d1f7b175c8db8875106e21242fc82cd261d3ece2308b831ca62e3a7adcfb31f6a11847db8f5b1f770f0458c4f5b87823d6c8988afe9f6f0f0458f4fb587822c327d9cba317323ecc7adcf5b103d3ece5c6846122622dfa7d8c3c115b5) (q (ReplayFast.packedGroup 6 0x512e0468937253a510e58e9443288f0f045d05443868a4b3c94e8937163a0ef46245441868a50b67509240a827039c3e048df95ae2b3c55b85d709e2202a3e1c54d154e2abc47188df153e13c42eb8703227621d440488690366143419f8341082610643e153f9877a3fe29fac3c1171549767ca8ab2a49f1fd43b647e390761f8a8f3c82327f9472e16393eaa37f4b4c67642c98592217441b8849280a0b3616693ea91b323649f5514da29a1c9a812c57f0ce61d1a7e3c3c116d93e7e1c68f62811b1d3c0464f73962e392e1e08b9692770f045b1480b8e063f1a356c3c115f905465be8b8b127e24ec5d78b470a9613bc2c092410bae1c3c9278d93103e104c20c8151101621548f3937e88cb1c64231c3931ec5091e1a292ce811b4b5c773808d07764b5c9fa808d08c6091c86484650a9a0ef45538a9f154a44ec2c0925d10ea21f408f881d1062490481285bc88cb0eec2a68f69033e517c86485d7077a2a7c552913b09de4fe2231c08d25ae24dc7ca8f9e811b504c9fa8f730a9a4b5c04691bf285a15348648b4d169e1ab4230866908ca064423144658b0211c48e5924e88c7392c969408d811a091e38c83971ec502362a6808d07822b3456b870124ba0d5c9f4408d8a9a2a844858b5716b243245a68b4f09de160435693e90e42118c23282cd048e0904168887510f621cc40e88490eb220442b493eb0d8614e433d84d90119504e9fa8f7325ae067ca2f854d282650b61e08acd15ae2adc38084ef0bae3f1aa09c19f28be2d5c8648b4d0bae13bc39093f990ea21a419c931c9ee74b5c49b8f72a37f1c64a2f94370e8206648df53f5a5ae3c8a9f7c3bb1fb14fa6390914da29a50127c9c837101250147c9850ca7c70ef457e525d8a9a1c9443a880926fe1434278925ca7a70ef4561521b8e1e0cec36d5045a09603426c9cd930ad12c4e0cf84fb076a15ec49593e2926f2c4c49b929d161e42148228345243542161e08b8e99bb2c3c1de8c36962724dc66e8b13210a0f045c95085868a421490dc3a126c60d6c0db83e4a10b337449b9276a0570f045ca4cdd99ba41148428f85126e4d6c8d893e90bae3f048158aa916e62e549f7858f0cee0b349e9921aa0570f045798abf20562c529f7cb730b1e486c44588370c624e045c84fc19f822e029f4cb1907822e62822c93723623b9a815c70709ea163c8224ee7a0563b9a90dcb3d173248445ca413b833e11dc09d909299bb067c8418cdc9cfb39f490d8d04a7a7476c9f553c58c6233929c7c33b0e1e21529c4c7f908cd411619d9044a6eb152c9e24edf9dbe2e0a58fcb1f07822e8a4eec9dd0e7524de49b9229875a4fd2822d3ef24213b9691491b317a538be8228b88964f38bc5938fcc9c5f2ed41e08b30964f175c77283c1164e2b243868675067638bc9f54ee5956a2eac33a82c91dca4faa9aed3890c890f6e91483db0b793e861de8fa09f27047c11e835e9f1b1b4c2b44f719ee22aaa775c5830bae19dc7c687369c3b06442b442c98bae1afc16482d11c3a4faa49bcf9303224d6c9f491b127f23bac49b90a9877642a249bd1b1077a43349ae893726e93bae7759043a7a62d62775d043271e2b345678eeb15ad4e3e8218ff9078243047b48eeb8e0e490433b8eea9ff30f045a749378e0e49044118891126e1cdc33b8ff915854e2e2c18587194d3e4e7c991b127154a161dd8ba29f273fe49c793e90b4a4fe47c9935b076a0ce41dd904307822adc5668ad9159e2b5c3849440a19b160c9424f939ff246c485d935b28260ed41db8339069a0b0c1808309285a34347c983c9219950b6a168b4f16ae2cd45ac8b4d2883175c90884f527dd504e8d890bb26b63da4a0983bd1f2550b6383870916713e4e2eb8aa7153e2ac455287091f2624daa09c5d7169e2cd45ac8b4d0e1246cc7c9c67709ea222c42488691f264faa9fcd1b127f1503609f85590a3550261a28f64a087160c82150cd968a19dc18890cca7f34e3c7cb53f79d2a0eec9f5868715a94fae2eb864496471a1c59153e9833e4e3c66eccdd27c14f9e377931ca7c711dc849413b8276027c0e153e1833e15ec9a58473205a16b29eec48d03814f6e1dd8c46a7b3152c20a81b2a7a70f0456c53d1877a2b929e2c4d328d54f0e26994351d394ede2a593a7882a13c477753a5a33e13246bd53a38b0249046c9cd930a714e7e26085a6a73b30ac1de8b02a72f30741de8af4a72b4c34a238642a727467c18493308a1f143c766943aa71f420c0cf9084a49f493c9e2538ba53a3d927b8c3bb1ee14dd61dd8aa49ecb4dd41dd8f64a6eb3dc45a953699d2a3da29aec3bb154d3e867d08b4ea69b3a545ab533b8a963d0299ad47b0bee1754590532f87763e6a78fcf1f16954c9e2c085bca64b101422153179d9a17fa985c70b09de503a984d0bd0af54c0e3809318a39710348e552fda6620b0c97bc0cf06124bda97dc1990992169a97bc5a70e89219643285baa5d70e341ad52d7868a262a967c39f13594b2e1a283a526794b0633b9038a57f1bf42a69315103e46a40c89362a55f2c5c1de8c3ea54b2bbc1de8c16a50f163c40d8568a4ef30ec1de8b12a4df31641de8b2ca4bb30641de8af0a49f207c40581b2a493161c74c48659062219290fc05703853a3e90f8709126e3a3c39b521f97fa3a645fb483f907e216a90dc67519f9) (ReplayFast.packedGroup 6 0x5442eb808d06960ce43778937046e11947508ac715fa2c2c38784f510aa207c66e90949d4324dc0468339068a0d2c2eb8151046e1bbc23283c11d413eee841874325f61d02750cb4716fa1c3c5c58d9389ea215440f924119bb064409f923888cb067c84193e0846f24dc7ca808d068a364a046c237011a3f447dd85d7046e3a8480c931d011a3f043468465055e08c481f86fb0e3640ec5798b0116322c442c7868719ba1cda81dc3c101193f062eb83c115e62c0455f84f5101614f409f83a922313eee0468237126e418a750cea1126e318a750d31d02a2023411b8fbb23221bf4392835107823f047508af29f772f5c04682371f75023611b808d17264b3c11b9277011b023411b898b1552406410391ad24aa2e5280cc23713163b9a750c4f10b1e3a82725c40d207502360468e4b046e262c680c54916e5023611b90191726340447e808ca0331d3c80c48cd8292233280cd019046e23f47735177883a147a80cc5d71c9608dc5eb8b9916320ef4620917b047a1f8a725c237126e392c5cb4eeba2ee14e2725c15111fb052447e42379c96154480c8eeb046e392c1e08fcd15f1406677582371c9648bc80c52f7a4aa2baa917c5d70b062494917820707824abc27a880b288a4972957d25515f5497692a8ac4a45f0eec2c183c1159a13d475091b6a0333bac11b8e4b13161d3c2eb83c1242240647cb5211a3b613d440583bb156d476e1dd8acca35b19dc1644ea190ea207475085689f9b1c047e650cda5a62ac2775c74f1dd53ff66248b7a9fd70ea41f24fcd9f6a0ed27e3c2af10924faa7dac19126313d7e2a390c0910f1bf44434eeb846e392c4c590c1076a06446244ee5954a2a7c2c0913b189221f40c88831235a16f23f1c7e30bf1246e17880e723a917f69698b88846f3bac725898b126e17f498e891b046e2f4c2a38ffc9adf0e4478d4bd39f9e1bf41e090cd124a2c24582c7250ebf0cc443e88311ade16f211bce4b0aa224dc4c58e4b1dd617f498e891b1f6a24dc4c58e4b1dd617f498e891b076a11940cc83b317a64bdc1618fcf055e1bdc2eb83c1157a202c39284ed10ea08dc424871727d62c1433a80690ebe2c2248dd1051dca42ec5c68b8712364194a4e8b889237223443b891a9dcb2e1c2eb83b508ca0ecc59d82af227621d441b884927d619cc3a086e70e2e2e1433a85f717121d7e20683310a3e06dc1f345fd9dd6392c4c58bd70bfa4c742d2875f1f8e1a34118903f0e363f3c7af83c1219a3b945824fc79f9e3d7c2eb83c11ee32b8455e8af11ed713bc405475f9ebe42ec5c3875f0d1a08c481f871b170a3b9634380c48ebf2e1c7af86fd16760ed49c8875f1dca48445c483b304624b4c6dd83691b013d7e2a3854d18c13d662a3854d15bd3bae775898b263a3c4e9fc8f129dd7262c98e8f9a9c971d3c49b898b1f2a364e49b8b5a9893151c9814bd38e021c0c5e94bb7a7c6309235bc25104c200ca2fec15117ae17f435b8bb71892392ca2f81910d1a08c42a68d93161a13c4710903f15fe053c37d93a29b27392ca2f81910d1a08c42a683c1171a13c4710903f21762dfc0a786fb1b25392e7e6854d0bae32941e093b71719329658684f1159131265db8bd70d6e3f345eb93e109da4cea564cab510162b225dbd2cf0bf91ade2fe8bd7259e1adc5b745fd82a22f5c7cb92a50bfa49bc952854d107208f48a645fda4de15342fe83bd159220867b5913a8bfb175c5e38703289e08f47f54151926e4a740a88b1d0bfa0d14a2345fda53a24dc0a88b1d0bfa312496794468bfb0ef458e4151926e054458b85fd1c9505462fe8937194a2f5c7b8815116662acc59585d710421bbc371834b158e4f8458584f1176e207c425888d1dd64b4c5974821926e2cac599931d161613c41da81912352207c410884d20b62c945db8ac707261c6c7b14bb786761c2442a4151994a17f45eb815106961b8c19c86ef126e2edc1e08937175e2d1c2eb870927c22e2c2788855103e212c4468eeb25a62eca0a8cf71194a17f449b8bd7263a3d7c49b8bb70bae054434682310782517c0c8868d055e2e2c8d48821109a19147ac871b207d05461e08937034e0ed40c88150976f0f045db4f71926e17f47b8925c9f3f2f5c7c4c6ef27c13dc649b85fd1f2a3e222fec247126e17f49574c338cd2127a2fec247120617f241cc38d22e117f61a28ca517ae24dc9b585fd16662c2c56d8ac707923a847b845fd926e2f5c65293c726d60d149b18191277e0ef461991a9103e20e409e835f047a17f27b8c583235248bc8d94ca5926e2bb47e38247194933768ed8644994b24dc9de4bd7a53a02345eb8b0f210a0d145f1d2cf253a33725ebd44b011a4a747b890830322067c0cc8f9f194a2f8c2a68bd716062b04381931915e92f8e2328f7097af1534a208be326062f5aa20c7031dbe4c6497ec3c116e932962a6834526624bf4115917106be0e2c08f8ca5101e21f439293d18e021c0c5eb4ca58a1a4dfc2788ca49f3f4a740468ae51f3e4c561e08b649f3f091c7b8d44b011a4a749e893151ee24a747cf854d158244ec43a881d26d62c0ca208af4a62b512c94e808d27a24c541de9454a8b70eec59f545587822d4a98ac3bd253a3e7c1a2854d177e1c0c9b58c2b262a207c1da819124823072a28c345289f04f41af53d1a7a230327cfc7191f3d)))) (q (q (ReplayFast.packedGroup 6 0x18f69e0931d27724f2c33b8bb70e0e0ee2272c7070e122f7a164c08d09ca157c164820f0c7a066436ac97b0ab619462d7864189ba174231ec08d041e4ac40e084930ab61742164c4e505924eec27883b5032249bc320863d15f1190627884150a160ef44039287184118f62c785fd882a39a42b442c989ca4e9c9ad82c922710ee62c7850f0e6e06444458fc707710b261da8191254a19dc28782c915bd143e383858f09ea1b5439b44e5a6b6139498e8f85011a143c7e7820f0742473c1ac4591817e16ba287c5d70a1e2af45708b0d15e22c2433b84ef23622a9c9c7884b271a4faa287c5910bfa329c2778e2f07420d6c08f84150a1d17f611b91ad2789164663b82370c6231ca282c4ef1e8113969ad931d09ca0eec9ad84e5077a46c455344e5986a30c461791ad159d10660cc83b482a316743a24025811a24340a880250832083c84183e703320ecc18082c30046119609188930b3a17f220cc7111f29009698e808d212e243420c8151004a3e5216fc4f115cd054698e808d212e243416f815109ca119420cc20f21061d0c1f3819907661d042ce8231060219441618023006208ac88a81230a0a120404c84190e5e126a272c6dd0e221c5c9698baf15662ea411b8bb288cb0b7c0a88b5b004b4c740469097121a1bcc0124151811a0544107839d07c9054637c92d309ca1c4438b856102a2278c48289e7046e275a0a8c3b50332064438b8711011a1be4969890d08ca2bb45958b2f164a175c33a8eef272a1034230815107660abc18493eb0e8a479c427456189e213d463644658e2e1c4437c92d3077a119462d44e5811a1be44869097263a0092232cc57046e314216fd31d011a425c48682df17161bcc388802485bf4c740469097121a1be416f8025876a009420cd06b0e810b7e388871719d246fc5858ce3046f19d4164402583321b9c28280252442101c0a88193a1020eca0a8c123093206e404c85cd0b3a0342091c4e509ba0342046c08d253a048c5878151068a42120a8c08d02464a745879085011a2f8c091d29d011a048c58d8151011a4a74091819316360d1446693cc83274a7449b808d0246344c5eb8d1519122c6c0c9929d011a048c58d936b02a1064e66d92bf02a30f045ce4123a53a05441a286e906721bbc091808d08ca064c7dd82df1dbe2c7c20c86fd131a1c9427a887510e620744248869228215848984193811a4a740a886ef08ca048c3748fbb068a2c7c4c681931dbe0ce411b841909de1bf43928e5310ea21cc424886922821586320863d26b905460a8929d263a048c04685610a8e10622b0cedf1f9a106697e8af482a34b3c046929d2812054211bd31515c9054698e8123011a4a741da819102a1064e2a7854718c905469ce8c49272d048e94e808d126e510a046c08d068a048c0a88fd11725054604686ef02a20b7c11b819308320544091808d069616441e088f5157e2c0458c83cd293a2c521e6c5d7101624942b083cc8b2308dc2c88418846f064c11b4419926e048c04683451ee5054620c815117ae048c046834b06721f0c2eb83c115c62afc5808b190e0613c4434887524611646091808d06961bbc0cf857b08c20f0455f87030b2110665eb8237824602341a286e315522e648d692d32055048e04686ef024608dc16fc53d268108de0468237083223fc4e7834b0326406c74a83c1160e2cb42c187250ebe0b7a4e7c6ef08c923fe20c8237126e3ec220cc123046e02341a28937175e2abc20c83bd16ae0d145c3834b16861c0c5bc813f040e3ed40df4419811a3e240c9c08d0dd23eec0cf9082824708dc046834502a2048c2a68f36824702341a58151046e2f5c80d81a7139e1f0c1e08b07165a240447f8ae9158613c42c1880b0e4a17642ed887510e6202440e9141036614348d491c10832048c0c949cf811a0d2c0a8823717ae406c1a28339034e24cc4978bb116d21f0c5c3910f09e2273c43a8873101220744349377228214348d485d90bb610648e081030327074c0c947c39f3e02322fec32f01a116463928875109216449874237846e02341a583450dd21bbc3e184651f7617f457783c1160a15442eb8ac90b062494589949d15892c4e2c186fd10161c9427a875f15f52b2657f84f515912c165788b0d0a8e2f4a577c5fd011a1ba43e186ef08ca3eec11b85d706960d141e08f591ee22b1c2c18925040e49749578f6b25ed2b1e6528aee8bfb02341a286ef0f8611943748fbb217617f41a582372192175c19c8937158e44345898925160a33747fe4b13a192364c5bf4ac7a17643248828b8d124a2c145c448e5840e49522fec08d0dde1f0c232823706960d14371833917ae154485d85fd156a249486645fd8bae17f447291ad25a62b1a57ec4f11c692b1e8648ffd16d62dec0c884f1040e06fc36d811f1b0523968648b7f16de23862778e348bfb2e348d685fc8f871f0c47082370bae02341a58345158d1f0e0468345069608dc47087c311ca43242eb833927f23d7c86084f51c692b1e78983c10aa24842472caa7154a151c77247c38f86238411b85d7011a0d2c1a28f1307823d6490847c397ae238411b85d7011a0d2c1a28339034e15447ec8f970f8643249fc83bd09e22d344e386da91c302347cf88e127fe0f041dd88e51625238604683451f3e4ffc4708b1290ab19dc2699188846f) (q (ReplayFast.packedGroup 6 0x2f0c5c48875077e20741de8a29158607f42b48191056e0eda5c4cbdb0e022d6e2a48724968f16642ce859f163e25444a78b46967716642ce859f163e25444a78b3b17862d1e10b820f01a22d163a0830903260edc08d81a4967716744a8894f077e28a40fe83bb27262d0a593c5570a352c7e10a8bc30dba1cc41de86711585083634e820c963328a41df8bc2962f0f941f18b15860a4f5a589c54f0aa23202359c0bd017e1aca587c0cb019a1aca585c08301121272583c79d0ec5030606085ac957b460c4ebc3bb13ad237e7fa8abd19ad10be21788de960b0d0c9cc40c78a9e031a57ec13f284d2be621084fd0a3d2bb686790e10e6a438a47ec08915d906760ce88fc95df0c04182865892e7010c4b94aed87f600ca575c10102a92b9e19582e88b2302ec2c84ac9a1aa158687c873521f50d262b08e8d18f10d1e1a3834900652b1e58b854b15d92afe0f3818c957b161c6544ab9a1ee1cd48694aa18a9615145af49e7a26e00cc09b851a93c7028c24d4361827a0d824ebc9d5182a152c61f49d58a9e46324e7c2090b9d24de86a90b307ba40d2495cc830a8232c247fc11102261bc247ec5030aed23d65a7858f1699237e37f8cc291b31c8c918918480db01b4a5448218dea4d22011c8210045233633b91889043023440fc20f1fd51f0e2a48b788047008c00f853d011a194437b8731027e082441085208ca319442a783bd018d1b561dd8b5e8ca3153c2a48ade857b153c2a48c68818f152460340258a9e15246304023a5ae466c011808d004a08243e186d4804b023495889372639008e96b919b003e14f43888f66803f0234011801f0aae023437b8731041e174424784930f8614640e086ef09f60af4012401f803e031c0118651027e1484393840d10ea20dca1d93688ca3008c2ab808c89130abc40f401f80461bdc969801e8593067c2bd401f818e007c8cd42398dce1462012c651004908be35d8756803f0b2400f80230dee023495882390dde0d341a7851b0a3224ac20e8489091e08bc2e485d10f8606dc2bd85ae84730b241cc82389043123c2e84239811a008c95882c9003e0ed4012857f033e066406385af019e137426484c50ba20ecc0db82af04620b0c28d8521047213b420689d510423da44668e8f111620dc99a48cd9802347c664833b29352086a1d88d9106a211c4108f9707824fda410ce75164d207e2308648803f0b2404680230dee1cc415e86ef0a361464495841d091e007c0db85d0857b023448684190766207c15e83090e821b9c28c892b083a42e240fc821103d009601281b70b95207e091870f8b9217442ce81fc88cb0fe421f42c9818e008c046855523350a0e2eb8642818f008c1a288fc804b148424785c88047031c8ec8283004a0b240118f3720360f3676487208047009414182c91e6e031c8418191033e008c37487430afe3f3c27885691d4e207a011c08d041e0f9c841819907660c04161802328061192164c247018d0a0e38786e325a60234063870f0dc61cc41a583450dd20ce437785d7041e009447f8283079a0b2456388cd0dfa2bf2164c20f274e0b22141c5d707ce1d0418686730e4e21d443d87590d7e0a0c43488df18ee13d463548df89e213bc653470f811a031c10792550e1d208601182c28e1f031c46f931d011a083c01288f523b20f3438793a711991c3e98e91d9079a208438791ad07822d12387c3c116910b261e08b8905922e321e6c5d70e1e2b8457588e915462ae41e68ac6924b083ca22470f87821c3c5b548f5811a031ca01820f004a10641d983e7055e08c418082c30e4e08e4115887510924fac33987450b3a0cbc88a48dfa59e031a466cb09161a0b26450813a818f0b241a2936911be0b241a583450672009446680c70776175c1de8aa7153e13c447a40c7818e0b22466c8df05920d2c1a28339004a031c4668ff909e20f042eb8b3511eb1c0c71a48df91ea0b22466c8df1541224e37c92d28e1f46b45b742c9a63a262c16493ef1f220eec1de93a7154d0b26012931d13161c3c9a682c907824e9c5a7470f969630445658245229917f685490428a0b1adc1ac44e589e213bc60c413b8cee4ed48db4025804a23341a583450dd21b8c19c86ef011a04ec10787310e1e3f6c2fe88ff1f62023410785d70a0a13947d985610eaa1b6c40388230a1a047c0e281bf092606449fe889291ff067c9ee857a8bfb023447f90830e8615fc0c88fb30ac217f2387cb6d175e2df45a385d70e1d04ee1a2919a818f1bbc0cf857b0112465c063813a920b4a0c96a48cd811a2414466834526d1233604688cd120b083c74148cd8dc60234969834b068a0ce447a8925139e4e9c2eb890507822bc455e82c916122c3427788cc939f4ac449bc6ef033e15ec24693f0924b02341a5834506721bbc47f93a70bae3e84578870f157924162eb8b7116761c3e277870f23c250f247fc599269523d61a28f22919b4e3c33b888d1ca9202e33a8e2c8c7b48ec26d43f5906e3a721dcc41507e90b269d38ace804b009404682c90c7a083c98e83b909c617343e185af099202342718e488f87066481643b98c7a0ee459583c1259e2eba1dcc63d0a0a1f0c2b083b91e8231b21dcc707259e0ee433b8b2f07822eca3e1d31d16164b3c9fa475f8e0e3bac39b4505999e1414651463da79218f433493612335) (ReplayFast.packedGroup 6 0x18bc424905b1fa1061e36f872f0dc2061c068931313ca130426481a50cae1b3c0169464830f1cbc18f901906124e440c386ce9ff31b8c48686dd207526a6371890d0dba1bcc37c8b7d13523fe481dc209033e06642e585d109c24c4c0c985aea05b1bcc37b8ccf2057153c637501b8de61bdc15e8cc6a0331b74371827f24cd4006371890c830f17140c34ffd9ffa37b46ea844f055635027fec44708aa375c1558d429ff31bcc37b8c6d024a298a7ecc6f30dee318a0c3c187055606224ebc53d13ae13a47ec4e179c2e32327fac54f1fe9275e37c86f30dee460c4eb821124a93fd62a88c7c9fd71bd437b92569fb70eec5d44fd9842617427e8c6f70df229745bb812518cd0e2638d83889f9f177433a919c9f9b07840ee8832962f4e946bd8b17233d3f1e1d593209f830c344264fbb8ce6514a7dac0df24a13ece35094529f63108c28c4b1589922c527d0c1e507693e7e1ee82f123fd0c4e18992509dd71c042c091868e771c1c775873a9f2b50f42a78e1e9f1345fc27791989e3319dc32247af8f824faa0d6cf89035a3c62124c7b50f6e1ebc3e582489f2319f438291889f1b138c24b4f8983623c627c2c2fb04f53dce11186b109921d0a7b8c4b908813dae2c1914110363e3439b4f199e4206a478c41ad835a400261fcc3f0d85017e02082d300be265a7b4c067086a2142242c10702a907e624281f89ecf157c0d24f5f8c0a3a82189d2530625108602e803308423a823e0c21f058e1f027acc1cb247a054a008c07f05da0b1c8ea400b801600444424f37896a12a42dd4d838cc2360a1b9c06300ca0dca789c66b05c53b9623d857a8d071a0c2c5873693cb165c4f285749d4f0c343614ea180ba09ba74fc347006604cc1ad4e9d82c20f92582c6f916093a562c981950f3a209255cc663256129f633e8ea094cf1af4a0c85f6866328dc1988a6714fa0e7450683c10ce227d253eca7d264227d253ec3c11d4d299e51b823d157229d45338a770c6229f437e914f0bae198c53c4a679d2a29ec533863714f93a562ea87050cfa4e0441b914f10ba29f435f83ab17ed2ae63378e9c94cf4e0441d887b2461246e0ed84a725fd231625381db123522fe422888e8e731d642fb89c1088a1af2198ca371d2a21ec3ac83310c620eac53b863714f619f4a12433194fa0cc453a8a371d2a1ce443a8849117e3a7c303862b118a29da511c323044123162068875109221cc8a088bf295215fc40488c500262b0c20f84271492424c2a781b30766416c5338a791c360b0401948bf8ba61bb42f183b3240e29e239cc63314f619f43158a76866328dc74a887b0eb20cc453d873913ea0f04506839d117e5092461c47f0ae922fe53e86fd066229ec4fa83c1141a0e7474a8873228221d440e8837002619cc33b867d14f229dc2f493010cb2523c8b882c1057e016411e85f90dae22fc39d839d22e219cc9b1829d07c242ac72486bb157122fe23088c500261cd49b18191021e15bc019847f14cd1ce651b833114f629f474a8873228221ec3ac8875106e0c8c39c8ee50cee213239cc2c50dfa230c45f823d0bf250142e98a7905762f8c346867314461af4a5487391d931afc0ed83cb17fd0cc653e86fd0c5e29dc2ea8331047a453a198ce9510ea20dc76489f5066252741108a49287a29e2772c22114f12cee1ce8b3a9d930f049b08a0c938b0cc44e24e9f84be3a761318e9f13e93a5674a8a7b0e6648c453e8631075618d453b8a750baa19f474e830d05521afc42e885f106e210c2fb89c1081a10b4224844528463af425e915a9d4f45c45064e958c6e3a52750d381106e2174a124e9f8782283274ed23114fa0eac1f14e95a46229f2747c3931d1b081c1f04e83871646f273ac38b25bd2ffe07384a723a921362eb883b109a2ffc2fc4e6986560f9a321ce9f0c85395e02e88fc9ca70ed437183b7010e1cc43318671232d39260ee808501f247e271ac1d90a522baa716c103039206526c9c1d92559360e2f186589a3f1a5c32c4cdd8ab245923f7c8090fdd336e83d836921a9335e2f48be2994f1ba498e4ca5872e0dfa27cc10109f214e2644d0d90c1a4342639c669114531a6277853698c315344d74c5b8752063261fd3b30e4530c6748860d1d7130be19c875497ff4fac11e82af05c52fde18683e297e72f8c5f2c2bb1e512f8e332933697af19a472b47bb843a1eec16749b985e626e25a3c0a325f12b0e3369364932f03644cb49518cc650ba4a5c0d712950e6e38a839b176d02d60e780b48f9b018c3e6494f83962baa3dcc7b90ece01cc002827886530ca418c80d08d571c5c35587408acf2f5c5e1856707760e8c5a14567929e0f945e98bff0ace2f0c5a3895109c22b0c3178bdb17ee11045c4c43721d12b0e2a48bda92a32f4c5ff895110be21dc5c4495197a62ffc5e18b470ace132c5fe913515862f6c2a48950968f159c265853d0b822f6c380872110f61d642718bfd226a2b0c33887310dba1cfc33986bc8acf253c5ed8b470b9a17442cc85570ab62f945e68bff09ea1c042b3934697af0ea44a783e497a71c445dbc55b0e592d1e4a7853d0ba1159e4a78809103a17342bf859917ca06cc2b3840d082a11849598bf2963f167c2e6494f963e253c3a14b3b84b645c24a8cddd2291253e59d8bff17b616645f284f50b3a15fc4a8894f168e))) (q (ReplayFast.packedGroup 6 0x4b442628f0f24ce3bcc25081d909723c2c94180ff051a12fc78480810f9949e63cf87b7044a49de1b48276853f4a1c30694a7053d05be0b78f06a4df008401382a501a64a0c06884bd1e15499e08a811707690a36933828d1dfe0bc478152679df60bec78152438e7e1b9432b522783b63c0a8f9d1f10ec249421e9c2fd0a62183492142878e663bdc0e5836301a602dc77f82a500e203f47808f0324ce0f741e987d50eca0a1c93b44cd860a489a200c369079e3e12167d1dd0a750a960e391991df60b3c785928324de38340bf8ef708023c3c0f381e51de63c0c77a93a105f60da403e87cd099a0a92200c2cf1e1649bc706817f1dee16dc253928323323bec03281c708023bcc0f18f031dea0bec03e877f0f5249e2200c2cf1e16129c8f98f07019a3c0c9778400a4df0b3c78591f31e0e03347acc45324dd0a961528f58a4f307dc152c3dd054910068cc8efb059e3c2c9418401038e0bec93c4401a3e63c1c06680811e12100421d528381c2039494151f3859e463678587b9889a1ee2167c2cf0f73444470642cf9e0648741678ef303be3bdc06e81e31dea01f40f38f0f038e033405d83dd0f7207dc2d884eb23323bec17d8065038e1ae436288791e2246343e347b9859e3bcc0ef8ef701ba078c77a807d03ce3c3c8cc8efb05f601940e387a30f5221443dc84b10c124a9478342cfa3323bec1b482fb059e47cc77b80dd10b24b8495742cf8f2e47748cc8efb06d2071ca5682cf01be4abe77c829d1dfd4ab6a568f02a54b12b44a68f08a37f46fc784528781c6037c941cef702fe38328f9c1df03ba47cc779429385263832940c28d1dfd47ce8f98ef4a4ef494477c428d851a3c02937d2b51e0948e601d9238a4cf0bc417f8eff1e2203ec25e9262a4bb128c92ac3ef08d10a4e1498f00a43b3bfc13ec2a71e0100360eb806306d249543be921d0f6e003413e5255800e0024a40525385d60c0c77d8f03044a0da4921c27d0f2a513291ec5b103ed48ee2268f0aa4733c041438ef8853f0a7c77c5209839a0bc44284f779eee48bc904816b1e0148be0b98f009eef05c40b492111eee3c2a908c4a5094646b478352099c1a3c347bb84571e153dde7868d4f1eee38340c7837b06ee113c7839207880a45528ffc40122a947e6910939aa3cf0b1c77e51e1a39e0dd28ecc15f1de54756006827682ff05fc78042a59dfe0a9478051cf889a112c70681811e190c561638314a3830734781510384f622248f88001220546fe2418f04853f0a7c78051bda2de3c1a8d6d16f1e1146761438f00a3330a54780416f9e0205bc0b98e0d089e3c32888c2ab1e013dde0b78f009dd3039c25486bb09b53b567748ed5089a4442774c44508923ba20d6c1ad1eed07ce06e81f2a32f05cc69e50ab80fe42aa8c8c59d25cd26a64d48e04a31b12d4428405380a605328c2c05b029942e685c82e68f4307448b987a10f52055497281949fd7015c7f551398402173a88ccfa10b5d445635b835c870f041c1c351138036443e018842aa21b05248475105871e0d0c99e50d989de150c28650cd8cda108c58550b9802e00a485c47c181ce1f0285cc32704dd42ae17b87cca15312aca0850978cda444a84ac34b1219209641290858fee119a840c1ab03e9418e28b842a8183030c06049818b824582437c087010a4dea3f2c86f0fca2602822c94d2502126a1b0c25b06c10fce21183f31585387e70f943a93a7127c24d840d08c2274a821c66f26e122c63378429116140ee37a86df0dba1bcc31c82910c4940b69218856a03711346d04ff988ea195a53fc6250c71275e2698b7a935311346fd497d8ae645a24bcc0e101be372a18bd253062d1ece19490448c2f0d5c79c433185761a3213cd1e10bed092e1988a7e830f092c03a86171fd61bdc37a842b07f60aac1f581870de618e41518297055218246cd8daf1b82375c6ec821d05de12ac13c92090871185e12582ab0de6061c12586f50c720a8c14b82a91b3618246ea80450dea1bdc39786f90a1231944be8b5f12f2104412182451b5e370456f82ef05d2028c13c8a450f6a04843a5424b9352185c4eb81870dea1bcc7fc84550c72187c30c82a1054e18246d98df51b3e3714a2e87b30495406617e82ef1ba13fe64d4861713ae3ff26bec21d1a630bbc13c49d7830e275c2068d31203205ac8b192dd1ff21d84227878f1afa38d46fe50198922103422792dd1ff2363c6ae87630ede08a2698c4571a62113c6fc4d318e5e3fac02b916f0935185e4d4818713ae34c430b4ff980e6115c22780d51bf237b42488d5c8c2f1bd43798dd50c72185c2278dd68c2f18247f586190c3e015c02e8de11b5e35646cd945d01aa185a698c45513533f444d48d3d1a8234d40c386f50de618e430489d7072e0a541538d371a760194177821d04f21ed43b784511a8e34c44cb8d2a9a63121c6a2808107de1d2c08081031a5e4e4469849a99fa234d40c386f50de618e430486f71a7a0a541538d371a760bbc10e82790f6a1dbc4cb8d2b00ae26a27e8c2a11a79275e37a86f7006a00e401f80471a8234ac4d4d2570922350c2258d468dab175473b44e183ae2baa18fc6d5180d061e7ec853d0dc60ed40c3820103ca172a0c3c53d1fb21b8c1da80131ff226a41d9890d13ae047c36e81870b921d0c270902d01a248c415f88752036) (q (ReplayFast.packedGroup 6 0x476414f91111c1a113c78681cb01fe3bda08ed1991df61ee478582992222383490e82ef04f61ef43ed829f023a3c442278f0d23823bdc0b68ef303b23c3c25d9163251e1ae43998690853f466477d87b91e160a6490e82ef22223834943800b054a0a340af836322050a663068298851b1ee4785828d05330474788428d851a4444706921d23323bec77987b91e160bbc94382a509661e7422785311e1a3c3c2e084bb22c20a4e8e385ac851b48748cc8efb05de4444706928700c20a34788860d09661934002c00511090a363dc811d1e150a1e176831484fb209c348423385e61df20cbc23306fa0a120bfc5e30c0d047613e8eff1e02047477b928705560a847068ef9007649443b487531e061f241e29244823b056408e8f0c82b303e436284bd252904760bf8e0d097a11542278f051e0e18642d4411b87f20ad207fc1831e0102ce0e793e481570f740fb40a781f61332006c01300190086a568efa801b0084152800d060a49d2010c00b0052005c01580891e1212ac783861928ad003677b8e0d1dfe008425082a501a2003477d80a7050e02ac989861b0d6902ae25082a50b59029e78183dd1c1a02ac059919d1df2186c189913323cd00861858efb001b2164781400b854a353c0138021005e499c77992a51e0e065c77a811b023a002c25084b3096212ac2528f111e1e3c2478585730902193c378873d22ae09d477b812306160c1477d8eff1e06444442c8e0c8017065c77a92671de60a3407f8021004e0a9414f8f0f053200340058f1107a6132406880a71e160dd493f8ef7113e3bfa053c00d053e3c3c0058f1107a61f9414c92671de60a3407f80a71dee072c8fb40a7a54a473c783400ba54a3c1c1498efb0c1a0a7c787800d0fca0a649338ef3051a0084013800b03963bdc0bf927324763832006c29905263bec9528f0724ce3bcc14680a706063c44306800d1e05029e067829905263bec9528f0724ce3bcc07f80a725064a1c7858eff24c60c1418081591e223bf43cb860d059d0c0e14c82931df6499c779828d01fe0c247818efd03ae0da4934429985263bec14f8f0f254a3c1c9338ef3054a14ac786829925064a1c3f28f0b1dfe033c2e09263060a0c042d38f111dfa183429d94af08dd0a669338ef30532075c78142999e064a9478392671de60a4c77d836905323c441e98437051a0a4c4448efa85330a641498efb254a3c1c146860d11124a9478382931df61834339829f1e1e065c77a802f0042009c152807f0102193477e8f09098215cc24080d10b221954763429985263bec14f8f0f032e3bd49528f07005e0a94067829900fe020477e8f09061215cc2408f110b5e19543068ec70c990a661498efb24ce3bcc031828d0efa1edc14c8f110612475c77e4299a54a3c1c146860d04f50a4e14f8f0f05260c1c77e830b1e2201fc14683031dfe4a1c9338ef300c63c0c0eb87830ffe11bc42887a3019e0a9414c8ef707ba075c91e85a688df065c77a92a51e0e157c2b9846f1e110a6614983071dfa01fc14683031dfe4a1c9338ef300c63c0c0eb87830ffe0c2c78880cf053e3c3c0cb8ef5254a3c1c14c852b1e1a170c43891691e12157c237429985260c0c77f928724ce3bcc78181d7060e3bf403f829885270a4c9528f07089a1faa438c4c112f91fae14f8f0f0fca065c77a92a51e0e499c7798063051a008401382a51e1649cc25d8ef701a2072c07a8e0d0fd614ac78685c10b4e157c2b98f0901020fc4842877a8fd74a9478392671de60a3407f91f7010211248df47e58042009c15280d32506034425d8f0a85330a3414c429f853e1f368cc8efa853f0a7c78892a51e0e499c77980ff1e060da492d92911b250a7e14f8eff24ce3bcc0ec92a51e0e14c414680ff060a49bc8fb83d3832e3bd401783d28f3b1834005429fa50e499c77981d9254a3c1c29881971dea0a34017800b0c1a3c4414f83d380fe020477e8f090986194c0d18480853f499c779828d03b24a947838531053303fc8fb400b8fd6002c21c41979e060a6477f91991df6499c7798369032d0a6614c8f1123323bec9338ef303a201f49528f07051a03fc0108027054a0c14937829f01a203ec78584a525661f3214fc2991e224a9478384bd2319065e0cb928723323bec95792a51e0e499c7798021004e0a9425084a501a23c2c07a83751c1a216477b4197a50e0a6478891991df6499c77981d1254a3c1c14680ff005e0a9406783091e063bf41b49279255e065c25884ab0abe3c3c78484810d4e16ba14cd1991df6499c77982991dfe4a1c95992ce85330a6406792a51e0e466477d860d24ce3bcc0e880ff054a0c0477e8f03044a494c1b483d30a5621c49678f0f1e1a1ed4941879d1e1622740cb4299a54a3c1c8cc8efb0c1a499c77980ff0042009c152829901a64a0c0688f0b097612dc78787e51e110a669528f070966466477d92671de6074403e8063051a1e048ee82991dfe0a7c00a8e0d000b00148e84299a4ce3bcc8cc8efb1e024a9478384b303a20a3403e80630f024774306829928ba3be2967d2a51e0e12cc9338ef303a20a3403e91991df6183444452bf897617042d352afa4ce3bcc03e81d101fe0a343e652a5a55e4a9430f8efaa54b499c77992a525670da47815263a4ce3bcc01382a501f63c0c93183691df54abe017843ea54b) (ReplayFast.packedGroup 6 0x105c77e83771cd22de43358b93126224d4784857f0b0e2ec4419874503ba08340758f069e13105c77e83771cd207a45bc8bd3172616f44178877132a0eb45d74f0785422b9a751d4331d4513e627787010a9a1c94630887510e621f44048811106243648bf853909f216ec02381cb025203943c4929e9e0b105c73d8efc97a7105c2a28b928c53105c5c984d317a622449248ba51e0618a42ac8b9d26ea2da25e9c417172615149004b879dfa105e5bc8b87175e105c5d887c3875e2f4a20bcb87175e18c45c38baf082e15fc3e18bad174a10dc76e863517393c062aa851a9dff0e6c0af4ecd9d9a2372754c5550736043608c810d0a353a9e2ab93409c731c64686d45f06963aa25c3cb790e022d0c37b86f516d22e742a1872516b721d440488dc96871cc477f866d0ce2008c5ce48d7a76a1c8a443c671226a2aba20bcb7916861f0c5d6841717622d6c71c8b571a1a3a9c29e855b175e221c344858f06222e1c557867111ae272a753cf011c73105c5d88707168608542e5853d0ab62ebc390887b0eb20ea43e18ea717592d6e5a187c3175a0e6c5d78b5b10f61d6471c8b57042a0e4c753cea707d138e61cd8baf082e2ec45a187c307ae3c142c78b87139638e49b44f05872e3c125adc41717621c1c5ad4f0597622eb4140904917493c0678085ca9e071c4c8d14eff94260f143988671155d105e20b8d7b175d105e20b8b43899617341048efe882f105ca1b8b42882f3c0c20b86730e061f0c5d6853d1c6338c439044178e061f0c5d68f030a7a24bc499943f16f22e948e1887b10e61fc43ac88110aae2da421b912b09de117429b84f7082e076435e86c305e619fc06f91d09e07172c781821516ad3c0e2e583d71e0308244e54eff842a272a766cecd0bed1f0e77f86370f862eba77fc637175e3bfc43a88370c6618bc5ce8ba50baa17dc20a949d16d13bfe4ca8b7886eb0dd488b4efd955e0f140468a1299b319bc1918cd89df704942884ef980ba443c1374ef79dee34843438d249def19dc33e8d1c9a4f348c69486751a4d3bd603d806101aa431a779c4bd25e9092610e82d301b20104124474781a2168435285750dce1d1a76ec5d51d3222fc4e043f58cee0fd4a1d4ec78cba195c706c3090d69364e33e8312856701fc1594d4f80b6418a11dc2c104750e861d083590dd21cb24a1c7111285341e11e8f389883275c3a14a678422299a0bfc66102fd2b462a5854515bd299e19783e893c7072c0fa46a98e2e1674354873e93af0f941f18b150e81267e1e283bf15a1002e257800a92fb016c964489f8cee4faa44ec69728a521c62588531087121b638b87428b2712b42da859290b312b49d647eb810242a23f2c06105de47423edc3a3028a146c37784fd09fe44523e9c66525611f361d2899e8f93179413483028f77043c0d247b9821e07740d2479d880a10fa3cac39d291d1b1e62083bb17311a564eb8b728d23237c68346558cc6527a327c6dd2291065602180d703564ea40ca46238cca0aec17345c584da4caa2c8c6970e8114ee34a8cd6899b0d1c1af44bf884a147a1c7ce7500b23a0a1aec343071e05041ae404f80b2013c0c5448184b620e2237c67105d10f4e04484c127a90e062c08ccc86f733549c58cee851f0dfc14783e286f307949cf437786560f8a1baced508a63b7218acf7f05220f8a189c5d514cd0c1e33a86bc860719bc30342cf8cc6195a152c40d08c22d1a14fd34b05923e8485e42998cca0aec32e426788f64b6a0a5c26702960d7a149c6630ce20232146c1dd291e043c80b427b8ce2278a119c6ed0dca0e020b7c0e3046503fe0d88f9e816304041b487ba80430da443687951f09003618286c7066d002e1f793aa8013088c35a84c30cb9001e041809f21310016331930080031f34780800105de0a9c77f4001800a0004003921106e9001e00091110016001407e80071e1200248de400781fe3bcc88884af095a001a005c001016203fc779800501a6444470680fb1e16002c9568efa8017002478384a709523c3c7888623258d002607f8ef3000a444425284b309623c2c1ba80079e220034787400181fe3bcc00280d32222383478181d700424a0400280d32222383407f8ef31e06075c01091111c1a48e407f8ef31e06075c8888e0d00c2001406991d11e0603fc77980010012001c77c800b0ec247c493b919d1df5002e00280d3222201cc706400781023c247818005000e3bdc8f091bc800f4444706807d1dea02047848007000203fc77981d7000a034c00583dd248a49440d387610ece103c3e9878f0f523c3c43181f70b0e0f4207fc16f245e002c152815f1eee0d8c00280d3017e44447068d4f01fe3c2c1ba80fb1dee063c77f837906f60ddc77d8f03264a0bbc0e68609220503fe786911108ae3832002c0ff1e0e001413d84c5244e3c3a13dc27b1e1603fc78391111eb23832002c27b1e164444706800508a63c12002c0ff1e0e0fe407f8f07087603fc78384bf1e12020421f8609000909ee07f8f0705260a347848081000a03fc78386091ee1001613d921d23323bec17791111c1a4a1c030800485273c0c25c82a503b607347878ef7258e458c2e28292851b03fc8de427b81fe3c1c13d8f11095e46b213dc0ff1e0e047630c93ce81ff002c15280ff01620a347bb815e81ff002c152811d06c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30942a08c149df701f482f4be5810a451c45787ba80171fdc005469982021a62557c701155d2da689b851e960b13d46044aef8a4e3f82457c6f10a07140c2808032880f101c58248ab8e8216ba34cc1d7215519165b48ec68a1f14b48c28606858f1c8c43a884911ae0b1c322440f8dfe3f3a0bfc50f0d3217a40bf88b90d2e103a34cc50f13da0aec5f1876b0d422f92287c9ed057622bc4558aef05320ecc1a7850f064e088423c824e8a1f27b415d8aef17c61a64332850f00111a66351869917cb05fc45c4aef97ca27b2507c33113d9281641b9380881f2fcc4f6417f93da0aec35c8f29140a27b414c8be3098619cc50882bb0cca22e445788ab02fe283c77d86bf10ba217c41b8877270208f4110862315de03b406883b31e7e0edc4da81a1081d3bee4f6830d044208f479c87d31369143e50289ed19ae1a8445b86731df60d2c5018e55111a21dc38487230a1e26d277dd33313d905fe4f6825f0c46122c0bf450f8fa627b2207c3bf0776282c1a78191081e35ec45b850f14112ec62f18bb081fb01dc10980fc9def13a43674ef399e632e42c38d189dd30f743df4b078f722c1c718493585764a2a1e7c1d706d20f3c49a48eb810e23aa76dc0df00c20bcc25991d097d32fa421b8bd49dab02ec06684ea9da73c745cc4ecf9fae33da759d13b22863952744d1c326464402563cac715a3153c5684e638a82333a312d16f0c4938f61e189f09c771d0458a87429c6300e406e80729c5b03ec27541eda1f6415487990e903da41ea568cad115c5349e77b8d2693af50dc1c589d69b070aec6c140b9893602e424b49b3814619c44d94d1f8a8246043f784589763097c1814baf9f621bac5614bad8a8a13d42c09270974b03648fb4b9d8a9a50025c9c4bd09d52e1e350930096f300bc00e814c96d31a8c9804b5780ba4962127c24f04ba00ca200c1d708010bde17d82f720cd2b9e2df91af1df501be1a6806e955f1c0c37e8be094270eec0f744bf881a147a037c43b00de030c4dc80c30dde12fc84949c791be33c24dcc135028600ca340c1c90d010dde0ed8376906749ec419496f8a82271a49ac2fb24ed24ce0e58156925f1c1c7c141f3839607ca459c4ab294507c636f81f0910f03ec779400d81f600321b0c3a306c1209e3348f8c8f970cac78947b9835238b23b5c65f1a3d10be38f842e8daf19ac57346af836e1ee2349c0d923f910be37e842e8b47168c7ba468987f2100c28f465da2de4b7424d43798cae197426386ae845b15cc1bc405980b208b2340c0d7210112160e884848cff1fb43b580728c531e4c3db91d52589134603181d70f0107b626881ed1ea1134610e801505fa113475f8249055242ca0f6c44521be07b424590f083db087400a87bd0c1a19fc3db87cb100a1ed417e84b300ce0fc422684d11d7e42cc07389b91dd218a444281ed206919fe03d80811ea243c424390f3088a122c86f462982ea05a47d58fe5008a04043a544d1889a0aa475f441781b23a221bbc2ff24950dd61ba8ed5089e112c2238ed286eb0dd41bb845508a23b6a1bbd10908ae3b3a1bac37522150c3e4b790e683e31b94376879c83df07bc5b486d7173a18a449a8ea3175d07be0f78bad0dee3c120f7c1f109a20ddc18781ee86ef105c5c9837716ae07b4349868089a324d45d78417172622cc5b4854d09a21a4c2dd858516f113661ef8e3c83e324d45d78417172622cc5b4854d06ee2d5c26c81f10d2616fa187c41706ee2d5c18786d71dfa24d45d78417172622cc5b4854d0e4e1a2443a84cb0cfd1b5e37a913f170d1a4e49a8baf082e2e4c4598b690a9a38ea0f7c92f12661e0441381ee8d0324d45d78417172622cc5b4854d0ad519fe5ce8935175e105c5c988b316d215341bb93771d66272a0f7c1ef174a24d45d78417172622cc5b4867f0c562e7233fc54d286a4f0c43a91b70d25117e731872683df0ddc5ab841717262ec40f781ed0cfe07c422f467f882e2e4c1bb8b57126a2ebc4598b690a9a470c43d87590d0107be20b8b9306ee2d5c49a8baf11662da42a68bb103de284c8e1887d106221ec3ac88450dfe134433f8887226a16ec55784b10146183c36b8f14976324d45d78417172622cc5b4854d1c62470a22fc92f12661df43c48bb108bd39162778f149763103449a8baf082e2e4c1bb8b5711662da42a691c310f61d6478381ef14263bf41ef8bb112c1117e49a8baf082e2e4c1bb8b5711662da42a691c310ea2024722850b09e621f4418887b0fe2134c22f85bf007207bc0944f07882e2e4c1bb8b57126a2ebc4598b690a9a470c43e88310b7e132c1de9011155d1a0618786810d7d22ce4598b789c6321f4418856a916724d45d78701082e2e4c2a388b3142624d45d7872110fa20c443d8759082e2e4c1bb8b571c6244d42df8aaf03d204fc9c34e31882e134c5c948b386ee22ca5e9c30d1763132c3614935882e0ddc4e586f3106524c62c3947890674524046462997a62de21bbc377175a20cc5d88629175e105c5c98b790b0e1c1c3e8462996f220cc5d884171726161c1bb8629175920ce4198baf126224d41d68b1698eb1bbc37387430ae20ed25a1c391188120ce5a18377175a105c5c98b790e021f442bf88330e7d2d0e5bc8701082e2e4c2a38377175a19cc2698e3090671b745a143b18ce20ec463a909286ef) (ReplayFast.packedGroup 6 0x30bc7c94a3d95960f14518492192422b5c1e28a3c92430ef41df89fa86df19c404d892086db48c48bd887a867f038ca02943b265201244d3841106de0db419f834100c647ba20bc07b082d40ae2a4902a92fb0d1437c92c912fa09849954fed9f4221b2582cb05180d09b61d1834704d93b468fd8fed1da148f6206902895cb2b941e28a4aa157500499c929b23513ace60e90d918193a7e85590d88a0b19dc759426d9d3e00b4282414982923e3428f826d247949de4f09329139942161d19085291d49d68bf8a609e133c241e28a070a9a2832939cb3d0a9a2cda938c215031d49be1e18a60a4d70c8c8c051f99496436452d504d8cee4132756c6771a1d388e75683c31c4546fe8df8c229d9f2dd41dd8c1c931b2634767519d83ce1d0a583c563160d23de8ce88f6834306848fc526983422f642bc86ef1f412f660d0857a95bb1bfc5ec4a4395ba290a56acad513f20ef451d4ad5877e2b52933c3c103dd498e00f8f64a4b70ef45684add877e496a521ca43078a2b7292dc3bd140149661a2917124a74cb41d94f2787863c9a54fc3c5153d492e1e089ea97b31c043818bd8a47b096489a523b8ce24bb247cc717210631cc3a1874103ca23e2913c26328a148765589227243948e6a2d8bbea46f05e40be83e4a45f02fc19b469f8d3e514a913c35107822ac2556c4ff242928469138aad1da20f141c893531421484e1919212a44f2ab41e2808d1421487e1e083c3011a27e290ec3c514294856132825300652e4e1a1814525d51ace3598b92959f2b3c1e28a34a423153c52444e789ce137c0685203817e033410c5201a32623fa8fec7190e1d28e64fb8a38a3f70eec76849f7877e0ef44fb51f98a0615f28f3c3bb16ed2b561e28ad49d9f3b3c66851e182c20dfa8ecc557246d475e05d9214a3ab0ae417151d1a39e146c28c841d1371473e27e91351372109429051c38b5a07942bd4ad38dfa160c8c34a3994720f1456951c1a86e1324a2944f98b0e13e20fdc1fb16d546fe1dd8b7aa37b467451c51af877638528d6c4c90f65004e09b8012a3430e4414046b78e321adc71c48f791ee28e28cec3bf07862d4a1aec26106b929d653a83c3171d3f0e2718f7d04f63f0c4b051998cc64bb2511c23d14451f063e086bca32b0ea4746491b8d7a0bc4073891aa31b0ea49c25181842a418a8bec4e30ba1070605181c0a2f719dc7e046258c4a4c02840c6970cbe164494486e90dca42041da4335866a46823edc5570fb545ae3889169875631023ebc7d707a1457e7b98740a2771c5c620508f89ea1b527b1d1350a351ade35b8f62a0df02f48af432983320ca22cfc59f0d621d12387c59f0e8507f684780d103fa49ac3874fcf827e08242ab81c50ba212442904bd397a625827bfc6f71c9131d61a28f7e962f0eac58b48a3814a12620a8c335227608340a84747a0de1d0a027cfcf009d07fe63a88a30ae9013e84e834513ae4cc49b1839f22f64e441f183e5291e0b5c027822b060207fc10881330d5e00cc161847f0e8d41ae84e831d865e0c7247cc8f9034a0d3c8354c738b3231ca5b4c08d13d9004e0098b6891d7004c475493d802624f25f2c01317c922be00988ae8a07004c2814c418026310202cc01300b138ee0098e3a849f004c12749b9802626e21bcc01306f11d1e0098746962f004c58b43b180260ec27abc0131ead1f6e00987da899b004c26647c980261f221e9c01307a5001e0098006a2af004c8fd5153802647e272bc0131cad029e00980a68f67004c3d945e58026179218ec013063910860098420a28f004c8be432980260ca274fc0131d3d0836009820c962b004c58a50998026426247ec01311f9279e00989e6868f004c1a341238026048a849c0132125450e009930483fb004c0fe513d802649d289dc013232944de009915281a3004c0684033802600ca89ac013226d20ce3798832a15342a45f151218746523a387c0130e1d39268a4927b0045070e00980a3270e25845a38e4903854456157830d28512d0e38c8b42a22304f49c3502981462d1c0e1846120512d0e0098b42a21319c405182e69f831d647e086be8637004c8c893130635275e009871913ad440e0ba83e8a18f1bd493d4f2985763ca414c50bda7ce0b2285dc19f1dc942ae08f932a9187004c28188c3006542a60099298a10b04cc28246a18d42335a282c0130a091ade00982510d6e17b44575081845a195a639c7430dba1b9c2ba8c730e61418e1d483e0a0bf107428c480b8bba202a824c39f270940fe3369360a02f1d645ff86bca02343a483d860d21f53f5e9c183e49f9f0e7ca47817907c93bae2a38eea9f1b05249a186ef0a3d3e167338ec10b6e3af27c1c58721f10d7e7c1835e9d9b10542ea8ecc9f071bbc28d4f7f84b64d0a46bc6ff0cea235a7bec0a308dd21fe43f880c9eef08f4995487f8baa21fa66dccdb1fc91d6e3ad90d89eeb175421b85f726fa27027acc66b26c13c762ea92029e2b016c90f4f138cca4d5c9af4aab9db23df45554f1189f644f2787d03f27212ac64fe83c31561310684e8c409e1b1c043818abb078a287a533c3a914cd3c2e1458a7e8cf30e7c8d344cf8cf2133c35e4f09955215345514f07a2d6012a49ec08512793b4e85d8ed317013c167828f4f01ce3cf2782c0d901b642c277ec4a9096a12bc8904c25818e)) (q (ReplayFast.packedGroup 6 0x30fa214c70327d208f439188751c3e10342eb88490911015602a889713d909662a485511959052e1dd83bf1cd6151c50440559f9e273a00fc055207e007c02a82590c561c0c391887b108a052c74a83c3147e202c51d4303a1b2103408f86d30605096631980558852307402a8c0d003e1c0c2a1872110ea202486c811f04b2133c51c44298bae015412c801f0e061c8c8a78875047a10a444984cd1d3e30ba266c7030bae453c6098acb058e19d48844429a89209621b9c4e51609015612c8055003e155c0a2851b0a421c0c20684fd028a3f744b38425239e28e412a84cc84b3096400f87030e4621d441b91bd0bae0dcc214943d169510a638189d50e450dce404870314622d3486c8b4a84b3007c12c433f8bae17dc725875484b348ec4f64055a25a0cfc00f87030e4221d443d887310fa202440e884510220dcc21487cf185e1be451e899f21b221bc1a2896f00aa047c5218ad52656171438b85e104b20ed4457819124822b3a3e7d449067d1b4e376936e8853051409c881d185e04e44cf886f068a4cac1da819124822b3c0d18af9226d04e6a0b826902724dbc57c8429068d0dce381912d0e4221d441b87cf1192007c439833f06e61c0c19f912d0f9e1c8443a8837119221ec42287d7222a202c369910c91933074a1e8c068faf3d6419f47cf867e007c0a2912d0fae1f3c51c47d7828a133a3e7c5d71eee1f8a267c3a328290dce7c98a38867f007c464833f0e0644b4390887b108a0dcc315814a86e71c0c896872110e61f3c19d8373225a1c8443e883110f61d641e18e2b146622d47f88a3e867f007c464912d15ca1c0c390887d106221cc3e7887b0eb2211443a8849106e2d445a6890f12162d4c5ac84d30fa2202c2678c3f0d7a16fc826858901c619ec3bf87d7067d2b96381872110e61f3c19d83730e4221f4418887b0eb227b41e18e2b078223dc3388a33116a28fc7e084d30fa2133c33d8c3f0b7e16248ef48c98cce1c0c896872110ea273c57288c916a63e545a549cf912e2da2464c9cf11912b9640491bd0bae28c47758b5094630cec1e188691d02384a4eac875139f20dc1ab94048fb70f0c51846d9869a0ae41d9424f80620c9c127866b23a9107e20f834689ef4fcc3ed447384124e1a00fd29d003d081611e8ab6837f04fc2ab81498846148200fc7030e4621d440e8837003e08240a481bf040a031c9c3912124c50816381872310ea21244048837023e04f475990d90bae50eca028ae51c7106fe00f87030e4621d441b881d0292212460680c7228d05261048ea7027e155ca1384ed038a06fc2908191081a50ec61585690afe12444e7401f82922754381872110ea202440e801f09ee302c60d84ef0cce45fc86c840d023e02349c3902912c22d1c1028c2908e613aa27bc01f0e0605244ea872110fa20c443987cf10f61d640d38f8d0cda199c27b80a31e4a1b64277837312b6308c26784d30d7a1b0c33d85bf01c62f4a7c6c1a7180e255c4a986671fe2304a27bd22716d1007e381814909ee1c0c4ea872110ea212441b801f186d13de4ea808d0e4221d442484f7014619c46068c1d09de3c92775cb4b26fe2d320a4d12d027e3bac7c68af9084605249b989b31dcd3e367c68c369dd704fc7758af9084605249b989b316d13fc626784d30fa21af436185bf0b1219ec8f54eeb8e061c8443e8831027e3e3460e808d112e311c26987d10b7e3bac2bf81e9185607149b9848b263d3e36381813f27d23f7411e840d1fe23e349b984fd1366498a861d0c31771461e1df8a1ea2131b4c6074e6b877e39aa832c72310ea21242eb8fdd15ca453a72fc3bb16c52f4e2df9187039e47a22ccc59910d904de0a381370bc92ade5e98f7c946f442451b49efa10a397c59a48c593de2adc59a413b8cee04ec4689065118a1af28e4c4d3060d45de11190fa9d3f202474f405589de1c0c02a514789ee008a861c3bf143927be1dd90c289ef4fa42eb8ae51c3d0d9e1df83bd13dd01562ee8055086e184c1b384f6a22b21cc43a8c1315ae311a886c87310ea303c6218ad7183d44261df83bd13d542161dd8f0d877e280a74ac3c3146538e656683c116991f26207911511ad052e5a68b5510162d6209cc1390f920c0c376814a986710fc20185188fd70d1484243358cd20cd20a4d10d02911f962718c32872b13f48bb424985de092218ac395062902c603280b08f43019c3f5438781be1f92083c1070f4107e606e81f883a7074c1c34b4581962d125e4c1d51d292cee01d92448b27073c2c94af581c648223e4d4170f912ba684e914690171c2c4054ab787822ada572c40d047a122200fc5d728765014206823d003e12268848489168d176620885d90bed14165d18b3f173e14145a942478da64684123483da42215342a38a44848f091c36986790e3e412463142478da6091c3698679073a0d1459d9171291e4724786823d023e1c8443a880915ca4fa441e4ae595ca47e486c83c515e920f64048a5f107a0f14a198ae8907b2c6c1e28a828da71b4ca2491ab0ca11b4ea2483a30df221bc1a291ab210a45c4a47898b267a00c400e85eb047a047c4908a39280a4fa441e86d30df61c0437e8703101e22bc521850d1c722f227c9cad7147928de50d83c5156d267e4cf8a36985f2b341e28a3295af175c56b4a5f949e436452f4ad789de) (q (ReplayFast.packedGroup 6 0x241a1cec39d1d2109b6044847904d915ae7e281408aaf23f496d404f809e0e9e3319360873f43a48528ebe873b41d422690788013002432c42f980b610aa15ec2170419013e4e2804e84c7435c7f3836920f9091e15e83a6809f0e748b883d706a2013c131824705f1013e1cf804f22e1151e37c886f068a22ba027c263009e091e38f82470c71013e1eb804e85af0b5c8f24505897238b226cc5dd0cea4992244c0dd03ed0c3e18784d928da3af220fd0f721de18fc85043f387e63af42258eb887e7113c4c943a1843a09246984381891e4bb21bdc6770cea330a1b0c38106f50c0e2c390ea84d34b1c9e78f4284b719dc64986870a8233020a0c3f321bd013e824839f0282096c0278c6304d2321465984ef1e8218ac67a426984d2157463184d321e61acc87d86770c56328c66783031a3509a66818a991996327c1818d1704d20c5e1e28b2e860713bc99d425b873e1574631804f060505061cf836123460e848b28f030dd2088c1ad8489028239f487d8ec308aa113c871846521d905061cf83610742468c374835b09124594781822302820e8411e916509a6096c2a5854518ce31bc53e903f1c1d096e20f90f3091e4ac20a0c39f0742468c374835b091205041cf850514ce096c14e828b014a0c5a282c54b0a8a31aa18bd0fb1d7e42cc83d8f5105fa037c18b92d889ef161c54d437b996234142c7837a87034e2c1c0837a89b3522c2228eb6899f219436142f985f207ba181cd2722ed0be618182f8874f326c2a08cc686070e9c54a944906050e9e1b083a6883f437c20f8e5c891305d49fd441f85463dc41f9cebf089243a21d3c39f23461ba41ad83a1053a48ca1b0d237074d0d7e20a931711b90ce654a8303878a2caa17ccc57068a1f3449041439d3639ca09cc4371a3d03267138722803f032400f8b19003e03240a18bc302720d7c9e94143803e03245ed801f01922fac2a387010e4204e40468671014631d47228bcc8273007c9d880c986c204e40648143003e28dc86182f9230e1c0418142f9a11a0ce417c8bba86c304e491381428273050c00f9043118903260a180c9003e06fc09c435986161d0219ccbb90a862eea0a1c1430192007c19c8bbf077e0ef4512835f15810ce60a186f90192007c19c9149146d0ce61af80228287007c91c89ef118a419484683bb219104d686683f3158604d40a185e484d34db4a0b826912d60d640a0841e8193032400f9449011a28da064c48909b2007c5b483610cda03241dd90c9067103260648bba8673133c84283bb0cce0ce2064cb3517720f0c27780c91435136600f8489084604e45b4813f168e258457c937321151226244801f0aa20d82244c01f0e4e21d4424883724722da42eb943b280a103411e848913dd133e1b092730a9a0eec5dc4361977a0eec59e4139946e04e44f742b18aba41ea00fc2b1003e248496b82b1003e4da2158d44905610c0e2a182f9a38a0be2158c01f13960d84158801f14250ac600f870318420ac461d8209270e047c09f87230eb63042158c01f0e06151c390867101463914608801f05623154381872110fa20c409f938703d215aa158c66b003e3084158820926e2028c27187e5270e45f413d83fb1a9d0ac6335801f0e0630ec2a387210146225c7228c1084b350040d9811f24790816206820482932d3c1e18a3480ab19ac043808321720b9200fc01f00aa0ac429e825902925124913830284b3007c02a82b104b2512427b830286bf0824888425984b214f438181450a4210347ee84d90a7a146c27f86ef0dce148437c835f04aa454c2a4899c84b314f438f825918c605260a2814884b3096492d870304b23fd42eb914f047a3f74206872310ea212424483bf1079096629e8703028a0962181c3bf077a3ccc1b34139828a04e2158c2b1207e0152158c2b109ee133c02a8303003d13de96b805485f309a417c430393ee1c0c391887310ea0ef41df836715ae27c217cc30322fd0ac6a24805485074ca4141930f05f20ac226cc4f713ed133e8d5805488e7153c23944cd8aa2340202ad29d00a90ce633683390f9218ac2678b9086732e545bd8b6b09de03220a5c6f5227e27b202ac01f00aa052c1dd833916ea150c5b243398e061c8c43a88490bae3f748a79329081a012411e84730a860ce424490c088e715245af414b80aa007c0a583bb0999052e26c8055029611cc381872310ea20249318b650412155c5cf8505270e1f2408f8b9b280216645c14557864e3f0a239c055003e11cc26c84cd9c2a1c0c39188751092175c70f93e92652012419cc7030e4621d44048873077e384c4548339141111ce02a8703003e1c8c43a8809029611cc26c8b9f171e2dd45b284cd22fe39bc93144738296015426c8b7516ca2e3c277808d0cd6032219cc4ef082643648f6875482971c0c391887527d208f470f840d1092175c244926280ab007c02a814b1f9e46bc00f805502963f3c29e87030e4621d441b88731fba0cfc20683390a32148427e85c48297052c29e8703027e0966290840d1fba096202ac5571eca155c02a801f235e04fc239455780aa155c381872310ea20dc4398e1f067e103419c85190a4213f409f85c593da139648684298db226e202acb6900aa007c21484d9171e2e7c38184ce89b30eec00f44298e060eec21488b91cd6133e26984cd89b2) (ReplayFast.packedGroup 6 0xb1e37e82c6933f0f5c2a388c900ee48c443d875910ea212441b899f13f627f42eb94050f8319dc96087c11e31267e9188875106e1bf41e081ef142a175ca0282c78cee0b1a464c0771191151e03b8546933b1544a1948c98be65274464499388f63ca22cfcf9d0b3d151e33192ed24f61b8c9998546931710541c6417f877e05fa11dc34d047525f68fe826128a50c6e38c91fd0d2e196c34f831b0e7d01a6918887b0eb221142ea8069206e11144e0469d8f961a7436b496f8baa40824b3c3c112cd25ae55283c51411259e1e18a009263087ca09475b87862a6a11dc5ef0475093e014824e8c530da431445ed8bda1d6a490c4fd20bd242e3778be4863719ac18d490780ee2842058c0450161230e2bc88c29207074477d48e18e0e24c2314c2fb0c510ec604283b0832b07240ca48df8b3e0f041e189f288ef11dc1e08ff288ef11dc50048c98a8e2aaa462c4491be11a7615b8e691f9a450c34e83471e5922be5548aa518922a9a451c54311c10b6e97682db0d19224e7968673109921be37b934886530aec79483b717e6130c1944547a46221d42a394330a0508be179822e8af30214044857890cb45d4475486180ee2da241cc71f15791fae23e931e8f9b514c7ae915e8e4301dc70941378dd604dc28f471d87224c821c4c68d28be08c478783888d6f113475f46a7855e103a328c3c115890e9e83583e6818f0e9c063462589a62b4a2cfcaa7078a282a2c5c3c32495151e2a78502857b080c15e448189022832281cf271f1512061e283c3155111de1e18ab488170aa48c043a7877611ca1d2c47b0531077e81692d8831f063c0c581df02bd0e8e23d86551d8e084c25e80b8871b153c0d94347897a12ec3a242db85b648b21a2c5e90c49098635386a501a1094632f93ec826704cc52284f5148d04ce27884ef14ad045606580cd0b3d01de0278133022a01dc24089030c620e8a08ac58b2362162c03b81150e2a0e948b8826104a20d143e6948f10de1be432883a7076a102c2a3810f068e140c23b9153071a15d2328c58b073601da08ac903022901de2c583a522e20d143e6807727260e9c92943478b164b2c37c825104c2140c2f883470de104e626981388bd7048c24d438da3ae4bc44514115907209841c68481068a1c64a2f85eb022a0e0a2c5c3451316162a310c0990939162ea24858a8bef0ccc77b4427884e181a18bc437062d16b66368437192903f638c91fd23223d5c06884e901f90d661ac82848b1704cc02783a28267512409991050266013c37c801f0cc21cc2288c02b08562c2a217c4e30ab904ce2d691a7009e19442c589030b1616b4140813286bb132476341338b160d742d69171009e523c09985eb047a10bc28887208bd745c443783430df21ada2c5c04f0b1516b6027838d0b170e9c00f40c59e6e162c0624547876a1eec205c0cb1f790e8e20583bd0745144643a8a39140a2b521d1ca41078a2b6a03bc3a300ed1266067828488ff03ec90c8336881727fc1df8ada821b077c0864405957e390a1dcd20325250e7e4ef849c86f7057c0c243678fee1e9203bc077068a26b219cc19f0a0211fc2bd43178baa183c9be85f8851b0ce46498c9084db1b9c372840a84b7186431c4213817a02fc35a41a1860a0cda03bc0770e3a5124136886f0fd6068403b41a59fea385a0d0c3450df2101428880cb24b209cc31093ce80ef09b443787eb005e0d1445781a111260d9c0d2815f0a0215d424c8077042609cc0279171234e0a3431882a3031a24a418b839f04b60ce42a08ccd06f6332219ccca11c6e327212dc25b1922150465f867d19890c5e18b83390896115c77043399dda113c88d4317a24e447c2268ef0851b013c00f903f0c72013c2bf886f0fd614048b8823d006240fc8d394490bd6151c20586fb081a0a8c14e83b9031a222c494828d0672091c45c83170cee398a19cc339062e19dc62f8b33062217da109c8eb076501de03b8213031912660d0826d10de1fac027802f068a0d9c0d285010aea15fc4499171047a40fc8d39449115e1be42ad85c124f6007c92c80bd014a1264206897d06721bec1dc888b051a0c5c33b8a42851b1cdc14643b9906e23121b3d44910c90a366948c5f1a362ccc651831107710686136886f0fd600c48b89449068a22bc2888fa103420d9c151828c8a2300bc1a281a50a0215d42d680cf099209cc92c4367a91e14f4136811f22e208f443787eb006240fc8d39449068a22bc02780cb1f42068492c82730bda19cc43086e70df6102c20683670a222034403883b2282290c39b85ff1319218643787eb289209b48d38345291e218437c92210932157431b8ed484db21bc3f5802f28920d14457826d08ee496406581a48e3b0d1437c886f0fd61014201802f0c3a1c747b88441119227940d2471d8ab61c72464cfa1227123162ff8a389173327c33b8ca2915f09849ef436786ce28f2432c6f9019649ec92c483d819e48ba3f2c0cb01760cda0d2c1a507691f5e69390fc851b0d141da9391051a06323e7d23f19c11f260ec900c8f2b47841f0475b88f24b6a369c6751d591ace9848576862f0c5c54c469191be1a444e38581199d196633180088c37187c156413d9fc6434c1b49078809f1e5409e804e8bef3ac4865844d2189013e33c804e8b8b186c15643f387e60e7a2ccd16f279e)))) (q (q (ReplayFast.packedGroup 6 0x1f344c68cbc845708ac03b826e8747198c1d283a28f9b26343e747cb83c235ea3e4d17522c11f1603080671d711f0625a84b321d51ec6443919e8f3f1c54396478ba58e4f3c39f47839cce077c790475d897a1ad217ac2230b4a1a443eb4019805a006413742b3a0ea12c483e422580ca089417a82b28b4f169c39f475589a651a239ac6eb116244d2357c5870d5d1b5e2c0946881fb1a7c07e46c39e221eec59346af8e0e394445f8f6e8d0b24845d78aad1f611a0e2c3865d8b76276474c465587f2485230bca890c2e2e8a321c67d1a29185e0928c8e88673a741bf43f588663cd2152c3f5054a190a2f5c85d0f15176e1228a7c862b0d2c18a4147828e3c5428f4317848a0c5a2b3c4150acd1766385943d26fa3dba2d5c92113ce10940a385208b3f1504985458d89de15047a0458b86960cc43e645118a2247222b3c54b0e0a10dc2c38f88893b45bc32e849c8a8f3f6c6284511907e202a279c7190f61068610981a0849f093c0194267a6a219541338ee523ae079447544df8cc64d4423d835c897f134c6c944779d2e316c357818a88e71b2c24d445f85520a8c7be445d802e144220ed05b03dd104e3318fef01160ec6331841d08f2125a1b8c05108550ca6141801f00d20ca405183b086530ca4141807706e2153c791437180d20dc405182830762007a1b8c283003e198c976828300ee0dc21aec35d0cad0f3623c8032876324d414e862286e31c9c43a94331e450d063319151217506760ce88c2866b103422f432b8cc611d425e849686531bdc7248068864319c43ae931b22921b8c20c81930e8646b43a042838e9e01a20eac1d50f923f220eac1d103aa3f9a128c0e701be3af2120c329126907ce19190628367198c2d592251ff104ce4628dfa824f09845f9408b8116426208ac66304c23fe2034c07700d2007c08a89ed0d4205446838e22822b01a400f81150266049a0a8c2bb0c4617b40508ae8826722dc381872310f61d644f68a53057617b409986bf061a4ccc1d883b6826727b4339867d19ae388a093c127078601a41dd8a1a824f01a47868b34822b01a400f811505762a7473d411580d227b2045c2c115d101a603b80692476049a034c0690782022c38087031575022e034808b024e0f042eb87231fba453c43a840d07860d4c434813313e213d44f94069822a049c045863b00d211dc841819121921c8c7ee8875081a2074099848112d6490446f4133a6e648dc9b34115824e1bdc8a48133024e1bdc045863b293a23e4639908315ba04543dd8f11097e3f72099c06908ed049e6bf8126825f0f0c50e41278116049c28185d70b161c0c19d83c30782228c4f841278a06022c0978127153d04be0458a03024f1c0c7ca408b811619c4976808b02a204bc03481271d2606cc1e18a79149e28a4549854d0e061c9c43a887b10121d64099886d0e2e15fc3a08c610ce607a445086be836701a40938e93238e06cc43a8809078604ce545861714bd049e33880690c9e1cc409386e30e061c8c1e18875152e20743a18c73076a15fc53681331c3906ce5898726835f0f0c5174151811607bc097c671018b1cc437193328117022c8cc8ec4811701a4062812f011611dc76283c10cc60f0c28189f50a9a1c9c22f8875081a202440e81510b3e13c45ce909f0c2e11845c389f8811704bc062806903de022c4f48ab515462aa42a6872708be21d4206880902a22a9c5ce81af115d022e0978f0900d2031409781ef08ee198c393887510f6202440e8759078a120490e8503115a280c45493770e0610340a88a0b09e22e7484f8461170e3e042ea8f3910d2090416883410d86022c3fc925c82a342742d181ff2316254493d85a101de1b8c36e819301a104be0348151036611dc84e812f1f9506ce1e0815180d207bc9618477025f49ec36e86e30cc60ed41d981930e861d040f289a50ca6048c10b85eb092e04bc1f340c580d203140a88fd300d242044b3415183de42045b78b990a9a3a8a062c1511fa6501c03480c512cd0546a03806903de43240628473079a2dba093c5671801031627180c504a2080c0a840c59e56138c34b8251163e167419a832101a101a603b87c1247601a43e0923110f619c48bd80c510ea20dca02823d03e6049c1e18b6a824f01a437e8f94818b1f0433892ed0dfa48c443980690bae1f0443d867122f621d441b9405047a07cc5158a1506761d5412188d51fba01244249329058a21f4418881d101206cc53d8a510a9a104c09380c509e61d349c4828283e719c419587cb0dae213415b809b0ce63cb426f92b70dc639a449e83b483671bf403487c1246221ec338917b03663e5452841b38ce20cac271889280d301dc2a381ef0786151c0f78a29104e2a4c464806914f1049e37e854d09e246a45ce8e79215606cc3aa8103024e0fbc3cf85db0e9901a619d88d3119e48c443d875910ea20dc1eb85d90f8a01a426986c30d0a1544269923110e6450437e868310fa20c443d87f10fa216fc2c6873501c621443c183710f461fb40f9887108b9232693587c0904f151c9188875104e29e4a4e899d149d209e3e08547246221d440484e322963cb4339806d0afe01ac78b949d104e15d429e8a4f081a06cc53647c180ee0f5c464899f135a48c443a8837280a175c43d875910921f0455849ad8a8e3b124cfc3c5133d) (ReplayFast.packedGroup 6 0x10c085907282ab173495e839c8213000c0d381b7200604240b08fd482131e6c74880d50eda4eba001c05f008641cc084817b20f6069c2d8816302ea3f5409f901f13c61e9c3c9800320ea0fe40c685b90455000e0b18fd5034e017c2d8810902ea407c4f187a50ede1e9c3c981cb02f641ec29581550006023a098d07f05e641a2084c0d70412407a021c04301aa035c7488175203d010e02f813120f60e047ea817b0086069c2d88e9108a641e42e38108870304c40b3907a826304c47ea84550c7904c602181a700be16c409881b7021104c68018043034e24140474109a03e4b344f140f18d721b34362906920fe0bcc906405f821205ec078805f20e603cca0f813120f20ac63168f7081e30424078855c8263042402f9073012203cca0f915920f10426078907b18c641ec31b805f20e6111c83a810908aa3a42084c05f20e64a84228907880bf03c4206805f20ea042483d8c6322ca04c483e8527089e112c7488175203e18c431a86370b6a32b44958caf1b2632d2098c10901e241ec631805f20ea02441c0863722c10426084810b891e03a2084c17b00be0e7205ace9109223cbc241907709560fc406a87e7016a10e496c81cb0ec23da43c787f510c6055c234810902161c342ee868b108102d674880d5006e19fa02fc05b01e236bc92b805f016a11942f088ff0e26318c15840b580ee461202fc0f100b60fe492b805f0052009c84b862728ad017e09880f100b6495c1fc90430a1e400c03e80330c0a41ec08d907f00be05d40b182a9203e18d431992bb1faa41a456392a120fa018c17980b520f1017e32a907b043617cc748805f0c661414376405f9d22411c834805f1e5e1244376c45720f1181607881a70a1e400c95e817b02ce05e483e8e911faa407c06e81070bcb2d5c3b380dd24a2411a287c0f1031b016c92b8085021e17941fc866d031a06ec3159044831b016c92b866d00ee143a078c0f120f2063483d860520ea1bb420b8fd48b7314a495d907c882f018c228845720e63a4415182a9023605d4823906920fe407c07384a905e61aec2dc81cb082e3cbc2458757010241da376c18d20f603c483c84570c7b058c7484605831a41ec0788381889641e20c6c0f120f2145c83980f388a605ec74840f181e203cc83a838103190b5616981de831b36bc28c86e70dde481a05dd01f031a0a8c154904720d202ec4cb422b890a400a079c0f1070241ec223907281e3145c0bd8091283e12e4a418f7081d336bc39840d39b5e488a05bd07701022bd2048c09120f202fc05b907b08a2112c83992b520e902de115811d045602fc83f80b7256a41ca05bc2d520fa024483c84a901a6114c74880f301d203c48348f2f203e1aec05b85b70c790b560489079095208ac06992bd22de41cc83b845301023a440c080f301d205c480f90691e5e3f5405b82f300c6072c907422b81220e7411590748597072c07c422b81e641a4033809120f21294078901f01d23cbc03d80b7017702ec3b640f982e23f5205bc9970546411a048c0ef01ea3cbc74892d9016e41fc07a80f9203e03bc79780fb20d2034c3b1876f05aa3e3c7488037023a507c02d89970122411c16282cb0c0a08ac8334547a0e64af483a42d58ec61dbc16a894a816f03d42a3941f0dda41f407d906905e603d4748806101de3cbc01b80f9203e45bc83b84af1106400c05b92d88ddb03ec83482f301ea3a440778f2f006e01ec07c901f01a612d40e7924c816f1d8407d906901ea3a4403080ef1e5e01ec07c901f016e02ee57a9070816f02ec05e80b7095e41dc2b9812322e91ace227907a8a8f4b7483a84b301f641a417980f51d2203bc797803700f6034c92680f9203e073483842a58bae028c4e984cb0549118e99f84de876f139c24d4347833e3c4a18cc07716c90bd62a0949485cb23ac4554009918a0d442a380771752230c4728008824f0adc172400980ee2ea4461846300120adc18c9428801334842318009019a06641da88bf076e1ba467d8ed50576134c358874108c606641db82bb05ea44cc45f8cfb076a1bbc5fd8d231a4e426c88383691ffe079c9a591290b06338a004c463024e0d1c68e866526660aec3768008868f049c1a388291a46348467d898919c64c740cf86ef0d6520a64148462824f118c4ed87b3017e049c327915e868f348423182f517f6276c2308f29217a3474671827b0996048c67d88c91a460d1c3d948c98e12160c4664463964a0f0446242f587220afc231807717521c64a2f8d6f270a0bd40cf88c2918b01dc5d444638e3a118a461c3c3151d118e15f8462917f48b41db83011ca50c2e111830b22660022458ca2d024a2f42457c58728ee24ba456c3bb00ee07ba454c7730782252a451c3ef10b2493c04748a18a2610aa449c6ff1e3a3cfa3cdc79b25a91bae2af85a487470afc046432f8ac62f2215fc39107ca081c1c883e3065e224c1a5890d0d1a0afc19883a31f4244f433180b88747517c1d18e97052238821d1c89307220d2c4868b43234235bc1d186eb0dca15d4686489387220f94a2f83e3069624340ee847506390fd61fa8e6490e31bcc724486d875e3372135c01f2046103a12bc26b04ae00ca364c1010d91213630684b328c1209e033808109561df2405c2ef29191f5e7f68b0e8f9f0a0c00f47cd9d763b042b18e5a874b)) (q (ReplayFast.packedGroup 6 0x3f54098906905d602dc83980031f1e044c0819003010a078c0c6411382260bdc8384113815a3f540989069010e044c115418d90d641d4223817120f5044e074907701f212b40018f8f014e221c0f185b1200606a419740ad815a0bac0749077016e41cc1f780031f1e011c07c84ad039e0204080894f25721e443fb81131d22063479781d3026241a20e9c21b01d241dc14d9047043e419c16c82c30c7611a2098c2f120e1044e8b98767022504ae36686c5026102de05b8fd501f204ac0c681d2825714c409540b781d241dc07c84ad039e02040018f8f016e3a4401c80dd042a400c0f1924d045b021404882eb01a212f4115d07f05fe41c210ace9100063e3c0749077160e03e205bc12b01f205c483d85b501d241dc25681cf00ce0a8c154904720d2038c05b907083ef05c474841b5823a41fa088c00303d2062207cc1111e5e000c7c781b103ee03e4839411183ee41cc088907d036a124483c41f7822241ec22a8e91081a111c83a9071022241ec83e81e900060aa4290906907c24b1c1ee86311849074e2488f2e836b41ec228844b0a8d044683e80e920ee044483a8067095606d483c839d088a0b2c83982a9054641a4823907101ca03a483b8081016e134c0dec87915ea1f1a0dad07d0976170404884eb1b5e4ada06dc0031f1e06c406d41aba3861692088d2c7098a10ec048800302220e5402686310ab9044626285c109d610ec963868901e718b42ae40e9a2de03a479781b5203e000c7c781b101b606ac0798111283d06d60d580f3030245bca0f41ab81e6000c7c7848b1e5e45bc24180db0362407c0c0839c81e703cc79780e9891a03a2079d16f01e641cc24181aa81e703cc83a41ab80063e3c0da80da82574b7483a40ff81aa403a07cc10b01b7036c15180db208e000c7c780f902023f54154906902d2407c07f907081b73a440018f8f20f2036c01f900e81f341e40d5907b01f2112c8b7907481f306ac83d80f920f2036c0018f8f007e41dc04787710eee1e24402812b08ae3a44225854b20ea459c154811b20d21aec83f41aba0f2036c0018f8f007e06ac8078e90835714f407c840d20f2000c7c78181203e05c47ea81ab20ea06f483b81d3039602ba0e9d07901b616c42db907d045a400c0018f8f007e023c0e99070837b129403180db007e01ec1f8808f0a661dc43b687890f261d343fa8129129e0cf4234852f0a6a177ca0741ab81f2060480f81711faa072c83c80031f1e4af483e85b7015d03e683c80031f1e00fc839845312e63a443b8878908a241ec07c82a302520d5c82340f980063e3c08080f880df0fe42ae851300de1bc20cac0031f1e06c401f84cb1faa04040e5818d032a1e240958507045202bc3b685b10a7e1fd483d855d08e222cc83a82b1254106560018f8f0ee208a20c6c0031f1e04040d8803f129e1e448b98787115204a2088c4610906121c08890731e5e1dc43b9876f00f6035c3c987a9032a400c8ff818c832b000c7c7853d0996040c340819520c2121407c418d831a07942b992be831b41d403380031f1e024483e82b3039e02d43bd8aeb05d63f540f191568227000c7188f8e8223000c7c7848704523cba05dc0e324d902de0018f8f01fe0f7479781f7091602dc3d140b58a4e14c407c907a809b01341fc80b500a210ac3158464816b41e48b790771d2203840018f8f007216c405a916724be200a05ac04d20f20fe415a907f08ca10ec26280cf01221ae435d9069016a127433885cd042a0cda05ac3f900ae3ee202fd079016a3a42026d07920e6013402f81c9038e41cc2d8907900063e3c8b790770102128c0c0901f02e203940578fd51e5e018c78381a713c64aac58f87a50f561fdc402925d09b618ec33d86b9161e41fa02fc04d20e641e402f845303023a4202fc04d20e641e480f81c922de03e4839907920ee128c04080e50b62000c7c7809100c6072c0578f2f01063c1c0d389e325561e943d582eb0fee2014068925d09b6131c33d907e809b41cc83c804388a241ea001c00302260444017818d20ea02ec839804320f636bc228805e8007063483a80bb20e6010c83d800308a2115483c8e91009a01dc0a6851909fa45520c6c0bb20e6010c079c44720f502ee0799075035641dc255818d20f21244797807b00ce010c83d844f1d22058c0ba80ba835706342419078831b03cc83a8043021103ce021907b01e63a440b18fd525ba105c83c40f381e64b7483c40f3808602d622b907a80bf41e425c843c8087010c05a805f20e6016c28b92570cda127202fc18d00be05ec74880b51e5e00dc06a85b101e641e42e385c1203e41f40e781bd20ee12b41f781ab20060e04244850f04561fe2287c3d720ee000c6d784670abe1eec83883dd20d21b2c3f243818f4e08ae3b292d8835706ac45141c988a63a420ded16f008506366d79148816b02440018daf2292404a021c17b073a41d402f817b0b8e170480f907d008641cc0b38fd50a6202d2021c17b283a3a42001c18d00063cbc0de805f0ba2010c839818d01e641e20c6c00302c33cbc0aacdaf252d010e0018f2f0922010c1ce9079008641d40bd8109889641ea021c0031e5e06f402f80431d2205ec2e8404380063cbc0de901f0376400c0e4805f0b62069c83c80e503ea1ea422b907b0a2e1792001c05f008641cc001810902aa) (q (ReplayFast.packedGroup 6 0x20fc35e40a1a4f607ba04ac2bf0505021ea1b801e80d718cc029c66918e2014c23d866926b215cc39886f900d5014e3348731010e19a437086e30dba2f642ba8053012a126a029c6e10aea2f6436e86e3010e014c04ac4e309ce064c97840538dc20b2437b86f90af6068c02980a10096021c33486b90abe02e424b80bd01da03ac04a86cf0236036c31d82c100660fac07480f101e638c46b9844d1ae103ce6a38d3b1a7e35146a180810946019c0de40f18ec21da43fa875308da372443c8de681d334cc6c8844d1b1d036e37b910f0585028633480a101b649a4333944900aa0c9c07482e905c6026c15b88eb09ce1b3a074c0db0cd21cc4333944900aa49a454e82b705ba0eda06dc0a10cd215cc9ac40a181b6386c2bc85750dc2140407480a1049d03a69348669093611cc09384e681b7264c03b806a81a739ec371931c819319dc33882a4816f085c10186ab0d52034205ac3c3049502be03b8b3881274a745cf8b7b01262dac2a18b5b132902b67ee81ee81530afc0f74093a53a2e7c7bf86f722924872048c67720b901be278825880bf1bfc0648610809b00c400e826e808f28ac33e8a26808730c47614025808e009457180431f8e302a023cc85008e017c63e82830099017e012904315c5011e023804d8086302a023cc85004a2b8c1988d6f19020f5c1b1897f1306320c0238c8724624b0433b887b00da45143ac891a808f0094571898513ae514c8e0871916c60f0c524834b0326457c3eb87b2808701dc72f403f87ae31fc643897f1306320c33e802515c63f1c64291451d5648c481c889303b621ec1779016804b01dc49d400380be41e401f804d0876100c220804720e6010c7488025203e000c048845520f6171c275851f01e5017e023907300860722026c04720e6010c748803f0972114c83c4047808e042c83c803f00863a446d784650c3a185422b907b0c6201ba023c10b007e0fe40218daf08ca013421d805f0c3a185421285130186424c3784043812641ec01f804307f2009480f81691faa16e40018f8f020203a483b804720f2128c040811b055241fc83482f301ce47dc0eb9070808741cc02390790086024e0128181203d011e012901f030200fc96e8025203e011c0b48fd4808f41ec8398daf0546411c08380031f1e040403180e920ee0fbc0238025203e020405487510e961d4c3c88092815303a483b83ef00063e3c2848047015a106c0808025203e090c096878501521e32056c0031f1e009480f87e10fba02a63a9878f012738d483e80f122c500fe012901f007e05b40498e910d6641d2049c025203e05a401fd075004a407c7ea80a9007e14ac0c0907a807f02a47ea80e920ee41d405687910fee22cc01f907d0ac6400c012901f03ba07640018f8f020203a483b84ab0102060483d8447089641cc83c82a9092208b48348ba51e5d00fe83a80e920ee0fc42558fd5015e10e405687910fee11a42ee88b30abe1e5c3ec876f004a407c04881e1012623ac833803f016a41c405b8cd3200502de1eb867301d241dc2b292a30e1a0d94420403f834e00fc4ac9002807f069c012901f00063e3c04281b9162a3cbc834803f01b2023a049d07501d241dc1f884ab1faa02bc21c80ad0f221fdc23487970fb21e1c05480031f1e040483f868b0d0e0a8c82380450126400c0e880b7016a069c97140b787ae0f4483840b5804a407c0f08091016d024e03380e920ee02040018f8f02020fc4022874b004a407c0f0809120e2075c05a8093016f086449485c3021241e2049c0031f1e01143c3876f004a407c0d381b902523cbc11f8092816b0f5c1e840ad9faa000c0568f8e815f000c7c787e922e602b62709070815302a40018f8f1d2200e47ea810101d241dc83a83f10956019c012901f01020e74227907b02b241fc056907d03b2041495c87910f32086c3fb87ed08d210e431d941b0d1647dc06f80d520d23cbc16c9086815b009480f8daf12a902a67ea80e920ee41d42558025203e14c4295907d20f607842e1839d086e458c3bc92f10d72157c3998159025622cc83f827d0ff9009601280db1e5e02a406990728153009407c90790b6e03940749077095a073c04084531d221144222907b20ea05c41548fd520d2018c11781b4804b02a401280f9039e03a483b80031f1e02b40aa8f2f01ae08a405787710eda16043c980b3129e01840fb8fd4815b03a483b80b720e6000c7c780f9095a05841f78229249e119a054c0b720e636bc83d84551d22111c83a80a9256e4a82054d07b016e41cc074907700063e3c28480f90152400c04084ad039e009422a8e91022202b42af8e970a42069c2da8daf26a64adc1549069168e038c955899112a60c4447440ada0f6000c7c780e920ee03e405b90730152400c25683ef022202b44128592815b36bc293939120ea12e48aa844108063842054c1030352158c953836b0f71009605b907301f215fc074907700063e3c04882eb015a044c74880b520ea12e48aa84410056100c06880a920f60444a2c86310a12078c801857d0ac6009463c40a982263a4407490771b5e05c40548195020f4a5c79740a982263a4407c81711faa02a40749077016e41cc1f780031f1e06a408387fb10b102d605a80f8822701c405b8112815b02dc0568113a83e12e422090710c320bfc83f40ad815a) (ReplayFast.packedGroup 6 0x4d4c3278f80825f01dc094812f22ca18c45d585870e5a1bec55c935b03de21545d3412f8c6203c603b8b76808f48a4023872d0dd2047c1ad863103c603c45b3812f0c6a2e6c2c6835f03de288c7c040f183c6011c08f8631245206bc0c480f0835f4594318804703c648a410685b1035d08365488125192d03c60788a76835f047c914812f008e1cb437286e70c6245942c38637041a0494277853f151a06bc33b8a8b09be429a106c631008e078c9148e24825f011c396811f0dce18c4097851b18cd08161e18a5c825f1cb4374811f06b618c40238b77024a48a452e40478c6e011c097872d0dd2047c1ad86e722ca146c5af8c6f0c6a31ac63293210bb62b7a023c12f023e18dc31a80470e5a1ba41ad86e70c62459421b81fd1e024c4428e81290b4a3b4c2328545223907f621b8b6f16d62d940b08edd017201640f0c57f09961722023c6350c6e04bc023811f0e5a1b94373863122ca0cec0f0851b03ef00940fb8ca1191e14442ea8c9d175a137c63d41f782c21abc64c8c8b09be17545d68c76825f04bc0fb812503fa45949148a6483fb04bc39686e9023e0d6c8b286352452141c766861683ef04bc39686e9023e0d6c8b28b7f0c6a3b345d1412f825e078608f8189881649c2097c72d0dd2047c1ad812f03c204a431b863516f606245ba41e1825e049431b86352452296452d8a610313105425f412f825e062409286370c6a48a453d85671509062639686e9023e0d6c09485870a7e13bc023872d023e1bec0c48539102a20bc7eb4189829e06240c581e913ba0da414b907a835f161c0d7892e825f13bc39686e9023e0d6c33e812f025214fc2c39249035f1d7c448814f10624e0c0c4412fa2ca049491483d702c2092a023c1af0c6e46e491481e1025e049450f8631008e07dc39686e9023e0d6c0fe8635032507f637d864f062e27aa097d22903c607848dc812e83ef078c0f0863123722f2c0929229144d078e39686e7023e146a0f0c72d023e1b9c28d91b90e5a1ba408f835b166e46e4318872d0dd20d6c5a08b391d9a072631a8b3e835f459439686e9023e0d6c8dc8b49245206ba0c9cb3f024a28920a2c0c7075207249c280c7818e072429e801f028a31cc38c91fd069650dca2f81930b3a1b0c09f81fc828b1524063801f172614f40a286fd246221d4439883703c64a747678fdd067e501420683530a32148448e90c109fa10a20a2c0c7184e0eec0a28b7e818f152403b81e1018d078e0f783bb184107860e4881f03a60724935854f1c25074603b80928393072403b871f230607447fa904307822b420e8c1d1039201dc41c41d18f9e072403b871f23060f0438e8ad0839315240e487cf00ee14f42a88059195a26641e083c315e629640e8934083a725ac1e08e3c83a313fc27e8257175d072629e81c903a21a340e9808d1c9e0b6474741d3a8be4c441c98e97051e11da0e8c1c907261a340e882310865074629e8921069613920e4c077099a0eec8964145828a19e4a1c801e83871c64a2f868d286e07944328740837301dc08541b597ae126a0d4c20d0e81068e5fc843717b90656182919e831b0eec02c41618a8a04aa0acd40503dd055603b8b66804f00b401391d124f905460188273210d04c60938940825b161c29f83da8257134c34140bb839a02ea089c3fd1141044686686848217024c5d941098dc2242a083d27d0aad040e01d924c80b304a45cb805901f22e543198b8f1ade0a0a07cc10300b22e5c07c8283020e2e3a07cc0f90225040e07c81ef0fa6040a07cc05901f2042418a8b96821304245c780f902060164491867106da2d0c5cc41098c562e4402c810319b218d4157840f172d03e602c810302562e3c07c8b970c5633643538b9081f304ac31a8b8e80df202440e806e80b304245c880f902220164096853d172a042c5c7810917222d440818e6b0e4e21ec3ac8875106e1a840f7943b040a4532096c059025a042c5c78b5102122e4408186a103de39ac081868d0572248c7bc85ab1702009427884cd1e8104b60858b8f025704a41948b968253448c081405997322d440888b9502122e4408189231cd6410c5c780c903de17a499982bb19ae054414c86ef0dc61ba41a7834d0bda1a8c72b8059038504460818109172214ec0f7935b172e044401291831eda199c5c7410b821218ac5c841098c122d440858b9902122e5c46c8873228204a459e8e550ce6040c00f8d8306522e3a089c11303dd04a6304810902162e5c46c887510922e64089834b0839049e2ea867d11162234447883710861ce2089c3310205042e085810982124d6c5ca410b972e1bfc3918875106e04245ca81030cd638a482180a3171e0c9c1748329047a042a088c8970205042e38c94050b2207ba084cb510206041c5c7810903de042ca1e923b0049042e08481ef020620d441b884710ba50ac1838461099609ec72c41098206054411e9381107621ec79f9123172d041e8218102820b1c442c541039dce03ce0798b970c6a2e3c0828b9502062e440798b9716e610dc08389430ab22e647ba8edd081a4d9c76941079d9a0092082c0f30c6e2e5a081c0f301f318c45cb40f389024a745c78ee707460a0a078c125004903b6a4b883710ba20d48a0867d1282364c74c90ff1d9103ae33e903881d319dc45740db84c242a205cc67d12de))))) (q (q (q (ReplayFast.packedGroup 6 0x42603b86331272410c3f940a980fa02040844079818a02a443a81550392051c1418079045e272411f80a3048108fe46580770786249a117d04302a907260a382831092020403f864722020cb432686730d36410c4e84155828e0a0c43a8849010201fc0aa864722020cb43268673253a1a6c4e8415582aa240403b926682ab051c1418155218e23ea0aac3c100ee051c141929d124d042648a930d123d02a643a8849018a05549948109078201dc054410990ea212406281552652207403e80810392042415f8f7913624c344c782db114a26fa084c0c510ea20dc0aa88492652072408482bf1135042603c807d010201ec37c838f07160d0c73a8e8304aa08f49c085f90c9a174c38d86f1045e401c7a681bb021108be38d86f911fe101c01941c9828e0254480415580ee21d40aa81c9015221d40aa86f5078207de44c87308393051c03f840f0c5619320aac849057e2724079832d1f762742062c1f7118203140e440f3828e020403f8eae818b055443a8849103a03cc0628971028e01e403e808106960cc43468f7912da09ac15c895d26521934986896512ae1cd48da4155828e1c8c380895a81e707dc4608147003e03cc410896481e7051c4a28703003e01f404080690e4621d440e834712ba15b427a895a818b01dc48780f30cbe0f0406288e681e701dc48781550cce25942d8814700fa02044b683c12652239c425884f112e21dc411895724624c340794155828e055431989650652027c19888e682ab25b4116887510924ca44b28155116a410c046422d828e08ae0a28726843f01dc471421b8b0244c427a870b086e151480e421780ee24520e4c8b502ab0f0c0fb414782aa051c0e48155077625d210ac3bb123d08461dd83bd11c508361de896c840f4c344c341fd8776249a0fbc077121d07862ad803e8393055403b893f07861d3c46d4155a56201dc347414780ee24fa079c95d12ee31cc4b140ad8776055204fc2c50652027c1d18146813f02b404f83c5078201dc50c40ad80ee07240a380f3078a02549188875106e0f0437e80ad02b207bc2fa82c7293a28520e4c14705060b141d1414783ee01dc0a383b506960ca20a3c2c501e60f0402c809f213a02340a38191218231247cd414789f60ce40cf829f028e424a079c077013e03cc1628f9701e60f141e08059058a0ef486084f91e4503ce1e282c507ae0a0c03b81c9078203cc1d18a0909f2281a0e4c0770506027c1e282c507463d6a04fc3c103fa02f40f081c900ee0b145b48077077a2444162872710fa20c443d87590e3e0ca438c889d0d1a517c08582c1033605842658413013e0cd479141618d7a40942dd409f8cc6125c24f809f02c107f60e481f780ee0b144f641e18aa202f20e4c0bd0392154439341c98e3e0a0c1e080770392042ca29867310ea21ec41b88490eb21afc0f08fb303ee3ce44968b4283ef01dc14194530ce60f0438f81c9021621ec3ac82d10d7d07860f791cb02b1072614180bd0782514c3398077113a07bc2eb85510e4e1f8c43a8849059902f603b80bc835f177443391c8834719a49154189936a01a447b416181120f32097d0af21a20f7481841298db2023207ccd6b0e61014629080511ec502f61e08058817302f4923403f875600fa023c42b00ae11ba01fc63700ee00fc8dc81290392011c01f9165237204a45a4812f1672058407c84370172078476e4161807e45948dc8b49025e058459c4129807e011c097872d0df61ba431891b9031219f40d1891d07660ed49c283e51d0a0f8c1579133060206449c881290d2a084418680d119b61b04550885d10b621248a08f6b22021cdc5b881ef0afe1faa0d1c189008e04bc01f8161270a03e20c4c635025e00fc8b28b7f086e011c39686e50dce18c40c4812909a6151428881ef09be3b4c2d2911d1ee244920c4c03f22ca2e8c5bf812f035e3b340fe404780ee00fc31a8b9f157207bc8b28bb5008e04bc2ec86af00b206bc5b54047807e01dc5bd403f8c6e062401f83c122462bea01fc2070c6e062431891650c6a011c10685410a8a00fa023c6370c6a011c19d8207025e1cb437286e70c6245940d1938503ed00fe9c2803e834704bc21b80470676068c87481890c6e18d48b28d19025e18c421f93cf270a09cc67986af1a21068e2ea84150b3d011e1038637008e0624097872d0dca18c48b291b9180a2f745e7863517ea068c2a084150bb2442c5fe894d279e0b3a103c749008f18dc103818906a204bc023872d0dca1b9c31891650c6a119465c8d19086e009c1068fbf042a33cc77986af223a344426f916c842b4d4c0d79184841b32e42a2854119e606bc6454207831246e4103863722461942103c40d07820cec09785d50e5a1bec13c818906a21cb437483e3040e13d431b9321243a4c7458442078c6e0c8c57d418983120aa41f14189831218c423286f30e62123c1f9418983120d440238631237215ac21f8f7108823a2c0668e43040e1d245bc41e3887e1104018849883131cb437380470552083410a81e303110856023811d07d205d47d28fab088e3e9a106d1030a39078e097867d0c6a0aa48b283c307d2081c52a8a891d9a29920c4d1031f5d04be9908189025e18c455c921e835f1cb437385190de639048ec4189825e1cb4318935307860f0432789f8825f01dc318812f0e5a) (ReplayFast.packedGroup 6 0x3cc08581151742193c5598237014104c643f917e822b01dc38880f302162db45be80590e2e0024372811504be19bc3038127881a04e208ac711022a198498d411580ee02da079c0770e2203cc84080b681e71c4403b8b6d16fa18cc5d080f30b1a07ba079c6e50d2e2f8a05bc08d07e9021e3888c6281032a1c50b8a63211e28b2029d29d016e020404380b701e6023405b927b0dba198c8c7808700a6427408283a70416098408a85a6821333440378024820b41b43a140f3864202da043c0b7010202dc1079403245a0e9c2ce808681e32a141e18092808f398402340b7816e03c438b8053020a0a9c0798746820b44ec07840b7a13a03c435480b7020a2c7c1d341058d561c5c387812281e31c7c31c80f107220a8414180770d3a2aaa078c71f1e3618e2029d29d01e2014c0ff40f19afe0414639808d028a168c94e909d16860a0c9e880770afe168418e83e703d203c2082cd7f213a2d0c141929d00ee041494e909d16860a0c03b8d7f0d4a168c18e826120962aaa082c741194e2aaa078c9af14e903260ec822e8147028c60f807723cd028e03b8b77020a03c43798323014632fc11082e11269028e0788637198218d465b80a3198601dc5bb80c9040904161e08af681e303c40048109196e0a0c0828caf07822bdc1c892130409042603b810916ed04160788105196e04261e0904315ed041600485b1013e2bdc38e83288147268458b405f80ee0ae40828109056a30541588875106e0ae470980a300be10342ff943b047a188c608405f848a304c08482b5182a0ac443d875910ea20dc15c805f181e258455b84cb047a1af4a0282c080bf01dc791805f020b410c606405f82120d8c1228c130baa01dc5a58105182a0ac479c83c110f61d64093805f0d7e1af4073880b05de45e2093c07716960914609810907822b2c33a8331182104160938c1700ee09143048109020a3c8a075c67d0e6617541b182a500be3aac0758f39228a21ec40588450eb21edc4e09037094a039c11f4127848a304c33e87330baa254c03b812702622d2c74c81db058e08ac60a82a500be03ac1e0887b05f61d641279036858f042403b80250b06384c7bc8c0884570e6c084c22b02123034163887118290b262c18f908213410c08442c7803e0424194882118190b063398cd7182109163198c0d058201dc5a5824515960c9c11e8f7d1c250b06160863718290b063178f39181d0ae603b8f1e856b01dc8918f22845701dc3ed8b4a8177073417880bb0f5208aa159cf7913da1c6c15f838885631c9c0a287230e020ac41e083bb057e0cc456642b18e460a9403b8727028a1bfc3808fb316ed0a963939231205601dc91887230e022dfc1e08aff0e4e21bc0a2429f8aa20092063c0c70d2e197c32d85f712f906f636f86f514fd01e603c81bc853701e495c429980f22132081c079020504ee03c813a851f01e476d427d80f2269a13dc07909a109be03c838684b301e457a416f80f205ba058c0790161095e03c924c84ab01e48f7424f80f22ffa121c079294d090603c8756847f01e44db422f80f247da116c0790e9508ae03c877e843f01e43bd421780f2214210ac0790ef9084603c8780841b01e43a6420780f222120fec079111107de03c91d2839301e444041b584461d7425e84830c8905562ac803e829307946bd414787ae01dc997410980ee3c8a079cfcd07cd02f605e8b0081db0eec0a440c5818a33c4076863519c103b60628cf10c62339403b8b8d1dc60314678803f0ab232ac7668c7a818b01dc5c68ee3018a03cc4728cef00ee2e34084828301d9042634691a1057e0422079c07701e62e32084c2af19ca3a2467540ed878233848218b0c818b031467080ed0c6a33c2062c0c50a7a0e5c076879f19e103b62a48caa818b03b467880c5050630d2076c07701da2e32079c3c314e503b629e803f1dc503161dd8077171902a639e865681371c4403b8ca707e9021e3a280a70b99020606581991ca501fe03c80ec80f713a4335809b036901e603c83bd028e01ec43a87230e0223c403f8331010d01fe040807900ee01fa040c07b10ea244c0a3407f8776242203dc077018a01ec437808680fb198c23a832b0cad01ee0798109103a021c03e808100f601fc986815500ee02a41e182bb117a028ca1482a71e7505564c980868213042403c83bd043e020403e881d261a23cc04383c30682229a084c8ed0782085a079c0790776085a043c087028e04240799328821322b403c408780f20f5c04389c9041a410c4804087828e021c079c84b10ee08aa043c087021219340aa80f30c5627420aac155253a27320aac147010e042432681550da21c8c43a881d0c5601f404089d100d626ac4a3899a82ab020403f86488213020403f8154810f042437a80870c9a08b443a8849028e01e403f81c9077a103c0fb41c98cce020403f89e102ab17743244109810e193411688751092051c03c83d7003e020403f89c90bba3eec3254087845a21d403c807703fa051c03c83d7003e517c0a3807907ae007c1a591b509da207403b807d0102021c2bf85710ade0852043c14700f20f5c04340c5842201e60a380790e46051c38087031292051c37f864d2342031203cc0c510ea212403c810902aa01ac43a881d028e01f4040949d1ade0a0c10389aa82ab051c4e6809524ed)) (q (ReplayFast.packedGroup 6 0x4982084c6f50de618e2053c0a71a82012469a40fd8df2062206dc00b02fa05cc6968d691ace35b41138d64814b0a840528dd51a7a1bd437b86f91cc2003402680c7858a077a052cd3d007a02946f0800b1b821bcc37b828b0006031c22a8ddd22de15746ec85c10b8e12bc6ef8d8b039e09ba063c6f50dbe1b743798f0a814b007469e809d8892375a00ec6f50de6096a005c0db00161cbc24e801d0dc60b641d9401d80161cbc8b7849d1fd6125c8aa86f50df2013400e400b854e375c153844d1bb61124153800b03be00366ea84911ab1002e14e82c5013a0aa4006915522de4b747b88609003a34d46a08d450522047469b8d4d02a2517469c800b0f69007600692dd014e455400e80fb0e5e0a9c3668505093a02940d385b1018e03f41078d8a81fb1b8c23f40c78dc607e41eb847e814f00f401d8d9e801b400415386cd2076029c006888704060f9204ec09d054e376a04ec2a90dea1bcc1538291018e027431c40f39bbe14c46bc40db854e0aa469e40d38dea1bcc34883290749031e3048d3d0006366c070844d24a2375c3b0861923e251746f040bd81ee0862054c0a90d0e19d468c40b79a121b4c68540a98c86344204ec2a70e5e34f43668ddb08a611346ea8dd7129a3fac24d409b895e3bd204bcddb089a375a043d16f06f217a40f840139586108c132825300264852037c00922d10156037809700aa026c04382b110ea20dc0298077287a272a04dc06f00a61c8202ac06f00a601dc47b80530c6601bc03b8a53012e0154037805300ee272c1358e22812f1c7c029806f012e014c0378077104227b204cc265084d0156315806f00a601dc47b806f00a601dc7098099010e0ac443a805501a650ca04cc06f00a61c7c04bc077141e0622042c66304c2194c310406f80de0ca404c808700f73c4c15d8665012e0b9c12e8935064a021403d40978106025c04e8f1300f7066c0cc80da80df01ec44e806e80f701bc198805300ee3c8c03783311ef20154158887d106221ec3ac800900ee01ec05e8e2f0a9a02da03dc06f0662517c0c886630696106484a805500a60ac443a8077013613c42bf8ee71dae01ec792409b903a15a42788f2280df026c821806e813701dc029805501363de4158887d106221ec3ac8875101202a406980c701e607ec404883727b250f467340f3804a262c66a40d38a9e0a7a063c009286602dc01240a980ee014c02a806f01363de4158887d106221ec3ac88750e3e00240d28109015202de269816081534f6c049409b80de015406981c280df014c430805580de02a402a871f013502a602a806f010e1a84821937881370e5c82182810c7101be03783290135028686083c123b5026e0378099810e431c02980771ec901ee04c826080df0d2ca2f94370afe31cc1588875101220740c8806f03220ac4439881110ea20746398053077a017c1b9856918320bd47a28c2c80df01bc5708af111ba4a74581406f85be15a202ac06f001201ec04d869f23fa00248c8866700ee0154068809701f901ee043865b00f5026e333806f00a601dc063889d24c501be029807700de27b203dc69703461c3c19981a880df01bc198807b00de31cc004834b168a1d047a28f7280f701dc333805500de1a7c0049191063647f4639807b01a101be034904300ee014c47b400980de002494e915c8013026c00484e30cd2501c7b0873d057a3caa04dc6dd22921c4403b87192336021e029801e8013002438c8053003e01be36e927a8013002436e91490135002638880a10e2e002404387190df601bc054811501e602dc0128cf50b1a33fa079c34918da2f7c654833b1cee1b6ca07880710461034286811f024a298c81486ac816f1c4438b800900de02a408a80a10e321ba40798bd117ce02dc1aa937f100e206ca1640b78e221c5c004806f01520454079871917a22f9c2c083490142021c03b86fb10d21b6ca0792e91026203c20684610a6e4dfc21688b104da26cc05b41158baa177468940f381420cec054871106921c5c004921b101e2eb463c88dd19bd02a6037871101421c5c00480870e321bec0798633015103ce1a480f319662fbc67f843706761362079c34901e62f7c663833b035d03ce269851119361b5c67440a99a4a340c6018ccb19da177419d8bac80df1c4438b8009010e198c03780f30aba16643198ccb19da340c21b86e50b02086c23080a9223903ce037871101421c5c004871901e6340c6018ccb1a2e045467640f3824e198c388834901421c5c00480870e321bec37286970ed6157432b913308c22534079843703e6424488f8bef027233d2079cbdf01e632ea0f9c437043646948488cdf17ce04e630584150676503a093c0a10e221c5c0048719004a31b45e88c79191a045619d812680df1c4405087170012021c38c806f004a31b45e88c790676045464681278baa2eb208ac02518da31e42c086b90aba16b42cc84d3223a1f2488b406f8e220d2405087170012021c38c86fb00de2f7c079929d197503ce19d85d51cee485c40383570a1901be38880a10e2e0024766806f253a3cc2040c5810ea901be388871700123b34037904319e901be388871700123b340378cdf024e2ec2037c0a1010e2084388871700121c6403b806f264e07a40f98b6080df20b4415880900de23bc04040a18e221c5c00480770dba) (q (ReplayFast.packedGroup 6 0x26a020c03d0042002c39786cf1a8e112c2288d430236350201ec0971a9200f437b86f3014a350c0208d41088a027c6a34041812e352402091971a5d010637a86f7012e35240528d4300ce002c69d80210e5e0104248805709161b3c6a3842b02123f4404e8d351a8a128c0058d3b00421ae4023806b1a720a1c3a9827b1a7d01ae018803d0992008435c86df0dc60c240358fa10586450c34b81b31a6616c40e58240808f00f401086b900161cbc162836f05c607dc0e388ea8083025c0058d3b00421ae469580411a9a0bcc3498fd11a69010669586f50dee002c69d80210d721cbc362849b07f639840238d350d260bbc1768d37008234e2052c03d0042002c39788950b82029204bc097014f008401e862f258d029608e86ce812f00f437986f7012e04cc05284530892027c6fc40a582661bdc01e86f3022a027e2e0855c812f002c37a86f70df2025c6fd8dc7013e12446ae81df058a0b4c77c8da0813f1bdc379855d0dee1bd401e85c31b1e027c6fb83fb09160be47308d5d1ae202940d88126813f00f42e18d8f0b6237e4010800b1b8e037c03086b90946459c40082591bc9025e01e8021089a025c04f84e30b86029c6ff84ab1b22002c6e5806100421ae403c8de8814f36440058dcb0dea1bdc1fd848b05f239846af8d731b4a06c459d8de8813f1bdc2268853012f00f401086e11c0a12ec27184830356008436286dd0e8100f601086f50dba1bcc37b86e1012e029c01e811f027204cc20684830922138c2ba8c631bf638046b084b107e21b1439f80d3074a1a4404f82b110ae21d43b688370fea50ec23441339ffa04ca09cc097004218bc7b8403d8272029c04b8021007a36040a881731c0d05460058dcf014e025c37b8455089e37cc6fe849116ae05446b1403d8de61bdc01e8e070137138c631403d830636540e5800b1b9e1b1470582f301be026c6f9803d0892095c6fe84af1c0618bc4a6409b8016373c17984830922380c04d8d6282a30b546d44139812e008437986f709c6318c010809709c61bcc37b80db8aba3772053c6f30dee352c06d8d2f023e352429481871a5a318c05385ca823f025c37b80210de610ba06dcd3d0de61bdc0b9816b1a92172c631409781b60084005872f0d9e047409c809713521bcc37b811e8273036c37986f71a9234f408fc55d0306173208acded1bde11346a0409d85de027469b4109801625e40738d3a81b714f42e48fd8814f05dc69e402181b6029c010800b0dea1bcc0848d471a6e039c17781151a82047c1568d350c7208743048d31074247746958feb1a8612942258d4902e634fc13d8d2e823f04247e8411582123f4401081091a8e11146a186f50de618e430c8d4d095218242288d4901b6039c0538d3700160ab469a8173048634bc0e581831a650426010811502120a846ed41098dea1bcc01086390c12029c6db800b12f2036c0848da4822b036c05386f708a6113408a8db31b6a3fac5ab811b1aaa365c6de82f30d761a4a08ac44d08a604541508dd50dee2d5c6eb411581b60bbc22b8453014e008400586f50de60ab431c8115014a367c6d38feb02364af40b98d531b5636a46ba84a903b23bd208ac609001625e4084d1f31af902ae39780aa81b700840058dcb1a76002c2298dc50e5e11346e380ab9fd61272053c1090c3e008404e8295012d029680d8da48083194c11840218082047c0208021014a34d469f800b1a7604243048d33039a027469b83a104fa34ac25080ef090e13ac6a285c1095a352a04ec2951a7900860538041021218240528115013a047c44a85b10b82061414a80db0042037c7da87610ece47c43d48d7d1b76361c6d881db015500860058dc31b1236b40108d76823f1bcc37b85c70ab902760bc811f0016027430f80db0c350276005817d0b8a027400581511b8e04e46f64151801605446e18d891ba235dc25982ff039105460308fb50ec204e46f18d8d1bea12cc12c41398dea1bdc37c927d092246140d38fb50ec61dbc01d92351ab649146a841278016371c6f28d8f1f3e357208ac0a70076010408480a500161b8c7a2817302da059c30d85c5022a375c2248de31b8a37d46c681cd051d045600583e30de61bd437c8491038a0622053c041021202940058d991b3a0bc40538da10892367c24184911b46354c25581151aea05b477a81cd1b0904560058d9905e2075c77a40a78016366406f861f0c36365c0b981eb1ae9010605381090c1202940058115008235246e68dfb089237c42488d611bba0e8414a8db88083002c0938d3b1a7e350c1788067088e350424184911a8a34ac255804101b20b4c8f181cd03b634cc8b18d4a824f002c22a844f1bda371c24882d51ab9045669a8da1089e369a053c0a50972029c69a8da708aa4ad46cf40a78212187c30c81150212182400580a71a7637446d6845528ba37148f884910ec24b646ab40a782121cbc24e800b014a186c2438feb014e049c6d984551a6d049e39786df0cae1b743a086090dc6087469887b523e21fdc3ef87611f6a350469f8d4d1a8a0fbc2578469024e153c20d8f450f9d049e37986f7117214242a08d2d0802059469741158016042436e86190e82187c3048d491b9a37ac7048db900c2037c178945d07421ed43db8d610fee121c7f58e011be20fbc2578467047e08542af8e07038e) (ReplayFast.packedGroup 6 0xc44916805e80db0244042800d0096431c03b809303de051446892c100da0f64186922d11e90246042800d009601540484097a18e0032036c67700d9024603b8093012e02440f740978bc618ac23140918c764b04186922d1ef2007a042c00d00aa01dc025809300b215348db88751012025c00e80bb0afe021404881ee810b19842f18099033a179c2068084817701dc04980590dfa1f4204bc54d0c49003602a8077034e012418c800d012e016405d83d709f22dd205dc049001a01dc05d8058812f012c02a8049001a042404b82bf0135025e03b8049001a04245a98f650662025a084c077012601240f7867725824514186922d07b22d4a025c04b0092199c03b8f6501d735bc04d40bb96a615348db887310fa4504418812d1d9d028607180ba812b0afc47b4085871a142c00e84ed04cd01f615f89ec80a749d45284049804201241418d6f00920a0c8d0807d00920a0c1588875010a02840298b3110922c8c81193ea810b0284024807d012a2ca203ec0a100920a0c02985f301d602148d0807c810b012402980a105060ac443d875901d6021408486bd2342482a042c04900a6028414182b110ea20dc1eb85f30c124e04042807c821715d400e410980920a0c1c893850142012414184d323422c42075c09500910286024828300a60f0405080eb00ee0afc0f786770cea46845d540eb87820742050c3c10e3e06e4024807705060ac443d87590d7e1af407388750782212441b83d7057e07bc3d78158809301dc2f9809b13da008c15888751012028402a8f971e4601242fe80eb1da204244c5801c82130d2c15940a1814201dc7e789ec81430ca403b89ed014204247bc801c821301dc77383291d96312207ec021163a01dca2340f98a2a0be2079c3bf01bd03b6247806881bf01dc5a683c100422b32005c00b2401036e005879c81a7002c93d40c58016454a055c00b2591029e00592d2814b002c11a409f80161bc2042c2b110f61d6420783071262235a03ecb2116522c6c0758b2c8027108c866813700fa19b400983b108f209cc2f68ed5010a3b1a04ed29d01350246269809081370ca4027c00b009e01dc00f93491ec9025e02780771eca013c03b88f700ee516c557804f00ee007c04b807707924a1204bc72310e645041dd8ecf068e2e8c00e858f2365013e027828300421d3c555406980161cc2025c00b1cf501260059354803b4a74005804b009230ac724801c8097002c00e804f2292392494e8ede8093002c8a48146808f50343778559041225ec32091188043002c8a440098012310200ec077003a0f0c46f802120862e0a010c01d078600845c5912311bd00862f9802100d1007646f8a0b01da00747e38a70803b007446f806914d2011c4108a6c808f237c00e806914d218cc5378a0b01da014c0628a210e060eec45d82c5258219dc03691450e46076c1e5887b0eb2093c8e6401d941603b415f831514da29c40108053003a0312010c2b110ea21241a58021141629a40768053012a0314536905b234229aa010c00b11be0ac443a88490e3e0f0c1df8b83169e014c04a868d018a07bc15793eb113e19cc08592b71e590076158887510920d2c82d862b14d60f0c5c2400d80ee2e8a005c04700920074010800b1bc2370417980971bb6012c6eb844701360a8c35c8d9b0d260032025c021012e376c07a800b1b8200746f080490dba1bcc37b872f09720a8c14b8d9b00063dc48b7843b068a318c3048dd907d6091c1d08d7d095e18fc6ac87b51b7e1fdc233855f013a08041049143056e012a04ec00b1b82012429e86dd1b16172c13e81c705c9025e024844b08a2375c0558dd48093012401082ab02e23772024c049012d01ae07a8980809301ac024801d00161bcc37b872f0136027c367409b803a026a035c0490e5e225495e916f0b82125a024c02105460aac03580491b3501ae010817b1bb9012601082ab009206046ee404980d6008404e8491052e0aac00583e9014a069c053801d0e5e37846bc8ddf1baa03e40018d8b05e6018c0ec84b50092040410e80e302de087c11687892551029601086f50de61b8c36e82ab052e0e1407e409d8dea0084379809d0c721ae414b82ab014e02946ac40a780163702052c01d00161a4c17990191b79027630480210546007400582ab052e37746cd8de11af2377c6e08003030212d40ec827d1b1501ae035809d003a002c39786cf0dba1cfc3708e091b9a17247038e051bf61aec1b0916f0ae901ae01086f30dee01ac2ae409d885a0074005872f0d9e026e01086dd0de60a5c0de409780420aac6ee401d803a011e1558020803b00740108041008e04746eb40479bb61bcc37b844b01b5010607a84bd281500760058dc1003a376c073804100421bd43798639052e0a8c30486190006366c6eb82ef043a129422582071bba06040b88d8b039635e200ec0210082002c6e086f50de60a8c00e86391b36375c14b860900060e846be8d59001a1ef424383ed088e1fb46ec8ddd095617040b880f30871010627180210082011c6eb8619258e01ae0c085cc808f002c01080411b82376c07386b90b62019c25281811b16136c40082591ba501066ed8ddd0082112c6eb4041823611446ea403d83762de2010c0a7008e00f4020844f08ae00842718df8808f3f6401e4041808200f401086f30dee)))) (q (q (ReplayFast.packedGroup 6 0x73403c80a10f421eb46be801506260484126417fa1e6113c75e82a92162000c40590d307e20bbc0bb80e3206605a40ba8fe301623ea20bbd1dd0f6e12ac413827b039a3f8c0b4903282130034879844f1d7a459431b82a91e0a3d3c85880670546414c084829700060bbc10e83a10492523400a843521ee088c31d8177061242848698225078e1efa0bbc00305de4d1487a90d3027a076c0b491f507ba40ca07fc1811d7a069c0a180ff1e9d055606e84d6828712540344111819a02fc06784bb02ed03e6006853d0e5601b40a18449205d03ce03b80090d8d03a62328c32816b0034134843700d90016006886d001222dc0068637001203cc0068009000a18c409d855502220efc5ac8b5516a619f421b85d50c1e3b74421857f10be3a1c2e4400580b202d4a4e83bf001215142c38b5909a6060c07c85bb01d22d54339882d03de001440e8461225e02da05ac00901e501be3ba800c80a7002418f403f80120efc02f4009801a0eac0aa918d00de002401283c3034500260068635014e1d3c03780b524de003405a800900a607a4053874f00de00fc29e84ef02fe161c2de882d101245fc4778415150905fe006817f231a052c037803f0a7a06746798bed19f2143436a8806816b02d400681912246067a0c8c00d082a448c0d54009801a00fc8c680090a7a4a740d281b1032206bc20a9123035106468c68009196a064465e41afa2fe06bc40641b1a31a052c0048cfd0322343a0d7c7f11076525c89584d319ed069605380090e9e1d6c037419f801a014c0f4806f007e14f42698ae7033d014e0068053034a10544dd863503571d3c76c806e83530024037929d1f6d06964dd815500ee1d3c281405382aa26ec03b874f00a6140a0d1c00d014e05540a580090e9e00fc29e8a5114aa29340958a4480a7014c05a419f8e9e01dc26981d3001a052c3a7806f007e14f409b8e4680a701bc1e1800d0c6a029c0aa814b00121d3c01f853d03462a340cf80528347003431a814b00121d3c01f853d09a606445408a890d06296a0cfc80d100e20ec3f88811033e13bc385843708b214dc26984f6833f525c52d40b580de00243a783d7231a02d2098c415026106768c680090e9e01bc0aa83d7004a0494125419b9f523eb4963818683330d64156400982aa002204dc09b2111062638686750bba10dc932413b8e0a1c1c051412d82761bac04b83b50dde03aa037c00d0c6200340aa806f014e0034096803f0a7a01dc8c68059253a2dd45cf8b9b02562e8a096c00d0c6e003403b83ad03c201640c48191001a01dc0aa8b5f007e14f48b58b6f0b0e2fdc0964191801a134c01f853d082a4ddc41685ea83130034318800d00ee078402c815516d6105401f853d16f613bc285880d108a1fc441d8ba70e1610dc2ea8f8908b2116c30786130bf616142c484d500760bf412b41879c6611347d3418389a619720bfc315001905560aa800c82fb1ec40064177a2ae004a0b9cf670f9905ae8b092c7061d05961dd8ba682c3000c808947d0a522bba0add113061d056676a83b906f505460978447126d052e318800c828f1514874414585e2039c413413b82720f4a009c013021504e606591ba801b00840064137a2fe1fbc8954135816e3b1a082d2f3020a1baa099c1431ce2112c73640fd81fa1f3422690eb200a158c87240c79c5a03ec06780c7066d045608a8fa4803f07747b3400d80ee007c006412d89a6133a093c1270b95029605285c8824f190407840fd81fa43ba087c10f1ecd047e7268fe5089e3f8208dd42121c5045671984491f4d007e01080d3003d04267a790b105a6414a07ed0f50ac6402207cc545115d02a625d92f281371a94054809b248503c62af85ae803b15dc00e40eb8af6007205dc57d003902de23d801c815311f400e40a58b2e007204ec59b0039026e2d0801c813315c400e4097833e007204ac0a722bd011e57e804681270eec0bf409187fa03e2042c7c3106501f6031829a80db40c4395904080ab02941ac404987922382006c00d07e9008e0068552803f0034011929d01f90036006801f00ee01240a588f6801b007c03b8049001a00847b2404f815202da009c4fb00390036006801f00ee410c3158667009e004c5b4404f837e0032025c34b013d007e025804f2086007a027c04b001a01dc04e909507221c7415f868d28be08c409a837f04a60b5c0ad8e9708421e549b9404b8042012403b8aab003f027449283a2801b012c821804f00960b14006805500ee01241e183bb003e2a2446388f70dfa49ac125854d0e4a21ec4398759228201b4541813b01d603c2036c04900ee01b200fc01f00960cc404d401f801a0eec02a804900fa312c622801f069648c41cb88751092416c1408c4280fb012c1919194809f012c006804907860eec02f83230752013c7468a4a809f410c025d29d0136012c0278077009224947b2404f8136012c03b804907463d92025c00d00923b62006c07700920034025804f155501b604a809a809f0034025804900da1c74027406d80ee012447b404ba086003404e807713da01f48d08d6f0d1a07bc48386a72439003603b8055001a410c025874f1f2d012e00680770096410c0368093010a023433085e30132245c045807700b20ce400e84cd0c49021603b800d208601b4551804b0126025c0f792c1061a) (q (ReplayFast.packedGroup 6 0x458c0a581d1054605d41548297164e000c0228027091e120c248845d036a042c0918f6705d6075403e8f53216a51f41d0905680fb149c25880a30c1a3ebc85b8fe91eaa040406c822e808b111c7d2904f1fbe4384080821d008a14a40ec807d0862028a011d29d018e03240fc86e7040208242d880a722c63f84875852903b2039c151807502ea0a5c8288b271f4e000c10e8045020238d403e879907d6206421580230a12436a073d0eb253a01dc0c58eb908aa436c0138483230a439400985631ece4012064c20102d2074c0138fc4818f080410480a722c64a7487c90e90192031c0b481d3004e0502063c06702963f940ec8531014610c406340c9814e458c87c929d00ee05d40a080270906461487880130ac63d9c80540c79fca062c7d582a3052e0404575905500061e4410e8045045900c60a58015018e05a40ba82a905460a5c01890b31f56039c2208fe5002a052c05381d103da43a470684a521aa336c34c90a28063052c00a80c7052e000c03282a302ea05a403a929d03a2114422580c9040207e422086e721b63f847d39051164e009c0808045043a00c41b888fd07d6439410685c909461fe407884668193112c0a580c7052e000c154817502d2074409486e708824a3428d8fe11f4e42bc87581330202039c17784a70191031e0638ebf08a6113486f85a921d1031e228845708963adc2d48eb8806300c422180c683ef023484c83fb0cad063e868844b21a905660fb8077087e00bc5bc818e818f031c1ba82a3253a0a5c11d83750556005414b80a7044602940f6844b21b50296111844508a2042488f401f803e029202ad035089640c2014c0310052006c02a41338a82151401240c7a53a444a006c13308ae1134006405b80b649f4042814c801300240ac406d8012031a006c06d001904ce099800c817b002405e41ff8f860032023c0470019024e00480928293052400641fb80120ee2042c085001907e65db800c83ef1e7c00641f380121f920f8c269001907be0048ece83d700248df41e9801207ea0f0c00924050776004906e83b73aa400641d39dfe00320e8d1650019072ea06800c83933d0c00641c7881200320e2c0091c45070e6bd800c837f0e6400641bda33e00320ddc55b001906e6394800c83671c5400641b18e2200320d7c009187106ae0048c448353002462641a58012257a06fc00901bd068e004896880bf002402f41a1801228fa0cfc009188d06760048c36832f002419b419580122d520c8c00916b1060e0048b5282ff00245ae41798012310a0bbc009189d058e0048bc0827b00245df413580122f12094c72d001904860048ad881ff00245de40f7801230f206ec009178d02ce0048c5c81170024625408980123162043c00918a5020e2ac800c80f7002441e4079875e003201fc03f1439015604581288097198c09a403b8012310c20a8eef1da2388c03d8c4c806700242a28059187a30dc0798bbd18723b74384867d067617542919264802b0054151800d009600cc00a80790ab201dc3188635088200ea025c29d002900ce25090b10066434a01dc30f222600847af4033807600cc00182ef00ca01e40258217042a1d843148fe302e2059c0b68ebd1f5238c4819404b80f2075c0e68fe302da40ca01dc07904a2038c0c0903280670a2c00ac00d0c6e003400480790ab200cc138805501060ab43188635002a0474220846521ee030c06780bf010d00560068033010618c403c872920a63af401d8055009643bc10e90e707e20054819816d02f23f8c7d480b121a500560068ebd21de019403c855b01ba005403982eb02721d8405990f481070aa40414087819a437419b81090cca021a041c00d00f205c47f1817b1f5204048298045030240cc0e5804b21de00cc10e806521620bbc07186310f42439c9e792c7087e43dc77e83eb04a90156006804b21de414c019821d00f21c44318878b21ce01540b8817b03020aa47f18fa9206642c40e580450202038c17787a080ab0034004871100f218c43c5804b20a600cc10e82710ab63af4156830f0076065400a903301ee1f2c07f8218802b3af487790e707e212ac06e80730ec247c43fa801508d243dc31d8f72809700348298033043a09c403c808922de012c388863500aa3af4156830f1c76122c1fd90331e9e353c0aa8fa880ab0034318807922de439c0b8817b03020aa47f18fa9206642c40e580e3053243dc2ca90a11346434a025c07922de439c8298033043a09c40a5804b21620ab40b881811fc640cc0e580e3053243dc11185950c76434c77490a0809700248b790e705523af4187848b1e9e077c96c82c50ec206848f8801521ed00ce0018297001a414c03c85591d7a018439482910c6218d485882511f6a1d843b187f50ede0484873830f24fa444c4cb8f4f0106015c24584950066044c87783eb07fe12ac234804b00aa0c2c899841e82434f3c8b781e301b643dc877827f032e0bcc9838fe303ae434a03cc00d0c62003403c80e922ca18dc090816321ee119486e8635027a04220b1c4c70d6904f6139843e8243033c2204109809e10541464079a1e6439c22784471d7a437408482970546122c82990ef21e6113c75e817f00f205a409e407982fe43cc2278ebd088e0aa48588003206604f407184ab043a0bbc03381631f52434c022825902ee) (ReplayFast.packedGroup 6 0x20c01f8077030a016c187404b800a020c0c0803f029607c400384371d723f340d880a7003a01dc04281fb03ba078405e830f2286444c7a5835903be0ab41628ea0807f00ec1dd8007000a14f403b8ba301062dbc0988b7e800f00ec0a5801d014e0eec002853d00ee01645d38b9b0062020c5b3841526ee20b400385be8077037c0a580050a7a01dc01f803b010e05fc045833b0baa020c02f8415261500ee0a580050a7a01dc025808300be13bc01d404b803a001404180a7000a14f403b805f09de01140ce819f03060204269833b002a04dc2068047031206aa023c0a70cc602dc04d4045800a14f4098403f8a7a058c09e80830262017a019c0fb032d008e9a7917e803b06ec0024011815a017a002c1bf0009001e2a5841526ee0f7ca1840058046004400a814b014e074406f80071daa4bc400281af010e15147c140058022005405380071daa008c06f814b1ee2001494e81d100ee10dc01f867d006603d427584bd003a447a01fc1d1000e004400a802301be052c7b8814701e5001e01180df000a0044003929d03a201dc09486e70dca1bec01f80cb0b96079c04e84f5008e011404580dd02fe175419d8279081a105428c805e808f15fc0118005002200540a580a703a2021c0b188cd03521964331835d2266120c66d85190a82017a01fc1290df6008c06f8011002a052c7b88005000e4a740e88077008e053c30081db03a60aa402f927d0a8213bc025808702f206540d1803f0e7610541e19189217e40f488584b30141012e01180df008e076c02f8541002200540a58f711711011e01180df009610dc023404b80660a5c008801502521bec3728023000a001c0a580a703a2021c0b1803f119a06a402584bb04c5011e01982970022005409486e50046037c0a58f71000a001c05381d100ee011406e817f0676011c02584bd09760582025c1270095011e11180890cea062488f85251ff501167c8803f8afe172a019c0071c8500a6876810921b5008e008801502963dc4003802302a203b486790ad07ba40ba011c2a90046001c0088015014e3b547214023800e10142e540058046052c053807702ca029c03b8029014e004400a814b1ee20014019802303a201dc87481eb0a8232841e490d080672f745e784370a8243a2014c43703d5001609486e7014e01dc01481cb000a2852014c3bb0047004400a814b014e074403b81770322008c7b880df086e43a42a0805f008e0f0c0d0402383a2029c0598135029605dc00880151daa03dc01180e901be4bc421b83028047029c07b81d10166052c0bb929d033e1754384807703220cec003805f0782152c20a83c30242503c01181a0804f03cc02c8025004e0eec0d2819d01fe10541e0807e804f03dc1e48bec804713c404b81c0803f05dc26981ae802704e49a24011837e132c003929d0296029c0e880770026174423280110896115c75c82a9025e007601980de8023001c0a5801308ca015407281bf09964a7405381d121d2019c252804505520a8c14b90b320aa07b4001821d004e007470690d5126e428c0e68010803b0334264815f21f243547f28531079d004e26580070296074400990df206a11148748441258e131c87c85cf159216dc07940138996001c0a581d108a2112c86d8441258e173c01f4007837e004c0a580a703a2007420680070656088a003c01d081a004c00f81e1014e008c25b8b47011a12dc05f86630cae09cc1cf85ef000d008e00e8013003e07840e88029253a052c05380150046253423a80a4804710341498496803b007c0e880130052029c0118133003a00fc00a9163097a2bb4079854b18dd00fe22590db098e13148708aed0b6603ca00ec029003e008c099929d029600740288015031e112c22b925700ea00fa028c013019e052c94e802922260a1400184bd09723224051401d8026033c0a5929d0052444c1428003003e49f40118133019a01440af81d1253a004c0618029003e0784053801522c612f425c848f00de033c0a59113050a000c0c5811f036e02441b4840117ba2f5400e82c917c101be889807506e2117c1ff81f680a34a74014814b0896115c01f8175054605a403a837124ae0fac7f08fa70162414201fc4651d71008e86f81d100264354067814b253a00a4889828500060bec032927d003e078425080cd017e029c232815f21d23f9466d81d70c522fa43ea8215025a0f5426a85610eba005200fc029253a01dc104805100de062c00f82a3052e000c01190d51f563f9482a8cdb016200fc20881928047004c2238451002a12e4011406f841200a400980cd253a052c0b4815f02b2009c0648140803f0144104802903160a8c14b8003003e437c7ef904f219e0da410e83cf0a8200fa00fc1290dd2004c014929d24fa137400f83b480a301dc94e802900a205d409486e90dce004c066814b014e08240ac837522c612dc085810f0769014693e8209230900a60df8028808b112c35b402980260434014818b00a201bc022823880a304fc0f04045802604340c580cd253a01bc3748027027e0ed400f8f67022100a600980c302ea014428d86e700de00a40f0403180b2134c5d34013a53a052c053807700624a4c8b182090402110406380c90046113c022818b1c7e009c241918502e6004a022c023253a031c06481f90dca1b9c1008209014e))) (q (ReplayFast.packedGroup 6 0x7fc0628e570dde03ac08281c2802b000c003829109e5004e00381b306960e0a007c003000e50dc0018009001649f40098099001d004e0a480851ecd003e007814b001600241ff911301a617c2000c00100263ad40aa8f468027005430180131cfd005675281551e79004e3018f9f1c3100067d18f8700023dec7cf8f98801f071c003400d8012001400b802b253a020c2154009800a000c00381bd023a052c006830f02e20022006c003038607fc0538007036602e476a80a9008e0252001c0050376052c0038363000a020c0538019253a000c0068015089a038400d84651fc2007c8768013044643ac00e863b094e076403982570ec20bac3c787f50d6a054c261800f08d2439200fc005003201c494e80830006003400d927d2226119400a844d00ee007c2bf86eb004200d401c80370856044c47e819b1e9600f407540218032001c002929d0006003400d8465003e1bac00a84a9010611347f080e108a6029c1b1853d00e648143b090050fea09d4872846b08ce18ec1fb804f1dde0a3200fc015089a3f8487581d9003d007693e9113002a1134038800500ee00d401c80370856044c47e81871e9600f400e401f802a12a4070844d000e3294868828b05fe040c828401b800e01c40d98021061d00360018019014e3dc405c8ed525e21d74076811b0036008c006401b8f820184038800500da00dc06a92d90ec21d8c3b2878f0ede023c0d381fb01f2006c7f090eb215e07640b7401b800e0d8c22490e11fbe14c4499400d9e9211247a54003800603b40018007014e001405c875d02ba4bc47b8816d02ce0064038929d010603e408a8e310ec21d8c3fa876f0452003400d802921b63d2c31d848724aa439200dc44900463d22006c4a10f8213ac0778f54800700140b68167003201c400381b3002a114c070800d061e3e94817844101b64b1c71884a106fa43843b28003047e433a006c019000a0054226816d02ce001c038929d010606cc232800d030e05547a58057069602aa00cc0a7000a006437591d7258e004c00d84c100223ae40b58ebb11661ffc3bb801f02ce05b47198e670452050c70c401f800e06cca4c814305160a4470c8e7f132e3a9200dc005000e029c8eb9161002a030409c80d1251e05740f28ca5052e001c1b18ec31cce3ad47268e5b0952039417f89028033001c0538005010600641098223279e18ec0088ec1253a006c0b3816d1c66007c27586b51c1a456c187827f055a444c119805d020d007e7608e67039e3ae42588005010601dc25e84c3002a3e1475d80e500b200941f8812508d20d9c0fa401ba79e001c75c83631c9a076429881570f26001c0538eb5194a09fc148875d0d6a3a9400a84c3028a3aea00cc0070366001400c801b02e20a24a4c401b80323b04761929d05160a74752801b000e000c17781b31d863b0425a800506c605b473380e3039e07f401080428033001c0028363003e0aa473f8ec11d860a4425a800300ca087417e82770f6e00640b68e67039e085407280d7002a3864011c49300d1007e003800506c6007c76190b721fa41640b8817b1fd23ebc364879723ba202c14b8002803f4a74002800703660d8c0088ec1055a3a9425a82f3003605b41be8e6701b63ad407181cf0f8a0f7410887d906ed006e00381b3014e00140418e4d00363adc084863b003e00861a580da803f001c75b81d900c612d41b1830f1d720fb429881570f221e4c3fb89bd08d238642438eba8037076403182f3096a001c1b184651d7214c40ab8793137a085470c849104a100661bf8006802300140b8800703660d2c14b838480130a5c6524007814e00140dc80070296006c0dd816d02ce4e4494e8019270e004476a80090232045c04f935f23250046003800502ce00640b69387029601dc0e28007253a0014041814b0022006c00a830f24fa057c06680cb02da270c0e186b5001a007c00181bb00ee3224a3e85b7004d006694e8021253a001c002814b0022007c0dd8083003601dc00c82ad02be013476a8e61061d008600280070296004400d81bb010607cc03d815f1c5a49f4187401f8296001c00281e30376020c00d929d003e057c0658ed502b60a1200fd29d000a078c0dd8083003600b493e828501720c3a00cc077253a0064156401d81fa02ea00dc00702e20012008c43f088200bc066815e800f4a7403b814b000e0044053801b01be028c0f581ef07760ef420a80af123201fa00dc01d000e029c008814b027601dc00d818d0036001429e8587003e04ac21b8f8918d2105440b8bf511223fda00fc0050a7a007c6858bf109a6012200fc0050a7a01dc20a8023077600c200dc0050a7a008400d801f02f21054011401b8b0e04ac21b801b033d00860d780450339006e20a8f888023029c003800b003a00940a5800500ee14f40298011025607a2003c0070017020c0024007801601dc00e8007007e029c01d814b0096005476a80b9010a02a40e484bd01261ac2005c01d007e029c0288015000a010405c814b036201dc042802103f600cc0c2805b008e002c0a6852d00360662028c00700760074025c0a700ee0eec34a4007807e052c0f88007086e00ec00e80050a7a012c05a805102fa0152020c0a700d601040e44051800e10dc01f814b03e2001429e804b016a00ec02882a900ab0f7c8574051800a) (q (ReplayFast.packedGroup 1 0x140098167001e002c00381b3002a0ab41be80ab00ae05b40d68001202a3c843c182d3204d000e00180070366004c8ce800f0012002c93e9113001a) (ReplayFast.packedGroup 0 0xf24a7400180110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36856 : (runProg 6 (evenMask 217) (s36856,get4 s36856 0) p36856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h84 h93 h95 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7297 u28 28),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),Z4936,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),Z5505,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),Z6658,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R Z7598 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z5770,Z1923,Z1923⟩,⟨Z2832,(R Z6797 u95 95),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R Z7777 u95 95),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4562,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1389 u95 95),Z5390,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2402,Z6222,Z2402,Z2402⟩,⟨Z3388,Z7079,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7415,(R u65 Z25 65)⟩,⟨(R u1 Z819 1),Z4958,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1746,(R Z5621 u107 107),Z1746,Z1746⟩,⟨Z2656,Z6726,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z292 102),Z3963,(R Z7647 u28 28),(R u102 Z292 102)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5195,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨Z2862,Z6817,Z2862,Z2862⟩⟩,⟨⟨Z446,Z4286,Z7834,Z446⟩,⟨Z1217,Z5303,Z1217,Z1217⟩,⟨(R Z2188 u110 110),Z5866,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6936 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4604 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1433,Z5406,Z1433,Z1433⟩,⟨Z2441,Z6374,Z2441,Z2441⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7470,(R u1 Z41 1)⟩,⟨Z871,Z4989,Z871,Z871⟩,⟨(R (R Z1816 u100 100) u107 107),Z5637,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2738,Z6745,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z324 71),Z4094,Z7709,(R u71 Z324 71)⟩,⟨(R u93 Z1067 93),Z5216,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2018 71),(R Z5808 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6845 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),Z4310,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1251 57),Z5322,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u36 Z2244 36),Z5998,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6985,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4662,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5438,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2485,(R Z6494 u28 28),Z2485,Z2485⟩,⟨Z3519,Z7155,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,Z7548,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),(R Z5026 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R Z5753 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z6779,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4190,(R Z7745 u28 28),(R u7 Z341 7)⟩,⟨Z1121,Z5269,Z1121,Z1121⟩,⟨Z2064,Z5827,Z2064,Z2064⟩,⟨(R u121 Z2952 121),Z6868,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4442,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1340 u94 94),Z5374,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2306,Z6086,Z2306,Z2306⟩,⟨Z3351,Z7017,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),Z4711,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5480 u107 107),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u121 Z2535 121),(R Z6566 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3639,(R Z7250 u28 28),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R Z7357 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R Z4943 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6698,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7609,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),Z5046,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1956 102),Z5775,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2837,Z6802,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z401 1),Z4255,Z7798,(R u1 Z401 1)⟩,⟨(R u71 Z1171 71),Z5289,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z595 76),Z4570,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1393 u95 95),Z5394,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2408,Z6306,Z2408,Z2408⟩,⟨Z3415,Z7088,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7436,(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z4962,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1758,Z5625,Z1758,Z1758⟩,⟨(R u116 Z2694 116),Z6731,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4057,Z7669,(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5201,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2868,Z6831,Z2868,Z2868⟩⟩,⟨⟨(R Z461 u12 12),Z4294,Z7847,(R Z461 u12 12)⟩,⟨Z1222,Z5307,Z1222,Z1222⟩,⟨Z2196,Z5872,Z2196,Z2196⟩,⟨(R u116 Z3105 116),Z6946,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z653,(R Z4614 u107 107),Z653,Z653⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5410,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2450 u107 107),Z6390,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3472,(R Z7132 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,Z7494,(R u1 Z45 1)⟩,⟨(R Z885 u20 20),Z5014,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1822 36),Z5641,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6751,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4098,Z7718,(R u71 Z329 71)⟩,⟨(R u30 Z1078 30),Z5221,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2023 71),(R Z5813 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2916 116),(R Z6850 u95 95),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z485,(R Z4335 u107 107),Z485,Z485⟩,⟨(R u121 Z1271 121),Z5326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2250 36),Z6014,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),Z4679,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,(R Z5464 u107 107),Z1560,Z1560⟩,⟨(R (R Z2501 u110 110) u128 128),Z6510,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3546,(R Z7178 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,Z5030,Z908,Z908⟩,⟨(R Z1894 u38 38),(R Z5757 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6784 u95 95),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4213,(R Z7750 u28 28),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z5273,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5833,Z2076,Z2076⟩,⟨(R u121 Z2957 121),Z6874,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4449,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1358,Z5378,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6126,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z7038,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4921,Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),Z5489,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z6582 u95 95),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R Z7256 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7398,(R u1 Z17 1)⟩,⟨(R u76 Z801 76),Z4947,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1715 36),Z5613,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2635 u52 52),Z6715,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,Z7614,(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5050,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1963 102),Z5779,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2850,(R Z6808 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z421 65),Z4264,Z7808,(R u65 Z421 65)⟩,⟨Z1197,Z5293,Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),Z5857,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6900,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z599,Z4577,Z599,Z599⟩,⟨(R u84 Z1425 84),Z5398,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2415,Z6330,Z2415,Z2415⟩,⟨Z3424,Z7099,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R Z7446 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4981,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1768 36),Z5629,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6737,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4062,(R Z7692 u28 28),(R u7 Z315 7)⟩,⟨(R Z1044 u29 29),Z5205,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R Z5799 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2874,Z6835,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z467 76),Z4298,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1226 84),Z5311,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6963,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,Z4635,Z663,Z663⟩,⟨(R u93 Z1490 93),Z5414,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,(R Z6414 u95 95),Z2454,Z2454⟩,⟨Z3491,(R Z7138 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R Z7524 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z5018,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1829 36),Z5645,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2758,Z6757,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),Z4106,(R (R Z7734 u28 28) u95 95),(R u71 Z333 71)⟩,⟨(R u30 Z1087 30),Z5240,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2038,Z5817,Z2038,Z2038⟩,⟨(R u57 Z2939 57),Z6857,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z509,Z4356,Z509,Z509⟩,⟨Z1288,Z5345,Z1288,Z1288⟩,⟨(R u36 Z2259 36),Z6042,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3325,(R Z6997 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4691,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1577 u29 29),Z5471,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6530,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3579,Z7208,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7588 u28 28) u95 95),Z141⟩,⟨Z917,Z5034,Z917,Z917⟩,⟨(R u102 Z1898 102),Z5762,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6788,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4219 u107 107),(R Z7755 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5277 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6880,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z581 76),Z4459,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1364 u28 28),(R Z5382 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6142,Z2334,Z2334⟩,⟨Z3375,Z7045,Z3375,Z3375⟩⟩,⟨⟨Z778,(R Z4928 u107 107),Z778,Z778⟩,⟨(R u1 Z1672 1),Z5494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z6614,Z2556,Z2556⟩,⟨Z3656,Z7269,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,Z7403,(R u65 Z21 65)⟩,⟨Z808,Z4951,Z808,Z808⟩,⟨Z1732,(R Z5617 u107 107),Z1732,Z1732⟩,⟨(R u116 Z2645 116),(R Z6721 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3947,Z7624,(R u102 Z288 102)⟩,⟨(R u84 Z1007 84),Z5054,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5783,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2855,Z6812,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z428 65),(R Z4277 u107 107),Z7824,(R u65 Z428 65)⟩,⟨Z1210,Z5297,Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z5861,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3057 121),(R Z6922 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4596 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1429 84),Z5402,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2430,Z6358,Z2430,Z2430⟩,⟨Z3430,(R Z7118 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,Z7461,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z5633,Z1791,Z1791⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6741,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4086 u107 107),(R Z7698 u95 95),(R u71 Z319 71)⟩,⟨(R u93 Z1054 93),Z5212,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2010 71),(R Z5804 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2878,(R Z6841 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z476,Z4303,Z476,Z476⟩,⟨Z1235,(R Z5318 u107 107),Z1235,Z1235⟩,⟨Z2212,Z5982,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),Z6968,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z680,Z4654,Z680,Z680⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5433,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3503,Z7149,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7530 u28 28),(R u65 Z69 65)⟩,⟨Z899,(R Z5022 u107 107),Z899,Z899⟩,⟨(R (R u36 Z1839 36) u52 52),Z5649,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2767 u125 125),Z6764,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4114,(R (R Z7740 u28 28) u95 95),(R u7 Z337 7)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨Z2050,Z5822,Z2050,Z2050⟩,⟨(R u57 Z2947 57),Z6863,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z519,(R Z4434 u107 107),Z519,Z519⟩,⟨(R Z1336 u94 94),Z5349,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2284 76),(R Z6062 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3335,(R Z7004 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u30 Z1608 30),(R Z5476 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2515 57),(R Z6546 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7222,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7592 u28 28),Z194⟩,⟨(R Z940 u20 20),Z5038,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1903 102),Z5766,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z369 71),Z4230,(R Z7763 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5281 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z5844,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6887,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4553 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1375,(R Z5386 u107 107),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6194 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3382,Z7061,Z3382,Z3382⟩⟩,⟨⟨(R Z784 u12 12),Z4932,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u65 Z1689 65),Z5500,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7322 u28 28),(R u1 Z5 1)⟩,⟨Z794,Z4937,Z794,Z794⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),Z6662,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7605,(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z5043,Z958,Z958⟩,⟨(R u102 Z1951 102),Z5771,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2833,Z6798,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),Z4243,(R Z7778 u95 95),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R Z6892 u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4563,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1390 u95 95),Z5391,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,⟨Z3390,Z7082,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7416,(R u65 Z26 65)⟩,⟨(R u1 Z821 1),Z4959,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1755 102),(R Z5622 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2658,Z6727,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z3967,(R Z7648 u28 28),(R u102 Z293 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5198,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1981 7),Z5788,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2864,Z6822,Z2864,Z2864⟩⟩,⟨⟨Z450,Z4288,Z7837,Z450⟩,⟨(R u84 Z1219 84),Z5304,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2190,Z5868,Z2190,Z2190⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6938,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4607 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5407,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2443,Z6378,Z2443,Z2443⟩,⟨Z3469,(R (R Z7128 u28 28) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7471,(R u1 Z42 1)⟩,⟨Z873,Z4990,Z873,Z873⟩,⟨(R Z1817 u107 107),Z5638,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6747,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4095,Z7713,(R u71 Z326 71)⟩,⟨Z1072,Z5218,Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z5810 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6847 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4311,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z5323,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6002,Z2245,Z2245⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z6987,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4666,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5439,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2487,(R Z6498 u95 95),Z2487,Z2487⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z7549,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),(R Z5027 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R Z5754 u107 107),Z1885,Z1885⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6780,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4191,(R Z7747 u28 28),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),Z5270,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2070 102),Z5830,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2953 121),Z6869,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1341,Z5375,Z1341,Z1341⟩,⟨Z2310,Z6090,Z2310,Z2310⟩,⟨Z3352,Z7018,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),Z4714,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5482,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),(R Z6570 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,(R Z7252 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R Z7358 u28 28),(R u1 Z14 1)⟩,⟨Z798,Z4944,Z798,Z798⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2626,Z6706,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3882,Z7611,Z247⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5047,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1957 102),Z5776,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2838,Z6805,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),Z4261,Z7799,(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5854,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z596 76),Z4571,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1421,Z5395,Z1421,Z1421⟩,⟨Z2409,(R Z6310 u28 28),Z2409,Z2409⟩,⟨Z3417,Z7090,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7437,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z5626,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6733,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4058,(R (R Z7688 u28 28) u95 95),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5202,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5795 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2869,Z6832,Z2869,Z2869⟩⟩,⟨⟨(R Z462 u12 12),Z4295,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1223,Z5308,Z1223,Z1223⟩,⟨Z2198,Z5954,Z2198,Z2198⟩,⟨(R u116 Z3117 116),Z6952,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z654,Z4627,Z654,Z654⟩,⟨(R u84 Z1438 84),Z5411,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2451,Z6398,Z2451,Z2451⟩,⟨Z3475,(R Z7133 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,Z7515,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1823 36),Z5642,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2745 u61 61),Z6753,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4099,Z7723,(R u71 Z330 71)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z2030,(R Z5814 u107 107),Z2030,Z2030⟩,⟨Z2920,(R Z6851 u95 95),Z2920,Z2920⟩⟩,⟨⟨Z486,Z4342,Z486,Z486⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5342,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2253 36),Z6018,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3319,(R Z6994 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4682,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,Z5468,Z1571,Z1571⟩,⟨(R (R Z2503 u110 110) u128 128),Z6514,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3547,Z7194,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,Z7580,(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z5031,Z909,Z909⟩,⟨(R Z1895 u38 38),(R Z5758 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z2813 126),Z6785,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4214,(R Z7751 u28 28),(R u71 Z362 71)⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z5834,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),Z6875,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4451,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1361,Z5379,Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩,⟨⟨Z761,Z4922,Z761,Z761⟩,⟨Z1659,Z5490,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6586 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7400,(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z4948,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1720,Z5614,Z1720,Z1720⟩,⟨(R Z2637 u52 52),Z6716,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3915,Z7615,(R Z272 u38 38)⟩,⟨(R u84 Z1004 84),Z5051,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1966 102),Z5780,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2851,(R Z6809 u95 95),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z422 65),Z4274,Z7809,(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5294,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6909,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4578,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u76 Z1426 76),Z5399,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2423,Z6334,Z2423,Z2423⟩,⟨Z3425,Z7100,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7448 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4982 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1770 36),Z5630,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6738 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4070,(R Z7693 u28 28),(R u7 Z316 7)⟩,⟨Z1046,Z5206,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2875,Z6838,Z2875,Z2875⟩⟩,⟨⟨(R u76 Z469 76),Z4299,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1227 84),Z5312,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2208,Z5970,Z2208,Z2208⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩,⟨⟨(R u30 Z664 30),Z4642,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5415,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2459,Z6418,Z2459,Z2459⟩,⟨Z3498,(R Z7140 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R Z7526 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z5019,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1831 36),Z5646,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2761,Z6759,Z2761,Z2761⟩⟩,⟨⟨Z334,Z4107,(R (R Z7736 u28 28) u95 95),Z334⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨(R u36 Z2047 36),Z5819,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4429,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1293 30),Z5346,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2265 u12 12),Z6046,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3326,(R Z6998 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4695,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R Z5473 u107 107),Z1578,Z1578⟩,⟨Z2507,(R (R Z6534 u28 28) u95 95),Z2507,Z2507⟩,⟨Z3606,Z7210,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3858,(R Z7589 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z928,Z5035,Z928,Z928⟩,⟨(R u102 Z1899 102),Z5763,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2825,Z6789,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4223,(R Z7759 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5278 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),Z5840,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6884,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4462,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1365 u28 28),(R Z5383 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z6150,Z2336,Z2336⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u12 12),Z4929,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1674 1),Z5495,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6618,Z2560,Z2560⟩,⟨Z3658,Z7272,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7406,(R u65 Z22 65)⟩,⟨Z811,Z4953,Z811,Z811⟩,⟨(R Z1737 u38 38),(R Z5618 u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2646 116),Z6723,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u102 Z289 102),Z3951,Z7626,(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),Z5055,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5784,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2856,Z6813,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z430 65),(R Z4278 u107 107),Z7826,(R u65 Z430 65)⟩,⟨Z1212,Z5299,Z1212,Z1212⟩,⟨(R Z2185 u110 110),Z5862,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3059 121),Z6932,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4599 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u76 Z1430 76),Z5403,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2431,(R Z6362 u28 28),Z2431,Z2431⟩,⟨Z3441,Z7120,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,Z7463,(R u1 Z38 1)⟩,⟨Z859,Z4986,Z859,Z859⟩,⟨(R (R Z1813 u100 100) u107 107),Z5634,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,Z6742,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),Z4089,Z7705,(R u71 Z320 71)⟩,⟨(R u93 Z1058 93),(R Z5213 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),(R Z5805 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R Z6842 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z477 76),Z4305,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),Z5319,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z5986,Z2213,Z2213⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z683,Z4655,Z683,Z683⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5434 u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6438,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7532 u95 95),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R Z5023 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5650,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2769 u125 125),(R Z6769 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4115,(R Z7741 u28 28),(R u7 Z338 7)⟩,⟨Z1106,Z5245,Z1106,Z1106⟩,⟨(R Z2054 u38 38),Z5824,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6864,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4435 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1337 u94 94),Z5350,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2287 76),(R Z6066 u95 95),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 Z1609 30),(R Z5477 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2516 57),(R Z6550 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7593 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5039,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1905 102),Z5767,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2829,Z6794,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R Z7765 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5282 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z587 76),(R Z4554 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1377,(R Z5387 u107 107),Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),Z6202,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3384,(R Z7072 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z785 76),Z4933,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1692 65),Z5501,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6638,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3666,Z7277,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R Z7355 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),Z4939,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),Z5507,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z6674,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,Z7607,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z5044,Z969,Z969⟩,⟨(R u102 Z1953 102),Z5772,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2834,Z6799,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z395 1),Z4246,(R Z7787 u95 95),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2131 u107 107),Z5851,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4564,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,Z5392,Z1391,Z1391⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨Z3412,Z7084,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,Z7418,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4960,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1756 102),(R Z5623 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2665,Z6728,Z2665,Z2665⟩⟩,⟨⟨Z294,Z4054,Z7663,Z294⟩,⟨(R u84 Z1013 84),(R Z5199 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R Z5790 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2865,(R Z6829 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z459,Z4290,Z7843,Z459⟩,⟨(R u84 Z1220 84),Z5305,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2193,Z5869,Z2193,Z2193⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6940,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4610 u107 107),Z647,Z647⟩,⟨(R u84 Z1435 84),Z5408,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2448 u107 107),Z6382,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3470,(R Z7129 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,Z7474,(R u1 Z43 1)⟩,⟨Z882,(R Z5012 u107 107),Z882,Z882⟩,⟨(R u36 Z1819 36),Z5639,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6749,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4096,Z7714,(R u71 Z327 71)⟩,⟨Z1076,Z5219,Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z5811 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2910 116),(R Z6848 u95 95),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z482 76),Z4319,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5324,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2247 36),Z6006,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6989,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4670,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5440,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2489,Z6502,Z2489,Z2489⟩,⟨Z3524,Z7163,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,Z7557,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),(R Z5028 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,(R Z5755 u107 107),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6782,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4202,(R Z7748 u28 28),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z5271,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2071 102),Z5831,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2955 121),Z6870,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4447,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1353,Z5376,Z1353,Z1353⟩,⟨Z2313,Z6102,Z2313,Z2313⟩,⟨Z3353,Z7019,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),Z4718,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5484,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6574 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7253 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨Z799,Z4945,Z799,Z799⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2632,Z6713,Z2632,Z2632⟩⟩,⟨⟨Z268,Z3883,Z7612,Z268⟩,⟨(R u84 Z1001 84),Z5048,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1960 102),Z5777,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2839,Z6806,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),Z4262,Z7800,(R u65 Z415 65)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),Z5855,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4574,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1422 84),Z5396,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2411,Z6318,Z2411,Z2411⟩,⟨Z3418,Z7096,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7439,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5627,Z1765,Z1765⟩,⟨(R u116 Z2697 116),Z6734,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4059,(R Z7689 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),Z5203,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),(R Z5796 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2872,Z6833,Z2872,Z2872⟩⟩,⟨⟨(R Z464 u12 12),Z4296,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1224,Z5309,Z1224,Z1224⟩,⟨Z2202,Z5958,Z2202,Z2202⟩,⟨(R Z3120 u128 128),Z6954,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R u76 Z1439 76),Z5412,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2452 u107 107),Z6406,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3488,(R Z7134 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7517,(R u65 Z63 65)⟩,⟨(R Z888 u20 20),Z5016,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1825 36),Z5643,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2749,(R Z6754 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z331 71),Z4103,Z7731,(R u71 Z331 71)⟩,⟨(R u30 Z1081 30),(R Z5238 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u36 Z2035 36),(R Z5815 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u116 Z2923 116),(R Z6852 u95 95),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z491,Z4351,Z491,Z491⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5343 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2254,Z6026,Z2254,Z2254⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z4683,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,Z5469,Z1572,Z1572⟩,⟨(R (R Z2504 u110 110) u128 128),Z6518,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3550,Z7195,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3839,Z7581,(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,Z5032,Z910,Z910⟩,⟨(R Z1896 u38 38),(R Z5759 u107 107),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6786,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4215,(R Z7753 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5835,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6877,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4455,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1362 u28 28),Z5380,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6134 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7040,Z3372,Z3372⟩⟩,⟨⟨Z768,Z4924,Z768,Z768⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6602,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7267,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7401 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z4949,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1726 36),Z5615,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2642 116),Z6718,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3923,Z7618,(R u102 Z286 102)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5052,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1969 102),Z5781,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z4275,Z7812,(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5295,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z5859,Z2171,Z2171⟩,⟨(R u121 Z3048 121),Z6910,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,Z4582,Z621,Z621⟩,⟨Z1427,Z5400,Z1427,Z1427⟩,⟨Z2426,Z6338,Z2426,Z2426⟩,⟨Z3427,Z7102,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7449 u28 28),Z35⟩,⟨(R u65 Z853 65),Z4983,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1771 36),Z5631,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6739 u95 95),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4071,(R Z7694 u28 28),(R u7 Z317 7)⟩,⟨(R Z1049 u29 29),Z5207,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),(R Z5801 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2876,(R (R Z6839 u28 28) u95 95),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z470 76),Z4300,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1228,Z5314,Z1228,Z1228⟩,⟨Z2209,Z5974,Z2209,Z2209⟩,⟨Z3231,Z6965,Z3231,Z3231⟩⟩,⟨⟨(R u30 Z669 30),Z4646,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5416,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2461,Z6422,Z2461,Z2461⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7527 u28 28),(R u65 Z67 65)⟩,⟨Z895,Z5020,Z895,Z895⟩,⟨(R u36 Z1833 36),Z5647,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2764,Z6760,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4109,(R (R Z7737 u28 28) u95 95),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),Z5242,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2048 36),Z5820,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2941 57),Z6859,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4430,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1294 30),Z5347,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2280,Z6050,Z2280,Z2280⟩,⟨Z3327,(R Z7000 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),Z4699,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u29 29),(R Z5474 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7217 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3859,(R Z7590 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z935,Z5036,Z935,Z935⟩,⟨(R u102 Z1900 102),Z5764,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2826,Z6790,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z367 71),Z4225,(R Z7760 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5279 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5841,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6885,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4463,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1366 u28 28),(R Z5384 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6178,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3378,Z7048,Z3378,Z3378⟩⟩,⟨⟨(R Z780 u12 12),Z4930,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1675 1),Z5496,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,Z6626,Z2570,Z2570⟩,⟨Z3661,Z7273,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7412,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1743 102),(R Z5619 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u116 Z2647 116),Z6724,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z290,Z3955,(R Z7644 u28 28),Z290⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5056,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5785,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2859,Z6814,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R Z4280 u107 107),Z7827,(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z5301,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2186,Z5864,Z2186,Z2186⟩,⟨(R Z3069 u107 107),Z6933,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z632,(R Z4600 u107 107),Z632,Z632⟩,⟨(R u84 Z1431 84),Z5404,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2435,(R Z6366 u95 95),Z2435,Z2435⟩,⟨Z3443,Z7121,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,Z7464,(R u1 Z39 1)⟩,⟨Z864,Z4987,Z864,Z864⟩,⟨(R Z1814 u100 100),Z5635,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,Z6743,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z321 71),Z4091,Z7707,(R u71 Z321 71)⟩,⟨(R u93 Z1060 93),Z5214,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),(R Z5806 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6843 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),Z4306,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1244 57),Z5320,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R Z5990 u28 28),Z2242,Z2242⟩,⟨Z3254,(R Z6982 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z689,Z4658,Z689,Z689⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5436,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6446,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3506,Z7153,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,Z7541,(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R Z5024 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5651,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2770 u125 125),Z6772,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4118,(R Z7743 u28 28),(R u7 Z339 7)⟩,⟨Z1108,Z5246,Z1108,Z1108⟩,⟨(R u102 Z2058 102),Z5825,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4439,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1338,Z5351,Z1338,Z1338⟩,⟨(R (R Z2289 u100 100) u107 107),Z6074,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3339,Z7012,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),Z4707,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5478 u107 107),Z1614,Z1614⟩,⟨(R u57 Z2518 57),(R Z6554 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7243,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R Z7594 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5040,Z943,Z943⟩,⟨Z1911,Z5768,Z1911,Z1911⟩,⟨Z2830,Z6795,Z2830,Z2830⟩⟩,⟨⟨Z386,Z4235,(R Z7767 u28 28),Z386⟩,⟨(R u7 Z1148 7),(R Z5283 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5846,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4555 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R Z5388 u107 107),Z1381,Z1381⟩,⟨(R Z2347 u125 125),Z6206,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨Z788,Z4934,Z788,Z788⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6642,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3668,Z7283,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R Z7356 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z4942,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),(R Z5608 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6690,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),Z5045,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1954 102),Z5773,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2836,Z6801,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R Z7790 u95 95),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4567,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1392 u95 95),Z5393,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨Z3413,(R Z7085 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7434 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z4961,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1757 102),(R Z5624 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2693 116),Z6730,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4055,Z7668,(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5200,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5793 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2866,(R Z6830 u95 95),Z2866,Z2866⟩⟩,⟨⟨Z460,Z4291,Z7845,Z460⟩,⟨(R u84 Z1221 84),Z5306,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,Z5871,Z2194,Z2194⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6941,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R Z4612 u107 107),Z652,Z652⟩,⟨(R u76 Z1436 76),Z5409,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2449 u107 107),Z6386,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3471,(R Z7130 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z883,Z5013,Z883,Z883⟩,⟨(R u36 Z1820 36),Z5640,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6750,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4097,Z7715,(R u71 Z328 71)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5812 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z6849 u95 95),Z2914,Z2914⟩⟩,⟨⟨Z484,(R Z4334 u107 107),Z484,Z484⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z6992 u28 28) u95 95),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z705,Z4675,Z705,Z705⟩,⟨Z1559,Z5442,Z1559,Z1559⟩,⟨Z2498,Z6506,Z2498,Z2498⟩,⟨Z3545,Z7164,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z5029,Z907,Z907⟩,⟨(R Z1893 u38 38),(R Z5756 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2809 126),(R Z6783 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R Z7749 u28 28),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z5272,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2072 102),Z5832,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2956 121),Z6873,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4448,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1355,Z5377,Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),Z6118,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z7031,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4722,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5486,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6578 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7254 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7380,(R u1 Z16 1)⟩,⟨Z800,Z4946,Z800,Z800⟩,⟨(R u36 Z1714 36),Z5612,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2634 u52 52),Z6714,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z3884,Z7613,(R Z269 u38 38)⟩,⟨(R u84 Z1002 84),Z5049,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1962 102),Z5778,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2848,Z6807,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),Z4263,Z7804,(R u65 Z418 65)⟩,⟨Z1191,Z5292,Z1191,Z1191⟩,⟨(R (R Z2161 u46 46) u58 58),Z5856,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4575,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1423 76),Z5397,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2413,Z6322,Z2413,Z2413⟩,⟨Z3422,(R Z7097 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7445 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4965,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1767 36),Z5628,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6735,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4060,(R Z7690 u28 28),(R u7 Z314 7)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5797 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2873,Z6834,Z2873,Z2873⟩⟩,⟨⟨Z465,Z4297,Z465,Z465⟩,⟨(R u84 Z1225 84),Z5310,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨(R u126 Z3204 126),(R Z6961 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z658 30),Z4634,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5413,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2453 u107 107),(R Z6410 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3489,(R Z7136 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,(R Z7523 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z5017,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1827 36),Z5644,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2757,Z6756,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),Z4105,(R (R Z7733 u28 28) u95 95),(R u71 Z332 71)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨(R u36 Z2036 36),(R Z5816 u107 107),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2928 u128 128),Z6856,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z493,Z4354,Z493,Z493⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5344,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2256 36),Z6030,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3323,(R Z6996 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),Z5470,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2505 u128 128),Z6522,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3572,Z7197,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3840,Z7583,(R u71 (R u65 Z127 65) 71)⟩,⟨Z915,Z5033,Z915,Z915⟩,⟨Z1897,(R Z5760 u107 107),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6787,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4218 u107 107),(R Z7754 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5276,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5836,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6878,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4458,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1363 u28 28),Z5381,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6138,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3373,Z7042,Z3373,Z3373⟩⟩,⟨⟨Z774,Z4927,Z774,Z774⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6610,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3653,Z7268,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R Z7402 u95 95),(R u65 Z20 65)⟩,⟨Z804,Z4950,Z804,Z804⟩,⟨(R u36 Z1727 36),Z5616,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u116 Z2644 116),Z6720,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z287,(R Z3939 u107 107),Z7623,Z287⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5053,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5782,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2853,Z6811,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z427 65),Z4276,Z7823,(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z5296,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2177,Z5860,Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6912,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4594 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5401,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2429,Z6350,Z2429,Z2429⟩,⟨Z3428,Z7106,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R Z7454 u95 95),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1773 36),Z5632,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6740,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R Z7696 u28 28),(R u71 Z318 71)⟩,⟨(R u93 Z1051 93),Z5209,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),(R Z5802 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2877,(R Z6840 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z473,Z4302,Z473,Z473⟩,⟨Z1232,Z5317,Z1232,Z1232⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),Z6966,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z679,Z4650,Z679,Z679⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5417,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2463,Z6430,Z2463,Z2463⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R Z7528 u28 28),(R u65 Z68 65)⟩,⟨Z897,(R Z5021 u107 107),Z897,Z897⟩,⟨(R u36 Z1836 36),Z5648,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2766 u125 125),Z6761,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4110,(R (R Z7738 u28 28) u95 95),(R u7 Z336 7)⟩,⟨Z1103,Z5243,Z1103,Z1103⟩,⟨(R u36 Z2049 36),Z5821,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2945 57),Z6860,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4431,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1305 30),Z5348,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2281 76),Z6058,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3328,(R Z7002 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5475 u107 107),Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z6542 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7220,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3860,(R Z7591 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z938 u20 20),Z5037,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),Z5765,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2827,Z6792,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z368 71),Z4227,(R Z7762 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5280 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z5842,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6886,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4467,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1370,(R Z5385 u107 107),Z1370,Z1370⟩,⟨(R (R Z2344 u110 110) u125 125),Z6190,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3380,(R Z7058 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z783 u12 12),Z4931,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1677 1),Z5499,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6630,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7274,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7413 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4957 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),(R Z5620 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2649 116),Z6725,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3959,(R Z7645 u28 28),(R u102 Z291 102)⟩,⟨(R u84 Z1010 84),Z5193,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5786,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2860,Z6815,Z2860,Z2860⟩⟩,⟨⟨Z440,Z4283,Z7829,Z440⟩,⟨(R u84 Z1215 84),Z5302,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2187 u110 110),Z5865,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨(R u93 Z635 93),(R Z4603 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1432 76),Z5405,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2437,Z6370,Z2437,Z2437⟩,⟨Z3445,Z7122,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7465,(R u1 Z40 1)⟩,⟨Z869,Z4988,Z869,Z869⟩,⟨(R (R Z1815 u100 100) u107 107),Z5636,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2735,Z6744,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4093,Z7708,(R u71 Z322 71)⟩,⟨(R u93 Z1064 93),Z5215,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2016 71),(R Z5807 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6844 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4307,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),Z5321,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2243,(R Z5994 u95 95),Z2243,Z2243⟩,⟨(R (R Z3258 u125 125) u128 128),Z6984,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4659,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5437,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6454 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z7547,Z88⟩,⟨(R u84 Z903 84),(R Z5025 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5652,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 Z2800 126),Z6775,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4189,(R Z7744 u28 28),(R u7 Z340 7)⟩,⟨Z1114,(R Z5268 u107 107),Z1114,Z1114⟩,⟨(R u102 Z2059 102),Z5826,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4441,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1339 u94 94),(R Z5373 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,Z6082,Z2295,Z2295⟩,⟨Z3341,Z7016,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z4710,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1620 30),(R Z5479 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2525 57),(R Z6558 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3633,(R Z7249 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R Z7596 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),Z5041,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨Z2831,(R Z6796 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z387,Z4237,(R Z7769 u95 95),Z387⟩,⟨(R u7 Z1149 7),(R Z5284 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4561,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1388 u95 95),(R Z5389 u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨Z3386,Z7077,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z790 76),Z4935,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1695 65),Z5504,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6654,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7286,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36856 ok36856)
