import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s40777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1071971072872398928) (lf 57349)) (node (lf 2080595991) (lf 918817893310365720) (lf 2080595991) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 8412553067204515938358) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 702645113813434392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056197) (lf 8633895967397272535068) (lf 12148056197) (lf 12148056197)) (node (lf 7047094281) (lf 1053944574500405306) (lf 7047094281) (lf 7047094281)) (node (lf 15638257893) (lf 7305703368091958116372) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570224147) (lf 98962489376775) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 6863008545114027376684) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223437) (lf 981902374564741206) (lf 6510223437) (lf 6510223437)) (node (lf 8523800663) (lf 7305658335394219212826) (lf 8523800663) (lf 8523800663))) (node (node (lf 1261025489527685140) (lf 126452897726560) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557072917) (lf 819754094670823476) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 6493929528659879837704) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211553) (lf 118759605190694) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3506533) (lf 8560199086184591867974) (lf 1597573)) (node (lf 8191210140627843104918) (lf 963853891194765336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 963870382258569270) (lf 1515697) (lf 1515697)) (node (lf 15638241507) (lf 828753600296828940) (lf 15638241507) (lf 15638241507))) (node (node (lf 253969) (lf 83570936971271) (lf 253969) (lf 253969)) (node (lf 11745419427) (lf 8412634117704157593628) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 963882476886474828) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857655943338) (lf 8560226080294565445652) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 86321931657363) (lf 981884780365135879) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288702989) (lf 8486340038001930223660) (lf 3288702989) (lf 3288702989)) (node (lf 6107619411) (lf 119855223930970) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 828752502127362080) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307817394313) (lf 126452293746699) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015777091751) (lf 7822338320538517733428) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 7453205256490795139080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 828759099868315690) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 8781695128555888640080) (lf 10000343173)) (node (lf 10805813393) (lf 1053925883742339096) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 1035927977907241014) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 7305766414088694906892) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 85769960259595) (lf 1695879) (lf 1695879)) (node (lf 15637880999) (lf 981870487116922908) (lf 15637880999) (lf 15637880999)) (node (lf 182524299550732) (lf 1035940072535146572) (lf 182524299550732) (lf 182524299550732)) (node (lf 131407411994799) (lf 828753600967917590) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6641530511650192507012) (lf 102263037575175) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 954857687056285740) (lf 7449485359) (lf 7449485359)) (node (lf 22817710162) (lf 128651317035104) (lf 22817710162) (lf 22817710162)) (node (lf 3178761) (lf 7305766425083811184672) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558611) (lf 6862963498122637312024) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515703) (lf 954862085505450036) (lf 1515703) (lf 1515703)) (node (lf 69825498701915) (lf 855785093397463048) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 55528894275619) (lf 7527082315773431414812) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839118407) (lf 8486457139288823463994) (lf 5839118407) (lf 5839118407)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432230536) (lf 1035913684658733084) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7449862223) (lf 1035944469373648980) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 972886381230080022) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 1035944469373550603) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 1053936877919010860) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 5903624711100845686792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195157) (lf 1044936279626416164) (lf 3195157) (lf 3195157))) (node (node (lf 2214830093) (lf 8633886957998994522136) (lf 2214830093) (lf 2214830093)) (node (lf 12550750362) (lf 1053941275965521972) (lf 12550750362) (lf 12550750362)) (node (lf 122609909481630) (lf 8560226073697495678984) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342667) (lf 118760007991358) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 1044957171689521246) (lf 548869)) (node (lf 6375596055) (lf 918817894920978456) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 7822338321638029361206) (lf 12819292335) (lf 12819292335)) (node (lf 15772475619) (lf 8559955859918876213260) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 810731499300257803) (lf 112711552868493) (lf 112711552868493)) (node (lf 125906229502117) (lf 7822257242551085383708) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477237857751449608) (lf 1026922977675739194) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 61030076801067) (lf 936849887495585812) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10403111059) (lf 1026919677798285323) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064430763) (lf 8043600165833586163756) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6510223377) (lf 117655798022230) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 891813891624452122) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 9060679776) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148048020) (lf 819754096281436212) (lf 12148048020) (lf 12148048020)) (node (lf 9076770979996205891734) (lf 7674521149379438624776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227941) (lf 7305766428382346068006) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8781587036667273412678) (lf 1335443)) (node (lf 53328528777241) (lf 8486484142194890063896) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 981884780768084022) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 828755799320117260) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 774704900767711239) (lf 385035) (lf 385035)) (node (lf 15503581351) (lf 918820094346887196) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 981896875395989580) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960551) (lf 1071975468502990868) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525670547) (lf 1053942375476805643) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390292621) (lf 7822338316140471222316) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 1026940570264436826) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139))) (node (node (lf 7969714099905612644488) (lf 6346382606463792283672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642742935) (lf 8412634130898297126964) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 828752500516749320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 936849888971980842) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 6862963500321660567580) (lf 2617548835) (lf 2617548835)) (node (lf 15369674957) (lf 100064014827574) (lf 15369674957) (lf 15369674957)) (node (lf 131407277777063) (lf 972891878117212172) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927837191354318982) (lf 810742494416699403) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637815461) (lf 981870488727535644) (lf 15637815461) (lf 15637815461)) (node (lf 14027432077) (lf 112158642733132) (lf 14027432077) (lf 14027432077)) (node (lf 131407344681134) (lf 7305676347593705472022) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7822230220957683957892) (lf 112156629106699) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 8412679162496524402732) (lf 4228243495) (lf 4228243495)) (node (lf 22817710100) (lf 1053967665184194660) (lf 22817710100) (lf 22817710100)) (node (lf 3293449) (lf 8560181050895361425440) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 8412490000317058220056) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 8486466143189543338036) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 118759604944904) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 3383707) (lf 1677860873) (lf 1677860873)) (node (lf 10773132750418740527108) (lf 810733701276532764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 8043744288718243676218) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 94567060668460) (lf 10805715081) (lf 10805715081)) (node (lf 58827831894059) (lf 6715425585324827770924) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 8486529211176512684116) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 7674755344256643710998) (lf 679987) (lf 679987))) (node (node (lf 118209782145171) (lf 116556688949255) (lf 118209782145171) (lf 118209782145171)) (node (lf 1369121227842879504) (lf 1026915281094344748) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441748119) (lf 828743704423596040) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 972886382169604132) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 7822257240352062128152) (lf 86322065875085) (lf 86322065875085)) (node (lf 434221) (lf 8634103146174271488052) (lf 434221) (lf 434221)) (node (lf 193520556818464) (lf 1071975467697684488) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490125) (lf 936857586492899398) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 7674737351848366751806) (lf 548875)) (node (lf 12819112095) (lf 8412670144302153367576) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 918834387595395126) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 7674521151578461880332) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552966797) (lf 837753097467133959) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368103) (lf 8412553052910864777244) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1053944575440011322) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 7305766418486741418004) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1220629) (lf 98965107179572) (lf 1220629) (lf 1220629)) (node (lf 26941055131685) (lf 819749698234925100) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 1026938371241181270) (lf 114912791199888) (lf 114912791199888)) (node (lf 135805122822326) (lf 999900282681540634) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119307817394327) (lf 1035953265466703883) (lf 119307817394327) (lf 119307817394327)) (node (lf 30239992635415) (lf 7896044232040197341236) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564376788) (lf 828747002958528520) (lf 14564376788) (lf 14564376788)) (node (lf 3260711) (lf 8560181054193896308774) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3457387) (lf 8560289158177139441734) (lf 1089541)) (node (lf 87046200935750735069642768) (lf 1035911484024815640) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630403) (lf 981884782378696758) (lf 1630403) (lf 1630403)) (node (lf 56631493189671) (lf 828759097855049740) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 918820090991050759) (lf 647215) (lf 647215)) (node (lf 11879637157) (lf 8486457122796149047324) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173263995074) (lf 981896877006602316) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523735143) (lf 828750302432985110) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108525703317) (lf 918836583665713163) (lf 117108525703317) (lf 117108525703317)) (node (lf 96768634470564) (lf 918828890037256236) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916691) (lf 1053962168028708954) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 7305703374689027883040) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161560200) (lf 8043483061248158040088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 855785096552431766) (lf 918833288486420532) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120410684874907) (lf 7305658325498614562824) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 1071957877793341482) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 125358554316994) (lf 8412634134196832010298) (lf 125358554316994) (lf 125358554316994)) (node (lf 131407143526599) (lf 6493929535256949604372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 1053928081825988636) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 8634040113371674230868) (lf 5436465223) (lf 5436465223)) (node (lf 7449944113) (lf 909828289865531414) (lf 7449944113) (lf 7449944113))) (node (node (lf 30238650343447) (lf 1053954470104891403) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 981879283209945132) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708308) (lf 126452293894246) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244301) (lf 1044953871544025120) (lf 3244301) (lf 3244301))) (node (node (lf 981886983952621714) (lf 6715425574329711493144) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341803) (lf 981883681256456244) (lf 4228341803) (lf 4228341803)) (node (lf 105785658228184424664121374) (lf 7674737322161552801800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375433) (lf 8560181059691454447664) (lf 3375433) (lf 3375433)))) (node (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12148056227) (lf 810733702887145500) (lf 12148056227) (lf 12148056227)) (node (lf 963883583311200390) (lf 963872582892437562) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274597) (lf 7674584206371291693076) (lf 7047274597) (lf 7047274597))) (node (node (lf 14027071633) (lf 819754091852234763) (lf 14027071633) (lf 14027071633)) (node (lf 96218878664867) (lf 7896017206044386557996) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 8634112170965712289876) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8781587010278994346006) (lf 1859795) (lf 1859795))) (node (node (lf 7896026202252887867526) (lf 117655797940235) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686289) (lf 1035922480751755308) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 7674512142180183867400) (lf 135804250415303) (lf 135804250415303)) (node (lf 3408153) (lf 999917875538673700) (lf 3408153) (lf 3408153))) (node (node (lf 87971467575436) (lf 8412553050711841521688) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823216705591) (lf 1035926878395613236) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 936859785516154954) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 8781587032269226901566) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 954846692342661144) (lf 14966579355) (lf 14966579355)) (node (lf 12819243169) (lf 8486457137089800208438) (lf 12819243169) (lf 12819243169)) (node (lf 1603338648727339044) (lf 7305631306099873546252) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 918828892453732493) (lf 83571944194072) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10846928735012479320070) (lf 837755301054070812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 8486457149184428113996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411765419) (lf 972886381095862292) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801155093) (lf 837769590141796359) (lf 46732801155093) (lf 46732801155093)) (node (lf 24741897609229) (lf 7896044227642150830124) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1026940568519573594) (lf 1728595) (lf 1728595)) (node (lf 25233924200) (lf 7674737332057157451802) (lf 25233924200) (lf 25233924200))) (node (node (lf 101715631349909) (lf 125352782102535) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544503578662) (lf 8486340042399976734772) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564376728) (lf 6125039683181291503624) (lf 14564376728) (lf 14564376728)) (node (lf 3195179) (lf 999917875672891430) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 999917878491463760) (lf 1409392645)) (node (lf 10805829789) (lf 1026904285978066968) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 100063611977782) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 936849886958714892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 85768349646859) (lf 1433745) (lf 1433745)) (node (lf 12416589991) (lf 8412679153700431380508) (lf 12416589991) (lf 12416589991)) (node (lf 182524299550794) (lf 112158642536524) (lf 182524299550794) (lf 182524299550794)) (node (lf 61030076833839) (lf 8560009908611962896406) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339626117) (lf 1026922976333217799) (lf 99516339626117) (lf 99516339626117)) (node (lf 1433647) (lf 954857685445673004) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 125352379449440) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 936849888300892192) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 702645112806801432) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220062870) (lf 8412670159695316156468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 120410617757850) (lf 7305676339897124077576) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162431) (lf 972891880130478122) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 125358554316932) (lf 918836587021303866) (lf 125358554316932) (lf 125358554316932)) (node (lf 135805726941351) (lf 972859992816402452) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 94564442800135) (lf 5435957257) (lf 5435957257)) (node (lf 828759099600830600) (lf 8634103132980131954716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 8634058127770183745620) (lf 6375989323) (lf 6375989323)) (node (lf 202317522337840) (lf 1044936278686892054) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 84023517438318590189256710) (lf 981901273039798279) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 981879284820557868) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 828739306377019400) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 891813892295540772) (lf 3244303) (lf 3244303))) (node (node (lf 2214830107) (lf 8043591147639215128600) (lf 2214830107) (lf 2214830107)) (node (lf 105015911211163) (lf 981883682867068980) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610177982670) (lf 8781541966586139164680) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490121) (lf 1044953872617766960) (lf 3490121) (lf 3490121)))) (node (node (node (lf 614411) (lf 117656804573195) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 7896026204447548293148) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 981886981401952314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032805) (lf 828755799856988180) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 954862082686615559) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 8486313016404165951532) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 116556689244244) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 828750302701420570) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 119855828107354) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 6863008549512073887796) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 8781316786604770230280) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 837753102030815256) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 98964503199796) (lf 69823216672799) (lf 69823216672799)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 1071967774337515594) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 122060287705182) (lf 90117)) (node (lf 4228112411) (lf 8412634115505134338072) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 8633913996089433210934) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 7674512144379207122956) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 702645106632753163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369412773) (lf 819740902141902876) (lf 15369412773) (lf 15369412773)) (node (lf 180326886932550) (lf 102262635233338) (lf 180326886932550) (lf 180326886932550)) (node (lf 15638249700) (lf 7674638249566820237332) (lf 15638249700) (lf 15638249700))) (node (node (lf 10134659219) (lf 98965106982964) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 7527091331768779194412) (lf 129205167022243) (lf 129205167022243)) (node (lf 663629) (lf 1026938369496318038) (lf 663629) (lf 663629)) (node (lf 8523800631) (lf 828755800259641370) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261025489527685128) (lf 126450683084811) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1387137825643986964) (lf 8412535051706494795828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 828744803935240200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244321) (lf 999900283486847014) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3359079) (lf 972891882009526342) (lf 1204359)) (node (lf 1318945) (lf 963853891597418520) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 8486466144289054965814) (lf 1515681) (lf 1515681)) (node (lf 15369789605) (lf 7305658327697637818380) (lf 15369789605) (lf 15369789605))) (node (node (lf 385041) (lf 83571944390680) (lf 385041) (lf 385041)) (node (lf 12282290339) (lf 8486421093999130017820) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 8412679180088710447180) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207784521898) (lf 8781587009179482718228) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516071190675) (lf 100064618610742) (lf 99516071190675) (lf 99516071190675)) (node (lf 3020201997) (lf 8633913990591875072044) (lf 3020201997) (lf 3020201997)) (node (lf 5839151171) (lf 8486529214475047567450) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563509310) (lf 7305649331493499338784) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119309428072601) (lf 128650914381835) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091735) (lf 7896125296833490157620) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 7674566185375712411656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1044957173837004894) (lf 11074084997)) (node (lf 10805780625) (lf 83571340410904) (lf 10805780625) (lf 10805780625)) (node (lf 14295867587) (lf 1035927978309894198) (lf 14295867587) (lf 14295867587)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 85770362912775) (lf 1433759) (lf 1433759)) (node (lf 15637733513) (lf 8412697168098940895260) (lf 15637733513) (lf 15637733513)) (node (lf 14027432139) (lf 1035940072937799756) (lf 14027432139) (lf 14027432139)) (node (lf 131407344877774) (lf 7305658333195195957270) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7822122132367603810436) (lf 102263037575179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 954857687458938924) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647124) (lf 8456700000) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 7674737335355692335136) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 7822194189957278826520) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 8043744285419708792884) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701911) (lf 891813890416492552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457347) (lf 118759605272624) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 29140078338053) (lf 7822230220953321111580) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912860231) (lf 8634031091878768312378) (lf 6912860231) (lf 6912860231)) (node (lf 8781695141208057757862) (lf 6493974571253223391252) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 1053936877918584839) (lf 10805715085) (lf 10805715085)) (node (lf 1044936280432214152) (lf 1053928082765594652) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027448523) (lf 1053958868151566420) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899))) (node (node (lf 100615985504407) (lf 1053958868151468039) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 94566053838892) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 6051198663690790535176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227925) (lf 1071957877390688292) (lf 3227925) (lf 3227925))) (node (node (lf 1946329101) (lf 810731503863889944) (lf 1946329101) (lf 1946329101)) (node (lf 483381) (lf 98964100350004) (lf 483381) (lf 483381)) (node (lf 1004422578034032798) (lf 8781587002582412951560) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391821) (lf 999903583229689918) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 1071978769453793374) (lf 548871)) (node (lf 6375858207) (lf 918817895323631640) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 819738698689216519) (lf 95118293049477) (lf 95118293049477)) (node (lf 125905692565637) (lf 7896044218846057807900) (lf 125905692565637) (lf 125905692565637)) (node (lf 180326886932488) (lf 1026922978078392378) (lf 180326886932488) (lf 180326886932488)) (node (lf 61030076604459) (lf 118759605043220) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1053941275965161479) (lf 14161207443) (lf 14161207443)) (node (lf 1053944578930204834) (lf 819749696624312364) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 663569) (lf 117656200675414) (lf 663569) (lf 663569)) (node (lf 16577781975) (lf 909828290133966874) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307280507029) (lf 8053850123) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 819754096684089396) (lf 101167217803412) (lf 101167217803412)) (node (lf 9076798002144061472918) (lf 972859992011096072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 7453376409769309945894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3359083) (lf 999917877820375110) (lf 1597587)) (node (lf 53328528777233) (lf 981868289704280088) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570617411) (lf 8412697182392592056374) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 7305676342096147333132) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385031) (lf 774704900767711243) (lf 385031) (lf 385031)) (node (lf 15503646887) (lf 8043735265026314502172) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 8412697194487219961932) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523735147) (lf 828747003898052630) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 100063611633675) (lf 117110136283283) (lf 117110136283283)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1035947769116541018) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 828755800662294560) (lf 3219847) (lf 3219847))) (node (node (lf 7969822190145161576596) (lf 6641530511643681980440) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802505322663) (lf 8486421107193269551156) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287405265141786) (lf 7674584199774221926408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309873) (lf 118759605223466) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 2885984291) (lf 7527046286976412385308) (lf 2885984291) (lf 2885984291)) (node (lf 14295867525) (lf 7822338323837052616762) (lf 14295867525) (lf 14295867525)) (node (lf 135805324288199) (lf 8560226075896518934540) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 837764092583575559) (lf 1187857) (lf 1187857)) (node (lf 12416491657) (lf 981870489130188828) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 8043744303011894837332) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407076245678) (lf 7305703369191469744150) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7822230220957885309060) (lf 1026932871938015239) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 8634040091381441675308) (lf 7449468967) (lf 7449468967)) (node (lf 14564368595) (lf 1053967665586847844) (lf 14564368595) (lf 14564368595)) (node (lf 3326217) (lf 972891879459389472) (lf 3326217) (lf 3326217))) (node (node (lf 837756402579759250) (lf 8633850929201975492632) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 8634040095779488186420) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 1044936277747367944) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260743) (lf 7305766433879904206896) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 8412526031313100505116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007486173379) (lf 963872581281824826) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 972865490374623252) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 94566053412875) (lf 11879456905) (lf 11879456905)) (node (lf 90067113590792198824411146) (lf 6862999537914772619308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 8634103163766457532500) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 972891878788300822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782210711) (lf 116556688949259) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702701) (lf 1026915281496997932) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 7010429355525432049672) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 8560181053094384680996) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 7896044216647034552344) (lf 88521223348365) (lf 88521223348365)) (node (lf 434205) (lf 1026919679140855860) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 8781695088973470040072) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 118760544862278) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 972886383914434622) (lf 286739)) (node (lf 14966595743) (lf 8486457120597125791768) (lf 14966595743) (lf 14966595743)) (node (lf 12819308721) (lf 918834387998048310) (lf 12819308721) (lf 12819308721)) (node (lf 8634112179769926238370) (lf 828747003226963980) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 774704907479523460) (lf 918817895927611416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 30239724199971) (lf 8486340029205837201436) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829174300739) (lf 102263038083130) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630361895557480490) (lf 7674701299961603538964) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 29139004465171) (lf 98964099989515) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 819749698637578284) (lf 3288703019) (lf 3288703019)) (node (lf 114912791199888) (lf 1035945570495938646) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161192) (lf 1044936278955327514) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 119307280507017) (lf 1053967664244621319) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 8043618184630142189620) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374647448) (lf 7305604282303086018568) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309863) (lf 972891879862042662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3506539) (lf 8781650087062056714310) (lf 872488965)) (node (lf 10625756950164884619280) (lf 83570937561112) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663171) (lf 981884782781349942) (lf 1663171) (lf 1663171)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81605370723245044590002182) (lf 918820090991050763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508069) (lf 8634031075386093895708) (lf 12416508069) (lf 12416508069)) (node (lf 1053962173398212802) (lf 1026932871938179148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8523735119) (lf 7305631311597431685142) (lf 8523735119) (lf 8523735119))) (node (node (lf 99516071190661) (lf 954865381221548043) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768634470540) (lf 918828890439909420) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698602707) (lf 119855224127578) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 7674638256163890004000) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 8412417942723020161048) (lf 1269787) (lf 1269787)) (node (lf 1107989974287311014) (lf 7896161325630509187124) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122060489244874) (lf 972868788104249352) (lf 122060489244874) (lf 122060489244874)) (node (lf 3359031) (lf 7453376411968333201450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 15235063971) (lf 774704904257503260) (lf 15235063971) (lf 15235063971)) (node (lf 116561924341892) (lf 8486421110491804434490) (lf 116561924341892) (lf 116561924341892)) (node (lf 131407143526567) (lf 828744804740546580) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 954857684640038923) (lf 5435957261) (lf 5435957261)) (node (lf 15637881009) (lf 85769960816668) (lf 15637881009) (lf 15637881009)) (node (lf 6376005711) (lf 963886876946251860) (lf 6376005711) (lf 6376005711)) (node (lf 7449747505) (lf 936849887629803542) (lf 7449747505) (lf 7449747505))) (node (node (lf 47830836387863) (lf 112158239719435) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 8412697176895033917484) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 128651317149802) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 1071975469308297248) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 6862999526919656341528) (lf 1286173) (lf 1286173)) (node (lf 4228341787) (lf 8412697181293080428596) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424395685918) (lf 972886380290555912) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408201) (lf 972891880533131312) (lf 3408201) (lf 3408201)))) (node (node (node (lf 106507) (lf 83571943604235) (lf 106507) (lf 106507)) (node (lf 15369281699) (lf 810733703289798684) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 963872583295090746) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 828753600833699860) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 837768490630152203) (lf 14027202705) (lf 14027202705)) (node (lf 102816082665643) (lf 8043591158634331406380) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 1035944470581657684) (lf 16040714439) (lf 16040714439)) (node (lf 16510632146) (lf 999917874599149590) (lf 16510632146) (lf 16510632146))) (node (node (lf 7896026205551489900678) (lf 1026940568519524359) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11879686289) (lf 1053936878858616876) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 972858892499451912) (lf 119311441649815) (lf 119311441649815)) (node (lf 3490073) (lf 828755801064947750) (lf 3490073) (lf 3490073))) (node (node (lf 86321998758028) (lf 8486340027006813945880) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823216705583) (lf 1035926878798266420) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 118760813297738) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 999917877283504190) (lf 1106053)) (node (lf 12819095703) (lf 8043744270026546003992) (lf 12819095703) (lf 12819095703)) (node (lf 1564849) (lf 8634031089679745056822) (lf 1564849) (lf 1564849)) (node (lf 1603338648727339044) (lf 828752500785184780) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 918828892453707908) (lf 1026904284635267079) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144907794593103878) (lf 7896125283639350624284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8634031101774372962380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 8560181044298291658772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801187861) (lf 837769590141796363) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251149) (lf 8043618180232095678508) (lf 3020251149) (lf 3020251149)) (node (lf 5839167571) (lf 1035947767908532314) (lf 5839167571) (lf 5839167571)) (node (lf 69826975227999) (lf 8560181047596826542106) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119307817394325) (lf 125352782102539) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437512784544503578646) (lf 8633913994989921583156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564360344) (lf 6493974564656153624584) (lf 14564360344) (lf 14564360344)) (node (lf 3244331) (lf 1044953871946678310) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 1044953874765250640) (lf 2483134469)) (node (lf 10805829785) (lf 1026904286380720152) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 100064014630966) (lf 14161600707) (lf 14161600707)) (node (lf 108202919607636519910162470) (lf 118759604977676) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1695889) (lf 1026906483658555399) (lf 1695889) (lf 1695889)) (node (lf 11879637129) (lf 8634040082585348653084) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104460) (lf 8486529206778466173004) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324271) (lf 828752501456273430) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525670533) (lf 1026922976333217803) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 125352782102624) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 118759605141536) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 702645113209454616) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639157) (lf 8486457135990288580660) (lf 12416639157) (lf 12416639157)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244351) (lf 855785096081817648) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 1017906985415508131) (lf 774704905868115996) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1630279) (lf 7896161328929044070458) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8559964871516177481748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 94567060471852) (lf 3288604689) (lf 3288604689)) (node (lf 1044936280432230564) (lf 1026906485001322524) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7449731147) (lf 981901275053113428) (lf 7449731147) (lf 7449731147)) (node (lf 202317522141232) (lf 7305766419586253045782) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 84023517546408279848181766) (lf 116554675683335) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452267) (lf 981879285223211052) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7305541231908302716936) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 936849888569327652) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 810731502253277208) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752216234) (lf 981883683269722164) (lf 12752216234) (lf 12752216234)) (node (lf 1004422578034032798) (lf 7674755336560062316552) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162443) (lf 1071975470382039088) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 9060483083) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 8043600157037493141532) (lf 12148121765) (lf 12148121765)) (node (lf 7047094343) (lf 981886981804605498) (lf 7047094343) (lf 7047094343)) (node (lf 860261) (lf 7305676346494193844244) (lf 860261) (lf 860261))) (node (node (lf 1812111379) (lf 954862082686615563) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 8633886968994110799916) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465229) (lf 981902372954128470) (lf 5436465229) (lf 5436465229)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 119854821228555) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 7527091336166825705524) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068487) (lf 5903633718300100444168) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293467) (lf 891813892429758502) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 7822338305145354944536) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 7527109351664846848054) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913024067) (lf 828743704692031500) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 118761215950928) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 127557845844072) (lf 155653)) (node (lf 6375596059) (lf 8486421091800106762264) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 837769594302578742) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 972858892767887372) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 774702707851493400) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369281669) (lf 819740902544556060) (lf 15369281669) (lf 15369281669)) (node (lf 180325276237832) (lf 102263037886522) (lf 180325276237832) (lf 180325276237832)) (node (lf 1925227) (lf 891813891221798932) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 98962489376779) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 7822239236948668891180) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6510223437) (lf 1035945568885276758) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 828759098794573850) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 128649974775815) (lf 88520954929301) (lf 88520954929301)) (node (lf 12349513892) (lf 8486322028001467220020) (lf 12349513892) (lf 12349513892)) (node (lf 8191327264458147414166) (lf 7010438362724686807048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277089) (lf 1044936279760633894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3408231) (lf 8191291226307494019142) (lf 1335431)) (node (lf 53328528793625) (lf 981868288093667352) (lf 53328528793625) (lf 53328528793625)) (node (lf 1450145) (lf 963870383869182006) (lf 1450145) (lf 1450145)) (node (lf 15638241445) (lf 7453232280287582666764) (lf 15638241445) (lf 15638241445))) (node (node (lf 647185) (lf 83570936971275) (lf 647185) (lf 647185)) (node (lf 15503515811) (lf 8633995046589074866204) (lf 15503515811) (lf 15503515811)) (node (lf 129207314784459) (lf 8634040108973627719756) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071985919098699946) (lf 999917874464931860) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108257235091) (lf 1026920777309929483) (lf 117108257235091) (lf 117108257235091)) (node (lf 11068262641749675245580) (lf 837764096744439852) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151123) (lf 8634103167064992415834) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884026638398) (lf 7674584212968361459744) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 119309428007049) (lf 128651317035019) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 8043699249423435006004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 972865489569316872) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 891813892698193962) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122437) (lf 3506545) (lf 1071978771601277022) (lf 1122437)) (node (lf 725166411895472272) (lf 6641602571436743295004) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15369609411) (lf 1053942376416755766) (lf 15369609411) (lf 15369609411)) (node (lf 135805726957799) (lf 972886380558991372) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 85770362912779) (lf 1695903) (lf 1695903)) (node (lf 12416589989) (lf 8486484144393913319452) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 1053954471044661324) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 7674593214670058078230) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309074) (lf 112156629106695) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243499) (lf 8043744281021662281772) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647124) (lf 1035953266674679908) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227913) (lf 972886381901168672) (lf 3227913) (lf 3227913))) (node (node (lf 120409073885339) (lf 8043555118842196099096) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 963869282746941492) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701903) (lf 909828288926007304) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162439) (lf 999900284157935664) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 7896017197248293535772) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912925767) (lf 954865383637680186) (lf 6912925767) (lf 6912925767)) (node (lf 9076843046387410583718) (lf 828750302298767380) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 1053936879865249836) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 1053928083168247836) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 116556286394452) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8560181045397803286550) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 1053958868151468043) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719405) (lf 94566456492076) (lf 3288719405) (lf 3288719405)) (node (lf 122610110882003) (lf 6124985639985762959368) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 7305766427282834440228) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 810731504266543128) (lf 88521223397525) (lf 88521223397525)) (node (lf 483373) (lf 98964503003188) (lf 483373) (lf 483373)) (node (lf 53332689952801) (lf 999917873659625480) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440973) (lf 1044939579503476798) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 1071984267011932264) (lf 155659)) (node (lf 10805829787) (lf 8043735262827291246616) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 918834385984782390) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 828744804203675660) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 819738704125280280) (lf 112710479093893) (lf 112710479093893)) (node (lf 125906229436549) (lf 8043618171436002656284) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1035930176930496570) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1044936278552674324) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 1053941277911760948) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 8412535047308448284716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510223377) (lf 8634103164865969160278) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 936849887898239002) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 9060728928) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 7527109350565335220276) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8559964864919107715080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1044953874094161990) (lf 1597603)) (node (lf 53328528744465) (lf 981868290106933272) (lf 53328528744465) (lf 53328528744465)) (node (lf 6644359235) (lf 8486484158687564480566) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616103) (lf 8191120057635816423436) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385055) (lf 810733698323546123) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 954848889352650780) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300482) (lf 8486484170782192386124) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960527) (lf 7305604289999667413014) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321931657349) (lf 100064014286855) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318390243469) (lf 918828888426643500) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 1035947769519194202) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 7305676353091263610912) (lf 3227907) (lf 3227907))) (node (node (lf 7969822186296669536392) (lf 6862891440528599253016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505322647) (lf 8633995059783214399540) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 972867688592605192) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 999900283755282474) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 15369609349) (lf 8043699252721969889338) (lf 15369609349) (lf 15369609349)) (node (lf 135805324288167) (lf 999917873928060940) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140957193) (lf 837764092583575563) (lf 1140957193) (lf 1140957193)) (node (lf 15637880997) (lf 1026906483659112476) (lf 15637880997) (lf 15637880997)) (node (lf 1695823) (lf 963886874932985940) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 7674638250666331865110) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 1035940071326973959) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 963864886311043116) (lf 7449600047) (lf 7449600047)) (node (lf 14295916693) (lf 125352782266468) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 8560226086891635212320) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615122) (lf 774702706844860440) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515673) (lf 963869284357554228) (lf 1515673) (lf 1515673)) (node (lf 69825364418591) (lf 1071957875511640072) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293511) (lf 7674737344151785357360) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10268778629) (lf 3441023) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 8486313007608072929308) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274597) (lf 8560009907512451268628) (lf 7047274597) (lf 7047274597))) (node (node (lf 14026940553) (lf 94566456066055) (lf 14026940553) (lf 14026940553)) (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1026937271326900308) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 8191291199919214952470) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 117656804655190) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450159) (lf 8634112148975479734316) (lf 1450159) (lf 1450159)) (node (lf 135804653084887) (lf 7305577260705321746440) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293463) (lf 972891879727824932) (lf 3293463) (lf 3293463))) (node (node (lf 720662262378037388) (lf 8043618169236979400728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 368669) (lf 1026919679543509044) (lf 368669) (lf 368669)) (node (lf 193520556703776) (lf 5534689831825006821388) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391829) (lf 999907981276201030) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 8560181067388035842110) (lf 548883)) (node (lf 10671579287) (lf 8634031073187070640152) (lf 10671579287) (lf 10671579287)) (node (lf 12819308705) (lf 954863183003811894) (lf 12819308705) (lf 12819308705)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069))) (node (node (lf 918820095555379332) (lf 954846689523597323) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 56628540137507) (lf 8633913981795782049820) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 954875277631717452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 7453376399873705295892) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29139004497941) (lf 98964502642695) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131661) (lf 7527109346167288709164) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027440272) (lf 1053959968602800214) (lf 14027440272) (lf 14027440272)) (node (lf 206716307161192) (lf 1071957876719599642) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 119309428007063) (lf 1053967664244621323) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633159703) (lf 837768493180338228) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647448) (lf 7674539163777948139528) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3260783) (lf 8781695123058330501190) (lf 1409359877)) (node (lf 10625756950164750401552) (lf 83571340214296) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1728707) (lf 1026920777310273590) (lf 1728707) (lf 1728707)) (node (lf 65427854647335) (lf 891813890684928012) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187975) (lf 981870486713761799) (lf 1187975) (lf 1187975)) (node (lf 11208532105) (lf 954848890963263516) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 1053954470105055308) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 7674566193072293806102) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235077) (lf 963872580610506763) (lf 117108257235077) (lf 117108257235077)) (node (lf 95119165653132) (lf 7896161321232462676012) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134467) (lf 1035953265466703968) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 972874287273082912) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 8486204919017992585240) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974287310998) (lf 8043735278220454035508) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122060489244826) (lf 8560036922513145774088) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522871) (lf 7674737340853250474026) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 8412490002516081475612) (lf 11476983971) (lf 11476983971)) (node (lf 125358017364100) (lf 8633995063081749282874) (lf 125358017364100) (lf 125358017364100)) (node (lf 127008828350631) (lf 7305586274501646270484) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 981879282806915079) (lf 2214731785) (lf 2214731785)) (node (lf 15637815433) (lf 85770363469852) (lf 15637815433) (lf 15637815433)) (node (lf 7449747535) (lf 981901273442500692) (lf 7449747535) (lf 7449747535)) (node (lf 7047094321) (lf 118759605059606) (lf 7047094321) (lf 7047094321))) (node (node (lf 47832447000599) (lf 112158642372615) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470535) (lf 5460866824533992112136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 7527082313574408159256) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8486484157588052852788) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 8191246156226359771144) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424585) (lf 8560226095687728234544) (lf 3424585) (lf 3424585)))) (node (node (node (lf 221195) (lf 100064618266635) (lf 221195) (lf 221195)) (node (lf 99517413499043) (lf 6863008536317934354460) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 981886979791339578) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860263) (lf 7305658332095684329492) (lf 860263) (lf 860263))) (node (node (lf 7674638256168252833928) (lf 918833285130780679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361732267) (lf 810742497369554988) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 1053958869091172436) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1044953870872936470) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1035947767908483083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450129) (lf 1053936879261270060) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 8191020976244990836744) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163))) (node (node (lf 87971467526284) (lf 8633913979596758794264) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823216705567) (lf 1053941276905127988) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 999910180299456586) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1071975471321563198) (lf 1204357)) (node (lf 14966579351) (lf 963853889584152600) (lf 14966579351) (lf 14966579351)) (node (lf 1564833) (lf 954863184614424630) (lf 1564833) (lf 1564833)) (node (lf 195719848542244) (lf 7674584201973245181964) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 139275) (lf 1026904286984699928) (lf 139275) (lf 139275)) (node (lf 10847144912193109417990) (lf 8043699236229295472668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 954875279242330188) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139978) (lf 7674755343157132083220) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 83417800140907063963435012) (lf 918834384642424839) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703013) (lf 837764095133827116) (lf 3288703013) (lf 3288703013)) (node (lf 6107603027) (lf 1053962166686449754) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 8560226083593100328986) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280490633) (lf 1053968763756265483) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512780695877238806) (lf 837768494790950964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 828750301493461000) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 1071975469710950438) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 1071975472529522768) (lf 2483200005)) (node (lf 88521223381137) (lf 1035911485232824344) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 1026920778652483638) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 999900281742016524) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302663) (lf 1053928081825431559) (lf 1302663) (lf 1302663)) (node (lf 15637815463) (lf 963856090218020892) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104460) (lf 1026932873280389196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361574202983892762670) (lf 7305649325995941199894) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117110136348821) (lf 1053944574500093963) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 126451891093600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567))) (node (node (lf 102815008792731) (lf 6641602569237720039448) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 8634031088580233429044) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7305703361494888349704) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 891813893100847152) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 774704906270769180) (lf 1351717) (lf 1351717)) (node (lf 5839052867) (lf 954865382027067450) (lf 5839052867) (lf 5839052867)) (node (lf 135805189808295) (lf 828747003763834900) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 94564442800139) (lf 5436088337) (lf 5436088337)) (node (lf 1044931881714614408) (lf 1026906485403975708) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989319) (lf 981901275455766612) (lf 6375989319) (lf 6375989319)) (node (lf 202317119488048) (lf 7453376400973216923670) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 84023517546408279781031942) (lf 116557293027412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 1026915279752134700) (lf 12819226791) (lf 12819226791)) (node (lf 65427317907479) (lf 972854494452875272) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293455) (lf 118759605174308) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 8412526029114077249560) (lf 18143888187405) (lf 18143888187405)) (node (lf 12752216218) (lf 1026919677798645812) (lf 12752216218) (lf 12752216218)) (node (lf 122610177982622) (lf 972891877848776712) (lf 122610177982622) (lf 122610177982622)) (node (lf 3195211) (lf 891817192172601406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217707533) (lf 126452897726475) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185285) (lf 819740900531290140) (lf 11611185285) (lf 11611185285)) (node (lf 5436399625) (lf 1026922976333529146) (lf 5436399625) (lf 5436399625)) (node (lf 8121032805) (lf 7674611227969055965204) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812127763) (lf 963869282075574283) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 810742498980167724) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223439) (lf 8412697199984778100822) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 828752501724708890) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 125351037239303) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 7822239241346715402292) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 6051207670890045292552) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 7896125281440327368728) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070832476190) (lf 7822257256844736544822) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181459523) (lf 7010429357724455305228) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 999913478834339920) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 130856380727406) (lf 286725)) (node (lf 4228112407) (lf 8633995044390051610648) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 837769594705231926) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 810731499300257799) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517413499013) (lf 7527109337371195686940) (lf 99517413499013) (lf 99517413499013)) (node (lf 180326886850568) (lf 8634103149472806371386) (lf 180326886850568) (lf 180326886850568)) (node (lf 61030076801099) (lf 909828289731313684) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 14161191059) (lf 14161191059)) (node (lf 1053937981860438178) (lf 7896026213243641315372) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 794705) (lf 1053959967663194198) (lf 794705) (lf 794705)) (node (lf 7986798647) (lf 7305703371390492999706) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 128649974775819) (lf 84122774184073) (lf 84122774184073)) (node (lf 12349513876) (lf 8633895980591412068404) (lf 12349513876) (lf 12349513876)) (node (lf 9076798002144061571222) (lf 7305586267904576503816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3424615) (lf 8560226107782356140102) (lf 1597575)) (node (lf 18143888220177) (lf 8412697165899917639704) (lf 18143888220177) (lf 18143888220177)) (node (lf 104465954111648) (lf 963870384271835190) (lf 104465954111648) (lf 104465954111648)) (node (lf 127558718603428) (lf 8560036924712169029644) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 253963) (lf 83571944439832) (lf 253963) (lf 253963)) (node (lf 12282355879) (lf 918820093944234012) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461699) (lf 963882478497087564) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 1044953870738718740) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 1053942375476805639) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390292645) (lf 837764097147093036) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 1026940569861783642) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 8456699915) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 918833286473154612) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 8560009900915381501960) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 909828291207708714) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 15369674947) (lf 1053942376819408950) (lf 15369674947) (lf 15369674947)) (node (lf 131407277777095) (lf 8560181039900245147660) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 810742494416699399) (lf 1695919) (lf 1695919)) (node (lf 11879620745) (lf 8634058096983858167836) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 1053954471447314508) (lf 13758980237) (lf 13758980237)) (node (lf 1076488969238724782) (lf 828755799991205910) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230218758660702340) (lf 112159246516300) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 963864884700430380) (lf 7449468971) (lf 7449468971)) (node (lf 186922681647124) (lf 1035953267077333092) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260681) (lf 8191246169420499304480) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 774702705234247704) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515701) (lf 8412679166894570913844) (lf 1515701) (lf 1515701)) (node (lf 69825498701855) (lf 936849886690279432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211591) (lf 1044936280431722544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1677795333) (lf 3359103) (lf 1677795333) (lf 1677795333)) (node (lf 55528894275589) (lf 8043591149838238384156) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 954865384040333370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 7305631310497920057364) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 1053936877918584843) (lf 14026940557) (lf 14026940557)) (node (lf 58827831877675) (lf 85770363666460) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 116556689047636) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 8781541974282720559126) (lf 811059) (lf 811059))) (node (node (lf 118209782161559) (lf 116556286296075) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288702993) (lf 8634103141776224976940) (lf 3288702993) (lf 3288702993)) (node (lf 119311441748167) (lf 6493920521460625080328) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 7674737337554715590692) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 7527109335172172431384) (lf 88521223397517) (lf 88521223397517)) (node (lf 483357) (lf 8486529193584326639668) (lf 483357) (lf 483357)) (node (lf 193520556818512) (lf 1044953869933412360) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457357) (lf 1071961177267748926) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 7453376422963449479230) (lf 286731)) (node (lf 10805829783) (lf 954846690329395224) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 8633995060882726027318) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 7305586270103599759372) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552835717) (lf 819738698689216523) (lf 112711552835717) (lf 112711552835717)) (node (lf 8412526040113556504708) (lf 837755299040804892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 1035930177333149754) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098538) (lf 1071957876316946452) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 945840594210685075) (lf 1053941275965161483) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 14027440332) (lf 1026938370838528086) (lf 14027440332) (lf 14027440332)) (node (lf 16577650871) (lf 118759605092378) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349911) (lf 8456503307) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307680279) (lf 7822257255745224917044) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441764505) (lf 8781325793804024987656) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227943) (lf 972886382303821862) (lf 3227943) (lf 3227943)))) (node (node (node (lf 873787397950718084) (lf 3441003) (lf 1071975471858434118) (lf 873787397950718084)) (node (lf 10625473221738958618640) (lf 1026904284635856920) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11880144581317376917571) (lf 8634058111277509328950) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 57731273252903) (lf 8560054939110678544396) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647199) (lf 837755296490422283) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 8412670146501176623132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576194228418) (lf 8634058123372137234508) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449960495) (lf 6493974572352735019030) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339658901) (lf 100064014286859) (lf 99516339658901) (lf 99516339658901)) (node (lf 792728653582860428) (lf 8633995055385167888428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1053962167626055770) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 828759099197227040) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576584) (lf 7526974227183351070744) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 918833288083767348) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 1044936280029069354) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (node (lf 11208532131) (lf 7895981168451274506268) (lf 11208532131) (lf 11208532131)) (node (lf 15369674885) (lf 918836585008037946) (lf 15369674885) (lf 15369674885)) (node (lf 128108608413863) (lf 1044953870201847820) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 918828891043889196) (lf 2214731789) (lf 2214731789)) (node (lf 15637717129) (lf 1035913683048071196) (lf 15637717129) (lf 15637717129)) (node (lf 5436465227) (lf 8412679184486756958292) (lf 5436465227) (lf 5436465227)) (node (lf 7449944145) (lf 891813891356016662) (lf 7449944145) (lf 7449944145))) (node (node (lf 30238247673875) (lf 1035940071326973963) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 963864886713696300) (lf 11879702699) (lf 11879702699)) (node (lf 14564368533) (lf 1053968764695822438) (lf 14564368533) (lf 14564368533)) (node (lf 3195149) (lf 999917875270238240) (lf 3195149) (lf 3195149))) (node (node (lf 981886983952629915) (lf 774702707247513624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 963869284760207412) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 972881982243979272) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 972886382974910512) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268844169) (lf 3473791) (lf 10268844169) (lf 10268844169)) (node (lf 11611185315) (lf 8633886960198017777692) (lf 11611185315) (lf 11611185315)) (node (lf 127008023109831) (lf 8634040099078023069754) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 7305649324896429572116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 94566456066059) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267569981440010) (lf 7822230229749414133804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1026937271729553492) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8560226081394077073430) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 1053959967663112203) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450157) (lf 1035922480349102124) (lf 1450157) (lf 1450157)) (node (lf 122610110881943) (lf 7453151213295266594824) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326231) (lf 8560226089090658467876) (lf 3326231) (lf 3326231))) (node (node (lf 87971467575444) (lf 837753100017549336) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564735) (lf 8634112153373526245428) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 1044943977549987910) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 972891881472655422) (lf 548899)) (node (lf 12819095707) (lf 954846691940007960) (lf 12819095707) (lf 12819095707)) (node (lf 1564857) (lf 8412670160794827784246) (lf 1564857) (lf 1564857)) (node (lf 195720049893474) (lf 828750301761896460) (lf 195720049893474) (lf 195720049893474))) (node (node (lf 918828891648401540) (lf 963853892201398296) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540203047) (lf 837755300651417628) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 8412670172889455689804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46731190542357) (lf 98964502642699) (lf 46731190542357) (lf 46731190542357)) (node (lf 3020251173) (lf 7822257251347178405932) (lf 3020251173) (lf 3020251173)) (node (lf 14027423888) (lf 117656200872022) (lf 14027423888) (lf 14027423888)) (node (lf 25233924214) (lf 7453376403172240179226) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954912905) (lf 125353386246244) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579116744491030) (lf 8412553066105004310580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311374647448) (lf 6051252706886319079432) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162411) (lf 8781587019075087368230) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8560226109981379395658) (lf 2483101701)) (node (lf 88521357631641) (lf 8634103130781108699160) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 1053942375477149750) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798918) (lf 909828289194442764) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 85768349646855) (lf 1302673) (lf 1302673)) (node (lf 15637733541) (lf 954848891365916700) (lf 15637733541) (lf 15637733541)) (node (lf 44535388921869) (lf 112158239883340) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 972865490508840982) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136316053) (lf 981886979388424203) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768634421388) (lf 8043735273822407524396) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134419) (lf 1053967664244621408) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 8633778871607937433624) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986675685179542) (lf 954862083492184116) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122060489179290) (lf 8781397851398063046664) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391803) (lf 8560181056392919564330) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 8486276978811053899804) (lf 15235080355) (lf 15235080355)) (node (lf 125358554235012) (lf 918836586618650682) (lf 125358554235012) (lf 125358554235012)) (node (lf 135805726941383) (lf 7674521155976508391444) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 981879282806915083) (lf 3288473609) (lf 3288473609)) (node (lf 15637880969) (lf 8486529180390187106332) (lf 15637880969) (lf 15637880969)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (node (lf 202317522337872) (lf 999900282413105174) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 84022336846697872777953286) (lf 112158642372619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 8634058105779951190060) (lf 11745452199) (lf 11745452199)) (node (lf 52232641470487) (lf 5903588682303826657288) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 7896017195049270280216) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834533905444192282) (lf 8634058110177997701172) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245099679) (lf 8560181037701221892104) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457353) (lf 999917876343980080) (lf 3457353) (lf 3457353)))) (node (node (node (lf 352267) (lf 112159246352395) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 8412697184591615311930) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121032807) (lf 7674593213570546450452) (lf 8121032807) (lf 8121032807))) (node (node (lf 1204243) (lf 918833285130780683) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 8412526040109193527340) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 1053958869493825620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1071975468637208598) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 1053962166686400523) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 94566456688684) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 8559955857719852957704) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244315) (lf 7305703377987562766374) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 837753101628162072) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 1053941277307781172) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778806307) (lf 6272559594774731063308) (lf 6778806307) (lf 6778806307)) (node (lf 3424599) (lf 1044946176573243466) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 7674755370644922777670) (lf 1335429)) (node (lf 14966841503) (lf 8412679151501408124952) (lf 14966841503) (lf 14966841503)) (node (lf 12416589985) (lf 954863185017077814) (lf 12416589985) (lf 12416589985)) (node (lf 195720049893412) (lf 972867688861040652) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 139271) (lf 1035911486239457304) (lf 139271) (lf 139271)) (node (lf 88859811120685952352403462) (lf 918820092333621276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 954875279644983372) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857656139946) (lf 972891878654083092) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83418980732527781374738436) (lf 954863182198259719) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941055082509) (lf 8412553061706957799468) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 119854821277786) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563640414) (lf 8781587012478017601562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007061) (lf 126451891093515) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437512784544503480342) (lf 837768495193604148) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909905995) (lf 7305631303900850290696) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309867) (lf 8781695105466144456742) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 8560289163674697580624) (lf 9463472261)) (node (lf 10805813401) (lf 1035911485635477528) (lf 10805813401) (lf 10805813401)) (node (lf 14161633475) (lf 1026920779055136822) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 1044936278015803404) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 1053928081825431563) (lf 1433735) (lf 1433735)) (node (lf 12416508041) (lf 963856090620674076) (lf 12416508041) (lf 12416508041)) (node (lf 182524098199564) (lf 1026932873683042380) (lf 182524098199564) (lf 182524098199564)) (node (lf 131407411994831) (lf 7674584207470803320854) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 102262634921995) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228259887) (lf 8634031084182186917932) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 128650914381920) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 1044936279357980704) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 6715389545532692463640) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107974297) (lf 954862085102796852) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 972874285662470152) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 909828291610361904) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 29140078338083) (lf 6862999529118679597084) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912794691) (lf 8412670162993851039802) (lf 6912794691) (lf 6912794691)) (node (lf 9076870068535266394310) (lf 7305604288900155785236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 1026915279751708679) (lf 5436219409) (lf 5436219409)) (node (lf 1044936279761125512) (lf 1035913684256079900) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731143) (lf 1026937269984690260) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7674737329858134196246) (lf 974947) (lf 974947))) (node (node (lf 100615582834835) (lf 116554675683339) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 1035922479141093420) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 5534689829625983565832) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326223) (lf 999900283352629284) (lf 3326223) (lf 3326223))) (node (node (lf 2214830101) (lf 8486313005409049673752) (lf 2214830101) (lf 2214830101)) (node (lf 104466155389082) (lf 1035926877187604532) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610177917086) (lf 8191291192222633558024) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260747) (lf 936853188446388286) (lf 3260747) (lf 3260747)))) (node (node (node (lf 80999653353768227677749252) (lf 702645106632753159) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 8412535038512355262492) (lf 15369347237) (lf 15369347237)) (node (lf 7047012361) (lf 1035930175722487866) (lf 7047012361) (lf 7047012361)) (node (lf 991337) (lf 828759098391920660) (lf 991337) (lf 991337))) (node (node (lf 3422740499) (lf 981883680853491723) (lf 3422740499) (lf 3422740499)) (node (lf 129204361715875) (lf 810742499382820908) (lf 129204361715875) (lf 129204361715875)) (node (lf 663631) (lf 8486484176279750525014) (lf 663631) (lf 663631)) (node (lf 8523800679) (lf 828753601236353050) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619751945) (lf 125353386082400) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 6124994647185017716744) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178785) (lf 936849888703545382) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 8043699234030272217112) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070564040734) (lf 837769592691966006) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181459491) (lf 7305577262904345001996) (lf 7181459491) (lf 7181459491)) (node (lf 3440987) (lf 1044949475108126800) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p40777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5e40ab51d58432470a8e9c02b003a115a8e8c105005d473e10780c8a39b057c0875075808a41d214dc0590535472e074807180ba01c2059c0df09a602ca3adc75b0165472602c83932271471e07991c589ca03228e1c0f32383139c0645155a2aa020a8dfc36d019146f603b9164a3770f141d94825909220928c0d1810465467e214919ea27344e405951b98686443a8dbc0f323691f1e3e387dd90c61f728dac34f019146ce0778244a27702cc89d8158a3630ea420851af98aa316435b8c52a35b01841a880c8a353080c03a91a8a3570e4c89051a981fa469e1c99164a34b00cc04151a38e8a1e6a88bd11701651d7e3af80b288031c74200418b8a9e062c2cd51a180aa05f40ac519f8d16126a3aac75501654446888829a9093219442486eaa33b094419b519b81ae442a8cbc055232d46661ea83faa32f00dc035519582fa035419e9120a327015489a512180aa451440487930532004c0039120a28b01543a4876d228944e689c829c87ff1c741ff47bd906e1ef28c8c0b3224b4494119518f8ed21dda398c01901661cc4394479f90121e7a8c6c05f043a15bc0b7518b84a20cca3e7c7c10f9d1dee404877aa2ab455405947578eae02ca8c4d169045d461e3a28750a30b14842df85a4a30716fc69d42eb80ee0baa3dbc8650f6d46063b487828f3b20dc3ce517f8dee45762e090fc865b0394196915ca2fb08fc0f74a15942a27845de811714dd285650a811502322aca50aca15023626da399c8090e6543de28e90f68e771cec3f9517b8dee1c528bcc86b0ffb21943fe485790b2215a3aec75d01651fb643287eca2ef1c042e18722a2eb085c20851738cde41aa433c86910ce43b28b8c4e9019145be27a85dea2a703848a95107816e441a3cbc8610f2d45b61268633053d45ae428878ea2d31e0c3a2c8510e89458602c9160a2cf05f4117516580ae02cc89d815ca2c703142085161806a01aa3a7c8630e9d457e82b8818a2bb0124049514980ee0164126914905da1e348adc8630f3144e689c878ea2b301648a4515783f2075c059808122ab1d54430874ca2a700fc04951518d562b828a7c03f008207ca8a6c6ab16e11cde3e780b30e6e1d7a3acc75901651f2642887c8a2971e4c40487cca293093414d51478852156c23350a38082428a8a2c06b000a055a8a1c07f06d21d3c8a0c8630f4944fe27180c8a27b44ec05947ab8f5602ca3b4c8510ed144ee3b4913990a21d623d5c75b213e055a39ac7350f551d964308764a26f015c01b80d502fa44d60359109816644243a05133906e1de288ed0a906d11e2e88e878aa26308040ab512f86ba0eda896c8610f151dd643187748f8b21843e2512b81661dd4398c8630ead1cae0db87750ef21cac39887570fbe02cc0058494a2531dfc118512781b6449a88bd1170eb9449e11780b3224b44243bf5123820605b23b5c76b106e1e42890c15700d6447e3b2911d90c21d0288dc7810ec3218c3b0511981b6442a88bc299222b1cd43c9511390d620b6432882ca2231e4c05987350eb9443e1268298a21b04240e8510b86d202cc3d1910990c21d52883c0470125210605b80b908211ce639c8840a20b03840385059a0b21c4a881c283215944062c3858921ff13c42ee505d8dee417287ec5070f6b19fc85b473d8e7a1ed287dc2570de543e61f38a54a1ef150c87ac7f30e2e1cee39d885c8e7f1cfc43350f3845217a2878c167076d43be37c86770e2543b637b87228f5f21943d7473f8e7e214c38b50eb818e1782874c6ab2079439e37b8716a1cb094c01750e38fde150a870c7030e451ece43487b2a1bf179c86ec7ed10ca203a86dc23d21b304c40f750d78a42169286ac52b0b1e04c42a850d388ca40ba868c1550735212e42586ea8fdf21643f750cf821a1bca3b9c73b0ee543363f587fb90d21fea865c7eb0feb21a43fa50c9805200ac30950c784b20d6c18350c58482021c0f850c38e1243060aa8562a17f0d6418250bd86ae0c1a85dc71f0dae42e64338869107542de38985178bce215c42c88108a1f143c05d8516a16b146c2a050b3803a00ac22950b187ba0f8412890af86b20c1a2bbc57d0aee043a83fc43920fd42b61e38384997732ec3368679198132ee65e8673197542ae6ee847b1ba542a63c588610f451ee643087b8a14f02ec0628244a14b018c239870b08e1428e02e80e9032e01c2850c7cb213f20dc3b5509d88e6426e320864b0de5426610985dea12f0304017425384a61bca2c2c70b0b0a018c2758472a12b018c2758470a12713b425950918346166a847c4f501914236083853ca117084c2ed45eb8b8217aa844c0e9041e0634122508781d201740d08070a10b066c2cd508389ce1452840c3550d9541fe27584ac8b17162c3778584a0fb161c2c2870b20f541ce2199072a0f713942eec063086211ca2ecc5dd018a176283cc4e50a2941de10984e70bbd41d602e80ed00e141ce26184e3095941c62728470851b0a3413c802ea0df0954182506d89221a42835c7150c3241a642a881b90ca206a833c6ef042a085c1da5065809e07d2831c4910b51418632d904ea0bf041c08681eea0bb1c5482dc72120b3214c82bc86910cd415637d8716a0a71bf438b50518a5e14c4017504f84aa0d5c157504d8b7e14842d1504b8a02411a824c5030a0e32da823c4650905) (ReplayFast.packedGroup 6 0x1ce434185070dae1a9c34e84c70986392a96fc7ed1036185c3728540a5b717242d552ad8a3625d63f6854092c3260c03c92c110aa1ff403a87e325b6258493f897510a6415c41687ed134201dc2a085190dca4b7c4a792cf25594b8604881c503e54b3e37b8603094a16cc967869ca5bf4b0442a87e325bb01e403984bea5b701e403984492516253a96cc7e3101d4b5e0b3870f0b194b5638783b4a5a7170c2f452d185060e2a967c6a70b7a1c7a966c52b0aa14b2e2de90eca5931c3c0b383b4a58f0bec1f046918d561a42962c6030d394b0e25285b2a583439c4d052bf901e179a95ec70f02ce163c2c352bb838a16d295cc433005d4ade303802ea56b17042d352b390ba1c5a871c07500f249fc28e90e30ffd4ac638992af90aa1fb42a452ad8d262672955c8550e2d4aa613d8388a54f181c302802ea54b13e42f352a38a5a16ca950c07900ee1a4294fc85720a54a7609e8388a5370bec34f52998c06189a94bc2fb07b54a563f38800a5270944183529180f201cc945528f80f201dc941528d90ae20ba945c50509794a268c292878ffe4a1642b8716a50717cc349528186fa0fc41eb527f8a3a16a28bac35907b245d23e6c0590f9a1f2488a8759001e0a6a93ec0e3019149ee2188470904b209431c5229845e48a403f52798096025293bc21301e24702850c0570ab6213c850815ca4eb1d943a6527383ba01fa938c33f07f549be304869ca4db0cfc935c75d0f260fea934c03f0129499e2ea92658a6616ca931c2150212072a930c0bb0172483430486c8a4bf07f48c4525d840e0e4c0ab520786860934903525b8396073c08685b28e671ccc14d511780ea01641a48203222d496604881f0a3cb18448f252578ca2195c37952558c5211da929c6130de510ee21e843b0de549468d28452a49f1394239524d904e1ffc2d1524b832a46323c5c249232e1e2c14c524989e211e2923c4d30ea94916218857320e1490e0c48140a48308740b651cf80be473a91fc0cd006601aa91ec3d5040606d291dc407019148e61a9821f238548de10f908ea46b03ac0385233870a052a918c10302e9479e10d805f23cd48be3148472a45b05bc0158470a45708c404092298e9e1e02913d1a508ad1f0e27a920c885f10bc3e1508f86c2423a912c6030d45488e3b18750a4431dac14e5169a2d208c290fc4310ad613c4238521d896a114a00cc159213e006290dc4e50a2148660718514a42f16e42f152158ad611c2909c43108a548460168454a40f45043a08797240d483e2ad815ca2531d54894520d86c21b2a905c12704e200ba904c1d30291481e18982eca40b0c3c04b520389e61772900c04300e147fe014816ea3fb086c8fdc10302d947e627980c8a3ef00a41c3828ea3eb189422b51f38e8a01aa8f8c1f903aa00d48c451db8c4a475e2188456a38f468c03551a9a23e01aa8d2c437086a1bca898c06b223e44c28d0c8150bcd467e19e919581a200ec18f9142a2db03c42885155a2aa05ba8abc17d2261455638783b2a29345ac14c40b381be02ca8a3c05923b51cae03c872aa28701cc8a1513980e64552888c059222144de02c9138a13b033c8ab486980c64272432c04100e1218e0fd91368b0b16142c3486180f2467a42cc3492351214602d916c909f13648a3484d83f6475a425c063238d211e0fd91a0908707ec8ca483980e6469241bc343229101ae02a806a836b01d40da429980b20a62041c07301050bb603b82ec836f01d40db41b980ea06e203fc07300fd125e03c849688cf016c233429f80b20a7a14ec0590539057602b815c82b3015c0ac415b80ae056a0abc05702ad125603c8494893301e424c408180e60202418c50509710bbe03b82ee893701e424d482790b2212a40ec859104d1fde42c87f68fab21643ea481790b220723f1c8650fc51e8643287a08e5b2144396478990a21e223b1c8510ec51d5643087548e4f218439347db90c21f6a40ac8171029200e40b88028ff3205c3fc47f3902e1fca3f4c8170fd11f6640b87d8885f210c217482b908620c2414c84310511f9e42187e68faf210c3eb481f9086207a397c8690e5d208e434882a901721a441147c18f82202a404c8091071201e41b88068f0b20dc3c2472990c61ca23c3c8630f0d1bae42786ea8f872134375472f908e1baa217c7c3085d006639780188e5b1cb400c47298e520062393c7270031462606a8055231147be1ea8203068a0fea8dcc059237144c607e8057226141c60319070a3db03b483c51eb81e2420a830c06120c10abe03082ae88e7018c239416d80be05b20b9c05f02e505d602f817482e3017c0b8416f80be05ba23ac06308e911de031847688e3018c2385095887242528f4c045210d413e030904ea3cf0d848b8418f80be083c0c7816ca31346240355123841e017c0c29122a3cb183c01751618992144a8a0c0d722c11e668a08798a20b00fc02e9104a24b189422a40b38166179489251e3804600ac239477980ea1de28f0c213048911e60318478a33303c428a510f8ed21eea3bcc1b90ef20bba3dfc5df0bc21e7629985b88ef31e743bc479390121efa3c7c34900b2080c8cc878f221d1dee3bd87928f1f1e3c42887baa3bf081c89051dd8b862d123f0c7c10fc1476e88782e72239476603980d1063e00ec03f473380321ccc3c951d781f2)) (q (ReplayFast.packedGroup 6 0x66ca1c54538a2a3fa2a26c507018202d4a2685151ff55136a29944d2871514e2a78590a89b141c013801b0b1e513423f94031ffa3ffca28c56d0aca115ca27c6210de547d6013801b23e9513603194031fd1512e2d981cc9b8b07746e24efb818202f42f04e159c2a3bec0ed8e189c2b07740ea8e14a8931c64a14c73b21694c8e031805f1d6605ec7334f478182017c02e858f285206a44b090989cf718542a980631e8e39ec187932300c61d043a187650f0e0564002801301f209ac7374e7b80c639ec3a09323a32e4c8c7374e7b80c6014c012876502b2056c00680f901fa0e4c3aa8e5f1d220d0c9868e7a9e8f068c03181fb1e8e15b42b286f2a88f1bdc38f54458bde185aa21c4a50d3951061c9834922791cde39b8466a87f09249fe543d8b1e1782a1dc19f2873153c2cd5437885212529b6c20126d9265e0298393069221d489e491191d224441328996a44705e42f44dc58102488c08f487780ba01cc03c88771ab2131c6e25435a27621e42c78872a867141c491543180c601746bb847b1ad950be031805f00ba363423d8d86a85b018c02e8da708f6367a732c05f00ba3992398c151029e1cc2a15c1190a9150a6031805d1bca11f4815542780c6017c23e8ee102fa3d1214bd1970e820a5c3aa542580c6017c2958588a84701746f25421818202d428a90389ccb394c7328d6900be0174a0fc1791b05399602f8e5300ba3672729ce6502fa05fc7294e659cca05ec758541d853e1dac0ae541b9b1205e46b8541982f63b4aa0bc72323434684438541582fa05fc72b5413a8122272a08c4910979503e72b817d1ae15036031805f00ba3b3c6e1817d1e6d502e02f805d1da6371c0be8f38a813018c03094078c021992a02d3bd257d500e06080b50a29432e28d94012196430aa00c11925e54ffe34c869b0cbd49c60fe9270a7fb0cf488853fb84924fe61a5829aa7ef425c23953f589e611ca9f9c6bf0c12197a8d8c35d23614fc605d80b90d994fbe26393ed886612b29f5c0fb03b606da9f4c34101a21d629f3c5a103711006105834d08014f9610080fd02b94f8e02b82090eb94f8607181e701254f7e05a8433009e00ba0c2c18502dd4f761a1829ea7b7013c22a53d983d2052a9ebc20702b94f5624e9266a7a720ac4004a11a7a628444d98119155d284608a811b14214f4e4ee8a6b022e2ee29e8c8551036185a9e7c6f90e254f3629593cb8e1e1bca9e4c6e707054f1e2f98616a78b0efc1c353c38cfa185a9e0c21126514efe2e093bf0dca1b8434691130e3d4efe2e0930527614ef633d92dea7771b9430e53b983e207bc0238096a76f1fa441049918c4e01444c853b58e1e160a9d9c49f0995392e35585f31c961a329d8c5c10b454ebe2f9881910461a329d6c6a90bf21a329d5c0910665026e025809aa7530d8c36c53a79ee63df43458f86a74b205c41f53a38f5e0e0a9d0c1110a854e7e28186d6a73b415c39046eb8dd64e6e3f98540a7331fd486153978d4e1c8272ece651cba075c6fd539587e241729c9c5f30c314e4624885a2a71f14742a150d18e1243429c6c4910d254e2e29685b8a71318fc379485f8dfa217a39ec73d0735217e1cd87170e7b1cf442f53878fe6217482953858b8216929c1c82710d94e067458f0f03b638ea9bfd11f02ad4df60258096a6f71b7c3728560a203059c2959100a6f3096437953778de609641f053758b7e4dce3fe880f0bd14dc603b833b0eb91f1e26b842908ce1f1c24d472780b20924393536f89b610a43198466a6db03f489d536b933e12ca9b4c07909b21d529b3c34904161d629b2c0d101b6355a9b1c24904d14d861e4813307154d7e10b83d903954d7637f8720a6b703bc9acc21101914d5e0779355842603229a9c4f308ed4d461a78327269f0944182534d883e10547e5534b80564c6c8288142a69338fc01c8e8c90cf219c42953478a3a16929a2c6790c3e4d0e83487148af714d42bd843d0de51b8e02f86e2a68314cc95d533f8be6187299ec6d926771ce442d53398fde20ba99bd1790b491b8e031858a873f03c40718e02872f0e5c371839ea66b00cc25b8080a66701340a353318cb60aba997d1f30ea14cb68c3807ea65746a40ac532986b20322993c0f901fa37ba992c7290e854c8e01a806aa277015c89d51a3a3460baa990c315263f0934175531d80a200ba98dc60b26331c343795317817602e4364531586e60224199479986760da43cc82eaa6270cec125831105d94c4610a810902e94c3e2b584f108ed4b0627592c0a27b07ec89e815aa61b0f6485f530b8d1e4c261f7930785ca0f6a982c80310e2200441586ab0d1a1b7c38f530388060f6a980c09103e94bfe27a9080a5fb415c38f52fb973e0fa459352f987d22c7297bc50721754bd62f88618a5e7146c2a152f18c72202c40c52eb8a364baa977c5c322ee17a4976c81510e14bae8bb854325d31fbc43652e784f60e12972c12f25c904de09b92e587920e1a4cfc5330b69052e08281ca828b052c00e8144929f253c4cf52e38d561c82960c43908e5392e30b8459902e20ba228c451004211624d0c4c50a1d267602584c7132310cc22949838b8217a24b0c52d0aa1253e4a788552581253e4b08991105a253c947899c929f25844c886790fc6206c4d086f700f201cc4c188310c2e1c4c4a785ef10b6) (q (ReplayFast.packedGroup 6 0x257474c819908be13748168dbf1bba362c6d980df067a156c43c82cd27c636b488a824905320e4c6e784152201117e031805d1ba506664ae845f00c6240c6b5805f20463f3c77084d3067a0b347b481991e8a179443d886288bf25742de86e300c2017c26e8f5908fe11f47c98eeb1fa60b34104855b01ae508c7b6887902ee019c12493fd08be18c2a11c4dd00a608242ad88792843035c19e875522761d04002806aa6f710b482e5325a67645ea74cc063264a3a6423e8e9ea64b01746b952fd818202d4210851512bb018c4ae92099fd6456623e8ffaa05b3d6481651018b7a1b8c02f805d1b4a37746c5902f8bca156c4b64e7b86c60b4c8168f591cf540b6031805d2156379a7acc47d08fe40ea7a3c24d22213bee1a191589d271c3c880483981ae018c0308f571c4600dc18f932f107139ee031890305a63f3a730c207235525fe433917a92bb01746e446678f0e1e9231ac33d04920c7c89c808308c61d448b5829a8acb009c00d84570c2a0354031806100be008c23e84811d9e3fbc7bd81fb23ea3d6401b8249232e1d0c3a387870f0a09b4118837f2411149679c847d1e6d097e33389890a4a260433b86350df21c4c42a87ed04be153c2a4895c8a4b18d42928667131221ec12f80c1016a018c030805f00ba014c013801b0aca25fc335943b0a9e518c6c18591210a166c22b85530e1636740bb86210a2a19a46e3850b0d4e13446bad44120ba26324bfc56513120174a1d867f1b95159606080b508fa11fc2b2943b0a2a3ffa2b2c0270036153c2b246358a4a199c06080bd12fe35d423e847f0c6a260473085e1284118d6030863528063e4a6bac97f0cce262402e8d751cf6260433b8de69cf7030405e8e610bc2508a6bac97f0a4a199c06080bd00c201743358de51b6618d44c08e610bc118d64c486350c661c4c42992fd131925fe333898912ba01746ba8063280642ac4bf4d758cce2624292847f12ba25fe95787188a4b199c4c4825f00c601742928d751cf6153c2248d6b12fe19f48168dd31fd60b347b482d31f9e0664a138946833302f405a8063033209140e981eb233e391273dc4f9018202fc031805d004e006c22b8e7b1ba63fac481868105a63f3c36986cb205d39ee013801b08ae21ec031806100be0174029943b0b2242146e1940d1ef63b3c2a98f3701b212040fd8fef23ea3d648cb87410d021d944c0815b09fe0a5a6bac25f2806018c7f4943b2045251e1e688988a4b030405a8511004e006c229854f08aa251c031805d1ba614944814d6b80c601847c74903a046120481645258cd61a044c085030df21c5442d87390dae1ac44c6425f8cce018c12f94031d2e149428189468a4b097c031805d1ada3a1402f8e550cce149444c817d0e63108c73345258cce097c031805d1ada500c74b84811d0a262443d80d900c239d402981770e623d1c224896d0a4a25fa398c17700c601746b684811d363a6406c805f1caa018473a8027003616448fa84570c4213fc73d45258df61c4c42a885310361fd49bd85610c36148c292803704924c948cb425f84be199ca01847d00c2017c72b8e891cee0f3444c817d1cd210541e08e930726248a2b2c68108ad098e88f884684bf017406080b504be50c4a33425f8cce01746ba8efb04be009c00d94031ae23d1ca288d7284bf154c02e8d730aca15b402e805f1abe35a4029887b11322624a018d712862134423d94251ad651ac3ae873528d2117c1698d67059a358c43d805307820f1c1b489231206097c1318730a8d321eca348980a8d7017406e80df1ac2107c6b34d6b80be01746af820703f635ac20a8d60a8d301740308d6500be357c029842d271235e2a12c05d00c2359419e82d31acd10b6319834b0eb21f242338015085a10ac8b2839507221c4c39788529df7017477d8d748ccf030405a805d0a0e199ca1294678a2a35c2a09c8a30e2e43bc38c86f5113e19ac33e9412a8cb1804313546380c201746d9943b1b5d509606080b50cce1454a12544d8e32122c3ecc7d910b95096283805d1bba0174283943b1b8d18c619e80530eae1d749fe8729222a18d431880ff02020a64397873110a61c4c45148e98b5e177a333d44d0cce50ec474509d80ea4272474c8e90cd6141c73e9424a8c31f743c6545f869246aaa12c8e90cce513428380c1016a14541668f6d05a63f4ca12945d879a228aa12c0611f260cf402f8eeb017a02d40bb817d1e9609140e981eb232a3922730c70b284923a6333944d0a0e030405a806311d250ec28a902291d35134333943b08fe030405a85070a2a40ea333c507018202d4474866708fe244628a8ea08ccf141c06080b500c62442331c6670dda198a488c5151d2d23a6a26850728063984474891128b70b3473849118cd651640308e77006e017c19e945b1cfa0f1c488545b81ae0c3c1b487a708461d14734941500d523a60308e770c2a11243128e71006e0924474830f04d61e243d382d31d06035c19e836891d319ac05a801b012e380c474831f28b30b4c74148e991d239f628b87189cc3500c74f80611cee017c72b8027003600942cd85912122115c8fa81770aa639a430a8e7101aa07ec01b919704921d043a187650f0e0b4c0ad884704d63a0c1c980fd061e0c447498e61261a39f2a2bc0332269513628380c1016a513428a8e88a8ab) (ReplayFast.packedGroup 6 0x14fc2c8442f81aa01aa1c8d4030aba00540bf80d5017a02d4031806100be008c00d81d303ba07541c88f8d1dbe390c78c81fb0126072c18783cf085e0cb41948f671f6a465c1248343234510be01180bd03960f3c02f80631dbe01847c68fcd1b7245048d5874120221e5c9af931f1f690e4600a81dd03a615740bf80d500c602d4030805f003612046bc83911d9e3b0c7078ee501260c3c1698ecb1b7245041cac7490e6a0da21c8c02303a602f400a855d090235e40e581dd00c602d4030801b07223dec7118f91012a024c16984c71eee3e2c03c84cf072a358c1ec8f571f120cfc431439585a60b34198439183f6005407c81d3004615742408d7903ba05fc06a803500c6014c6b78e351c8e0b4c7198db92282210c8d587410e860e541c88e410eca4d7c4238e2b00ee481c6b087550a46124c2fe842e9adf157400a80b5003602540498d93065a0ca46b7848100c6371426382d31b7a3dac7db80791ae9371626784c71b7b018c16990209b27364c05a801b1d09364e6dc80bd004607ec0e5817f01aa018c6de84ff1b2536f603b80791f660f648d5900e9b73018c011833d06920d0c7e5935f1f45364e0fd817f01aa00d402991349af307540e9817f01aa018c05a806100be014c00d8e151e023c247568f1b012a07ec2638f1705a601e42678f0722820cf48844d758686218a318c1fb0c611fe637d85610ff24aca6b7d4030aba00540bf811100c6017c02e8fe91adb069c6b5c5071131359601a91f29ab7461c8a0455d80ba018c02f8d87002a370c2ae84231b3e07ec07c817902b21da43c194031ba20374283823103a607746ad80dd00ba018c02f8d8703f603e40bc8159213e01846d880b500a6006c049830f1aca36e4194850709fe36f443d833d0eb5359606e805d00c6017c6c381fb01f205e40ac87690f061d9c8ad80611b6202f401180770686093489d82eb09fa0f3c11881cb03aa364a6afc1dd1abd358e05a801b0656024a6b0c077049a1ca26afc0cf0101265e0ee922a922300e40678dc48abb030405a851500ba018c6e88dc31222017c6c38dd30346367c6af85e50aba265c4c44d5f80c601742a980c1017a17846ea49978cfe1c4c3ec84869223154c02e80630b32374a453c62f067a036c3e684670022005c9fe487d80c60184385866490f34cec36b47318726210a318c17d0ba745a4035450b8e8201aa14ac31f0105097e42d87188333173c3e0876e81670e3489b406780a603540be88731146265c9bd88a6802b066406080b5004e006c059806708a6153c00a825f08fa11fc2888ea084bf0174013801b08a6153c06080b5286214446b840158332009c00d806708a6153c059801504be030405a805f00ba0a540bb858f034614442858d5f1ac240bc6b8450b80c2017c23e8e571cee508ca2c42958332166400d802700ce11543128199002a0174229854f0a9602cc12f85bd018202fc05a806300be1634288870b08421b2c14a8d711ace1b4c6bc429589ba018402f847d1cae39dc7388e831d46082412480d7067a18cc43e911080cf00540cc943b0a1602cc12f805f00ce156ca018e5680cf142c12f80b309ba0054030805f0ba611fc39894031cae39dc10488791c06131c74e842905a63a0c03c833d01ae11fc02994210eb205dc03387c90c62119c009829522c921e6a0184b528b2033401980611cee014c31a945a8e63030405a89108ba7017406080b528cd142e12f80b309ba00540cc805f00ba11f423d8d5f1aee156c39884490a1617948488d608a17017443c86251ac6142c2e9487980e601e46aa84c71add174e02e80611aca0924a12805f1abe0824029875f0f82174c88880c1017e017431486b10d9635e2398c0b308fa005423d805d1aee509412f805f1abe156c10480611aca137428586830c520b343e68d6308ce09240089110816700540cc825f00c6500c43c8e970166179439840b380c601746b684811d363a0402f8e550412134c06c80611cea014c0598d6b0eb245ac6ba86830c520b3414d82491cdd35d63128e6f0492218c14c8e670726105474840b380c601746b684811d363a04269805f1caa009c00d8e5f1cce02cc22a862510f6218c73740b380c6017c72a805d1ada05f4740820901b216f402980b31bfe131c74a85b326d214b43a091f5232e39ba059c06300be395402e8d6d02fa3a04104805300e602cc6ba4e5f8b3a018c02e8d6d09023a6c740805f1caa082426980d900a6068c72f875f0f82173c2a985989d33092414c4e5f816a018c00d807300f201d46ff8e951cbe079c742c4c701293a0603080631cea0cf46bac2d31d0135ae060806300e601e46ff93ef1d2921e600a943b03311f1635886368acb1cec38c442d80c6017c37886ed0b190a5e3ec8482802b500c0cc806300ba00542a78d691d0a11f4744401580ba066412f806100be014c2b284dd085a3a246e38ed31efe11fc104855b1ffe47d48428f5b28163ce401b80d500d61d043e2876502b6211c0068015052e119a216c25f0aca01740cc847d08f635a48428d9d01ba179402e90851b3a017c6c1855b0412009c00d8453096a21dc26e805d00be360c0308daf00a6166c4c48177085a35d22b2c19904be018c7428fe9210a3cdc2f2805d00c6370ca0685651e6d117e39d85408333097c2de86e300c2017c02e92fd2806)))) (q (q (ReplayFast.packedGroup 6 0x54088805f035235ac6ee4293822601a4a01801501f209b402e8ddd09a2018402e8db300a6107c20a8dbf1b9e0cf406f8393040e1eac43983c310e909b602e801502f236940dac42302270054089805d00d2017c0da8d8308fa500ca0c41b580ba044c00a817b2806371c030805d022600540bd8daf0222399402f841d076237041c9943282270174089801500be360c07c940312ba371c03484d104da08242ad82931b7610940da429380ba017c6c180611b5e009c00d833d01be44eca1a921d10ed09b6089805d00d2500c6e3847b00c2017c28389890526248c1d883ef04d90a4e4c4805d00be360c0308daf072609b64bf898c836b044c02e94031b8e005402f81111ad9068e06080b522c1044e0d180d501ae0334034847d036a3f0471881131e5d06d606080b50a2a018c0d180d5084a14920d1c015006a01ac3a0876500d211f400a806100be068ca018ed31efe03e492e841d1fbd068e0da805d002a044402f81a710e61d043b2874300d211f401a806100a63ce47698f7f109a07ec07c815908ba11840d18728836b017400a811100be069c3a1874f00d211f401a80c1016a144444c84b5099209b40da85bd0a2e504a136ceb11abe38320dac05d002a044402f81a710e61d043b2806901f206d479e82358412156c0ac41b5802a03e43a087650e8600d4034806100a6211c42681fb08ba156c23087291f06068e149875480d315740318069018202d40d18fef0902514a0d1c55d00d2018c00a805f1d9e05eca018fe901b203e40308f7b00ba014c01281a31fda082426981b5046a3ef419e91410e821d5403b807300ea3e9471a8f0905b20cac986423580d2157400a805f00c63b3c0bd80f9046a500c7f480d903463fb410484d3083206d602f80631d9e01847bd805307623f741a4839310ea1eaa0d1c06900c608d402f8ecf28063fa40308f7b0a0e068c0da83ef07260ec449141b580c63ef420c8fdc8347157400a805f00c601a4767817b0346500c7f485071132018406080bd00ba0d8c16c943d23e9068e2ae806300d2500c9044069846a018c20f80691f9e01a411a80150aba068c0bd84150925068e031805f1dc1044e060921880d300542ae8235083e018c02f81a32806174c166811302f601a476f8ecb1d7a105476d84fb1c1e09b40da81e701f63ab227dc05f00c601840bd8ec3034600d405a805300e60c7c8cf81d3022a47849b18ee30f12134c9b341b580be018c0308ec3067a500c76f81a300a609b40f381b51d5a44cc03a820309fe1d6a136c0bd016a09120dac05f00c60184761833d018202fc029802503a6079c7568075040648f40db81b51d9216741e793ef060a3b7418784cf221501fe18f807e8227157400a8235083e018ca0185d3034600d402f863101b201ac3a0876504da044c76580f924ba4d32136c0632806174c166841f006a01847bb805f00c6018476180d9034621cc029806b0e8210547c4833f040e1d5427d84cf112620e42638f8a8227228c439866b006a018c02f833d22821d043a18765225a1e1c166878b0dfa1c4c42d8829082a2234124829b02263b6c07c87270bf61b4c31b4113a25a0cf4124829b10e6018c02f83930da618dc2fd85f10e4e09ac13680fb063e044c7568e0f03ce2202446c06300be3af47b280f924b91e2e1e0888c8c6300542ae823500c6500c2e981a3114619ac20f80611f1a3f34241833d01ae1f5c42d82cd0e263d9c37e878a8ba7107c2e9817b082a174c03180610c623e448138fd1202a0cf406c8e608c63018c03084811f1a3f34808833d01ae39822e9c06300be3b7c2408ee48927035c031806100be3b847c79013067a39821c8c2c50c4d08d62ae801500c608d479b83911e62174c249863100c6030405a84810a223d0a249c063092618c61698f488ba7018c02f8eb301f204449918035004e006c70c80cd0ba618c43a88081096a0b1479191970e861d8408f8d618a7e114a318c0631c32033408893231ac9174e0318e19019a017c75980611e520444991803503a638542e98f410bfb081ca2f45d3804602f40e583cf00c64d7c79685d306320b1479145d380c2018c794824d068603348e382ea87230054031805f046a3acc07c80611e5204442ae9323017a008c8a0833d0e821e5c3b2925d1e820e440e985d31c3238549af81cb1e5a0f3c99045d3802a157411a80630722074c088932300c23ca48a087490e6a0cf406b80b50036024c1878368892712042648f428723018c02f8eb301f2044499180611e5245043a0876524ba3d043a187870ec21d3c06b8035023e14fc1c88f4300c6009c00d8453096a13240408e18872301840318f2901ae02d4013801b004a12047a491f508a6115c79184b50c2a0924040826b1c320c3c18880931e5a4c340f74235802a1574031806100be03540bf94030722124c2e981fb1d863b7c765850722821d1c3c282348ba7157400a817f006a018c030805f0ba63e3476f8fcd01f245043a087430eca1d84423811f0aa614fc2c890228ba7157400a817f01aa00d428385d289270e442ae80d5002a00d4031805f0926141c2fe86311d9d17f624985070aba12041c8801501aa00d4318806300be0b4c772452383f64622249c3912806157400a80631fd2017c0318edf01f205fc06a80351cf601ac3a087430eca1d84423811f0aa6) (q (ReplayFast.packedGroup 6 0x2f3a723ce711c8d3b8e1b783369dc31fac82b8ec89dbf1a043134edd8d56417276dc73f22ed3b3e34886ab1d9b20ac43787209d97215c8bd4ec98d624d72762c20d01913b0e1f58aac9cdf015c89e4cd199ea33dc6788cd10ce639ba75fc85522f5116622c86189d7b141c4b64eb384fe189a758c8550e253ab637286929d470dbc2134e9d84fe0cda74ad28d0d213a4e33d93c69d2309541ab830c9d0b0f8c4d64e8384fa0cda740c371066d39ee73d8e7d87d60f8c5474e7b972a0f9c5344e778d6e434a73ace7507c60fac5444e7594c60f9c5c74e7187d60f8c54a4e6f8d62399e2e1878a9ccb0d6c3644e618dee1bf45c54e5fa2f6395e8298b8a9cab20544194e4797360f9c5374e4380a24492720c281241538d608191f69c6703448a141138cda044a029c66f00a501fe06d807e8e67033c39947c58dfe1f12715c07327d1389602c93669c47163c7494e198412428270ac0ed10c90a5601d82949c231aac9df4e0f840a4f9a6eac35326b5374e10985e09b8b00e49394dc18a424b6a6dec17f23e1218626b886090a30d1c428484f80b6213a2e9c2190ba51c9e10c87269abf00e46af4185841e06126ddc21b236136e633692f49b430d7c9984d99878e4b426cbc12f2789364e34b90c69b1f0d5c8374d759aea35fc04b4d8980920a3a6c2c433095d360e0c890a69aff007c0108d7d860e031c25745a98dca16a26bdc1c50b6d35e60e283e09aeb02e405d8307005a12ba6b7c4f51adb0d6c0644d6b8a0a179a4b7c07912de41344bb4d6587c60fa44664d6387d622fa39dd4010e7641526adc7e5102e1fbc2a4854107024eea6abc71910ae1f924cbc1c510e9263617980c893134ed489149818fd221124b6c6dd26761c624aec17f006a497a4a3c173246206c2491c4ef06b61a64363490389ea23a610f85de91b709349ee48cf957e0f9c63948a39fee40343458fae913f0fac1f68afc913b1c1437d87011aa12266387870d08e9225e33d86750cfe3512449c881215522361f08327216122166f388819eb2240a318c0330c6121f602e80e1211d21ee1248349053121de070926890eb14b42da48738de64694426c60d005d20e65f583e319111e2e37b90590e3d1e1e21890708d8b0f8420846c38c8e4fd231ac255217918c6066932d00d5174e27688e88527183c251869c84db093c157426b8d86031c36241b585f60cc2089c5f125ea1ac497840bda31e06e2034c04b0125019e022807080a71be42f893d10e29006e31993f8802b017c02e8067022601a400a801b084635ea00dc0c1016a145423e805f08463ad200ac05f00ce044c034801500c206d401a847d08fe05fc00d84b500a6500c7628eef1c220b4c6af8d5b1d99014e00d80c1016a145425a817f01aa11fc23e805f018202f403080531d8a3bbc26382d31dd23b3403c84d708520cf48a087410fb61d5424a81ff0b3a177c776401b82fe035423f847d006a017c06080b500c2009c00d85111d8a3bbc22a86150c4a0b4c75f8ecd0492465c3a1874f0f0e01fc13592051c2106d602e806700be01846bf811300d2500c6c4942f05a63604283887b01ba134406080bf0da6363c20b82cd1b0a1b2c6be81fd0c5250fa03fc1dd00fd068e0f3809480cf174c00a863100ce19ac0d181791146513413685d3002a068c0bc81fb01f200d406a85990aa64caa0d1c01500d2044c2e9863100ce06d40d18292885f14742a041a3818202d4030805d00a605ec6cc8da303460b4c6ab8d9b00724d9428884b50c69019e3188113002a019c217817b018202d402e84230f1510be2e980670c620a4e44c941305262172033c6310ba609b400a80f902f207ec2cc859b1146504c2a9885b02b21f5c84f874700ce112444e867d091600d42174067907200540bc826d0ba6504c42e881510b61f5c451859b0a9616642a981fb0c6201a406080b500c6018402f85110bce16f426e842d0b1a21f4387889f0cee122c0338f94907300540bc85d311311e7e39f871e8c63174c00a863102f235aa3c4c1df04611cce01c89968c6301a423e85d304da0054089805d0f3e108ca168d5705a6166c6cd80df0f12131c2248da100f210a4318806908fa01740308d99067a044ca16801501f200f4399478980ba01846cc833d016a009c00d8455012e1854312830f1b2e00f4124826b0f121e9c1b4473380ba01846cc80530d0618a416687331b2d1e7e00a80690226174c01c8839096a034c23e8423285a0b4c166805d1b3601846cc807b00a6365c19b879e8c6b18d4318483980d2044c23e84230036009c22a807b00ba50b431282d31b2e0cdc6cd831f11b61404467479f863e221431ac249067a0a5431a875102a24522399c2490e651e2e28a8da28e5316742ed439185a60e42393c5af039918c61668d968bf707ec06d913a8ba70f34089455d85d61e7c9b84525819e48a227dc07300f23892249c785045d117638c851d08bd09b622e826d002a05eca2e811288bb030405a851508b9118611185ec88bb0054136817b00d211fc23e811300c6017c22e858b0b7a39f44a3445d80d209b423e902d08fe005408880c1017a009c00d845d08ca156c2af90390e26176c42e8961102a115c2f386811301117600a826d02f601a423f847d0222017c02e896d112e1c640d4885d04460a4e40a85ec84db09b4149940300ba) (ReplayFast.packedGroup 6 0x140436b54c3988e2fdc8ae8bd6a9832e9c5f08be50d5645ec43cc50310f110b62ef842ca97f2f445e28ba717c22f94a11c491284552f605f8306a97742bc0f781f3003e090404b54b9842207ba8a4d1490cfe2f8a7d2cbf517b22ebc2488fa4a2932f445e28be117ca45245f150aba2f642aaa5bc02f296b070485754b38176176aa58cb59230a2d32a57c1f503de4df40e080b5005d52b62f28fd29e9f181c12d495d9bca25747a754ab869e0c1a88dc1e907b908c608f911b046126064c094a58a5a265c0e285b909da5292a54c6fd21f9529e5888505293b1aac381949ca92b1aac2829494a94b11246c254a38dee502c38b94a190a6415ca4fc6ab288d51c630386f29aaf12447084981a8e226049b293e708920fa45ad8b330a0a124433f8d570971526e33f8718a92f16fc863904ca8e32604a38949b277e11241f49496a93b468438f549ba7c651c64c0947129331aaca40530b8bf21adc985935ca92f38442488b30a92b4684a23541982625062330c70d055618043408660a9271bdc2e087b493034d8c4c09370a923100c1dc83b3078605ba4c0d40b1302523e1f48b62930311241f48b2d0d561244281867f0972260436b548d8b92511aa45d33d22f5522635886730dad521e3328661290b13cc2385483843e0f72a39c8e5091a51cca3e83e9166e2ce47088b42a903141c33f947f90f245eaa39c997089210cc25854238a42172498285a2a2c314848b048e591ca508a92ec40326061c3c92e546d822235f611181ee91cb51b447284331af92396a36940b07d22394a3981c51af2127486283dd080e4ca2a39c3e9091a51cc5b94d7d896235f46bc547d9af240cc6be547b99b251ec678547387d22cfc5ab901116e951b6a369472a4d34c0c2019268a8e751cc9f147f78ffe1fdc861547b8b823d9aa3cc7f70ffd51de0d9920a988f1bdc37e8c46a8eb0d048855473a81651c61f48b5722fe2dd2a37c1b31b81481ea11920714dd51b64cb94229e573ea479585e51f5933f62e08cfca8d71c3430686f2a8d317242e08d08a6474c8c57c546787da29caa31c70b0b31517631a83daa15f0f8485783dca8b717246815459913e29c2a29c96108664f6aa28c3e91495513630382730c4d510638586f2a87b0a94306825aa86b17043ff886d256a50ce7c890ec9aff1adc6bf911326b950c61f48b429cef2d0c59e8e77166950be1f48b40a85b0fa459b542787d22c1228bc51722f54d0e9a193c6a7374f1c9cd882094ab0fac52a542587d22d1aa11c3e907d62962a0cc23f03e9504e1f583ed15fd503608c8542a8170fa45b053f996ae0fa45eb53e997ee4f9e1f48b74a7c70fa45b953dd94ba4f461f48a72a79f21c49e2c6b70dfe1c7a9e0d2850fca12e29dfc3e916b14eee1f48b68a6f70ddc42492aaa6e30fa45a853698e2e4d9e42a881b24612d4e1f48b52a4130aac904536587d22dda9b1c3e916c94d6e1f48b5aa69b2c4c5a78155139d4ce60718092a663045c4f2532d95de0fb4531532b8b861c7a991c3ed14d94c861f68a6aa63f202c42951738be21be48b952fd86ee1c1c39752f18df22e1295bc627089a4ada819d1f5093a07146bc83dd06b2131c226830703e240cc01293c0a5b71c341db52d18b621bca959cb7324e70fa45fa5033810e07c481981f2a4d318d41d9525d8c6a0f041d9523d97f21adc5f852318cfa4f1a30ec4bf276e1872915c3e914b535fe2fc86b70d1935f66be8d7f1aea07140f881f3047e051a914c3e91499487653783e914b129561f48a54a43313bc064520b88060f72904c70d0765481e1f68afa9afb00a40158d7ca40b012404a51f7855619a275fd2df1d7d47d629d81c90b6947ce1f58aa0a3e310e427584aea3a309fc19851c787b6085c0e651b187d60f8c45751ab9ac6243a4c4c9890b15468e3858668a31f0dbc16d82dd079a01c28c3d0510aa210cc094802e9eaf34bc68a8d531eae353a8b4cbf517ee3fb45f751618b92168a8a4c6ab0b921e2a8a1c5510866474267ec5c319f9450637b9284a27b0f041d85125905e205c9e351098a0e17b2880c02900560c3406384b2a1a708fc98050cd87c63202863c7fd257d42f60158021028d3d5e3588f56a1574f3c5f950a180520742848c3770705423e0488f6aa0df097477150598a6a00ba822c11921ed3e967d28be2846f08dc0645033847a051a817c1bd03e140b61f38a66a02b13bc1ad9014a04309641288626a02b0c3401684b2a0231bdc9438f309d9719cc7b38ecb10d9403e33f87129fdb1ac47eec67320b93f461da8fcd842a04240e64fcba2ba2f827dec6e90a853ede33c86d89f6b13bc3644fb387d62b8a7d2cbd91c222fe27d1d3390a853e461f781b307b93e2e4168f89907a1b5a7bbc5070dad3dae1b78e9c9eaf17247ab4f678dfe1ac438f4f6587d62b727acc3eb15c90c9e170832705bd3d5e23290329d1f3a3c3698e889e8b0fac5594ccb8b82170c6654f41823604644dd4f378ffa4ec2798c51d27613cbe01788938a6e1bca442c89311093cb69d890cd0a8134162e48d049e53347c6848d3d0b921adc8224f239a66354468b84650b7e40aa78dd2df10a93c5e2e0897e9e13014422b4f079a7e17046974f01867e38ca4a3c947035d3bb633c906a9dd336e463f486790ce1c5a31bc4650c6d3b9635586790f1539c68bd87130df6))) (q (ReplayFast.packedGroup 6 0x1404808501b8a021244808c54109721f9c3f84f2d8dfa40ca292c98103a6408484683e90a4a2d645b98b3116ee14742488f2c8a4b0fa48088b0916562d6c37e85010e2e215442e87e30fda205426085490bce17b401c81190b8e1492808c3e92022406c5898b750dfa140424893c0a02314741f48b0316662cbc1bb86fd20221704942871710da215438f8687109142364c0902107d22d8c5b28b510dee40ce87a842ea0433e94a1683e916862ca45a0901b8dee17047eec5010f693b864c080bf07823b82794c1ef03e6038c04b4ee1a60618d490581c1037a100c1d983b10e1e05bc11f842716af0d3c5ab4e5f8a3a418a72bc50519a31aac36b4b57860e1b8e00f802d08a5117e3009318818314749c240bf8182431405f845f26824f542eb83dd080a159600a80c888bf030490589810dc619ac340845f07ba0fbc20e81ef02222d5c2b28bf117f23b842a44b5798864ac222fc6810cd6117c80d46e39e5242c4313445f8cd61a047ee8e56885b1c0c39040c1817e26040e281bd03821134216845f0c4e11141399097296e12cc2ef805f016a1b8c28a859b09960f34060445f8cd607140d980bf1302117c340925d16ae395c72f8bf917c62f645fa923d19a22e2272fce5f10aa216c3f68739085e2f6c5e88bd5185b141ca444b5796ae406c9df851d1859406e6798ce519b633e467a86ff0d6e170497b4b579fba310c38988550fda20b4217901b26b60fa4a4c8b56a0370f6c1728d1b1a3a34842fc86b70d1d3f76621871310a6415c7d29431293251ea7d2c3e91671395e5da8bbd177e2edc5e086ab0b821e2a616c5410fd60fa49b287fb16c64e145ac445f817e10b433581c513020fbc1ec8403082e106c22286250d02395c148845f22d230b45fc8b8917c62f6491e8cd18a0e1c0c2e090ba985b310c8558edd10b62fcc41486a90bf218e222fc40307b20fbc0e28cd108be15969df851d0ac9117e621871310a61ecc22f8f570a3a30b272bc25b05b20174a5b4cd1a85e310c389885320ae071400a8cd1296e096c1488e5728f633da2b2c5410fd60fa49b2905716e62c4438192e288bf117c38c45458aca151272bc71910a61ecc72b8f5786ee1bf41cc442d838206f40e286070c0a425c21694b6985b30b47f68c329e53181c8574cd199a2339c67086b719c533466738fdd19c1239668f851d19c903060f481e7034e0174a5f40bf817e07144c088e52906178406084cd09ce127427884f507ba16e4222844d0a7600bc2c883e1048e18d49058417083a106c0ba8cd09e4745dc8708c249caf3b7460f4cd19e1e3fec8038fc31daa3fac7c08f3b00ea080406e895d8c664ff2472d0331af50bf627685e0817f26042c888e5017e257420b82fc92bb11342228f2307b50bf62268e5712ba008c02e805f05f925762268445296e00a4a6640bf91ca26042c8844d088a02fc7918cd1295d23962ec89810b22074c31288e5229253047b8895d2006105c210945d1fae3e648cf911b1c9925768a494c10bb2074c75294af0846105c80d82d712b923964c0844511ca02fc7d2908d289d395e20e81e507b90bf60d78146817f113422280bf1e460bf420e83da85fb111422680bf1e46239417e8cd1882e0f6a17ec9810b2211342228cd105fa1bb472b86269e4740847914e57889a11140fa84c9220a09cca5b8063110914f681d8f510bca410a17ec98105fa52dc01194090a7a3d5a05fc8e50bb2113422289810c42189405f8423082e07bc0fa945d037a021c4ce84c91cae1c44322864b07b613dc0128f229caf260417e8f28817f189447289810b22113466880bf084a090420e807128ba0b6217ec0290a7a51c205fc9810c4a18842ec844d088a07bc72b81f5037a0704043899d09923d5c05f86450c96193427b8f29004b009412d82fd019102fea388873212e018403180bf0d9219a27abc71128e23ca600a94b69d5b170c8654cd1847e07bc98881aa91cb26042c8844d088a482c2019303037a0704172863529221bd438688991e4640843358ead078204440f481e511ca109c265836309f23342791d4bd296d3ab690581c108060f0482f823f084e0b540d84cd1a41606f40e093030c6a524438686f503663ab466885490fd61fcc3fd885d0e2639de1f494b099a309ac2c88cd107d239da756d20b037a0704981863529221c3413586f50bb2164475687131e523d5a756c85b0e721b72472c5d913021644246947311ca09ac2ec8ead0a921fc43f9882b10ba1c4c3488f229d5b3ca438988550fda20b47568544a99b09cc95b54bf84e652daa57c5d92292530480151df9daa3e046e48fc31d163f841a4839302f6035c8ef4c438dee1bf437c8c42a94b0fa44e74f298bb23ca46a1505fa416100c0de816f07613e9634087109caf417c29e4981889e111c2248981027a0e1c1c48279084652ba4c0d4a51302113c22384491f4a52fc2958e5708064c0c387863528e20ee402f94b6a97f3e94a5f94c10a0e179c40888570cfe39c2a65cbf70b822f5a86dc13121b64df40f954c7a30a16fc86350c3979627845c394c70a42430aa64c5f90d521a3aa63cbd70b7e2f2aa61c6650cbe0aa436454c197862f6c2df8bce9787170c2e08bc29caf19fca6094c3298e2f6c5d88aff1cae141424888550fc625b419084bca98f1aac8bd878b10b6170439c8ba5298b) (q (ReplayFast.packedGroup 6 0x4bae33c83168a8b35d418b93cf20be15146988c47256325e487b4545a0be17cc33c854518661bf47c8c45920d535d618b8d751afb50c45e04d7599ee417c60f86fd0cf22396a75845984ba42b218bc07d062e33b45b48d391a9a116469394f50b82352482f8c3d1f221fac9c7811107124bac8584459862e01f45b493cf29e90c5e18b8b6308b253b218bc459062e239457e8b730be62dcc5bb8d7516b214742e08d7d036603043ff880110061fbc41588710d264c2c4e68b6f24e62c4420183c30e1a5172939c3770e06209a6bed20b07ba2c441f783770e064e0c8704d75838a0f741f090b1215e0fbc31a8d75004b07141f08259005a0f7420393410a6617542dc8025218a12ba6bacb7727822d340888d7d25dd239618b84591aea49cc47285f325620fa490581b326060b945ec80c1100220ac9ccc6ab0d1d4ac647283e917122f642e092b125d706cc060880310e22d82958c5c107ba0fbc870886b1c831fb42174d7591ca49cc2f983e9038a0f8431a83dd07de42bc8588e4129764ac4088823f25d607c45e68d750f3939060e2920b17120f8412c82e507ba101c8628025093a35ec2de94ce91cb0fa45fc4459862e11649e788e5293a34fa22cc317279e417c22c8b77162239045ac505fa5ca52d482f4459862e4f3ca7e84591a5e3114720cf910fd639027c8c5c120ae1fec7c890e088b30c5c9e794fd08b242b485881b301821ffc3f78e41a71e25e608894fa88b30c5c9e794fd186253ec9728a2b215a044422c94e71a021fac2e1851b273111664bc86ab08b219b47208d2b0a6a182ca2054fd9aa634cc28e949ca9f70f1c1c354ef8a6a4c6a66dc5c1018245e48704317968253bc6728cf9296a4b949e78cdb062e307482fd30308060eec31a945d0e1e417a18bc5c119ea17cc5a0831707de0f6c17294cf8d562d84889d1130d1d0c5e2e086ab29960c5ca6754f98b7a146495d54f787d22ee2a7ac3e917d553ce06f8798a9e319e422c506987d22f622a2c51d0a8a0974834425f903e097a943d287268d15161c481110a89116622c883d103620b49c98317296d449689294b6a0d341a438c455d86761572a77c3e9177d53b61f48be2a9af0fa45db537b8dfa4deaa58c3e916994f8ea5885f327c552c61f494b11622535c3ff46bb8d7617a2a75c71320d341a49c954e98fea214aa73d2f3271e3402a3cd4790b494a5694a84b8a9cb0fa45ee539da73a20eaa2ed45d0765538e5a383e917894dc69b88bd0a9c32d941f48be4a9bf1c0429085c9266e1c8aa5ac029296953762e48ca0a9b71ff42d254d9811a07d2a6bc3770e12209aa6ac1b303dd2d4e5a98bd296d72dac1f48beca9a74c440b88029215d53468af9392a99f1704355872510d6206c99f4bc3a3ba0fa45e154cd97962ef4a36d2ef28da4baaa65d4b722261c929b9d3732099530e37085a4a97f06cc2d244598be61b64189831d08b252daa5ec67b1eed47762e091dc943717042e18a1a9d9b3b34a5bc5f30d1d4dde9bb90aea95f071495d85b929060bf2a53d3a50db950162839404a93b19ec9cd54998a0e19ec9de8f88a92b16fc8c29479a8f2158aa3ec4ed0bb551ee93f9473a7a61a328fcc06323f14e2e0e2938aa5b34b6425c5471892212e2a27c5bf0bd11fde29085bf0fee4612a17c5870b1213c42ef52b1803e00a4958542d8a0612e2a04c1ef03e2011c0a340bf8176178203ec0bf00fa4f3e0e283dd2162105c1c253c196ee4bac5a6505ba0b61c5a944c6fb2511387e190831d1c3d4efe0628510a74721142f35223a5e6488c2b1407da20601f29c3c5350de54e16355948a9f233e4406052858b821bdc94287ff10da50cc06052f787de0f7295fcb0301814ac60a38f28a2d314048a4d0df085d45063ff87ef085d446e2e18f66908b2054422501b9e52404602581f29fbb18d41d083da9607200c9e74981a74621aa05fc07d038a260405f8b031fba2f8c5d7850517ea2fe480d85bd241652745c44fdda022260403e81c5017e2c0c80d85bd24163f748658bb11716141437e87b49fbb482c5d68c471fb9404603e81c5202221b442b8b032416414c5c05011930201f45818be1203640445f24b03817e260403e81c52416406c2de8b03291e0fa45b98b31294e2dda5b0c6ab0e061c7a581c98100fa071480d85bd241602fc5b083e9165e2c0c37e871710a6217482b8815293e179c2828b3296072c0ca4a8b12965f311c7ee8b2ea1eb1bdc87e4b61930201f480d85bd07d22d945b090cba93e42ae8a0886ca11b1c2ca61503389da12ba80dc1c528fa16da808c5bd293d3cb6172868e9dc3522499d90ee8d7706cc6be469382324e3a292c3c32591147e1bb839a891f16f4a23431b879a06c203ec0bf0a4a26047708f2d00fa2ebc5df8bd917ea147480d407d8a4a02fc4c08ee11e5a1a4c8088b7f15e62f5c5ed8ba50a0223fc9c385410a9242d437286e90a3e40cc24786fd0e2e215442e87e3105a205426085e70bda01f418d85c70d1e1aec38e885f02f244ea819c4b9253e1f92808d0330a3a1404808842f09221fb4a6592bea0672dec5d886fd22b91a4e29280bf13023b847968ba1176a2ef4577850109224234372903310aa1f8c41684bd06361a4a846cbbd092240845e05033a0a62df2810c5c1218e4ec2796cb8117c62edc7968bd08a4b3b8405f8524a023) (ReplayFast.packedGroup 6 0x146c9b34c1791ca176403e82670a8a4b9446c859529a6305c67e8ef31cee438494f886c9cef0fbc1c983db0c6a3e6260bc6fd1a2233bc6948a3b0b7e1484911905491cb01f41338545038a0f741f793cf16d61bdc47283e91db62d22472cbb928da2f1a471d4f71675236660b8c2b250a30fa2cfd0531855151603e826716d21514a7a45298d5e4462293c443005d0c5e35585070cf642ea175c1b3026245f2133c2eb11c6502c73b925d062e23942f982eb19b2238c1f488d911ba2d445858b650dfa0ddc33e917b10aa214c40d882d10921ecc293852904ce167ca514e7791ca17cc175831719b2238ca5a8e772606482c1728635037a524437a870d1dda2d1c5a88b6516be172435b91130e3d3bb61f488e29cef17cc1f48b4716a22c2c290937a91cb238c175948e90e71c2c439484d8c16213218bc8e305d6502c47285f3062e238c1758e771dda3e941bf83e926e2147492e937b16153bb67d286f70e2e0dfc1f49371165e2d1a73bc8e305d64d8a472c025295e146418b82eb038a482c1f082e507ba0fbc2f988e326f639dc61d48e385d6238c47293e917c133660128eec921751ac01748e391c6242c37b82eb11ca2f8467193cf25623472472c8e312160bac47290c315e92dfe0e283dc91cb238c472890a965f1474581c5c926cd242e1758d410be6238c1758be5215a097433c8b7e91c70bac5f18545a7d20c5a175c90b0a8a2c0c1758cd90b823c8c1f488e321aa2cfc28e93672479238e1f488e311ce170437b89cb0e2e214c42e885726ce415c40a94350a4e43b438f85e70bd213541a680dd044a1d7c92e87e1092e12d45974f238b821bdc1f48b4b0a421e6a66cc2eb27ce242a175c54516063c8c175479ba6ce1c5a175c90b0a8a2c0c66c928707d2497447788ed0be62c4c97786fd20a6149c294885510a6206c41687b304ce167c87e42678be60f3c346928305ca0d1c1ed83ef1eae0934175879b22d61cb477d82670cde4bd2943c5f3121615145818cd907d22d3c29092ef28ee4a22861c6ab29e1243e86a89e4921715145818cd9250e430c9ad85c11216278486a8679177a45ec28e93669217170437b890b121e4f8c429885d10ae4d9c82b8815286a149c876871f0bd2179c267834d045a08943af87e125d54f8e829925d170d4d9e42a88530ffa415ca1985a4a6b733649438bf6a1872f2c5fb90c3047e19e48bd8ebf10aa2ef43fe813129aa4612861cbcb0df61c5c5e5859d10aa214c3fe87f5230a51dc861522390aa214c42e87ed0fea205491152878a8a2c0c791854516063364943925d241606cc9448bcea50f2c0c66c8b8b0dfa4da2791c5c11dc92c2643383ef07ba06cc94348678dee219a2a2c545004a33649fc854524ba2c225bfc25f0c312c262f98b7f0a8a009458183e91e462c225bfc54524ba33642a2802517ae17cc5818b7f1e47414c42a881b27852d5636b85c50b8e2d1619f80df22151cfe9b3917a8a8b2c0c66c85451dda1cfc5aa8b449ce30f049344b55a7f20fa48ee8ee4968b336458185451dda4d6c39fd4c117b62f5ca4f886d10ae19f4738454596063364a5a85451e461cfc5a29303241618d40de94910e1a4fe41f491dd27c62d525a2d3f90be60fa459b8b09168a146c9bd473fa96a53045eb873f2606482c31a81bd29221c345ea93e38d6e19bc3c5473f97ae1bdc5bf873f16c13c8e581854519b207141ee83e11e460fbc1f493e3169642ae8559176a7c70b941f781c51cef39dc91ec67922f53c8e0e282e507de1bdca6687171cef2154429882d20ae4a0c876848d0b7a16da581ccd9062e50c4581925d0a564d942e08e771e4606cc1f485c116e62c442f98703247a1704a674f2387ba0f849bb83ef05ca1bd4385872310d60fa44168b7316de1adca5b4e778a564d942e08bf517121c0c73b81b31e4648f617283db07de1c8c435886f0ffa1ce495a868b29793c8e2e094949cef2fd41ee83e126ee0fbc172870b247a532a581d4310b3a3364a5a8f232606482c31a81b3037a524438693650b822c0c9f188031ced4f8e43883e916e64f145b74b038b822fd45e68bf116064612791d43119b251e479181b327c617045e694df07de0f6c17294949e4717041ee83e107de0b94791886d292a0fa45b98b11169a17cc2909272a92b2fd45c485f3299d51e666c9364a7c752c42ce852127c54d969b28bf8a8633364a189069004b071485890af07c218d40125431862e33647769069a0d22d62776c52d295d33669f483170a8a336437b92851aea417c4728c2f20a621543f690ad078e09741c381110a861b9477653e9827a53ea9e0c271050200ba6bac6f7038a0f7485883ef0712044438b885510a61fb482b854329f243b266cc545062e4f3c82f8d7519b2258c4b28c1b0b82414c42a885310ba215c3fe9057102a50d487694470bd2179c1f783f707f2135406e83dd0eae06cc3ee85a50a4e4bae28284969aeb0c5c2a288e58cf21bdc4724545862e35d42a292eb2782482c0de81b3260618d420194b527d22d6c28e925d227a52445a7814d0dea52529f4d3c1241606f40d993030c6a100ca5a83e917b6147492e913d292253045e7814d0dea51e29e0d3e90be64f0433e83e917b614749cd53c196b6147497752eb8a8a35d40e283e1216242bc31a802527d252bc28c92eb27354bbe57f937b1625))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c33b923d159919de13f8ad322f619ac31386010cee2b3aab5c3c3047e109aab4c3bb070d559e1dd8384aacb037c269910aaa6f17cc40f882b2a6e18627c5cf8b0d19558e02892b8aac350a4873555f80be0f74084802eaabb206c3f6861f0a8f0e042a3555ba1ba1502aacc30105e60092aabc20d01e244faaaac20d0395554e32785dca38303b402e821f2381554607d81f9036d0c26184830504b21a72907c209241d553e34c8e649ca305fc0be8e50aa9b180c34f554b9f020e4c7f055498c124a6aaa3c48d0d3955162cc8550aa871a642575541879a06baa9fd33b0e2954f67bd855b1f0554ee0bd81791b4d54e637683b6aa6f52dc12e82e50661157606f855c82271bfc089407f807201fa9a5c1792a6d405634c901490fb087c43e429581a20a526e2c0cf1b8906160818184a4db00b49a547ab80ae1eaa8a3c1fd24d90ba61749146a29718cc9b7914b053954de0fd8da4aa6b1e443a3806b000e0a6a9b6c07526d954ce1b9836b019154c602790b302852e1e60183e3170d54be35386d6aa5b013c229552b81e245c2a94c25d0c3d4d5e1aa9356aa4f3a2c6e4817b1da9549619b833506d60c32a91c5c121c154860428e80aa3f030c06286c8aa3b3f0c7ae8e3b233e3e02a8dc1690b1252542c3551982d20edaa8bd043205611fc6f2551582be0edaa89c6ef021d544604384caa28300bc09081c10a6e450204bc0e1012d543e84381f48c0b189c30284529b0305fc0bc8d80aa1b0ae41dc550b8dda0ed2a84c60704e6541e151825aaa0b1dd43a146598cb21bca0cfc19f033a0b82a81c5b30b72499c10c80c8aa03138c28854ff8e1a1992a7ec52d0a620742a7cc60704ee189aa7bc20d03a14cce0fa81f1020a4ccaa0fc04f028d3406a348d011a3d4e1e01781c107b945060b0810e9e6307040874d138e1e4e1a44ec89d1a25394e5db842f17a136768a08f309ad3394c6ce941f1ad153c62328d1691271c2c44950a1a1420c12a76cfab1f860c5471d4fd783a207c27b8cf711c9a0c7c7eb54e78f3a16dca72c4e70bc1444e0e19112a79714cc9e554df869e0d5434f54d3869e0c129dfc0b7277d533e7ae8e3b063e3f0aa56c21502dd3cd6a568f3493030ddc4c054cd842a04240b64eb7842e0742735c3e907c62c7272cc3e507c62bfa6c5c3e318f135ce6c58e6b1ae605f472c4da581f205626c5cda51b1605fc75b4da582f205ec6d254bd881650baa5dc359061952d621f84aca9670edc1d994b1843605baa51c0b72965528617e85b88d9b0d84366549589e211ca9e9d3d316ed523e25592c4a2ab45541d854799fc251de801871d200d50d629d81c3286a51b681985b8a86b16cc2da84af0386425aa19c1bf0b6950c676a8dc91f863e044218f3a8e7b1bdc39e90e6a8430a340938386a817320c2e18c70a7f30edc9f3c10b0de54f8e7e18f5d06223eaa9e9cd5305ce324a9e7d2ef1ff94e8623d84811b854dde093802ea6c710bc5a8535d8aea15a43794b4f96ca2d6c2df8b4ea6b7139c288505b8dee416a3cfc6f70f3d4cde02c9420a48314042f64d018b863402665cccb2481334e2df8cd2a5df400438e8fdea5d71c3c44952d7a0a200bc0948550a57f16f43c552b18e4a4d7469585c11a7943c638790f0a53f319c1f18bc0a5270244265528782ce0ec2942c59b25ae1642920cccd0b92335250dca1b144a172450e4a23945a16fc511523b820e1bca2a2c6f70a8908de11e8236a44717048b451a3810a07c28bec5030979444e29d85b49a271be4689498193021c82013c2fb0c061a8c34f84ef1f12009a860c4ef27d9417e202923a9f4b06f41ef402787c20f6c0de81c5080a032401384ad08364eaa7c4c08506e60cca791c6ab2175238e47192e2921f243c5e74ef3a5260f6a776c5892482160a76dc1c50b7139de18f86309aeb0a8c1db4cd9886211d266bc5f30d19305e170920105b51e6e2e4879a9613310c389497987d22f02472c1551da9238e98494b691b34f041c2479b8a42430231bc6a90c6d167e40d8f888a8b1c043818c2484cf1c042e48521266e1c7a03ed3d320c50096133807d004a2d74a7293e904ce009403e8b5d29ca099c012807d19be151468c8d391a761bdc958454580fa099c0128d391a76337c5ae8d7529c9009603e8267004a2d9c2a293e900fa099c0128d491a9633ac2cf807d04ce00946a48d4b19d62d9c6ba85448b3f4a14692454587d22fa2012c07d04ce15140128cd90b3e2d4c5b585c12195167e9f480258f3649743cd80250a8a099c03e859f16d62d4c2e086f71612238a2cfc79b004a1514133807d11b223942cf85c12942414a2cfc07d04ce15143cd802511b2239466b859f10aa214c3f6882d20ae4c2c691870b182e06f44bc85bd0bbe13d427890e1018e0fbc1ed8635060e09648d14979a96a4b9403e879b004a099c66b85450b3e21543f688d911ca20b442990572616348c3858c17037a05b44bc85190b36161a4bcc07d0f3600941338cd70a8a167c42a87ed12f2150a60bd0b126ee0e2428c93a091cb151437e807d04ce1e6c0128cef256234a23cdd4b50a8a099c03e88e50f36417c981863516d633f490581bd29221c340d98b53182e4a241f48b48982f2ee495f8be68f37099c03e88e50a8a305c5b58cfd16a639dc37b8bb9178e146c3cd4e778dee0fa438b8b3b1692) (q (ReplayFast.packedGroup 6 0xb5c6fd563b8ae63812b1cc6cf0da2380c6fc835310954e263229388a56302140fa4ef98e421bdc9584e5d9df239723f5c7fb0fd558de2b885670de509b613682e2ac6b414c61f516781aa459a50ccf41143158ce2c086f2ac631c3c2c3562fac5e58c45268119148958c608a811715dd58be4e189a9023626f2a39c52128e558b60be815aac57011c0a45629809e0522b13c43308ad4cc61f0821707b526d64da8ab1023229b27a0cf41266229cab12c6970d89588e1f894168927124c3a956218a565102b0fc2ab05c1587637b92e2ac37037cad05473892251cc2d14dd98c5e3762b0cc1a500e1585e2a78456a49f4b0492784caac2b19f437d93429ca300ac29c85b91ca216ca725c4cb091a392ab06c23f02624c028cec091038606fc017960d233a4eaab09d60f2c230bdc1ed560f805e07241ee560d86d654cc24e85b32386132ab05c41d07b95826301802b05f64a6c91283e109de072425640e585f606d419a80e501292d1633d8b44ac0f15bc0d3560586c21a7ab01c4ef241958065198505141157fe0749200abfb16f496155fb893e1a72afcc0f904120562afbc5af211557d640d861eabe713049db861eabe3071490555ef87a61692af6c091141157ae06f8368abd30fa44e155e785f64c0a56ac32515a9579619e829aabc7132493c55e18be24bf2aefc2071b4906ae0778336835306a416b81aaabbb278c1328a3898c32ad408c8a70946b31841f18bba863708fc18d4a239436288c51a55db8e1a0ee2a68d4d125c55766304869eabaf202435e553786c654daaeac56b212916b621f85ad09653ac696f8eb0aba70bdc1f05211803e4842144c28928c957460748244ab9f4bac017535789ea4d5aa53d4a70c3d57362528d7a9d7f19f475f548389ea13b49374d878432520a31bc6750c6d199e02a805700b6361a134c0d70676092c01b831106d2199c1344f3381b2035479955cb867e46521cac395232d570e295870f02ce162285bc5c1288d08c637d85bf216d025e07c81fb046100fe01f8096a4874b340279242a57b14ac95e53918a424e42addd38f21ba17aa968d2d107c13be6ae18ef92b75572608281070b69571e33686b10dfe42eaae2c35b2a55570e0ee95baab831bbc1d955bf86b60c32a61c2ab05b51fee2e090570ff6530c38f55bd8576568aaddce1703aa384a77cc1db1df154fea9f86dc8f531e143d455b99b9205f476a55b780b6118c3aa55b58052050207ec0fd02b156ce91d8140ab631b0417f869eab5f4de418255ad842e0f6492d4e9b9d4211f474d55ab862a0cec1b455a9a6f242fa921c1032485569e0858174ab3f0074acf4e518432072a6c0c21d02e5359e7288d811acd5696028802f088e55caad1c3a9074a109aad0c24b06221e62acfc02b08a946060fd9180ab3b07ecacd9181a302055aacdc1791bf556664ed89d70b862792a56c1092959565e0208146ab2b05cc0b880b72b270074038559189d610e423c40118022563e00b9110a06710cc819558d89c213542f3558b8ce618f276fc6011dbd562627086bc873b015c02c839cab0f0dbc1985585a20a0b62ac1c4a50b71560635985c50e3d06260c4957f820605c2a00c7ed280155f62da85b909da417c1ee557b87d62bb2abcc3e3162955ce028828eaae300bc0918386aadf045c2a453958c1611b433253838de216d42dc844120654bbe9c187229f77173c0db877510093e46358867327293cb6355859f27252d162818aad8dae4e9430b4a7d98fa0fc461a4a5389a6082c5a248b9847619de2058426852f0a5c389432595a655cc1928acd14a619dc42990570dee2a3c45c872107de21544168a7d2ade189c3408aad159d39f61b781b4955b2154416885320ae1bdc39083ef288e16f442d87390fda005436b8503153e1124222844d155a10bc1ed930b15822b448fa8303005d29f62f7860307b63cb456848b9aade22e2529c325159a55cc5698a5320ba22e4141957094a70f3c1928acd07e229f42fb8e7d14d122e635586b115a22b3c45bc6031dbd17de1419566864b55cc56986f70cee214c82b885b0e72215441688b714a60fa453483c7064a511c3908fb70b7a0fbc1b184270bee2a3c9ca8a7d2ace1e8612e93448bef00541ed8387070a0f74172804d04e2041410694b7005e073456885390b5712ac2d9432595a61bdcab98a5307d229a47c883c70cee214c3d9905710b61ce442a87fd0f42206c45c80150d4e1aac35986b50d622b44567860924de1a7c1729579151e0e1c1c283030602013412e86190dca17dc2d587231f76100c53e83990736082488883670dba034c1924fbb878e0e143538fe507ba0b242138fbb2aae1b4c97745ab891a00541f7871d07ba06cc08285ab005e12ac560557987ca294a7c8c6e71f2122deab98ad30cee214c82b885b0e72215440d836f116e55d456881b5151e0f8c5349577878e4b9aabac6ab2a6d22de18786f7117222dc12e827b0c324e4c53485ef15a20f8c54782fb25364c0c3538a7d0dae511c3908fb704160fdcab2557395a655cc33e8accaae72b4c3358673159e1804313956f84fe0a0cab6d56d14a519de33b957315a645ecab78679159e519456655738cd645ec569557187c629a2ab7c67322f548f629b85888cef19dc529923d159a0a0cab6c3e914d148f691e8ad2a2bf3b248af8db88cef) (ReplayFast.packedGroup 6 0x382c01481f70d2e02b4703877d0a6e3cbc2bf810e8efb5a3c29d85e2815b37d41a18df70696382c34c8e010d0a0d246fe80ab07b237bc1e7833d1bf2028c0118dd51be246dc70180b1015a03dc01585e50b42383c3be87e10f82126c2e784290aa652146ff40ab9bea0cf46fc81f70672028c1a48dfd004603241a18df700520dcc85f40a3804637d48db8e03068637dc19e8df9069237f41a58e0b01460ce407b802903ee13d470380ab08221064186838d1be2104c34b85e527f20eb4ace8dec81570d2c70584ef1c0213cc6ff842909ea381c01191b71c060d0c6fb833d1bf20d246fe80b1015602a407b83cf07b237bc2d08e0f0eee1df43f0849b0d0a22346f982490e5a00dc9b5d6791aa946de1a58e0b03ee13a48db5215acda383a8e4c4ef0d2a4daa8c4c20b2c820e8c6fe51818696156c31996a8a2e305f40fd80f7000a4c9cb2991889cdf13541a6875889fb18bc16b8e0888730d548b8421d886213c4a0e84708423445446d41f783ee5b3c6fa96e51c0659948e48d552cc637c421c8e07043a087c10c8ded1bfa37bc9938349072601d410887ab09fa4602108c4391c0e47246aa82111bfe031405b817700e238140109214887347246aa80b7087205dc0334439adca380c8e48d552cc637c42f284d32cca5b3c6fa805903ee10e46f6821b042a37f46f7834900ea464221cd6e51c06134c8e48d552cc637c4b3282111bfe5b3c6fa80c526da085c6fe8349072610e431484772582154c70080791cdd4db68e48d552d9e37d49b6833d2cd54db66f796e51c06134c8e48d552cca08446ff80c5016e4db42a984711c0a37ec0109618a3935b947019665042237fcb678df5018a12047028e090bba49ec90f86290c8e154c2b98e071c1637b4b7396d906960a7c9b68dfd042e37ba21cd6cf1bea5b947019665087207dc1a491c888735b947019665042237fcb678df5018a01e403a80a91c0237bc21c8215042e37b46fe829f2cd3154c238566581b20374b324211adca380c108847d1aa908461088ded016e38140c9806684235b9470184d12d9e37d402c81f7042237c406e96690ab6381c10f82191bfa37bc9938349072601d43ac87ab22d605dc0be8d552d9e37d405b92012dd159a6b728e03042237c406e84d108fa3554b3b8dfd042e37bcb34936d08f65bac7045669ad9e37d419e8df92dca380c23e9668add70b5cacd5677adca380c1088df109a2037423e8d552d9e37d41a4829f0c5e59da108d6e51c061344b678df52cc6083410982111aaa37bc7038dfd01b2156c42c5669acd23552b73c4dd2dce37fab74c87b1be55b9e27084d91c16380421c86c2adcb031405b8514adc74de418656e181b6035cb32d6651be15b6eb2f8dfcadb35b7cb6d8e092db237ea92ad2551bfd5b7eb6e8e04adb707dc06280b72d8237d41a5862d2db637b40be8df1041a08446f78dfd00ea0e4c89b80d92dad5b6eb6d8e04adbb137c27084db1bfe381caea8e00adb711fc2408dff248a380ab6cc0c5016e0b4c6fc86d32daf145470156cfad6a5b3ab6ac6d11c115b4e15c8df8ad9f5b3cb68d64d1c115b3eb608e0b1aaa031406186cb0cb65b2ab66cd551bfa0cfc06a964f1be60e541888df720c25b2e23f8dfead835b0415cc2b91bf55b26b5d9192ad8f154cb62d27b1bfd5b0e03180c906a65b063688df8ad7f13cc23c56bd843605d2b5dc0372d15473e07791cead730b0c23d8e08ad6f0aec21356b5857e37ea8e5c04523955ace1698dfaa44348840ad56b18da6382ab57ce07283b15ac702429f840e015c1c9800f0eb245948b58013053d003e006800f28395ab603b824d27f95aae19c835106a637d46fe824d07265aa614f876b27c95a9e70580b909aa138470196a5a106381ab51d69704655a860fd81fd075337b41d48dfcad27192470480bb016e02e4b498d5501da5a0c70186d51bf15a4e32d9692ad3f11f4701569da8be5a6e6fd9699882637f2b4bc17702fa05b46f6569586760c441ca566f8aa6156cb3756939bfe1924b48c47f1c115a3e10f8699242d5a362098dfaad1737ec1598df2ad131a141865657acae37cab43c4e30a23130c288568580260a6ab41c05d01d60322b40c3cf2ca7074c0e5535783fa0cfc3aa44cf814a02bc26884cf09a613546ff8e011c0e382cac893572ca637e28dbc33d068637e48db8df6acff13a42f0518d8322463298ed1a5263959f6030919700d637cc018824f234a00bab3dcdfb074a37b2b3cc47b2cef58f4704567583263812b39c3111bed59c6b33839eacdf05d46f651c189ba4704703566d879e104220fc41f1bf559ae6fc966985a237eab33c47d2ccb3554b31d1e91c0959861d28dfa8b5b13b42d6565f874237eab2ed0951bfd596e02c875f22221f8400b849a9e8f01dc7a3565983ee07fc0fd8e071bda139c2b785e08a170a7489b912d0006142a0d2ce05034a37ea854d0a90539470626891c11c05595e1658dfaaca7084c27880630c8e3824b2992770192380c07484811aa9595620a8dfaaca7196c6fa833d0c520d6c6fb8077049a44448f58e03099e3804aea8e04aca359046fd564f856637eab26c2c11bf5592e10d9649ac8a05ccb23c56f1c0959166fd9625832a3812366c3612c4a1b32b20d6411be2063c0848def0406590e20a8dfcac8307e46f783cd299958fe00d8dfeac7b))) (q (ReplayFast.packedGroup 6 0x11e2113c57d08e102b601181f7044e03240568df1073e0eb470591cf0da637e2056c3ad1c164db405640b38afa41c2056c1091bde07e411385bb1bfe00ac91780ad1bea01640848def00ea028c01181f7044e0324065875b226616ec6ff85771c020eb470580b31bfa042c07b802b226e3d1c1c68df708220f3c0dc859d09661a6c37996390b02382432584788b7715dc70083ad1c16008c0fb82270192032c0598dfd015a37d402c81091bde01d408580a301ee00ac31984df2ce237c40fc875b0eba174489b87cd222244cc4048e071b060e3400b868508ce1af42e4966d037115de1d68e0b09b6008c0fb82270192032c0598dfd015a37d402c81091bde01d405180f70cba37fc2dd81690aee104470383cf040a44ac70745bb8cba37fc1d68e0b09b6123401181f7044e032406580b31bfa02b46fa81091bde042c05180f7005611e431485bb242e381a32ec3ad1c1602b46fa86330cb90eb611386cb03ee042408580b31bfa1de41d68e010c52495c32e8dfe875b1a5434c83ad0de51de611386c88cbb008c0fb82270192032c0598dfd015a37d40848def014603dc26b85bb1c0e17440fc85e3ace237c22e8c075226e0e34b2545bb80b201d410291370eb60e348999214875b0eb43624227815a37d4113865d1bee09342668059021237bc03a810b014603dc4468dff09e213ac2798e070b76380470582050b421a2c3af85e30ef21f842e88d9907c62f5a446d1c91c06007444651c9844e19746fb84cd017602cc6fe80ad1bea04246f780a309ca479c2738dff1c16381c31982051e8d089e0598dfd015a04240859665036e380c27384e30b76089c6aa80d701aa37e420c8df0844f37bcb328e0309c638042738e070b42139470596631be207b406d8df9044e0b543314227acc637c46fa96651c0613946ff8633158a089c0d28a288cbb02cc6fe865d1bf60e8cb20465d803a197427584e31bfe380c446c0bb08fa3554b3a80708cbb04246f78075014613340568df500b21d6c899875f0fc208ac05d80b31bfa03dc00e80291c02178c18683cf1c1e381c27884e71bfe380c23e8d552c96057c03845e39c02133403a80a300b21d7c3f08685258a17442d08e0709e2139c6ff8e030852140c24b45d1899a00ac00e8499096a1152115c4cd01ee00a427984f509de37fc7038e010b42383c214888c816702b46fa8059021237bc03a80a301ee00a41f78203016606dc2e891330bc6133427984f509de1d7c6ff8e071c021f842d08e0f08520f54115849a8bc7174489980b3036e04246f7820307de02b46fa80750216028c01481f7239218a492b8dff249237dc32e85e30d0a1a647038e0109ba1684b2d52498406028c07b802b049a0f547a38efb0372135c3c6859d1c02456c259868505dd178e32e86970d321bcc2dc857f0bc5472636580b29b0716d42594835ad7e4724b1948078afa5afa2e8c02b021602cc0848def040601d405180ad1bea01640db875b099a1e441f780290ba237fc26b8e010d9618a477d8df70d3219722e8d25727e906de01181f70196599406484e91c0502ce0848def04060fbc0568df5014603dc011802903ee382c05980cb2cca032470184e509ce138c6ff8e071c0218cc38e85a11c0a06dc41a87df2b122184115c6850cba37da0dbd6651c06139c70384e31c0216840529133100e06dc2e881d30456360c6f840b39c1604246f78203015a37d402c807501465864b2987590f9202cc2a9963b1bfe18cc6c0d58f08cd02ce0848def00ea028c10180ad1bea0164b29875d101200ac0598e071b0218cc23a8dfe9b031c7405195890d0a5672059d653005649246ff8dfb016658946c040b3815a37d431981091bde01d405182030165594e08484e109be136c7038dff1c0215dcac856199c1602b46fa8059021200ac31496190e165674b2984d509be380c8388dfeaca71a143148e0b1bde080c03a80a30eba202435e871d1c0e520c0fb85e0ab3b04246f7820307de02b46fa80a300525672b0cc6291c1604246f7820307de02b46fa810b014600a437986092b3b19746fb8f4726db042401584e109aa137c7038e031bfe15dc838465d87ba0c32056d661021600a415780ad1bfe0d1632a865d0de502b60858029055e04246f780a3068a5ad46aa936d015a081470384e72d3d4db606b8df9057a5a42446c49b079e5a22056c0ab2d6a355470584df00b601d4056888c868b008c0fb80c9068a3554b5c80ed1c050d1601181f70192032c0858029055e02ac70584df00b604246f78075014602b41a2888da26a11fc01b87c19c120adc6f94345804607dc06481f91be211f41cf40ad83ee05dc0b9870b0de6190cb4840a38672008c0fb80ad0f82382c01480a3111a0abc35f80c90c9238241a28dff08f64dae70180ed236f11fc6aa488d81460ae46fc833f2db50d1605680a3068a380444687c11c15223601580291b42196c34a91b68f831f04051434581462234b6d80ad014600ac1a683451c1637dc32d8697236f4bacb5f4dd5804603b48e2488d891a02b4051833900520abc6d0926e815b028c0568e0b0f830d04b6946599c1e3802056c0ad09d213cc7018dff0ca711f49b540ad81460ce401181f701925a4c36340ab8ca61962051c3391bea0d2c70580a30d9237d41a18df7069237f405583d90056008c00e80a30696) (q (ReplayFast.packedGroup 6 0xe7c6aa88431be108ae6fc96e1002e382c0568ded040201d40078dff014603dc0fb91650aa6156c70384f50bc1056611396e1002e382c0868df5015a37b41008075001e37fc02b80a3004600a40fb82c50eae21640ac86950eea1f742a9855b1bee0f3c703822b061a032434286991c0210a424d859d29450b160078dff015a37b401181f7099a13440648e0301da0e7c6aa87311be1089eb7080171c1604346fa80ad1bda08040078dff014603dc0fb836106b637f46fb839307aa089c0ac81b909ba16748b78e06802f04346fa80ad1bda08040078dff014618cc26f8017058a37e4b708777072617446fe42c5802e031c0078dff021a37d431980ad1bda080407b81f7069e0d4c6fb8dfd049a5aac1ea83932302154c4288e070f1a1dd439481b8802f003c6ff810d1bea18cc0568ded002e5b843b58df900370e4cb4d4017801e37fc26f810d1bea18cc0568ded040201d402b80a30eba1d7c88a87cf0eee0b146fc85770036355400b800708ce055489a42c5815a37b40868df51bf6003c6ff84df0402028c03a80570eba445431982c527f637ca3bbc00f1bfe137c0568ded0402028c03a810d1bea18cc89b476b801e37fc0568ded01ee008c0fb80cb2cca032470184e709c6381c70c8e008d7b14dca51410d821a5b4234ac0ad1bda01d410080a300ae49aa0acc0ad1bda01d410080a300ae1d743c991ee821b003c6ff8dfb057e46da007c10d001e37d432d864f1c165b04704400f801e02b46f6839302b219766fe8dfb03f616ee20a8df082b302b46f6800f072637f46fd81590827104c6fc4159815a37b40078dfb072637f40ac8d55021a18a405180f700565b8432e84f3082a37c40be9535213e16ea32ece0b0da23824086864b0c82382c015801d004600a43698e031e5e41c22e8c35306b237e46fb96e11e8d056600780ad1bda1a5432e81f7021a05640568ded2cc637c40fd85d11baa380cb3286291bf60b4416582d71bf237cc704943f0da201d47058def0cae194486745d18c520d4c15483591bf237d46fb96e12d5905660ac8d55001e02b46f685d10d2b37f41c9865dad6a37d22e8c1591aaa133401181f70ba203241b096a68ba303b410e8e0309a6381a0acc00f071a02b46f6802902b238140be96dd1bf637c47058da11bea0e4cb214159814a02bc266810d0c5202b46f680a301ee00ac238855302b2427ca9a8df50cb65b7c70545bbacd2056223cc0ad1bda008c0fb8478821b00ac086847288f348e40798dfd235a0e4c6fa410d801e0e340568ded014603dc00e8029018e02ec26684f109d613941578e071c02380c6fa820900f259941c98dfd1bf6043489d817700e210546aa817d1be10436015855308e9003e0568ded014603dc015800f099a13c427584e51c0e3804701820900f259948b2855308ea003c2788e07015a37b4266820909ca380cb3280f7014613ac70080790f5605dc02b875d222a02ec00e862900e235542408e090c9e0a746fa400f815a37b4051802b003a07dc23884730aa618a40078e03021a3554b318dd501da37c403881fb055205dc9108df4821b04346fc802b08e214dc2a98473015a37b407b8e050ad6381c104815d213e11e40be8dfb084637c223cd6e10c52028ca9a8478821b003c701802303ee0434079884b08725a9a007c02b08e25abcb32802b08e618a423885370aa602b46f680a301ee08242699165001e11e61a28df4821b02b46f680f7005604341a88353069e37d46fe8df708e211cc2a9862927ae0eb63b588da821b02b46f680a301ee00ac01181f70192212cb4180cb01de380c6aa8df102fa07ec3d580751bde043424088691c110bbe15c8df4853303bc6f8817d2241089e3bb916b049a02ce1c98298815b028c07b802b0212042c6f78075015a0eb40598e0b06aa0d841ad835f1bf237f46fb8df52dc20f5402c8479044e37fc4038e07106a380470784d92255089e05680b31c160d7c6fa822706b637dc12680a306aa37e414d862f1c120d846fe8dfb021237bc1ea96e1059a56846f94227815a02cc705835f1bea01640848def06c237f41ad8df707aa09341aa8df92dc20eb40638075014603dc015878d22d6456c3ba875905de06e426b8685044d11e605680b31c160d7c6fa835b1bee09341aa8df92dc20d846fe80c7021237bc08580a30c52495c6ff92490ef60a6a059c0ad016637e41a783511bee37d423c878d0b7618a477d45bb88f21e3405680b31bf20d446fa834f1bee0934b1f80ad018e478a23cc1091bde02b40598df906a637f41a78df707aa0d446fa824d075a031c05180f70056456c3ba82ef03721a1434582278b3a12cc70040b3816637d40848def015a0d746fe83571bee0f54b7095a10da21f02059d6e1075a02b406381091bde01d401580b31c0e13841138d550aee37fc91796e108f115deb70863308f350fcb2b4227875a01640848def00ea028c3ac87c90eba44540fb82271bfe18cc00d9137002e001c1c68467226a154c0bb8172844f02b406381f7044e58ec91642278056058423840b38056089c26a84df1c0602cc6ff4227adc20eb40848def00ea028c05680c7005607dc1138dff0c6644dc1c69648875b02b406380b9021237bc085802b004608140fc82031c0e37c46fe92372cc6382c6aa83ad1bfe11f4b6b43ad83ee5b0c2be8e092136) (ReplayFast.packedGroup 6 0x2b46f680a301ee008c0fb801b1c0e06dc050815d1c16089c27a80c9021a380c1cf91d501da37c46fc8d5502fa17ea086c0a10036381c0ae8e0b044e04340db81591bea003c6ff80ad1bda028c07b82111be207ec23e80112276355427e959a8423003cb338dfe82bb003c6ff81591bea18cc00d8e07014204340db80ad1bda028c011801103f637c4b3192772d3e3552050c1b702b237d40078dff015a37b4051822b01420eb47058633053e37f41a983591bf237dc3698efb1c061e543e7936f20e63802050c0c7036e05646fa801b1c0e003c6ff80ad1bda03dc05096652dc2380c6fc847906aa0d3c0ae8e0b1bee1db43198210875b06dc0ac8df5015a37b405180f706c20d6c6fe8df7040e0e4c8de422b836e05646fa801b1c0e005c6f780ad1bda028c07b85af1c0201e411583ad1c160d846fe8207234d0eb611580171bde006c70385af1c0216740db81591bea003c6ff80ad1bda028c319829f0f8e37f434583591bed08ae06381b70036381c0568ded01ee0284b3296e11c0637e423c8355069e05747058df70ece1f741d641b782b237d400d8e07001e37fc0fb8553036e5994b70810d1c0637e4063847906aa0d3c2ed8e0b1bee18cc46d9461075906de0078dff015a37b42a9801b1c0e008c0db81fb1be2598c6aa822b24ee5a7a115c0c71ba506de0ac8df5001e37fc0db8dfd04560d4c1ac83611bf237dc7058077049a2572115c553045606dc6fe800f1bfe11940ac8df5002e37bc0568ded00ae028c0148f47222237dc12483d9261a37cc9a8830f221637e20dbc00f1bfe02b46f6855302b237d41c981b707aa382c11384650146056489b8df487ab06dc0ac8df5001e37fc0518633226e08ae00d8e07002e37bc01181f700f2380427685af294603220dbc01b1c0e005c6f781f7018e08ac03c81b71c0108ae0ac8df5015a37b402b80a30eb245ac1158e0b06b646e46fb422b801e37fc05186330539056600d8e0702b20d5c6fb835f1c1601dc05183511bf25b840568ded00ae0d746fe82070ebe1f841d687590ed2031c07b81f7045637c41ea913b108e566c15f8d5487ab154c2ed43ad802e37bc0078dff0b3a16bc4308e00845705641ab8df700ee028c1a88df92dc202b46f6805706ba37f4103875f0fc20d7c70580c70036381c00b8def001e37fc1d685530456422c700859d10c10eb6b318d5502b20d446fc96e1015a37b41ae8dfd040e0d5c6fb80770172006c70380171bde003c6ff80a301ee44ec0bb91e108fa070c83b8e0285a311f46ff415982b20b446aa800f2d7237fa168c00f1bfe11f40ac422b89da57da0dbc5af0bb5056600d8e07021a005c6f7800f1bfe02b46f68057014600ac01181f71c0649dc2738df1019207ec0768d5502fa05642a985db0b3a16bc700807908521d5c8c987dd006e12549b58df3096a390c70441598036381c00b8def015a37b405180f7227601e470085af20e5043601181f70196599406484e71c05006e00d810d1be9006e0ac8df9001e37fc0db8e0b0c66006c0078dff015a37b407b834f06a637dc6fe8393075a483a00dc0ad1bda08ac00d876a8457003c6ff81b71c1618cc0568ded0412156c0518010836f05646fc80ad1bda08240078dff0ab6028c07b8355036e089c8b2822b072637c420c8dfc844f005c6f7802b005201dc03c8df7044e3802115c1591bf20d540db80ad1bda08240078dff0ab6028c07b913b02fa566c1688d5482b302b46f68209001e37fc2ad80a301ee5b840ac8d552cc637c44538e0907aa382c11596eb227508ae014807700f237dc700822b0d3256fa1ead6e1015a37b4104800f1bfe156c05182c58c660042115c0171bde003c6ff80ad1bda03dc1e783d91bfa0e4c907910f24e10566b7080ad1bda08240078dff0ab6005c6f780a3005600a400886331c16056403b80791bee38041ad822789de1a6418681c9096505660568ded014608246fd800f1bfe156c07b913b22ca05f41c996431be100463e6801108cd005e0078dff015a37b402b80a300ea08040868df507aa37e411596e10c52005c703855b09ba1d7c3e78d80802f05646fe83d51bf2089c01181f7058a032400b8e0b021a37d405681b3001e37fc6f6857709ae13448e08e01073e35546f88843071a553c362457782b237f41ea8df9044e008c0fb96e1058a03240568ded040201d40d98057014603dc3ab87750aee0e3420883cf0372043c2ce86bc8aef01d40868df5015a37b410083d51bf25b841158629014644da0acc3d51bf204346fa80ad1bda0e4c0ac43d5802e382c0868df5015a37b41008075001e37fc05180f7004607dc1aa81b7058a0324b4180ef01e635546f88e0302fa13446fd87ab07265a62162c0171c16003c1628dfe8457005c705800f1bfe08ac162c4e90ca6380a115cdf9015a37b40868df504560e4c6fe838d044e06cc0fb86c5015a37b40fb81b32a26005c7058df9044e08ac1c6810d1bea0e4c6fe83d51c0e008c06496e10402028c03a8057058a1d5c3ba80f703ee4fc42088699079e19621eac023019200ac00e802927e21b342088f2f0efa0f82162c0ad1bda04346fa822b072637f41c68df9044e005c70581b3001e37fc01181f7099a135c0648e0127e21a64362422b9bf2089c0868df5001e37fc0568ded004607dc0ac8dfd0456133426891c10192)))) (q (q (ReplayFast.packedGroup 6 0x286b468012804700446f6800901de37c40fd80f31c06032c05d81a51aaa015489a8005227611f4b6340138012032c0d28d5500aa00446f68dfd040e04343ac916b0ed21d543bf80bb004637d41c9913701660284314801308fa4f5c6ff855308ed008e0d28d552d76008c0088ded1bfa081c0d28d5500aa0024065810d001e07dc89a969702a5043600480b5001e01dc03c8df71c0204346f982512ac5043603c8e01001a008c0088ded1bfa00240868df102da37d41c9887b0f22427c9eb96710aa659720b6c0091bfa008c08681539be2098c1cf410d834a355403a8def00f238040068003002237b410380090196003c0fb817d24be465c0e987410e8e072c39387b90eca1e141e78e07108e5a8c2e183fc804700446f68dfd040e002406580b5034a3554007838d004637d4086807700f200346fb8e0104aa558c6f98263073e37c40be8157223e465a086c38d002237b41038009019606946aa80550eaa1d643bf8769045602860088ded040e002406581a51aaa015400781f71c060e7c0798df11bf2455c8a38def2d02459a031c24f2639008e0088ded1bfa081c00480cb034a3554a2f80111bda002405d81a51aaa05f46f8839f004649ec168402380220a4438783b8802300241ba802300c637e40868df50046154c00896471c0d004619e800909ba00440ff85e28023002406581a51aaa0284008410d801e07dcb22966102d902861d2969e8047003c0fb810c801300246ff802302a613c40508e0682a7054c00496c482a7008c0048dff02a637b410496ae82a70024031d63b1bfd008e0a98df70422380c0048dff00c6008c0fb81b701920d6cb5841b7804600246ff82111c0613ccb5841538422380c0a980091bfe008c0db8df5067a5b847a3862908624fd4b58429f83f637c2108c00920f237fa0a9ce05099a054c70384d32dad054e004921f1bfd002600781f7001202bc1a982c50aa60436b22816e8013003c0fb8e05074e00241c6810d1bda05d40b6856f03220844703410d874e002414f865c80130e9c3298e03034a355401181b71bea0cf423f810d1c1600240a9914b2d0e38020a9c177001e07dc2a9815305dd00260db8df50ca6380c1d281a51aaa008c19e829d225a1d043ca87cf074e5b84702800f03ee01ac004965908ce37c42a983a91bda08248f58e06875306440b743a7836e37d43298e03074a008c19e81a51aaa5b8400781f706a60b142a9817502de0e340bb850a874b18cc1d342c5858a135c26e8e01074a381a162c6531c06008c0db8df5067a5b8400882c5074f18bc0868e0a874b194c70184e70a210d4e3298e03034a35541a983511c150d4e01181b71bea37b43298e03067a5b8426f82c50ab65a921a8c47f02190bbe0b78dec853f081c6f6838d2ca106de0db835f1c16008cb2696d4836f01840fb82631c0644fc700829f036e37fa14fc2631c0601840fb91c4836f098c70196a504c6380c01181a51aaa003c0fb847f021a3814705829f036e07fc1048df11bda06440b6429f868210a426b80792dc206946aa8055001e07dc3ac87c9053e213c1d38466853f0d04b708079034a355402a875f0fc21aa428784b5092d02860508dfa84c706946aa822bac9a120470440a1a31208246f640239bf20284177802303ee18b43178e0b1bfe0d548fc4023804606946aa80632d95008e1318e0b0cd606940fb83a5045637d4331829f236a03246fb802306a601dc77d8dfd22d6381490f96dd1c4a381a115c22b075237fa115c1a51aaa0d440fb822a875306948db43a7acf659ba1d2c1a51aaa0a7c2ee96ca853f06946aa81f7018e11fc6ff822b909608aa131c1a51aaa07dc00d822b8902380a0d2d66b0456380c0d29074845758f436a8e08844f45d4213421183fe37c20dbc20904160ea20cad30f1c0905760ae96a1071a37e4b70800f03ee597c6fe81951bf60e941d38ded2cfa45c49bf419582ba5a841c696e1001e0f3c93887bb0f261d148a2967d075e37b20aec17d2cf50566b4a8df6821b38240508df91bf602c41608df5059a38140768d551be602e405e8df109d204340ae81591bfd057632385dc82b30cf4b70800f03ee056431484650d8e1a0c301815d1bda05f44319197001a098a0aec19526ba05ba0acc249067a5b8400781f7053644b43a0919702ee05f4b4b8ded074605bc6fe855303fa0042086c00f2dce381c00b924b1bd902f607880b189d21452056d4032b89029631282d8814710c436140a1ad663822011cd5501aa37c4b70841f1bf1006e0798438802f37c46aa817d0036005c6fc8dfb2d320294057806128be37d200dc1f700460d548e14017802e07dc03080631bea37fc421873109ae0e346fe8e010ba610449938def079e006a011cdf11aaa37e40118df5014237f4056838d1be2355400b80af099a07dc2f085df0146154c387859d0a664c9c6f7962d21f61d9c3b687750f2606e48f783cf1bee0c3434b93ca815b35540be80a501625b34b278e091be619241ca904f2ce5028e26685d31c02135c6ff865b0d9502866f88d55004637d426680a10ba6380426b8dff0cb64832050c1f7002e4c9c6f7801b079e597c20840238e6237ec20b8dfc803702bc26685e11206154c2ce80bd108d005e1af83611bea1cc46fe400f801e37fc00b8def0036137426b8e070ba6380200dc0171bde) (q (ReplayFast.packedGroup 6 0x4b945ee429b829e02cc0ae870d057234642e490e710ce0a6c53e42b982ba439c42987f520ae21543fe870b0bb208440a78207002a1bd405082b90a4217243cd944721da158435383ef07e2116c33182a5058a27bc6c783cd2a9a168c7d6868b19010b16376802507ba4a6434e81c1050a4ae215ccb5107ca31d4012929905064dc2108c14f0166081c0ae82b904221a0468c42118e161bbca57821085731c2c2ce85d90cd645ec42987f50c9a1c2c37a85910a421724433856307263e6214dccdf165e3462108c15d0cd6053c103821106fa0fc439e897f0ab6192c38585912026105c7f5421182ba19ac8bd88550fda053c85a8c5c829f02cc3858d0322060284a7140b38dea4aac103815d0e1608440599561040e057414d870b042202cc3db8e41053e1c2c103815d07e20df40e986f5143a439c39e886720b6214c0a8814f09c2173c3d98fbb100a0e641eb915b049a0d0c9b482ec853f0f8c9728bc485371c2c0ae8207042202cc3f6829b053e0ae42178cfa85731fb414f815d0a36439c15c8b5116062c7215cc51b0fda081c0ae82b904560b142e48d1d0be64dec9728bd0858b439c42987f50a361bd44338563071e21242f993671a390ae62178c74853f1c2c377829e85371c2c0ae8207042202cc3f686ef05360a7e85a94af18d50a6e38586f505362d1c50e8cfb208a43dc14f8bc48537057438590e7040e0a6c2e48a2316a21cec5e887ed25e60a7e08892a88537146c42987f50dea158c0aa8a2526ce27ba059c7fd0dea333459c829f19aa332c14d8c5d0166283c82a94e90f3502ce05983ef07b60bec7728ce28167148437690e110da4b945db92730be6338c17d80b2853f333437794af18ba0a6e1318a0f25ca0f8c5db426387e20df40aa873c842319e43f6870b07d208445e290b5176d084640d84590c3d081e0ae870b0e1a308433f917b10aa206c3f68207186a084458583e91702098c14cc13d2a520e22108c70d02ba19fc8bd88550fda1c2c610821104c742d460a422baa920bec35383db07de416a10ed5d906621a9c9d442118dde1c2c115870d040e30d40ae867f22f6216c10e8211186d08ae09d808b0aa207d411f8598843b4e141b1957484231c34385815d0cfe45ec42d873918420844353879f0dae17242818c29036e3032108c0150e161c34376929b2bb249bc17c8bff230e166497283e31701081e050870d0e16057461082072ac23052103c70d16161c2c37783e917024b9409e9544836f1c2c3779583258606fc0db419587ca2e520aec15d17ca06543858d0b0dea1c5c42a87ed1b32044409e92f319cd0576377870b02ba0f8ca578c84836f520c2f041958e1a30ec8298d3b032a21543858d0b19ce146c3f6854119cd06563858d0b20aa215440d86ef0e1605740ca8be5027a0e2412e81a4832b0f8c64292bb271605b66c382fc82bb34843858d0b0a421bd40ae88530e1a30ec0ca8be506ee1cbc42a87ed103605b441f87e5085e339c0db8d3b07d217cc33c861f16ca350412e836f036a07de1f18c84836f112465c867f0a061b5c25c86a7091a1a1c9628d40832b057442a87ed032a53ea0d2c67d0c3d06566908111027a4e3c673416d90ae057638590551a15056610f85e082a70bec351410d805e184418180b5894a1a8a059c6a307c21234a3740af8dda0eca050c27f1dbd008e1b09358802f0774ae5401381ba491a008c04b2571003e13586cb09de1a8a004c08d270d001e24f926e800b131c9be4003801e37d415c81a51aaa001c00180091bf203d41a080051c160d446ff400f9bf6000c1a48dfd067a104a003c00901de37e400296711bfd0016001833f1bfa0cec6fb83411c160cf46fa965f20c1000e00480b50006003c6ff8005073e133c26996ae800b000c0d28013001203d40038e011be2003c6ff80111bda355400b8df5000a1d043b2912d212a4b042a986292d0a211a003c0111bda069426d84d9000d00166f880171bea00446f681a51aaa05f4009800901ea000c0078dff019601ac002907b0f0e18a42a99535213e211a00bd68b002237b40d28d5502fa004c6fc8009019605640098df9002e000c0078dff209e418432796d51c15004e00180af002237b400480cb034a355407980ef1c0637c4009817d2d3a37d200bc003015e00446f68009019606946aa838d002e37d414c8003071a005c6fa802309a6381c27c800f1bfe002405a81a501ea50742674023802237b400481a51aaa380c1cf80f31be2210c6fc4017801206946aa80131c060e7c079815d1be1004e0078dff09a613547038e0b0cb60652007c0111bda00240d284d109be1374701839f000f382c00b8e068007004c0088ded034a355400380111bda02cc14f8009016600446f682011bde004c0018df50142008c6fc80cb034a3554007810d1bee5a54b45410d84824d7a059c013000637d4050800901960694b648d5481430024007807700ea37dc6f7825526be4c3420e92b08007004c0d28d55002237b400180079bf605f42dd4003802600446f68009019606946aa80a11bf2000c3a387492caa1e1439a8df106d207ec1f691668007002406581a51aaa01ac0598003000d02ce00480111bda07ec6f8839f0412381cb33821d1bfd001e0508df9002237b400480cb017606946aa80550eb244d499b916b000e154c14d846524a9) (ReplayFast.packedGroup 6 0x353a3cdcd510d52354a3cac07300aa0334a2b43bf863e034488e4133877e55c409983868d6f17e435b86388f2307fc0fe897e8193540c25480c90f1b175ca19477d838a3ca23bdc6090c1a0c322cfc6ab0b3e4f1a3bcc6a30d3a0d6c3654777a73a1b5a3b5c6b10535196e2a7865a8e93013cb0b47478c02510239dc58902063bb2397c30304b51ca67938ec102fa36ba1aec35d055d01f6248807d0d191c9e35894c48d9b00fc0d346c78b8243ca361c40325911af61f18b248d2b0fc459246898a664b0a343c5ef0dbe4e5c34f418380ae01540c1465f8ade52b232ec361043e07c432e8411038a240a32ec4f502b207c40fa810508063adc00a923724c24f2a291c17d0a45196e02790bd08ad1966014802d0dc64adc22b46538272049c426464f936a193c08b811b13bd193e5098115177518c607180988bc7012c91345db8d5652da2e8c3c90709173e26e855b08cd16ee0f8804703dd169e026804903e5168e02a833d226915de15190f08ac7041c82c4561878a0a9c20492868aaf4c6c4854543820a0732288c105041a0732285c0e3008e025227ec9e517162f945e787f717b5136e351833509de4fba26acd011a85133e28092d924810c2e016830506160d6c14944798cf2417223bc2fb0669116640d87af279218621dac403241604241e083b48873559c0269568883f04e41c444138c1611b432f43d78dc2150a1eac27b2acd0eb631a95da872700ac0108140871f0d5c555811517690d5e08b811914cd0d0e5b1850516610186030835f24310b462769354837716fc9b9405f8762017c1a1838f2a4e0aec0dd834300be0e3ca9392d507620184213820d039a07441da81e726061c341a8835712465644aab82b505a106ee96a83b50e1a56441a1805f071e549c1d8806106a20e4cb5b81bb0482079c15d82a7056a555c06484ef05a10ea61a69194874b3b4c744817b1b8d0d0e96a83a503ca017c1a1859902b90e9e67f85c31a350e961a1810500be0734106838f02b90e66027814080bf017c0278398873f1654801439980be0ec4082806105464ae21a1c3b107260794b5b405f86860e4c96a805e87270ec4b5b820d2ba1017e02f8343144606cc24683b100c20a44a8583872d6e083412081e7076a1bd438682bb054e0ad406483370c4e0e641cf8025093e0e4c2d3439fab2607421a1c38f06850e4e40083930fce28cc4188a088733289c51689d914522714132811287271ffc40088570fce1c4c65d8673106228c21c7d2d50b310d4610c947c86874b54839805f076a1c34ac8888484ab429c2f0405f80be3f3496a83b507621bbc15e8427041a073408285990aa2017c7e692d50bb2165c1d8806124120af415b82c3054e109cab3820d214e051493e952714461a0c7528f711d3a58ba02fc1d300be4b541d882bd056e0b0c21381e503ce16642ec9527144637947268f710c61017e904868303a6017c10a94ad0212443438791552606095415b82bd0586109c0f38ee328ba180c9e68d130de6166c0178579089a143c1a88353067e0d0c71d43539b7e3f3c23e8fd286a3405c6e7847d20250d0e8ca82ef9eda36b423e8f6885db0d048ca42d19c763fec7ae8feb1fc2400c8038fc300e60c7c02d834d04165592162c6090c061a0a15cc20d04890a7e24893050b4d0a6e33685f115590a662489295272108463398bee80c70184031420786863d1a0aed5b91e75053e2c792cc81671bbc385815d0166053c1038211051252bc1f493e917a1084610386ef0e16053ca57815d04220a245a84211840e053c0ae90e704220574377870b0166053ca5790e710a6415c42a882d04563474377870b295e005437a92e30d560fbc1ed82e505ee52dc68c844f088e4e1a144d0e70423148458142078e1602cc10393e91789081e38586ef029e52bc67d80b302ba1bd438b885510a620b410383ef07b6509417282fb1a0e1aaca5b906d1a0611246504207829e057482b86f50e421a9c38583e9168e55249718d06829f02cc38586ef029e31ac1f18bc5027a154414f8598829f02cc103815d0e161c3437a86ed0dde053c10889ef02aa415442987f50f3631d414c829b18fa32040db85990aa219f409d957f1dea4e24144429b829e08444f7820702aa02cc385870d0dde0a64b0a8c7c8533112462785990aa2143cabf85031dd508460a780b302ba1bbc09890e710b61ce4108829b0b7a444c2d9943305323204b0a8c7d0892313c355867f273d0a66059843302ba439c42a881b026200540db84a9057231f422a867d0096014414c8b9507d22c740fa8337066a0d3c11b42b9989e12340ae80b321ce216c39c87d710aa1f8c00a86ed089e143c95c867f0a0656c436e848b0976032411b836300ca01ec07a429b82ba02cc0a781310422439c429905710aa1f8c376879f0d4e08fc0fa807b0096527c64081b7189e0a24962848d22f90a2622a826389561a72108d0e710aa1ff463a85210b9208fca5f81ee829f081c0ae870b07e2098c0a7821110ce172497283e317a108461f88a2310cd053e103815d07e2219c05985bd10ea06cc0ae820707e20df437a862921ce217c82d885510a6155c3db88490f660f941eb83990d1220da059c20702ba1c2c37780b3029e084414d94af05720b1462e83e516720f8c1448bb6858b0574ab0814e857331f41318a2f07c6))) (q (ReplayFast.packedGroup 6 0x3e661e68426908b2114a624de5838237927bbc0151af24aec17b8e0e9edb53dc0fa4f69802a149cb154f4787b2073a7a0c01502724dda43cd00f0cfe21e2799c10302dd3c6e9f3816e8c6f17e431b4efb82a2082c42f47f58b821fd275cc6731d713b962ce84ac9d731be435488369d4b13e43b54e9d81220cda741d54b1da939b635486d69ca3510c37892c29be309048d14d1b9c1e33ce18183e099c3013c8084b0794aa4c8457b4a79a4c6042498882152921226637d86fd160e0fb453c48698d3a1a8c1ad95ae9017005401747d1963e0fb454846cda6221b3227fc6ad09fe1b5a362d23b0a9a219a127c607049e189a32ccfef1ffe11f46e546558cfe19ec6a4463ba98237c45e844858b2240121a2ce3f03ba3cfa15fc3e3162d0a4669385c11a71017615f804508620b0c15a805d05220aec2428345209e3364a4a84732582031c06282af0052196443486c5029e065c2134345808a10c416182b500ba0ab4152905106891216022843100ba01c405d8473054a10c423984710caa429479742ada8ca115a148c045055a01c402e8045054610c41558cd91a2617bc1618473292a226422d82b50522019495e922724a24a649ea863b090a1f4c3eb87ed10b61f44a4d8cf28fa310bc69585410dc2403a31ecd1b085e3382242c487090a19fc2838d3c8c77394433a84870fa61f443f6880b0c7618f435486e10a8233d2728c6f921de4c7cac542ad8862011402e80bb08e611c415686551a253936815903908f6410a723d0671c32150a5b2c6fb16c9344e68995ce9c8734e46a68d491c22349a71ac6b1216d04ce70581329c331bcc707c53b0a7200ba430c861200d382e21f931a9c130f242134e078b7a35aa702c6031c0731843bc43d78fda0f5a188c71510aa20b441b83110d1d38060a984ef253537fe1f383e314e137f634182e283ab0754a828d6c9bf7184417c869e9bf30bec1994df782f61e526fac4ef2a8537ce29d810e9be32f942e48bc49bdf516c69d4deda1de4a34a644de5824207b26eac8970d0640126e7c3592c0936fe84a86689b5b0fac5274da187ce0fb458b4d839aa219b46a646a5895216dc2dc92370de21a926c0c6f10d3935b601a80d502fe01aa3acc07706761d626aac0f30a29213e8038ffb109e3faa3cdc7ab0f35347617d954c9a1714bc29893c1253901a603484ca8ce319c42f886169a0f0be4308950699ff01bc16c4cfb894a49ba66ac61104b5333628286dc943b053c50e8431026932ee3358eb29953123495a4ca189de12b250ccf4114322adc08a8bc098d705a40874c618d8249ba614c05123b5309e137827d005d303606d83690f5208ca5fbd0b32c512836387912f25a90e3e1c78a0d023627625f4cbf717d2274a5fbc115022e2e3a5facbf518c2045c08a8bbe97eb285c4dc811b13c52fbe736953b1d712fa65f48a89023226b25f4c11b022a27a25f0d04f055e0d7caa64bd78b8635aa5e5c3f122ed2ef65de8b9107ce29925dec3eb07c62a2a5d6cc7917370f8c5ec4b658dfa1bdc61347098a8a1c2462442998b7e140414c42978cfe0a5a598cd011a652cbe2838503195104d60928135005d008e078802287ff082c1ff46b78dfe1ada592c21f2cfd2c0e380932a95f712847284aad81a256aa555c1fb22cd2576014895c94df135ca1b4a2d81e602c2209c70b0825289e0ce8864944b035c7994a1d8b1e570a509c70b2729283e277954e83ab0754aa848b9878622e2285c1eb0a1514460f2851093c3085488649b581ce578a4c6c5332a05257600e9434921b007471a489d8dee2272485c4e522d906660cc8da4914f1a7435184f31ad909b613682e0911b038c93c48698a564354a2541a381c6068a1a8c5af06a1219e02690e490c7131c882899d21aa21da07ec20101f91d2e3e7874b00d5213e42788618da63f0a428c04b0866131c22a484f88fa11ec6e482d520090ffe1a683fe907f0f6405b80b91d6e428408292b08fc304ec094884c8e373c6c38c45838d4e198212ac5c3282d08465fb8bf517c208445e585c30e0243f2108c7e117ea20fc12a8a6f04222fdc2c18bd70a6650cc93284a10b6a4f5448680912a663a0c8ce45838dee3f2a108cbad17ea2f84282821110aa21743f188150bce16f45fb85c117ae4994267c48d106108463f082110e3109565fb81d3121a160c3588bef0e1609545d6886117ae14cc42884cf133e2fd438d867f0e26215440d83ed15f6391c0e3884f04ba218c5f486190bde1bca431c6010de521865f085c1099f2f8487a8bf484ab160c3588bef17c221442678bd70b8209545fa4851907e2fd22c1cbf50dee403c42d873907da2bec1088f7717c1133e3858bf70a6621442c186290b3a2f84282855310c21f1c41884cf0fca077c11487ef13c215242c78bbc90c31f845fa86f704220a5a428c4b50a6647c42d9484fa7aa54cc19b8331011226320ecd18503b2513a421c6fb28521c5a41fc5bd17ee1bdc41f425597c22fdc282867f0a2d084e1098254907f2f8487e8bf486fb0df48684837a67a1c5241ac4f50d911fd628e938f0b4a0444a6a4211842219e43fa44bb891a12ea404c2ab2279201e9998336900b1ac437f8776804713a401147f581422fa2030c06107611f8657d83e507da2e6c0128a6e8f9b0dbc8e847c986ba413c1ed47c18a0e411a3d5c6ab0d62) (q (ReplayFast.packedGroup 6 0x2b6255dc67f23aa194c5b2871310aa206cabb91b5078e0e1c1c290b1237e150c297828104e209748818599219e4a8c30f85bd21fa4ae2294d3430dc24e6a27fc50709fe43f436b86dd0bda07fc2944ab395664bcc55d43bd8e1a0aac1de838707660edc09394b09d031a0495b408981123a029b8d17b232e216a9b7c6f3234a1534a96536188863d02870c70d077a0aac1db816929de438287cc12b11b114c6140804f07150f2e1e593608a5f0f1c298852f11b10afe15f8aef07ca2e3a15fc3e9057d096e152825a8fa31f441f290f896772cec1f68aaea6db1aac5815239816e48e29b0d10d0052236299ec07b098106be0d78def2d794cde140936084b70bdc12d4a45a66e4cf45224ab9955e4bcc55c536b845217b253fc3eb14fd4d9e3558d469bdf06c408181ae99fb33f46f741d58b420752978c1c71b0e16da682c6fd25e1308e37c8c22874f0e9c2e08d04939327c41f289c8a6b30fac5f952fb97be0fac5674a939526295c1f38b2095270fb41f28a929cb3396497d4b7996f20f941f18ae89e830e141388f40a6ab0fa41084f419e820e1a10dc21f0436162a8edcb1f23b53bce7798384860f030c1839330a67b0f9452f533787da0f9c575522987d648a2995c3e913514ca61f48a4698471bec37e8c22a64f070487d841d03dd481690283308c0b3a743028336a6430fac1f18a92a63b0f8c1f48b20a61f2be41f28b98a53b49c4939428d827a111c94e85510a620a32366c3cd0d994856a4f86910b7a4852366d0d5026208fc0fa86cd03dd4c369d08dc708fe3fa296cc44325af04d40a752cb97164af61f48b12a5732b341f68b5ca56f0a0ca3251bf8186101c7794a4994920f941f383e3148929268df8aeb07d629228dfc3ed07d2297a5bccb7907d22c02426c3cb070a0e1c1388281024621348df4b1f87c60fa458f52ad856a0b2c1db52a9888e4392302c08b0c094a9e024804d03e908de11b81f4a52b1804a038431290d0e8617183a105b94a3629b9254a50f100c213527d9c1e16ca93bc43124c149ce57c83e507da2e640128a6ca4e30fa41f183eb1642009452b526d8e1e19ac94c8c69289a44da930c28504e6202a7dec71710aa1fb43d78fbd0705497e20483b0a4b7041ca0f40b1a62e02c2634c60325d5103e1f18c6882c7058c20783b0a4af0f0c205816307614956387951aa40b4814199524b8cd6189c227912aa1a3111486850c9a1924baa924c3eb1521491e1f792ca9bdf37bc68c5239847206fc9dc478d8a661e32184c3090d410e8e1d183b6817f02dc05f5237809607d21d6c40324164c0c7e683aca46b14b4379477ba55a21aa1acc3590ef548be0238336a45b10342078564a0e3008483843a3874605bc0818386a41304fc90452218862521290cd2190aa2110c09a5219889641422f0c5e1043216e22f1c5e30995485e0278550a42b1234951520f843e15927e8c4031fa2482a904c12b101547e61e091ef86ea109a8f3c3eb17d947268e48a6b07c62a428f2d4ad077137ce0e18df2a3c7102c0b751e18252202a8edcb9707ca2bda8eac40323a30f0490451c987ce0fac5cb51c5a7f252ca8e1c5c30f3d470656683eb17b9194e1e38387215a09c414095770ac646fc43986530c1204ac09191b4a37f158ca2051bd8a6a21ca8dbc48d24dd46d685683c7050242c41c38105028521864308ffaa35b022c22a51a79df64462360c2fb2a923e243604fa5aa921b0635f86c120be3e942b2409782f2025a8d1c99f0a66468c9324d0b827a342a8d1c59b299a16162c5858508da4b02685cd0b0aa146761b795851dc5465e355901088271a9c20951898d7e1b042b2518788ae10cc2654dbf9b7e49ba411c819104652da8c0c5212bc145f62958872a2e313e4a97516d8a961bca8b3c20f02e53db67b681f2a2cb0d04112915b845a442a8abd1a508a9452ea2992a2a28f019c16c514385be0b6c0229234a28304f4ab45121842e52e268dc3752241005600a8d1a8d8b00543624d6f802a35ba762c0151d89391e00a8e469c33005470c4e0f802a383a689c0151a2504ce00a8132943b005450e4867802a219a685c0151a15309e00a8c26826b005409a46a5802a1a92453c015114d1f8600a87e0819300540644023802a008a168c01505a1158e00a8562909b00544264873802a21ca329c0150ca5155e00a855680130054004513f802a44fa008c015002144de00a931ca26b0054ab1401b802a006a293c0150a4d44ce00a9612a25f0054b07512b802a4a9a797c0151e5d448600a91bea23f0054ad2511d802a54ca88ac0152a55444600a957ca21f0054aab510d802a55c287dc015270d43ce00a9140846f005411b498d802a2632877c0152841417e00a905ea1cb005496b50e1802a4f02868c015256d433e00a9142a11700548c35077802a4ae2838c01524d941b600a9328a0cf005493b5061802a475282cc01523850a3600a828ca0a3005482850559f964a6a823d25b0b6d405e12e9016a05719e438d46e58dca185a80bc36f1d39404e0488334a0231ce4a9b86d8821b110c225810c8f871f0c1ec95829fa713d43df47c3894a02d435086090f85264696195cd0de2129405a95ad0b6d16ae3408990805f005470785ab005d043600a84552b0607240864fcf8de63f2e00a91e49f77163c4b048d9802a23627d6c0851bf1) (ReplayFast.packedGroup 6 0x50e1c280b10286251c1418a21112e1a0c6f38cd91101050e0588137077a050a527c50f1109251e058884b826e1662331d373084d11ae221920884932cbc28394dc828709245b940b1878e02c41c24133a0763bac811867b0cfe156c68740b182660f1c0218283028604cc13d915308d602c22e8c4cb09460f2a235c28308a20a0c0378043230e0d7e28a84e905260f2a099c3c7070a04cc52783c70502050e22b802b02860e1a154cdd91b6218ac6db4133826617420d7d077244904ce99b83c7016204cc23582e10b22198c0d7824304760f2c01582a904da413c1af91b485534624154926f094e1592331c3c70506587c331446b82664cdc0588591109608ec1e583c906ea22142358cd8909716441b682b1026609ec99b83c7016255046f7841b1096251c9888fcb2dca0f749a78885212a1a8a425c28326ae198e44b937e8a27144c9df884b09d2198a1e4c50f145a0a4a099c27b04e20a0c99b83c701620b2416286830266090c11d83cb23120a4c2284133884e06bc1e48133217e1a8a727d0430a7a393c7ec903b1f363d440ff84d300e60cf402c8f8ea2b33fac8ac8dc8a50f3dec23e8f7e87930f2494381aea707003c34f537786b60c1284bd1b52102003c3079096a36b3f2c34f5191a1460e2a77acf511bce05f477a4dd98c5a37627c7c0cf232136ce6d98f8f08fa3e4a058d0ad016216448da82830caa4dfa8dad0ad06fe02c4141846d236938261679004816302c470485970cfe4ddc9bfc3c720094dee229850f086222129bbc0b11c12293c23653738172030c1224e0987924dcc1c241af879238242c881aea6e70a0c058846d079219fc242446d88da1a0a235c36d056215942358663145a22129abc70d23750e8e38683b308161c341d1531f93ee0f944e64279a26a10cc13c8456a61b4ebc9c94249849202c297ec67b1a1e349c2e48d4ca3e74804038813f071543e698686588eef1aac3bb4fb58a9e0e1a2c9d0011fe21a2c7d44249878e04dc2cc8a8b0b26092480245938b263fac7da8dc90862011423880bb00e13ed624087871ff5164e23f847b1b9241d47fd42498c5204dc2c98feb1f6a372488282cf05860b5471d8f5d1f023f0c12483bf2bc93ed623e8ffb1443143c305c4430a5e43e42a845938c960d5429786f286ab182c3068213a4120e1a058d1f3078e164c5108fe10426109c79d92fd0d56401c98b951f01620d547fd8fb5106a412428380690996400c26a832907b6411a109c593214e084c8cc8ffb0a0e350ca3b93172a3e0912510c5931442107479d4a2187de164c97e86ab200e02c47fd850719ca2884380877b25c54bf65218d4304522b9a510ca211a1208a455e52b982aa30e295bc89724b71a0c80651f3879247cc92d8ce51a12146ca4e8e811a71496e2c885071ff602c480386ab1d0233e468b8d4d0a3652728f9c3c90b222a2a8a8c6a922a1458e0639162a3c7087c0ac80c7082146fe9d186dca36b2dcc1084a8b8f362a2a893c62507092dce571957716e543c65718b7387da2dca877d0a72331433e89593cca1634c7c38a4f4790364f1a753c52d161a10cc2dc490f8df61bdc487434f9d3a404c1a796e29b4316644b047379d3a4eac949825100a210cc89a90fb22264402215c05b0856155439b4d9987c60842152c2a51ba9365e5fe871b180131be2c88f80980707149c146e58dca55725a5c505298a49046b586dd2b1a0d040ff9126847b08f49584b498a3a4bf259fc3212a7d2cee355939e96330e049c94b0fa4c23b7a586c52d28da21d255dc899038a502255cceb1176d2576050827f12b9294e35593851dba527c52986d695673ac464349b38a0e2cb2126c24d13652a2e135900694eb1aa4a624a4d8a0e32ca4e5d1f3175127261f195a09387413c16c41899dea05cc0c49595041e3a9c6f3817f1ea126ce1898798935326cc1f589dc92bb0cc419b904f2b0923961f582108e131bec38448cf8a9a496a10bc2171e8d2266015895c877f0cf41df44db89b61a7a2d1c0d70b45080e1018492819314cc064484d81b64d5a009c1ff00250e5606b83948c6f1c1431b45f5a1de0e12294c5f50c2d11b633f83c7077a04dc236870d05560f542fb9567070e365c87891d5076609740888a4d14b21f441f7939310421fcc97988cf0dee5342236c3bd109a0ef497283bd026e0f1c33f9577070a0e1c881889904ba044438988550fda14a4a75846c8a532cec55c92f307da2d22236c7ed0cfe2acc85883ed25be2cfa1dec46d1352559c87083bc88db0f1c4d48f41005629d4294870b0a6a11b42cd8eec8a532aecabb83c714ea19fc52385971396270c29490050d02272454583e518da23946004a8b9692239458649c393860f945fe89e911ca316a4e1cb35160a23944e149cb93960f944fa8c6f11ca300a4e5c9cb161e23945a54a75a7d226a6abb8abb1352293c3e88a4d14b219fc2944a4f878e0a0c6cc804f246529366d08a8907ca29324d4c9a9149e4384ab34a4faaee2aec52c867f215a097414187d129d61bdc37e8a8507ce301a4d4cabb2aee0f1c86785991352291eabf8386935326a41f683e5135a29d44728a8a935326a41f389c11632239458049a9948e293c47289a8a19f0f1c38682ab070e0ecc1db812b23c5296652c83ed07ca2a5252ccb2307ce296255dd577004a2aea858cb6707da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202a57dccff0ac92ac627a87788b8b56342e2879e94b31294a8880c8948f14ccafe4a3d9d3635da4e1c42f1655243696090ff254523a69ea84a50ef12366b0d86d8914716f43538e50910353340f74781a582480c34e473ba3121a720aacd1714860554624452f94821aac52141438a5e050c6bb46639102357232ac87527d910ee21d861e8ca7383c2da46498fba1e02305ca3d0d62290a2fbc1c50a7212ac2dc45d1807e543a2bdc66d2021144e307830b861609e226ac0b901761b2a235c64905c510f643b89c288774cfc32a43cb8d464ddc34e435f86be360a1dec67f077909b6341826c879303ac19b43c788e64fd496080c706110edea6691fd07b90e163cd900a86bf19cc33c8d4686ab460c694432d860a4e0a141c2091e210a061b6866282fb17640be427b856e401213cc4a30d4509c63549366842723a42c54187a94216d20bec0ab200504e6254926682672ac41f68b3c816306f4058412f884a07c2093cdcb1e7e05f476c40b1880e0f72055cd0109aa2cc42df8d1680870f1c05880ab0086559c38782b5076e05a413891368087010c9728f41004200ac05880ab220a04bc03880b9016e0dd42138385082207c413d80250ca6071441f81239f964e0a021d10325ce0e1c05580b1070a0b3c13882b5058e010c8a990a3024e1c2c44b813302ee04dc037819d024644340c3813923da15ec72741398162010c055858b2106114413c806882671c2c8a98e150266132c23596268267225c3e89004824f02c41c28043015609c42b18127033a44340c3843b0b11049e0588385008602ac1388563058e428c213807123fa02e405b80bb0822194c8d2821308e6166c2c440b1a20604cc05883c7070e04e409392e501563d048de813f8b363752099d3e9016104ae3559124816302c405584390bee04fc3879226816304fc05890ad05060a048eb40b1827e0d5409583c701560e1c1c29103009a09c444b8683087a0f2c05882e104da1f241ae80c715f6109c84c88d8816302ac1e38385070e013488188970d0610f41e5827125ce0db41ba832d026602c41e485d081633bcc05893d520bd04ce1ba836d0d06225c12e804d078e4d441ea96e5145a0d7c89f8133114643c221ec59b20090f5634190f886ab02ac09f83c7215a09c414083870e16158c43981230b361cea09fc12b078e3ed4305412b827e0f1c28980ab0e1e10ec21c95692ace17dc1ea827106aa4fdca4a812b0a6e243421e96308a2704fc055870f0872144c09b92508a2704fc2fb83550d06143c09f8a472ad10d56ab390e1015504fe28783c7015604fc1aa8a59215a09c414082c90a2610f62cd9637087a443252cc355078e42b413884310425291e3e8888486ab0f1c1aa8a470a1e43e2523d1270d050d561aa8e8108a10d561e380ab06aa588209fc13f148d04ce6218132948f42b41418450827f0f1c1c3812b027e04dc1e380ab070a440c8be82710d06391246cc387224642142c5488196e63922425c4c92dca3f5a3e8c54f2a6117d632096368a633d3423e8f488a5f2fbc0bf817d1cb5144e909888488db18241d1c893237a202a1c5d2c127ea4b1218dd3ed0ef10c1e3049620851b1c0c3bb412fabfe4642055c3c7051a02aca7d812f024e04f409c8e15060e4414265827907090c1e18383c701560e1414183a2851b0a34183c84b0b210a36055828d078e0c1c22285f4860f02ac14683c726c242b40288457005610d418385571ba90c1e1e380ab060e291c18d846d2a4d0c6e856805101560a341e3936108ae10cc2188435060e0c6c44296e5071511b685680ab051a0f1c9b08307148e014422b8433086210d418d815d03ca16e480285d90cfe3e3a1c5d4e52a2e16cc511428d81560e8c146831b078e14c49bd431b878e449c18d80ab060e0f1c3418f41070a09ec1c5846d086a4e24149446d88da142e012931e871702ac1e3830706361a0c4408a470c163d0421a8433070a0adcadc815d2a4e07940f581110b724e24149846d083a132c74184f9189230c460e95bb18710c6e0558307078e14c428783a3051a189485984532ace0e2c0b884310d020c6c0e982ef1402377477580370a463d2c28584251c9239dc1a9431b8a6202ac146845308620c1cab390b302e20e2c371850f03a60dfc0ae850b084a0b64157904f06720bbc1a9831b232a2dcc6ae43a39a16114218dcddd04d23ee2183c12f063505be52090e9148502ae1e380aa828754ec6c6413394b253ac3e840b1a15e0c1c2a140ab816204dc29785990aa204ac055802d11b102ae0588137015647cc05b837501d214bc2cc8551025605bc30580bb084e0564076821327be10c422392a3070a0b3c72681330a06141c1248cb881570e146d880b104e2144c1d182e1028604dc29782131ea23914055926e9f1f4bf4a8b4f518c1e00acab49071226e0eac21390a70ef1144e219821287470dd41b682b104e236c405883a3042600ac21884430a261c4489b45138a260e1c2a7888487470db415882710a62050c1d180b09c8b0b84136835d0cc50e8e09b9569074604ac6f39351212d379e90584031bb352b41d84db19b620e126dbc5d91402288c81c46498c920b626d8c0b102860a0c1388213086614bc341938924dd2dce23e8e449403141c2818a00944342549a992c4928f4a1c6d7488185560e8a1dec67b1471) (ReplayFast.packedGroup 6 0x11b604d860308da387c76f884f0636357406380bb018a3d3c37190a126fa436c0f8812f00ce396a70fc46d0cfe1bf4021809b0e2a180c76f831b018e4e0c1818eeb138721543f68aa307d2270c70f4aa390aa1fb47298da115453bae227844721ca202c2a78eaf8382406a236c67f0086026c2368edf0dfa1c5475783e907c639ac6d08b149d5f1bf438a885b0e72295c6d0850317be52245f24e9b9dbe180c85986e3065a02e4063836d1c0a001421990772a5a01140fa8e5b88460b62236c1c519c22dfc00a94af0e5e11b420b841d08362f840f8803f05b1393e22792a89c3b0fa470e4e3587ca2e4a397c6030e5e3b7c4274c7590aa1fb463a8da1189a10bc6254c7598ea10bc62e478d8c0e44ac045952482731e34a9081390192447417a833096530f8c58d49c39b42270c5944e1fa6c62ce270ec3e3164536de57683e5171906560ca8af49b43216c39c88550fc6393a64ace6117161c4c99d8e5683c7217440a88550fda1f8c2a481df03c6308c8848ba69847140c2604befa8562d2a597caf307da299a584c3eb265110ae26e842a95472e842178ba49417140c5d8409b81363b8c43b836f01421f3482782d9079a010c33f8a0b05ca2c241878c4307d62b545978aa51bda2a8a597c71910ba205442d873910aa1f8c2829291298a49046b5953f2b1a0d048a881ff01b622f48854b09842237b44ef8bdf14da2eac6bb87189417026c77180a10f9a01ec021867f0c060bec93c80bb1612310c3bc8715091a21543f183eb07c612fc5434a05941628147c889e696131c6442a87e30ef2123425f8a5797622dec5c68f91175526ee022845287230e445344883a4524cb2333c13314c105960b283eb265505964de83ed1355026e04d804302ca010c33f871910b61ce40b88ad5243a395c9ee417190a6415c42d873928260fb41f588c9118e05c231ed56d07230fb41f58af482eb21e428184c1052e1b7424583210066016c1a08e3307d6504c0b8ca5304210596099945114c104ce1f6957a813719fc1c892990d0205c4371813316122f8442a80430fc642cc5fb86e30a1e180c94c86810f02026c09c8779091a41dc022942d02ea0f3416c836d06ea10942b28165034d05d62cd81750cc60bbc1918a4a8267010c33f8c431612215442d87e30fda1ce433388830d4e1ac4962863d0266123421788311959220e36b8879165e141c64a4667a8262adc2178aca872305c494c86810722213c09c86030ef2123422784470ccd150e28385428ccf19fc584885320ae215430180430cce2914397880b225e491c8fa484f8c06413c5f082a12705199e3f1942d17620fac55445438a0632e21c8c171088e180c94c86810636031c9c180430722291418192d687234a6434081710c060c6c0639383209e02ec033839105b20d8c33f90a71612216c39c850f0f021b6436e86a71402213c2a7935d1ad10e460b8860325321a0418d8043148a02ec03390a7018a1e0404d83910a864b3433f8b0910ba2054429905710b61ce433345438a861b1e20b83dc8ccf143c021867f0a9e4d7433389bb0d8e2b544418bef1846295c71a8a5098470c7419085071c391b1e1f683eb137a2bd43638af29377504c56a8d0b137634042f64b3d87d62bfa522ce7b1cb22a4c3e0c6b1290105d642a87ed07da0facb17854915dd05c694c868100861c440b8817517ee42cc2c887c1079a2cf402292508f83291433f804325321a04388817102ea2c243e0859101363d741918e3a948b19fc02192990d021c440b8817516121f042c88c2301360b5c70f86a71b4105d6301923482e34a643408603008619fc18d80c5148a1b8c5fb90b30b2205d4584885510b61fb439c8171079a06b40229077258a1a9c36b8b2f0a0e4e7c64ac42f192905c62c890b30176143c853806702e236da522c6810e22026c301844f1cb62c2442e881510b61ce418d80c72706031438887812b5e4dbc2a595a7018a073c2878a45079a3fec9c08d0a948b02ec8538067148a35cc333888315a93a0e9bc95a929a6109a70fc60325321a043c085910a1e308c04d80430cfe1c4c42783cd07221f04331832106a5368670f88368f83216c3eb88550fda58bc2a487c0850336840a08029060a42fc1404a4587d6291254eca9d1536413454f4e81894a510c0a9877909ea03148234e7785f6136a606c33f18190256025809509aa098a072c0e5009611da731c70b1e5d2cf60d881ad041e05d259ac4a528861de426a84e900d11f0659c8b350f822cf272dc6f3246a414418d8303018e4e0a727c831298a39262468e489c9b46241314e498d4e4b121d3c6b1074d066610481989c8b0be426d4d9ba34a366a70cd12b1c3137a65158491141136fe3048dbe9bb332f469384911a9136c624f85649047208c9c94d9b84a6494a6c6c5a71e5127ee61a8eb11829225644a8b4b13f5360e2878ffa98b740ac62d4d778452217440a9240956719fc5598c628a37146c9cd488391062d2c4d74b379d622cda6b3c42f195d21164229240949b140c5264d5d865a031c18d4d4785460a9c1964d0b8a0e140c54f4d01a82a506a67fd211234a184a60ec59b1ae505c60b885951ae5161e40585630206161a5f7cd671cc6366c0bd8eae8e633d4c7ce8de91dee3f6c398901c96e737641ee4b318b2a4012185cfcb0616202a131cfcb04c6)) (q (ReplayFast.packedGroup 6 0x46bc1f18edd04210eae748862729f252ec05743a78a564b3490b839324aa0502178c03f0136078c15c8331066e0f04178956b084e44140f382d924163a42178c4090806263215cc03f03c60a06021867f004a1c6442d873908d9078e01f809b03c60cc419b887707820b647488403111a109a131c4032975078e0f1803f0136010c1248a4508064c0c31a8b73012b025416c42498782026a0f1c03f0136078c1248331066e3a4443b83c105b1092604d803f008629140f1c4032416497419b83c12592109c0d8c0e3057104be1e082d92b46069a04ac3c3084e063489e403f916e00fc04d8603012a111c22793cd253219fc18d81e3018e02ec062836306de0af49c1937d049206c4850812e83632274389885b0e721b742a181b10d622a4a124c4030606557c89e41e381360f0401f8603012a4f34021867f113a1c4c429905703c6098c0da8e451c9e1664ab583ef035e092477c42638c060c6c0639383018a02ec13190a11a8e436c8a3426386063baa0f1c09b0c0602549e6867f007e0c6c05d804324f23b8c0f14249874e1c8a0f1c89d0e26216c39c81e3091a4b1435381b10a861b5a0f1c89d0e2621543fe87e3285a04cc54e41b1913a1c4c42d87390f161b5c43c8248807f026c3018095088e113c9e69299008614b4427845f078206c40f192391a8e00fc0c38375083610940e1937d22aa04c40fa41e38a5a180c223844f279a1f3417c880b1c9e04a40e191cd0b3100fe021809b2532180c04a844f088e213c296845f0362074c1e093cd1a8e0b6401f94190b3254720d8c3c1246a14b49e681e329be0dbc15e93830362495c14041e38782078c7718877111a0b641d5842683c70f046a382d9036202dc45c80668363061c93181cb076200a4204832c835f216c3eb81af07c631cc6478c59209632120d7cbf3179e2ec48258be4812b42cc371809b07823b7c30192990cfe02540d7831b017603140d8836306de0af46ae937d080645548dd823f0dea07d4389804f10b641dc39c92c5039b1a9c36c41b18c06026c04a8edf035e0c6c0628781008619fc0d88ee3036a022c4ce8453258a10d48b79285276a227453a41b1813602540d780430cfe270c38c41afa1661b8c76f8603035e3b8c045899d04c62ac401741afabe23b7c3018d471d35025676f86e32532026c021867f17ee06bc04a82d5057a0dbc30194df07820cb420193cb16e644f42c8889d0362473c38984a910b6214c962873920ae1a9c0e68ad505e22c0c9cf8a9a839b1c4c44183eb03c506be76f8603035e3b8c93c80bb063506be85986e30c060c6c6ae80c50399025685986e31dbe06bc04a8ee2835f42cc371809b07824a641d782c3008a06bc131835b060a100c89e9089084d0ebe04d86031dbe4f2c2c8804317ee1b8c1e0867f05b20a9c1d7832d241652b4a938164875f06b41d786f3113a146438988550fda150444141cd839a482a427c40326060c0c897472f847219da178cae1157e2aa42818465052d05d63e6836f12ba08fc11390d88137026c021867f02ea0bc4397884f129a2e1c49383e317f62ffc6038919a64a395a427c175109e1cbe04d82f10cfe010c0ba872f12320f8c48d87189233398448c871492372fec6d08bfe92332dec6d08b808e5f009c3978eea85e3010c0ba82f10cfe24745c3809b03a61c6442a885b10ba1fb439c8815124e0f8c5fe891917f62ffc48d8bee924f2dec64a8b8092430b946f6491d82ea0bc404d8a0515460f3c0e980430cfe1c6442a885b10a621743f6882d0e72415c40a892712524e14a4f8edd0d560d8c19f820b25421b5c19883fb01be134c17287bd0d221d6c48e8491124124a661d8c1f1716304c497892d18661a4c5a549278422249c60d8929181e311c6178c37208a2d2a502c2f102ea213e04d87c1808600945bc42f18136010c33f82f10f82009c42787188f83010c0ba82f10cfe1f044e1917a85e3026c0ba82f1008619fc5bc813916ca1c543e08a051b423054ab08c20940b3024ab08c0a8f8330ec6098da10e310bc601381c50bee54b480d4175808619fc37e81750f820bc438a88550fc602843e68ee305ca01ec5028ded18462eac1f18c52940b084461183e318a92636371830c85e3026c0ba82f1129b111c227857f05ee0cc420d83da85e305d43e082f11dc601ec3e682e5014219fc37e871510aa1fb43f1830f131a37b4611894f10a6415c42d8739129a294c661498d9dc601ec6118d6719351e3609081ee8aff4394405854f264d0bc60ba809b0f82548437e80430cfe226438a88550fc62a8c2bf844f088e14b440580a10f9a3b8c172937905e201ec388898d091a12fc52b83e318aa37b4629457f82ea1f0433f86fd0e2a21543f1809b11322a8c3c686270a1e1b8ca92801100f6022c70c84531c1e10c42dc85b303d2079c05087cd06de09ac3888e912976109c2b6857f05ae0f3460e83530e62281436984c0954754840e28ce11d4e114c21a91108f8305d433f80430136009c37e8715014221543f18ee300f61f041f18c2314ad1f065518c59189e1f046294aa390aa1f8c6114a758e2a213e55183e318e911b623683e307d239ac9388b2314ea2c52236c211032a36dc53a927282eb19fc021846d0136009437e871510aa216c42987e30fae1ce482b8e59109e35941f481752af1213e1088b3b1b6d) (q (ReplayFast.packedGroup 6 0x1e468bd885d102a216c3eb88550fc6206c45b917f1749097e0ec81d304be2cb48bd88550fc61bdc43c85030d6a4d1426091952a7d097e8bd88550fc62bd43c8832304bd2bb68bf8b2a954745ec42e881510b61f5c42a87e31036065445b8aa307d255e2551d17b10ba205442d87d710aa1f8c40d8aa307ca2bb25a3c71b17692d1655c83e920562ce2567d41f000a07d2560d34303c52afe30a8450956f53341ee4aa5a5be2e82551cb95116e2e32446c88d170d2a1e2f78e00950b0fbc8af48a3a0ba228c4bf4a8195de10bc57948b186060f6a192c5bd1ca10436296810c83b319f402183251162076437e8a8683b34d0c0ec48b1916207624e5c50726d5173e54c884e83b30c940ec8f590421076654085cf13960c940ec8aa307d62a1437e8aa51557106c94b4aa5836a097483585ef14b92a8e19285cf15022a640ecc9cb14e639845f2871510aa216c42e87fd07ce1ce440a8b9f0f862f6c0ec8bcf0a0e17b436b82290d4e27946fd92d895032a041928a870dfa1c5442a83eb277a2ada543c3eb15092a061928e611d622f02427ca7307ce2e7a3afcb5f16162d1c8c08b508b9f25b4192c6f72686010c192821107d60c941088a8115a20ddc45f88bd22f6216c39c8855103614a4a4080530a0e1b742a1c6b50a0e45ec42990570dee560442e881510b61f5c87e85ed0b8e1c7406d87550ebe217c3bf87cf1556173c24443118dee1aac18843258086213c2a186f7064a0fac1f38a8722ba45ec42a881b1cf654a410e4a87a2f6216c39c8bd11726014c2838bd50dae1a9caa443258dee2a1c8ae8324950f2b04533805329020f8c56286a72a922a32427c543109e29421c7d0b7071e4ec2427d17f0c79150e8bd885b0e721bdc4e58543109e1f0e2528153252e1bc43e1484f9cf6141c87e88a30dad150e4e584a50dee213c029852d254628142de860921fa150c5674a5d85f64a5c700931520bd292e2968a05a8864b0c35392be939719f435689c384ba097e12f81a492531724a3949278d4e1a7248ec6092631230e55f89aa8d5b19fc01f86ad008624743568043007e272c3568043007e2c1c1b7830f22f6216c429873920ae230c4848a6b120e294c1f389270421230e55183eb01ca24a2459c5f30d562d123c8cc23174d1ab633f879111660fac1f48a9915aa2aa446188c514ba03943568ae49167010c3c88a7307da2bfc1f38b9f01ca08441b78be517622fbc1988ee305ca21dc6f682d917e60aac458ce6126851e468bd885b10a61ce482b89c307c60fac1f48ad50f22281445988b1150e294c0728aa4940b45ec42e881510b61f5c42a87e3103622da454c34122311e468bd885d102a214c82b885b0e721bdc45488ab149656045a59241199a5314116879128e9270e8bd885320ae216c39c8043140a199c47a88f713860c3c52980e5042128168bd88550fc6010c5fb836f140a06d47718e7b00f614142604bf7a2f6217440a885b0fae21543f1881b008622dc31e4b2d87d22cb25f7c043079a1c646bb89e497d3166c7454af195e20fb453243d18be6010c7308b870e2a41ac355938510aa216c23c882d0e724e6436b83d1049653ca5c3c71b17812dce38d8bba832b39ac0ca425b8c1a096a5abc02b25191c262a9870884f3183c13c4b3d808649ca4c8c0471ed11f0e3e18990965f031c70242558e020952352c0bb0d4920fe0e98be8842f20fc10b4a51965e0fa41f58a5092db25b41f4946692db2cf452e46af8e362bba356c5050e3225b442d885d0e7220545a594c51ad6490435786ad03fe456a54cc3eb07c62a625a4c4772a42022c94b905f15c338047e581c1258d2b361f18c4e8dcb45ec42a86e507c63172372c81b0dc92afe1f58e8495470f8c9244a9d80f64a2a549c6fd183d243e0e98915122e05dc487871510b6217439c8815169529e64c3929112a129d68bd885b0e72531482e8b9507e22e02522c2fb25364cc48c49382940b206c9188210843b06d41b182fb22f6216c39c86f7106e08743588bde935726ac1f389d2938729841f38b8c931b16f48d14929959a395c56c4927836a2e5a446c3e91119222644488871696276a45bc671116d24768f38adc92371ac49cf48b79ad6140491885c10b8612e43e38482911b1c6c5a1484fa2f6215496f88828d9317c45a4454387da0fac57c44bfa0ee49f2237c70f02d214dca17446d825a48da22fd39f285a0e3e353954686db31a40b84357996a45fc65742f18a9210bc1ab838f13610a061e2900484931a9c82e41af8e1e2dca0b8c44f219d02561e180948137007409d8f6c807f06bc1b781af007e026c0b8870d0d020aac124929483c73874108417182e200fc140417182e2028404d81710c0200fc0f183ac84931c3434082ab0cc20db4a03846f0d9105c60d7836f007e05c4178809b00860924522840328ba0ebc37693cc875f100c981863516e505c6021809b007e06bc33f8a4906c60f0c201945d0dea1c4c42d873902e2342c36e42f1835e0dbc17843ad80862922178c043149206bc01f809b16ae4c0a0d7c09b035e092415cc6812985078e38684032606482c1d68635279629e4aed41af807e026c021867f05e2078c15c8331129a0cdc748807b07820b6488290d5117204c4ab5823f113a07bc1f794bb0e2653f40148855035e07443f1905d12fe16f42d9848d097e) (ReplayFast.packedGroup 6 0x1ff41f483e3163a2c9c95a8b1a86af1ff472c8195256a089671a8af2843b07d40fbc1f1020a507a0a8c3e316362c7459387f5162d027e10f8dcf0821002e7c4905e800300040a8830f03b21c6442a881b0016255465c8bb11826255c37e83e318b20874663871910ba205442d873909fd002e38c885d102a214c3d9885b0e7221543f1800102a20c3c00583cf013e35ac9208ccd2522531427081ff0682036c1b4910b0f46015c02c892d0f720ff41cb409f83b21c6442a881b043a48c46a0400b82a2000400581d9013e1c6442e881510b61ce442a87e3061e07dc6b59241199a4a44a6283e309c207fc1a080db1282442a0fbc1510002002c0ec81f7013d08765a482fb252e09747c4905f150e186204fc71910ba205442d8739061e245c48a8be5121e35ac9208ccd298a2794270916480171c6442a800102a20c3c5c3800b25be327a005c71910ba205442d873903b2074c38d896912d6339c60f8d6b24823334a628b4b06ee138477d88a8800307640a8917b10aa0874112885d102a214c82b885b0e721f8c40d86f7061e074cac080010016027c1b3839b06ae126e0e28ea6813f0f8c04f43d1a2f6214c82b86f72b023b2c3588ee11fda082c41b850d07ee442a1b3c151001607640e9830f22f621543f1885b0e72217440a821d10a6415c37b958100021ecc40d852900a6141c36b953f06ce0ddc1f1839d1262150a1b3c3e317f5002e0ec81d302a20c3c8bd88550fc6216c39c885d102a087442990570dee5604000822510362dec47a88f714a608441cd8b8d14ae2f2c3049621174500066b59241199a4a4472b94c50b82171c06d834106d2442c3d2800100161f74719849b251508768bd885320ae216c39c88551036054418781d9043a0d9c4a4894514a632d41cd8acc86cf054410e917b10a6415c42a87e310360c3c0ec873f06ce0e6c61b8a79130a0ddc25d897f20ba1cf435a820907a112ee39f81d922f6215440d885320ae0e6c4c287e314f230dc18783f907ee0f468bd885b0e721f5c37b8503273e54fc24586b323350d9e39f90cd22f6216c39c88550fc6206c37b81d903a64f0c281939f268a17bca9f86a70d6a465425d869c86974844acf8010843b45ec429905710b61ce437b8151061e24044828ba714a608441a587a104390d2e1088b8122f621543f18b9514ea3e443538bdf24de0986246942c84bf097422c422586960f3c12f917b10aa206c0a8836f061e07640e9822502ee0f3411f842707de25fc82e85bd0d4e0d9c2e0809f04c20f440da92df19350f4612e827d0c323ddc2f7929b195d098642987b310aa4b7c1b2805700b20e5c48f4225879e45ec429905710aa1fb418781d906ce089404f826107de25fc82e8ec922ee16f42e086a70b8a32949a083d119351716aa48abf195909865bf8261252e326a130d17b10aa1fb494b83d0813f45ec429905710b61ce442a882d0dee4e14a75928f0bb60984529809f0f310f465038693195d08968bd885320ae1bdcac0885d102a216c39c88550fc6074c96f85051cae35ac9208225292616f41118963002a25621b3d17b10a61ecc82b885510361bdc18781d90c2a27ec1bb839d06ce0e6e5a482fb252e09741f786870c310d9e8bd885320ae216c39c86f71d62257c5298ce28697097c0a8836f03b20d2c1e6823f084e0fbc1a581770dca25fc2e0917b10a6415c8bb87b310b61bdc0ec81d30c2a0f8c6cb8c5b232e3b241bb8ab3073a0d946268c530a661824a20436590ba205442d873910aa1f8c9488b4a86970c3c372917b10ba205442987b320ae216c39c88550fda1f8c37b81d903a618542e283e31b2e0ddc1ce82251896279c498842f023250045298c4d08b2316c559825d027108968158ccd252253146b59241044a225212fc6f702a20c3c0ec834b07a2097c10887a116910d2e8bd885b02a20dbc0ec83cd047e109c8cb821107de41743538dfb12fe16f48bd885320ae3b240ec8b732bb245d42dd86530f21097e37b8ab922f62154552917b10a6415c37b958110ba205442d873910aa1f8c0ec81d320563334444929114ea35ac92088f9044b0d042e3915a82a307641b283ef04be4b2ca7086fd0e2a215442d885310ba1ce43d98815111a1b3472c80250d0a08941f483771eae23b44778b33139e0e6ca628505199a0544ac6834b22b617b212fc36507de07648bd897f20ba215442d885d0b7a138440d87e30fae1ce440a83670d9a2a8c4cb825f0b82171c59683e9138a2cac46b88d50d6a33348ad9240965b1704576c8b717490d9e1b283ef12fe16f40ec8aed047e0d9c01280150f220fa437b8b2d0b822cda3c8c6f70f222ae200ac1c5257616ec00a436782ee07640e9836707d245ec42e881510b61ce437b8b2d07c6359458a88cb16952cb67588b3895db0fbc4bf85bd0dee07645a285c10d5e2afc59b83e9168d2afe0e291130ebb1074a0446af86ce0fa41f1871b162d0d9e35783e520562e3a1b2c1d9157e1b340ec8aed25961bf438a885510b6217439c881529c239640128685044a0fa41bb88ed11de2ccc4e794c50a0a33341a0958d0bce469c2f6422590362ec448b891515fe279466694c524820d941b3831d2b1a08943ae8db92bad2bb6551825f03b22dfc59683e922f6217440a885b0fae21543f1881b116e2bb2596c1d916fe1e42458c8b121f5)))) (q (q (ReplayFast.packedGroup 6 0x14ac12f81a9021a110c458830706ce101420382210f024e0c1cd91750b161d240f742218dda3f2c1fe8f308353000400d81d904be1c6442a881b10a6048c30a86170bde17c4183851321aa0f1c34188e9035207d40f78851220a06cca66869d02861a9c51f8a310ff628a20d4c1b70252153c425888500e202dc0e890c482470764000801b036e048c0d48025043b110c45841b7827653620d4c01b03b2000430a82370a261c6442981b703ea07bc04381b326220874304885124de1a8c3539189290a363c10c84bb04421bbc2a586650352441472c8d7314361e2a110c60924de1a9c43480b31cb21e2c3fd91c3081e18ea10ec1d9036e07bc0fa801b046e1c6442a881b0c2a1c44428944510d21de406294fc836f000411b85130246006c0ec8615026204a409d957f1f9608742a6854f044212940db886884433f2c0e985d910960d8405b80c5044201c423881e9110a198c8ac82c1059a0b4c6d982ef233e0d4a1b0c1d103e24314428873a843b000411b85130036076409d812910163f2c2a682178e221c64429886926f212948da8e590d4e1e2c31d83e90795048e00d81d9000218541f7836102460874012810d080e182409690c5042e06cc34f86a720ba4b2c27e837710be0fa49a6421d82460d841f7801b03b200048b1884123c610443f0837d043a39644bf863b07d20f8c8ee8b1c882307bc89094fd2a890df65b28ac08247006c0ec80010e220df4012840507fa53640f791750382048a1fec12902763f2c9c1830320a23f3a1bec3ef06c22d94389805306f90d865b2801b03b20004098941900de07bc890808706c20ff401281c11f9604b21fec1d90002006c0989121283210442638c6115810d860ec8001003604c40f7917500de0d8401281c1080a048a1b0c1d90002006c09881ef22ea4484a0c8b6508220d8426386a115810df642987b3263a277c5c28bc906fa2e621e8c3e316410a0e1e882831d550f4610082051dad0d9e8fe8880803718540ec800100360d9c1cb80911dc6097438c885510364e4c6239344872f090411c809106de3b8c9d582f50aca127c949911505263c221b3c1d90002006c04881f106ce45d41b793aa86cf0764000801b01220dbc7718427079a4cca00dc01b04bf0764012823783c61c647a38854827f0a4c34f8303101504b68c4835680df04b4a6c401b8002076430a801b00de08fc11b8609027d08de11f823904820d5c8c4813f884604fa058c6a30606413cab9914680df006c00081d90c2a01bc30886090f92002420b841b01624a9c14740b1858a0b6a004c6110c1e002483290fa815b129476d406f8036076405880ad079a0764000801b013e1c6442a87ed06ce0e5c05c80bb010e43141ba806f046e37942138111025a45d48da938308d6097c5404397803602b41b3871910b61ce442981d9079a000404f83570d4e46241cb83d1084e0fbc82e92cb16b62dc43648b4287a31a9c1b18fb686cf1c6442d873903b20f3400083e91cc20d9c05c80bb010e43141ba806f046e379421380f5025a45d427c952f23690d9e38c885506ae1a9c1b3842707de417496f897886cf1a9c1b18836815b006c0ec80b103b2000400d80ad010e43140fa81518382507a056c71910aa1fb40ec80010036027c1ab918902a202b45ad8aff16861a4c4e740ad83b2000400d835723120544353871910a6027c1cd83670f1641741f78ab707960f4445380ac87a3248c1ed43cba3ba1d7a1abc69f0d3a55646d8415187d200040ec801b013e0e6c0a883568737177c8b795fa86af0fa438c8855103619c45f9415182a20fbc82f905d093e249a0a8c09f07ba2adc0e08acf0d3a229c353878b0c7602b62cd858a813f1294a2195cd038a4bc47e9401b8002076400d8223013e1824621871710ba20540a880ad06ae0f8c1cbcaff06cf2be457a88c9118e0f445744357963a232c58088cd164e0f4459041518de21294961958303ce47ac265409f83b2090411c82230002027c38c885d102a054472c819513062ca457941518e32217440a80ad87d20f945ca8b9f13062e4a04fc4a5288602d41e591891ade02b400f87790b6e4f849d9401b8002006c8b18841013e1bc437686092b52310c90687150d4221542528366813f027c8b181d902a208762529443097646243bc401b8002076400d808706ea3e6410e401b83b2000400d83570de21bb43088609072e0f342138e8325fe1a842e981ef0b76048418543978c12310c38a885503b200041b386f12b06070c10e808d1f950d5e00d81d9000218541ab83cd084e0544252944309ea4bfc0db8d550bc50d5e0ec8151094a510c05a83cb1ade00a410c9408803700041ab83cd084e006c37886092586310c1cd8714803700040ec861502a21294a2192c309761bbc00d85e286af00040ec83fd06ae12ec0a8c1d90e3221543f687fd02a21c641cb8854897712940df85b687fb1bc430492c318861c5c1cdc85506cf07641cd836715fe2ba45758f9115f10e6e3fe87ed02a30fa40a8435783b200041ab81ef2812572491d86f50e2a21543f6839707d20f8c58b842f16350e5e3fe87ed03b20d9c57a8aff15de1fd457943678ffa1fb40ec83e51cb206545c787f517250d5e1ab849f0d3a46241b383e907c6014c590436780a64c3a1abc71910aa06cc2b28e03091a12941ab84a5091a) (q (ReplayFast.packedGroup 6 0x103474e83272be2363c7d589c904d1103601182ab0c9e1be433f83c1200a1c4c4299057056e00fc15e82a3081a3dac04788f914320c9c7079007259e09aa206cf5d1f860c74b1742a78b2e0aac15382a307822fd41938a8b2be2180c1968187a11e061a1dfc02307821664224896102fa19fc1c2c27b007d0d661df8e98864f17648018a230c7604646658cdd19a6339a0c2c145076252b40c2810328110c667c0838d07623f84a568f0f0f1e36f47d58f3b29a6083c8ff4305abba2732177c6ef0c35097e13585d901560e12103cfe51f8e372c7f790091c7e3b64746833f09ba082c6fb40cf9ef613747c140238782166401181d3019e102c2018dd50c521c34155825f05de081c882840d25b5081e1e08f3b06323e046e4830501aa0dbca698d1b1f561334103431983f607e476a94ad1e1d0c161c687a528610bbe1e08f81080610241c684191f860cf414e916b0f4e0bbc88295ff2a390bbe7c08fc3067a372416c80d706d20c3c9a78d8929d9033e1e08326804716641e0838d0046441471d83590812102c20195d11e76033c32386290e1a0aac12f8f81060a0c3c1b78fc3067a0bba182c3c1071a0c147d588db22d61e9c5568fc3058e0b547ae9005063219fc36246478b3237521acc3c10b320c9e8e88dd4804716641e08dd507820e3438682ab23aa097c8e884090816243c7d590bf064e0d64186836f1e3636fca18864700464562487d1d108160f041558f811b920e348dc916b225a1e9c3a0890f1e7635b474584070731243e8d9824501c63f0c5568e3a91f32864358864e91eb1b84aad48ed9bb2390a3d2d4ad0f4923a6a7c880b05164342454c44f20a122362e090df271d222645489828b1b13f42c6466584fe0dbc332919d114e0b642bb888c8ccb3dac04787cd0e1e0a8c153858d0cca0c3489593cb1fa11636301844d1a2505c6050870f0f9a3dac444817102ce15dc2b086c31c460c343018c690f02012c22990770a6a08842c64171911209fc3e68f6b0142143c824919d05460a9c0b8808b11d2166c5ab912b1a2523a61b6894d061905c613f919d054e0a8c0b88bf50b36051474f41718e1e0db4332817091133dac3e6808f111215dc2b086c311d20c32444cf6b011e09fc1b78e9d01424674151844917ea48cc2cd888911d3180c68948a9a1ba4e3a453c70f2a31227e74e803e912b0b94a6446658f9a0ed4186418784fe00fc050836f0f9a3dac8ce86650e5e022c15182a72be2383c0c3830d0386180c3d0880a911b01b4222880a91131e6c1358ea8910319d448d485f804a25b239ecd4724be0cb239dc6032705012602493388cc3112401f45138e7a388a279c513089a202a15cc70d0d02180433082ab29fe13cc15c8d1b0e764a5215cc2ab0c021c3434093f929fe49dc15c484b8c06510a40cc5c30feb179c9768f668f9313ac453430989520c223d2cf3303dd1e86255822103c51e469ba91848f1b227c915475fa52612346ce473f905a176a39ec52b28d6287239dc40b02d60ec2206cf3303e90dc694b92c7081a0d2452283711f590d2630781c11f96309c0458476822719b497a86b122be044c40c881b0692415c41e8f670dae1b642e395648e370cf471946f587d626e21d7d2690e1e0eba372d3831a8e4d3c16c46c986660cdc12882628d8b2d8c4e6822914b51a1e11092a28ccb1764055850f2092166481c4663a95a061a32cc3eb17f10fd61f983f52ac9194e151825326f2335230dc6f12389178e290924c8b8b110c22590e4880f040c203454d8a06529a2a1cdff173a0fac54b45378a6e2bf41f28b9c8a6f0fa435e406f847e01ba12ac50704a914a62879049112e1436341903e89ff049409a8c271a0d13f61378d0684334b0ca2180b52b0602fc10c8d6e897753c46a844a38a5a061a208c15f1be5103e96184a50441101e15592da835b3f34aa0851103590ff624f8308879714b42258556878f462434f43978d5608421bec2f903c50d9e29b8c6a86c3383c96143578116026a1a9d4bb1d220eca11ec13104790bbe8548368854b100c1d9425f80520a8ca59421d889608720fbc09103ee4c0211bc1c107c10886558869c842f128c40540ad838246d204fc0ad0de2027a000c0430001078e889802e835314cc502412d81223b8c1cb9332800319f40004123858a305a086c609025902c60e0878c803707d40f881211d6d00060ec80010162024438c88551036006c11c8241021a10949d58e9d05ea09742b2861b2766127c2f784e90d39043640d93c703b200040588c47084a1e8474e401b8002076400d80b10e32215440d960d260206dc0888129088615349e3880b021a3f2c17c8dfb27564c5480986a309de28b4840842100e21b149c490a50cb10436048821120de1162058c1d9021a006c00086150246009420e84230162183c22588b0816310742128241047e08e41ab812d0162283c1ed412383b20434120823f0472006c00086150886112c0388123046e109420e8423035214ac0f183070d060f1c87c41e3a3d61324b43919925863db406384e900520c1435041a982e616648ef82a521c9048e00081d9021a1c6442a881b278e006c2258443048208e409481e5224615342a7880b03c63f2cac1841d08460e6c72c8123285e262438583c682473f2c10b918928f104360ec8001003606dc30a812321aa) (ReplayFast.packedGroup 6 0x1240e095f1006e0f048ea804326060c0caf38403006247e42138363024e02ac099889d0e2a216c39c8207057a02bc0e6869c840f17647f290090c7620dc1f4890e8267579c9818303060247541e08037009257c490581c1037a100c01891f9084e159409380ab0a4a4b540d782bd0e32401442d935d0ae615bc39c8d93026613e427b40ab88064c0c90595e706060c048ea83c1006e0124af881c1006247e42138127040e180c9628221030e41247ff8ffd057a02ac29281ae840f100c981920b2bce0c0c8ea83c1006e0124af881c1006247e4093820701561764294420788060f0421380432bce149496a81af2b7a0af41588dcb1e7e3d84182817f200a3a349ae804f1f95049e287867f26fa07d40278fcb0442344c0344031a41601240e081d3078247540218403047e079c0c281af0e1e00c40938163a4da225a093c50f02c6018c8248fdf024e38e20b1c2bd20923ffa018c50f006104ce1b186dc824f3d6cae58fc0806319fc1e084030086012411f818525aa4c0c180920b04823b140d781e7006e4754af381271b264f342cd8043009208fc0c295e72606100c18191d5078200dc90581e7035e0c041208ec525aa19fc0938d9303a609ec2128d1300623f8471d83bf1f85049e962812709ee15cc6ea412783a615f42b7827b024e0af415d90f8824f017c161915880bf3f948068e3f1f8e0ea47b04049806e0f048ea804326060c0418195e72416100c02f84270092049c3568133258a55ca099c6ad0cfe0f042138631041a010c353818709aa1b2c6b78245099a05dc292889d0e2a214c82b816302663f7c7e08e391ffe082c19f82cf0f2a371a099c207026625b2103d5730c4a3fdc25b8e3e826704cc54f85c31535058e7fe8ff51c7a1c7c25b8b3307da2aa2034c0ab20923ff2024c0370782475498183012bce058c34e804920ce132c071806882c7061c26a806880bf010caf3805f0f1902666608f671991017e02f8375006e0f0498183012bce02646c390591a3613c403486ad058e0b2487c40998cfe0f04905840320120b2415e86ad076202647e6405f806e0f0490584030b7a017c15883b12b8216cc7e64099806e0f048ea8098824f010caf3878c81330124377405f8b7a0dd401b83c123aa4c0c18095e700921a740c380690d5a010c3c640498de21bb42d98fd0806f0f048ea93032bce482c20183cf0d36283c2e9804900be00dc2128099024e00dc02f83c12416100c0b1412780860e3415e82bb2532081c33f86ad201a3f9479f8dcb166a082c20080d51f9a1e4c09391451db1081e9b28207112e4032103c71d112e3f9204cc38d1fc6402c7af8f3d03fa0d341fd87bb22d63a647c182bd2532225c804403780be012490585d30782010c98183012bce100c213910f064e44f496a803704863b1424f84a901321ab40558f5f1ffa3f1471e831f0685017e9059303141e1a6c1e080430602100caf882072ad6109c0c2805f221e4d744304207a41606f40e0930307820c0c2128d1b094e202c10382bd08da06ba103d20b03824c0c18181bd1a36129c40584eb06020dd489f869b2be201248ea840325320f040218207030a37549ae805e840f0f0403690f880934c0c181920b0092070489a4049a416174c1e091d500864c0c18095e7080625142138049064e44f496a82b7056a564401b82431d8a12a428882070cfe1e32193d3030d360c049058fcd279616c4254832704863b124a2c3c12416100c1588163835e0ec40b18fcd0952346a152c2410ac906be20181af0549250646794d8925b04ec828478d8f1a516221ec0a10f9a3dac1b7827f02ea10f2493d2c50c0216aa48fc21f20d9246e3018a5c913f14842e4924c8cdf180c01382fb1cee02d4072447986de09fc44f43f58cde3b2c35886d708f20fd4a4549158cfe4e12487c71d169d236e1458277101514c62988da68f4b1bb4a86950a8d2b1a54588478f867a3a623acc0db063e0da2397c1f503e20414acb435586aa33f4688428f8b4e09461288043051d1bbe7408b3480fb17cc831807d0ffe200440b87e70c2e1b3ca3846bd8cf64e7c9d2861e8c9f4894597934e8af71aa42bd461b84ca186a323c0a10c0602d4a2184a51d020bd40c392928c37010c5c442e7939a0b9c4fb438f90aa214c3fe9057071d0346068875886ab33f41aa459785ea0cd226ece691b4605ec75a440d80aa016c6e143859d1e39fa1acd005071a441416a82cf1c763f0c7ae833d06b10c9e10786628633140c4d9418789d21b2a0c2c1870cfe0f0401b8de7004616648028185220a0b541678f6b2a3a074c52441858782008c01b81870cfe0c9c1e0818504fe46720c2c3c10b32372433f9005014a379c20d818506323a2a193c599200a1124312803e830f0f04011803705de16641e082b9030d09a63408187854e05f45458603043100de011803705860ad494c82bb078244147b583af0c6a061c2cb900527c619fc35e8afc830f0f0494c8f6b075e198429b403784d2008c1e083270b2e05146e481d3030e0e1433f8b31057a0adc3978fc31eba3ccc01b8ed50a463cec20e81eb1fc238ec1dfd4cf1e010e161e082ab02fa2a2caf886031a8d0c9e01183c1064e19fc2cc844907090c9e01183c10b321124153d0491b0509a601183c1077e165c6e48e8b054e19fc80282bd056e3f0c01f8f5d01ae))) (q (ReplayFast.packedGroup 6 0x3461678f54810701140708e2101d23c9c0758f75019e3dfc268805b019603447be8433010605dc0ce8e7303ba124c03fc32d00fe18947aa4083808a0384710807301d23c9c0758f7501960b3c7aa803b063e03b43a680831b8a476425a8e7303a61f42076c0cb0eaa0cec7b989230c8a18fc340916d244d03460708e2101d63dd40678f7f09a2016c06580bb096e10a41678f5500760a5418f874d22721f6c19d84971ee61a1473240cf81ce03b47108daf06da48fc1848f8701da03c479380e71c4203cc7ba80cb0e821d0c3a2874f03fa3e041be8e73062a033c2a7907b08621e1c051804f0cae19441568567064d033e6d78055006601cc7bd80cf08fe153c027884d01a23e147bc8f7302d63d5414a91d9096a074c0eb90b326be3bfa0b5c16b0c4a12d4128830f01050c566d78033075a3dec23f804f1f0a143c25a829501063d5418783150c4a09447b943ada43e3e020fec1fd1f010ea625a850e86fb1d0c3a783211b8907f60ff81fd03f63e0c7bc8ec10ade2c921b6c0ed1b5e03c479383599f021ca40bb817f1ce6040c2a78043283d0d0e1ec8f72864f48ec43343099f020c9c7bd84df01e63dd41a080ed1b5e01540738e21006601cc0788f27019602dc18483431c561d148c98d6d02ee1ca47998e72868703c479381ff017e3e0a184c0f11e4e0c240ff81fb1f0615bc7604309864e3dec26f80f31eea0d040768daf00aa039c710803300e603c479380cb016e1d543d1919302ee1ca418487590ad215d40b48f5504a644da196c4550e9212d46af8e72864f03cc7ba834101da36bc0738e21006601cc0788f2701961e1c7c0921f0ae63e0c39484e103fe464a184cf271b5e1ca40bf91fb1ce50b260488e4b09f2167a15cc3c105710a0e04882b1094a510c6fd86a10de21bb417a9583050644dc19b42bd80862ee215dc27f007d0ac60e1853b2b050a9e04f802485470cdc198808b06f900be8fa8603016a0c0c226802e85074a4c83085b284d31454949421da9be48120d5c52d0886485c89941a385ee0c0c0124187810a06ac958417d80862fc40be8171843a061c64681a302e24a5c6a7417182e2354410e8187191a34f47088b7f1a5505c610e8187191a068c0b88c41091a4a5c5bf8d4f1a561244660929309f234f41348d5104f71c0c2e08f2284d3068c8478896843b061c64681a302e231041f784051aa21c0c10e8d4504d2353c3d592e310d621bc41687391a7a09ec17293990bde141c65d86d684f71f340d1426985f61cea10ec187191a10140d1821d05f64e0c1f08349008605f45f8421d9aa205c4620870307de010c5f883770346353c3d585f325c63b3443582e5105a212466b851906de087466093ab02f90876246804317e2061c64683eb09222b7c76d8d2a840f4b8c43787391d9a534446c8776839b08a4444418787c6061a0d1cb6f07d2061a0b8c18702e20f8c6464171878200240b8870f00862fc4905825f038a05f20b8c171030f010c5f84171a60605c417b83b52416100c1e0836f084e061c89b8ee2830f079c0bec3eb15bd05c60048e7082d71894228416387d62b6a0a3c5c323422c0a099c043042104be3a983e91b89049e00f95b4821f14c4087847f08f6368a087cf430902367a055c59d0bb101a6004802480bf4eec5f54049912e1a0c7ff40318b223752008c043006200440c24031806209fc1e0804302e2163401f40118062180c05087811ed6012c759827f09fa0f0402480111016088421a8445088e4a1401f8268809300c41b788b902ee180c05087810f9a0bd47b5827f078200241c680f702be012425a908f0c8e1124044839b098e073c2c885651fe60a0c7f58f0f1daa400c26685a1085212540ab909f0fbd01260af802b00623dac025836f04fe13f41e090b30a1e22a427f8069021e10440d18877025d00c630183c10086002409981850e1e31a401884f30156498429a812710d100c61e080430266061415c8c6924da1c3c3018009003e00b4a8482a30ca6433c02f82ff0ad2233c5f48f8106b21b941b18031009104ce30183c1001204cc15c8d47028e495c139950905fe05ac0b1823f0759058e266944d0cd6542417f8273048e00a43018d47144205dc1c681630bb207440e686a7202a061c03484490b223fec7c08f3b1fe63c3c0be900301ba17942d0911720ba3482034c5d900d107362ec92c507fa41cc034c03f00d1058e17f8163061105ae68d8afa82c7167417f8a0f0d96061c1108687099a16443718feb1ff63cec7f99003096a03742f2842903fe12543248232828f0f0415c860300121cf46a3832d02be102459794df226a0252099c603078200242b0857705720cb2093c00909e60f040218185226a02ae1b6803f0b360a9a02fcd75101500c601883750192002423781d10782010c0a38fcb1a260a8c8aa841903dd00c61b7840b02d600c2024c8f917ea286433f948a806f1a0c44b8e8c80630f04004913d2a1620246a34009a3aa010c981830308060124018800902c6061403790fb088a225a004c0490062482c0e081d3006e0f048ea804326060c041818403001255ac213818503ce1c3c2658187226e4b14341805e80130124018804326060c0c20180ab0a4a1c3c21280091a26250437940ab806201241e091d500864c0c1818403030a01bc87d821d088a1a0c2424031a416) (q (ReplayFast.packedGroup 6 0x464c00983390aca13a47c3834d068e0d0c7bc4161a48a3dec08f8daf01da39cc04b8f7d1ada1d043ed83a914dd056e23f8f81248a3dea097cdaf01da39cc04b8f7d03aa005a08fc0d120e903fe07f811d9c42020e264850e802f005c7c0403b8992486a00bcf83012e3df490f8f7b00b6135c08e8f7f0072251c23d8e2101063e1416a82cf1eea3d5400b8f7910fa00ea00bc0dd0a0e005a08ec0fb1f0500e60768e7303ba00e2041c1f903f6020a07ec5e10bb103de278851481a706842cc40979f0203b473980971c4203dc84a80fd0072077479380cfa3d2251a04bc013098e4df4428827f019e00fc8248f7e807300e40768e73012e03e4760801300ce03460c98f80807336bc0768e731efe034c01c80cb00d61d0c3a7933501a23df204bc0971f01042e20e8f78812f3dfc06980ed1ce600e406580971b5e042c7be932f2669042e04b80f7212a251a04bcf7f01a603b473980cb002601148f480671e4e064c760810b1ef6134408e8f7d0866025c07b811e812f07ec01c8733012e12d46b0411f9efe034c2f28f8309da0d4477f850100ae03b473980390196004c040909d04060ce49078f78823b134402b80d3007201cc25b8429010224443a8874d0ec61da439687db023a4d2c1bd84970ab2157c2ff86ea821747a4793801300ce064c76081fb1efe03b473980cb243e042c7c190950bca3df425b87328217034c0768e730072032c2b585731f063b0408080f90ece1d3c3b08081023e12d429f8045242504268b68590820303b473980cb0aa615ccafc8ec081a3004c0689687128d03de06880f71efe03f626180ce81ef10cc27c855301da39cc00989471f02011443191e900ce163c2298e211e4e064c25a8d5f1d821d443b4934a81a3040484a8553258210cc0768e730196004c7c180fd1dfe042c07b84b50986131c0228f7f1c4201c401c81db01a6053c04084570ea22c3c3b4816101a103f621984eb212a004c084907f0b3a03f4b438f7e81fb154c0768e730196004c27c84d301fa3b040cc85090bca14040908f271c42079c93c40fd81da15cc07e92cd1375042684a8553258213ac21980ed096a130c2638f7f1c42034c26981211d8215cc07e8109259a01145878456824301cc0768e730196004c07c82092276369419c87671d8a1d3c6af8f2681ef36bc08090950aa603b4739803501963bfc08584b50986131c7bf80fd1c42034c76081db01ee0202085d095133e41fa080d5d51f0103fe0768e7303ba00e40658ec101f203fc2a981010ec6047c29f8c6e820303fc0768e7300261d446af84b524364d6ca9e40ff81da39cc07c81dd0072032c9a58767213e1d84097811c80ff16849f5401781da39cc0658013002e30347108233061e001403f877e81fb251c2b98f8081ef49d407e40ed9f0203dc076859081ef03dc7bd80131f02289c6d780ff08fa075a07fcf810aa603dc7bd80ed1b5e042c7bf818b1d8203fc8428f2681ff36bc06584c91c42130c7be847f09ae10a406684fb096a0484233923f03f61d04adb87650fb6211c0ad849701fe040438385f90d722092090cdaf019a00cc065874a821703dc23e8f7a81f7004c84140f7809e03b48eb843108a612d40858eff024203ec01480f702063b040b58601112631ba0b5c2010862032c960847508e65254901838b1efa154c06384cd1f0603f42d087670eea1f740dc8499079e0c349d3412181da013c8eb8431002605ac09088651b5e05cc61486231f0a48ec85284e509023dfa0b9c01302422194076804f23ae05cc31082de82e7013c8eb84312476189c32584750ae23e020b5c0ed009e475c8958f8101da58dc2c8410b81da013c8eb81050862114c07d81e9161e493a07dc0432c5103b62a78f8081a303f476040cf80265402065cf8101963c9c009817701a23dfc08580cb1e4e51540658f2701a23dfc8cc80cb1e4e033c6d78e7302f63b0410780fb01a23dfc0bb84e709c603b493281f3021207440d794cc82175b9412240fb82ee05cc0688f7f03fa13147be84b501963c9c0b581e71dfe07ac73980fb03a605dc0bd8ec11f02042c079841d084a3e0c7bc8f7509b2168419f80d70e5507f606881d78a1e3dfa0b9d1051b5d05ae06889b51efd03ce10780f28217032c7938177041e08147c180f3a31a15bc08586630bb103c684d84811f0903b60b980eb80860612068c0d10196109479340d189f205dc0098c1700ce36bc4a382d9086230a47c0854b0a9e39cc0bd8ec10ae6426c23a40cb819636bc067c1770026019a065c06504460d6203fcf7d00f22132009cf81019e3dfc0098f85090236bc07586d51ee9004e00980bb0bba17d493d403b8da63e1a009c0cf1efe032c4a38f7b01d60384074805b09a211ec7ba8e211e4e3e14039807f0e9a1d3c01d8f8706821d5c00981f903f63e0c041ceff1d82064c32f403b81d63dd402d80cf1efe13440748f2701c23884039807f0e9a21347bc87db0f2e011407680831f0600ec7be8a6f0b3a240a01dc0eb1eea03a479380e11c4210cc0788f7300760342041c0e91e4e07fc04140f18d3216b49c493f0807700ec3cb8073019e3dfc05d833b2626427400986851dfe3e0c2d784b281db033c7bf80bb096a12dc7be84331bea12bc22a8f730d0a18949898f5480ff011407684b5096e3df4219807f08a6153c73940ed852a) (ReplayFast.packedGroup 6 0x1ab433f83c10d864754905859100620a0406c82c30359081e0bb81b504d60c3c3cd825f1ec63f247f381c9067e0e546e6806d058600c48958626840b038c0f3820d048a09ac10286ad0a1e41243cd9000840b023c22492190d06421c171420381da19ba100c44511d1014e641805300862e541f58a8f08f20652029c04318fa2e540298c830cfa08044f78e7b0406044411f930125f1080e642917b07d2215458e901708b108066418177008631f4000867d172a1c641f4885510b62c7440d87ed040232148cb8c8107820dbc011820304ba467477182ab220a37f2101c52b123a3ba2100d42b0071014e641804318fa000433e8c4f172a321437b917b1d7e0fa49a1805310aa216c01c8b1d190231fc40d87390e1a187c12e82ab273e0f04353919d0a2636fa0fec6b10ce6522a0fdc6750cf62b5a0fcc5030ce24edc26041eb8d56051a0f0cd3f251633120eed2b91a1104260848b1083b7045456941d787d227320eac1b9139906660cc89b8831b0f8c0c641b987d206320ccc04307d602320b2c08d07d227040128164831b010c046418b83c20d920b9ca2f143e280c5eb8a3a82d746949ed412f8c8e0bc204bc3650e25023604b89dd011a278a04bc9e313ca1bdc04b89d50a0604bc33f8879017a059435382111a3a26aa04bc9e5012e278c33f89e50dee276c28390fd017a16f42e082110d12276204bc9d70e0256644ed90fd13c5023604b89bd13ca0234108867f26e1025e187809713c902364f289db0cf2025c8bd885510b6217440d87e30fae20540ad89d3135605ac4ec808d116e27520b5d17b10a6415c42a87fd0b8242dc7b3897f0d4e277c1e98ca924dd02368bd885320ae0a0c0468248812f278c4de867f22f6215440d809702c308442f983112725025e4f18001137a002404b415b80120002097c9d50cfe074c44389db06ca526a090c1c91619047e6f48a40823b1bfc3828d168217417c1ed41098c3630f2080c3370662023c17b880a81ff1aac10340fba2ea0cca07bd1892a9103ce882872e81e309fc33740ed8c06054c13b828b2c1212ac40540dd85e610141ef40d988060364222913281b30a2c0478ee281a7423c15340cf8a3a0e3a066d3690421032e1588a4b08963f2a05ec6ab28fd028e023810503d2050204bc3e513a502361f7808d16fe1f0c0b2408d93a60fc44e881850a664b0c2de89e3288e1a9c67d8f6713bd020e15884a509964a4c52c808d1f960c2c17f80b48103119455e407f847e02440f883cd06de089c9d5406b8df242c431c405781160cca01ccce5007600e40008cde8073339401c8b39057600e459c8043176e423c761403b99ca00e459c80572bce00ec62e405799c619fc1c6895b12be339c8bd89150d56216c3c5905b0e72082c19f86d709a6037c3ad87bd07f600ee1f18043176d00e602194d680333e548208633204d005e7cb862f2051004e7c080190862004c2a984710f0e3dfca428cd9007236bc00b8f27007606448b382ef01e100ee00c84f11f0600e46d785530f0e3dfc06c8f87099a03b47398035012e3df403c80cb1d82082401d8f750682464a01dc01909e23e0c7608209007236bc06c8f8700aa005c79380971efa01e401d87451cde10647bc403b807236bc06c80ed1ce600d4065806a802700ec0098f81007236bc7bf80d901da39cc01a80190196487c7c191a9020100ee00c803b19b2192c32081091f01004e0099079003100ee01c8daf0032005c79380971efa03b4739801300ae3dfc272878701023b0401d8e21019a3e0407b890b1f0612d426c8209020204843b38eff0eea01fa040cf850072056c6d740579f0a00e42408dae80733e0400b91e91e4d006600b8f27003200e402b818d20e9015e01c805703a6005c793801901da39cc6d780351f02064405e8f870146020c71080cf096a020407981f3083a1d347c194cd1ef21ee41c683fe819f143c01c40a3819a047202bc0171e4e00641078013048a06447c040198032015c2a98f81002e034c79340579ef6025c7be842909ae3b0402b80cf08ce028c3b387dd092e1a1406e862904d503767bd80971efa10a426b8ec100ae033c23380a30ece1f7424b86a91f0d03461ec94ba81473b040768e73002e3c9c06580a2819f03b473980171e4e032c3e5909f0147577c0854019814603b47398daf006a015c76080f9012e3df47bd842909ae016c00b8f2700f2032c4a380bd1f0e03ec7c18209046a00643b3876f048e1f743e7849708ce1a149d386b92276035c0668f751c420ca4a5540a39d823dec00b8f270ab63e0c8f5894680af015c1d48f7e80af13e401cc0171e4e033c7c0401781fe00e4710801700ae015476080d11b5d005e00b80ff1efe179406e80971efa13640ff807901da39cc06580a303be44a2051c0a31d82058408f8f87068204bc7ba416181fe00e4710894701a30344882411f8862480ca42870b0ca215e437940a381fe005c7bf85e501ba07fc0768e730196028c7ba812f1f0e047c3b487830f11047e0768e7301f2005c065811e825f0d3420d8f78814703fc7bf86d301463e1a08fd34b046a154c9108f7a814703b473980f9002e03fc7bf85e501ba07fc06586d51f0a08cc05187831ef61da411a40ff81fe025c7be801709b207fc03c80ed1ce6032c08f8daf006a03540978eff042a3e040b0859d13c2))))) (q (q (q (ReplayFast.packedGroup 6 0x105c1dc40ef809e4f3401b80311d2203bc19840338e1e14ac2a785892c6210c4a4a852b279a155c3f08032809f0784387852b02d2013c8d2845510164de48098043033507861e0844f03c1011e0238ee283c34f34867816925aa00dc077827f0c0e06761318330833700cc0a04187a092061c2f6880f1022204c40d87e30faa1ce441c9049046619ec24193c70dba1b5c3e382ed03c1061e69f8d43196e22cc69c40d58d3e3284351409b8116026c02881870b2e032202ed105079201c201bc05d0e1e14ac01b81671f7614942c794bc806f010c18393cd0c06017400480d5006e05a41e0836f1dc64b548828683074100de0b4870f255a0f0445382b7112e00dc76c8dcb02f60b0a06ad3cd0c1e309c387852b1f9e012c771405d8e1e010c9e686110c1e01741b7852b026a3f3c09d80d480bb4f34183810502d2180c2a9830f058a225c02e80ef071a105c20e8fc71db23cfc78980db27ca1db439a836906760d047d78697201903be20d87a481ab0e4c433922f028101761e092d4806700cc02181450a9e0e9c1e08406806700a4015813523a603bc02e8177020a05a41c68edf078a2d5c75d8efd033606749758f211b52188406a91311ec200cc70d8481136a3d6a077c01d00520bfa02ec3c504ba0c240b492d5114e00ac00e8a0d00521c3c91e858709e2554c02e821f1bde159407782e2861305a496a825d00561d240ce92eb0c42106c1d042ff8c46344a178d61100490bbe2a287091a2d0b7e82f83dc8587023415dc3e3031506a60d4959e8563408c81e86331f250ab61978e9105b90a5657883e91b59092628381ea843b180c34f873b09aa0872118c2110cfe4e4a0dcc043177506a6014921923a5062e4fb867f13f208c40d486b113e618240dc870d052a27a40c5923513d9062e0c589eb049227e214ac2b110aa1fb40c590b513d509262e489f713f206e411881a90d6227cc30486a7031627ac290870d0ff2116c8fb41b993ee06e400089f0835306e44f889f713f21bdc9a281a913ee0ac442a881b037227c411889f910a6415c0c589eb291a27b442d87391f6e0d8ca2385bd0c2e17bc3f6825d05461ab485a8a4b13d108c60dc89f10562214c82b885b0e722154416881b031627ac4fc89f7112227d42f986ab293e4e4c2ed8fb70492172c2e68311049615720dcc05313ee062c4f582b110ba20544fc85c302ca399c6b5850713ea1a9c4f38231109627b20d4c1b91381062e4fb818b055a27c433989f30086028414a808c831722444fc81a913ce0ac442d8739167627d415689f1273e1a9c962848d00a6217440a88550fc64a2c0c59240856327e48bd89f6835306a44fa89f713f2059402941a993ee19fc15689f10c060ac44f489f913ee45ec02980cf035227b2158c2ad089227c2156c04311860ab44f389f713f219f48bd885d102a216c3eb88550fc6206c45b8052855b27dc33e89f9011a0fa44e086f7268627d415680cb13da457402942ad8c2a04b214ac3e91381059637b86850cfe0a54021808d22f6216c429873920ae1aac48a8e57293e1c8436b836307c616f41f784f902ca0ab4501873713510ab602186850cfe45ec42d808d07c6465c0b2429580860a5404682ad0d0a19fc8bd885320ae216c39c86ab1cae527c9b683e3216e16f41f58165056226b44d880d9135d0ab633f917b10a6415c42d87390dee222c44786ab122a527cac0872107c61b5c06f833f0b8e49aa14ac0430cfe45ec42987b320ae216c39c82ad052a20b437b808d06ee1aac950949f0db21c841ce8b548563423c4ff89e7268227f2156c6f725550a561f28685061e010c0b2428b8cf61532141c25d00610a061f8842c84bf141c40c41cd8dfa147a08bc1170399096e00483ae849319e436b4247801249a208ec6f9023909161e186c2846b09bc12d40078d7e001a0c4c177031108ce30a843a844f4a641d5420d84fe00c2103c3e300a506b61038053035a2f7c5f180cd17023e445f2420797c603340008bdd041a084407880e2835b2f8c0668001040e2f72066cbe3041a084407195e7035a2f7c05080cd17b906b633f80e30c521be40d642158e721f9c40f86170bde117a106cbe3041a2f74071867f26e22f92106c0e301422f7c07187cd05ca37b45f142078142038e5f180b3840e02cc0718bdc816702cc103c391004a0652059c39117ca1bdc0598ba70892403c42a81950fda0a9c72940b397ca1bdc25a80b3040e5532059c20d007e18945f28ba70dee140c770829717be116c05993fe841b2e9c3018be50dee1a74103c6a710f106b6029871510a6415c42d8739061e24044828bdf17ca3d9c76486b104160fcc41b9565291106960088210819b2f8c33f8be50dee45ec06688550422206c3fe815b01c606b402983e714d20694103820d17a106b65f18bc50df603341088be30cfe2f1437d871510a6415c758803902b6038c0298be5035a2f4431d85212bde1c8a0d2cbe321aa48c433881a504222f7c12e80e307820aac8ce420d8fda10bc01c420797c619fc8bd8855035a4b7c01c4205894a33ec8b89292835b0c3c0ad8053120224145f28205035a2f7a102c67f22f6216c39c83f4835b1824386923481c72f8c0ad8194819b1a140664095818e12b2018c36f036a482c98191d508060f0417b84271dc6079c071820d040a09143618095040e) (q (ReplayFast.packedGroup 6 0xfbc0689297260a268a087c09b00f201d44bd80ef12ce49fc3ff87ef216903ee1f180ae81eb026c4c5897b0b82269a077c9a70166229409b891301de026c4c580b3114a04dc489897b00ea01e495a83e3127e200c43888011056170403b90d512e2099c1f48f670d221a9c475894f2a92268a059c98b013625ec03a807900e601dc02189130166088c11488c1134e4ad42e0880110061f9c415887107c624fc94883e91ece1a444a988eb129e268c048954905f64a5c32e8e2c8167026c4c5897b0086244c07a896700f202cc0dd897081eb046487140b3808602cc48940ef87d62302059c3eb1182003c068409b8086244c04d80ef134602cc46089a72be224ac38189a700f201dc76783ef16fd03be02189130166230407781c507d24b1c47540ef8086026c48940d187d223aa059c3eb015f010c489409b87c624fa02ec0431741012e15192a703c500f601e804b013600041f4830f228202cc034805d21ce217440a885b0fae21543f1881b07d219fc18788b71b6d026e02e90e710aa206c1f4830f0d5a0974021823102b6292202ec04321ce215440d867f00960174296809b288a281204dd0e710aa206c1f4867f02c1017600083e9035a0174873885320ae0fb41878a67149242dc004839680bb00041f4804b061e01a48a080b300ba0f948bf8b9280bb00041f4804b228219fc06590c30421012e02583ed061e000402183e907ca017403482bf10862e4202eca651086298a01ec04300020fb4187803d00d24f4201ec0430079012e0218001061e012c52482450782096a025c001061e01a433f86ae807b0c3c72c401f840e06b2007c00f003e07cc0488033009610f4007801f007a1c2c0f9809119c2455a025c00f003e108c0f7403d801e007c0f78423001e007c0f98091006610f400f852b001e07cc04891ad086243542a88ce100ba143c1ea401f801e3384094854f003e3f2c04d803d084607c4025826f0656422c351404b801e007c0198ce10a9e04a47e5809b007a108c92c8df10272136c025904f1c9e1a0c8c7409b860e007a01ec54f1baa00cc224843c803f153c86a800f19c2007c01e8443234a111c218870b0d06293a01ec03d001e14ac0948ce11016026c4339379069e1f340b5409b8e1609ac0078ce1025200cc2a7880b21aa026c2c0912323f64964b72921129f209dc01f817502e2412416082b081371c2c135800f19c204a4019854f1016435400f809b018a08e4852925904364844a7c8277007e0dbc0ba879b05821cc204dc00f19c204a4405809b161a4f54048911d009d026e01e854f0066026c8b190a50425026e385826b0a56003c67081290066153c40590d5003e154c057858b20fa161404d90a4815f09ac0078ce1025200cc4058df121aa007c2a9909321061efc04dd293099a4844a7c8277007e0dbc0ba879b20920b042118f1f1bc63bc480c8f97144a216201ec54f0252003c67080331be200dc29590d519c2007c094844708623bb438583b705be1a0c2c584e7110900d679186ab0dbe3e2a00fd0a300e203840f8400f86de007c00781e503d200cc010c0fb084d003e00f81e906de0ccc00f81e906de003c0f281291dc6013c61382b305960b345098021037a0bcc01a856501ea110c2874035803e07a47718129184e0b3416584690a9e110c5274021861a02e406180c70a2a0744486943b1109003e00f81e503d204a409d8fcb001e10840278333066e37e4613852705ea0acc16582cd0a1e03d450980c903a2031418d400f803e04a409d8fcb03d2435401994cd0a56008419986a3066a46d41b585d3001e1614a3182530745008600f81e5006645d4751401f803e10dcb108035003e110c86a852b0aa2008402e8431088e00cca6681d30d06225c01e824103ce0dbc197904f231d00f62878a3d021e050c5008f6f1bc23bbc01e852280bb47a403880e103e900d600f84370862111c219844321aa00cca66836f2c4200d490095ff256100d628781d30d06225c51e805d000243e41598a4d206e409c6f08fd51dde3e5403c84d7006a035c0bd85a30bfa28ec104897e80bb143c8248de11dde00d40bd8523141228cc3058844803f435401980af01de0dbc00f845504fe143c02194cd066e00fc02e81e720920b0c022cd0109b9007e01980af01de0dbc021852b03a6154c00f808b01360144227804506ae07d4197859d04460c3406382ad1b0a19ac34185b30c5216f40c380010e32217440a80d112fe17a453e40ef86de4c0429585510896421c04880af009e202c0e1908f0122013c9d58241084603bc1869101018e09a2077c03305ea0c1c13640af838202bc22580912602149c212804e815f03bc01380ae81df0704077808b235a202c46d82f705e2106c19840ef86de0704613833681a332fc9208d3a815f11548d6809b00a211da027d18b066d012e016861105f2035201bd5d3101500ce01981e1006e1c3c2958d9b006609f4155870f22fa05a40cd88a6806700cc02581e124222872019c04b0b1e059c2958551089600ca025c04b015e0aac1e091428097561c05793cd0c8614aca35804f006e03448be804b04c61c3c16983b28097012c19b40d18e1e05a41b380d1077102be0f080370e1e14ac0778443279a184c9bc82570662108420d80ae81df078401b870f19fe4f32027d3cd009e1c3c07795390337) (ReplayFast.packedGroup 6 0x28ac52185db1caa17aa03bd2e1119e3b6a03ac047091a01ccb00811f031a062c76d81c525e235ec29980dd29ce20d42ca816e808f01cc520807505ca0754021808d008e20bc41988170fd20fac4dc80771ed63a4c51c4077946601ec94595ec808f01cc52092832992011c51c407583aa01d412e958680eb07543e681d500e62904021808d147217cc1b783eb13724eac504833300f61872039c043011a0aec021808d0dea01cc51c8043011a009c0eb40739486000c021808d11420fa41f583e3139a26e40c582fb16923e2412e804d02fa044c519404d85f63e92023c0a102f900be31a8e26801b39043af880f2549000e04d8003201e026c37b800d0086245a006c09b0dee1bf449783e301361be44a791d501361bdc4a140038006215400680470136000442990570f6e00bc492899513361bf4039893b05f601341f79296809b1c84764804c80e701d403b9280809b1a9caec894e805f003442a804710a6415c3f18043009a1a9c017821111e2245c14088f312364b7447b402f809a00bc0068855008e1f8c03c807307c602748478161004e261c9458950813b358c8d8891b0cde054c07690c080c30bec48d821c809b00bc0068855008e1edc0268060805f026c006804310aa011c301827f005d0186021807500ee084447889171a3a4a04479404d90aa1f8c03c807307c60134945809d07d6018204ed08f02c24a6c4a84061917e3474457404d930e347402940478136000441687e300f201cc03b86911336010c48b898f2516255c84783eb1189003642a800d105a01dc03c8691008623bc1f48916801b0034473804326a900be01f802f08922592017c07900ea1ff493f8977042203bc1f580d3117d003603a809b000221543fe8079001a23840178043007e198446488d307c60fac93f88cd1156034c46b402f90aa1ff403a8079005e235c47792b511b900be429905710aa1f8c01788d125222372017c6030136212c05a86a706b64d3c017848f11dd00361f4804310aa1ff43f1807500f201cc1f683e5115a23cc071928b11ee027c48b92b511fd000e04d80d9007a215441680d9251e1ff403a807901f6000c00680092be225dc93f8965001e25bc4c3400d90aa206c06c810f105a4a3c04d867f0ffa1f8c03a807900e603bc00683e3008e003c4a1893500a637049458937019624c2023c3e325be24ca006c855105a0364947881b021e03bc04d867f001a4b7c47d400d90aa206c06c810f013619fc429905710b61ce43fe87e300ea01e4039800f122e23f40d68dc12516446c47f88f7040a253a001c85510360364416928f01f6043c0b483c110aa0364416928f01f6011c40d810f013601d400682c30006018402680a7065602a404e86ac815301d403c8f0b24c63b42053c07500ee3c0c9318ec6813b0b0c263800280c3026c03c80771cf23a1c194832b141e1ab42628384809b05340bd804d036244146c8404da20a35a2001c07500e6000c70992631c1a05ec0bc8d591c2e03a4ac99554801b215406c882d251e03ec40d810f071a216c39c809d001a029c054807302ee013493180611c1a055c3b6873506de0da4718406186de013404d867f00f201dc45c81cf039614ec03080e7026e1b4c7df8fa10ba603d2073c07900ee26840738fa701de16cc17a84e70ac901860e58029039e14ec04d867f00f201dc0308fa71fee3fe419593892b7e1ab434b8e8080c3072c0e7853b24c6026c33f80770ba603d47d78fb127121354b01806081eb026c1958a0f01e904de04d807900ee1b5c7d48ff10d4e0cac2e980f58d5a3944077404d80ea01e403980771e163c0c7098a0f02cd011e42a80d901ea013402340f59036043c416928f0c2a04dc09c8149078203d40a54169801246aa0a5c145020f00cc01140f58296283c04d807500e641dc08281071c263c5498c83290656253c45c86ad01ea022417a8db082cf3c5419489a11e0a1b4c786414b80ea01cc03b93031c523c0c9ec80a306de22e20a4c07500e601dc014812702920f0c019814b260638a4781801f13420d44aaa8f2a82970be417b80ee8273043c30a809b0cfe01dc09c860d024e09641e186831f5d04e622086ed00ea01dc405810524160f04781869b06a504de087809b0cfe04e409b85ef0c32097435683c100ea01e40398f0b1c6e04144c8413980ea01e40398077024e0f0c7858e371f4e0ca417b88b9029504de0878615013619fc03c813707821a0c7fb41378e1a04dc1e195b2826f1c3403a80791e1648ec7238556821f026c33f807500f201cc21c83bb2ace55a413a825d25ea18644a785ef0e1a1bcc0878f0b1c6e07a4723410f8e1a48ec705880a81f7185404d807500e601dc473815b119a0f8c46484390776559cab482511c523c0c9ec81e9220d0366021885501f6043c0d2885501f60f8c09b813900120fa4473898700121ff43f1807500f201cc94592b512a203644bb413987c604e20b0d08f12624a440294137826e04e6008893c826f00244d2410f905a026c03b8ded2542160c4a740fb808624241f1893b001226544cd809b00f201dc74a90e681eb1ac435489a481df366449e40d183863f2c0df802d1c9a1e82059cfcb02a502be700800b85f6002a04dc0af00f201d404d898b12f603bc4b3927f100621c44d380f50166229407d893f021e25c4122892b2a46))) (q (ReplayFast.packedGroup 6 0x21543f1881b0cfe00b403880f11d3a0f8c02988b7189900b60148043015a03c4054802d06de0364109800108060f04018956b030a1c3c8648063035d084e056807101b219fc8bd885320ae216c39c802d061e00a44b980031a490366054802d06de00a4056807101e2056c17d8d231a324eac65580d922f6216c39c872681b3056c3398d22805b00a402180ad005a056c5a940a9805202b405480ad23aa000401480d91a4a19fc615897300e20c3c089d17b10a6415c42d87390dee4b8c48a8cd116c20fe41fb811281b303c436080ad23aa0004014804316a502a602191d500022d4a016c02501e100a605680f1015205ec10980d9005200b41818b0f1162101439d40d9815a03c423c804301b202a40d6860302f601c437b867f0a0e1c5c770851710b62f545e187390d02398c20986d68427010c06c80ad01e211e411240d9815a19fc05680f108f20fa446a8b5100e2034e37b917b10a6415cac0885d102a141ca4090fd2a7e17b435a85c701b603ba054c0ad01e211e402180f1004a02a2056c21301a6349c0218bd9015a32c4281867b04ba036407880710b3e34bc5a48d8a842702b465880d31a4e03640218bd907c631e433d850305161af4af9836300f637e469786ab00e107ce85a92e91795034e02180d9015a32c40788bad004e34bc68f85051ed6066403d88330fd21302065c57f08ad02b60568d2701e2423c06c40ad815a206c0658c7903e619ec30b861f0bde09740698e7716b107ce0658c7901e201c4697810b8cf607ca069c265042502b633d80d3107a03c4056810b01220362109c04317b1042e10980f100e2392c2658d2f04364ecc085830104121592085c0710426392c69793b30996042c10dc0f10172086c0d18611287a4e0a10dd0c5048207049ef81f4842701c427c907319a21b5c3b58d2f0d4e49bc0be4209847240ba073c6a70d62039a056c05101e221ac41e861500e202b4012825104f222c41f783e11d9207040be91b50d4e1c8438191d5186102b603880f101220b2469782fb1bf20d8c36c92c70d4e02b2102caf3007a2f4a0ecc3cd087903c60218a510436082407883eb17b207645e98205042202845ea89210f99081603886f71a3a246c35388791749076630a821b0412084c0ec40f19592081410d820914a20764561821d01e22b1a10eca51040a01c453d86fd116a0c3c48a86ab0cfe1e2c82d871504160fdc42d873902263342102c21b041200245638ac904260814038421b87c640b2109d49b10a6415c42a882d04262b0c0ad8071158e4c2c8ea8ac48427526c42a882d07d62f4c0ad930300e2084417285da84132a341f58b92840b2944a4d885320ae2154416930b01422b141f58bd4816b1844014830319e602d48e341fd80862fb20fbc0df045a17b20f9c2c9004907a633a867f02f9079e33f949b0fb212220f2cc930d5632420f0c287083d076e1ed83e107de06cc66d400d8b8200320ebc50f20010186013806081ff1bfc07f41d581be0ba20e7c08501164a5c570922c8377141c0d6419b8d56066a0d8d60d014d06961e08be8833720bc43688e2833302843e6889502f9002e00586091c0106360e280dd1be215920c3c2cb05ae189a0bdc2850295043e29b80250f1900660ed81ac802f005c00c40f981f2043a0bac27305420b620b8cc01172e31dc62f89f10dfa41120b7ca6b011a272c0d640b7848202dc88e8085009e012a0b5c04323b501d61548074802f005c316862b1f1905a68fa84be82c34a740d68af926460f945cc8069170a414c42e881502c2059e111910882c301a46828161035a0a9c00a8e07175505865ea81ad22ba2fca07dc6b10cda17c41c6949b00d63b2c0fe917320b6216c3c788290e7245ac3e2948909a2037c07d41578b82571a07ac78501e9052e226803e8293217c72c41399f3e0acc80640038006294a09bc0031695047e001842a8227000cab2410f800617ea083c00327f903ee0018e2481eb000c3ad40ef8006442a076cd69034e011a074c5990066166a073d5d902f90366021906881a731e4065c043173502a603c8224813b2f4c1f18c76813704647de407987d22ca2038c0711a6501de13f866080e301c40218bdb07c631ec03c800100ed01e698191d5001201e2038c04300e22f6a03cc2e51a5a37b4698407787d234a423c8b5a80e30fac565404180860dbc213809d00f2010404d80a7220a01c470a802110824b1c98b865b00ee401204dc079008603cc0a2407980f20dbc04e80a7084e0c3c8828ee3004241d415a92011cba004c4208df9262e01dc71f809b1f8d029e0218106813b0dbc4ae87cd04fe08341134079a20a0dbc1878ee303ea0ad400980791c7e3f1c746834501374d2438d407980862fa433f8bf480ef01dc7e486d5200101de36786d11f8101d66da8dd70c6637aa039cae30d562b9a023c043011a01cc023807500ee14b41f583e31372062c4cb90331db501de0398a4100ea28245198a2b1aae290a03ac043011a01d403b86f480eb01d41de407780ea28e4039852f1486290402182c9004a0c14173882280eb01cc0cc908f0a15011e021808d0dea07540238073008601d4847811f113206340c581c50eba2dfa03ac047142e28cc0398a41147201d4345949880eb01d40218047091a07dc1118a39011a0aec94984f9146601cc520804300ee) (q (ReplayFast.packedGroup 6 0x26c0b7885d102a216c41488550f5e023405a825d002a00e42c885730ace034c37383770e8e307c3e28c1881a70e0c0888167034d026e0468029016a097400a87190b2221543f680f50222026c311854108ba146400d80d32c6e43e2069c50f09864f542d991992c0d026e00a86250169023633f8029016a097400a808d04fe026caf4871910aa1ebc079885d102a216c3eb80390a0e17b40bf848900b60fa40698b4281e74244a13409b81361bdc37e92bc8137026ca5280f307d226fa079c71910a61ecc1bb83e9073a034c4e340db8a0610bc85a942d0f8e0a5a046c0b50086005438c88550fc609fc06d808d15fe2ec45c58a0b09821bf459f408d808602340c28210811b010c38c88550fc6005404680f30d4e1ac49628261175503ce0218194811b005430180f3016a0a14021871910b61ce442a87ed005202342d592c50c9e114c353956f08ba42f49cf8a610efa006a079c0430e32216c39c8029002a2df45e08ba10dfa2cec43c888104221a9c4938bba81b7005402180b5005209fc06d8bc1057e00e48bf8883054e006a06dc015016a09cc142804304fe1c6406d860301e6033e37b81ad019e43f400d85bd06c103ce00a80b504fe036c021802917161bf405a801504e60a1438c885d102a216c39c808d0b3606b487e89cb0a0e16f453985ed0dae078c11186a700364ccc07992c521ee26840bf8ddc81b7010c38c88550fda00a40468211032a1aacab780db14e5065638c885b0e7206ec36b414b823203d61eb8fbc805b09fc05a4029816a005413f8015016a0a1413980290086292433f863d12da141c28b94930b7a006c9518875039241da014c015029603d405a8043032a1894a268447223e04a40168d8d038600a20cac4790029052e00a8479008619fc0a582110292061638c885b0e72010c0b0c1bb19a1052e021867f01ea1f0437e83e30e2a0fa442d8739004a052458a8b3b164503d62248014816b005433080f5002a00fc05a908f0cfe010c06d411f82920654616929c81b7009438c8855057e217440a885b0e721f5c3f685410dc205240ca850721fa17b436b86dd09063b842e386b501b6047a07ac0f50036005401f84450296198405a908f0cfe010c22e816082df45ec549871482c30afc458803907de3c5c6be40f5802a180c3309299007e02d4847867f0086027c07a85190a662d9438a885512ea0afa07ad4432712103a05ac0150086058433f8661016a39d438c8e7b10aa216c42e85070fda1f5c39c88150bda1b5c36e8483091615240b785e703fe05fc06d822f2b1a0d0402d80f4816b19fc3018661007e11140a5891b016a220c4b6944922f60a5442a8e630fda1bbc06a40a381460f720b0c01500863b7c621867f0e26216c39c8161061e1f34172818504220fac57288bd01a62b420c2cded030a1aac9ac9150830b1b5c28392fa82df0fac0ef9109035905a60a48a49240e4c2c94e41618292481c31e80f18a0e02f206ac42f003501e6283860322f6145c770885b0b7a17042e1873900361b5c0f186a716120a54a478e6302c100868739634802b0054000804316d60054010800107d2237c33f80d316b9005600a80790d5a000401080431eca439c1f1885d102a47048bf801b07d62a845488d6b0b7a0144908816880f3005400080432382035403c80d9a2fe006a03cc0d5002a00040108a7f0cfe01e206ac01500023d94010407987d6141c05e8ad90f86228c1f88a90802b0084000836f002a024403f8e9d04ba09f403c83e301aa0dbc1878001186a25f40298df90cfe044c69b40d58122010c28390e710ba205437b94930f6a17b400d85bd0b86088c9998f77001e31b203cc091000230fc69d905310aa21743d7881521220444283846103e9005601081d30002005461f8d3b133232fc37e85010e2e1ed442a87ed00f205dc33f836480f316f451d942b19de003c2cc914b06a9005633f850f004245ec1b781d300020c3c526807901520054659894b061e034a00ac0bd22f6217440a885b0e721bdc1878881273e54fc35386b30d6a03548bf8d6b248202b400d83e30b7a088c4c980151271035669b8d352a92081a056cd6b248207dc0ff80ee8153226c5018365145d01e60e98177047e0f342138f391f820fbc06d897f20ba07fc35a822f0f520da2010c0430152000433f8b830dfa403c42d873917da241c4299057061e000c108836f10ba205442a87e3035a141c056816f079a43f42f685bd0b8617041118bc7003614cc4cf92c30b6600845d4848d00f102b60d6836f00022fb405685bd0b8617045e3801b24ca0a8c88984ab184d02b60d6800129522e0a054c00100862e0c37e900f10ba205442d87390cfe2fb40d68507017a3b8436b821117ce1a9c054915d003502a657b83ed14d633ec5d48d6b248216f4111801523b502761278be0812b1f0c101407980f612f2038c77b22ed018e0e78476805b111c2248eaf24c100a630180d5269e0254327401b808600a4016809d015a00b40148043003601e4102401b815a526c42e881510b61f5c42a87e3103619fc021807101e20dbc03181ad0036097474e8aec803700b402180ad0002526c42e881510b61f5c42a87e3103619fc014807101e208c4576836f008606c40968091047e006cab54063815a526c42a881b0cfe54a41b780ad2936217440a885b0fae) (ReplayFast.packedGroup 6 0x21543f680d52be20052068d0e710ba20542828d6b292616f406940cda71e170428e811101e902e600491c8811310bc2a0801b0a320862035c6090172030c18083c680c70dcc88e905f038e0f7a02ec6f31c02054ca5a815305f64b4201dc211240e0fa40128b2280471aac3fd40138002006c6a5949b10aa0f8c64580bd1c8233ba000c03b00d6004c30a8043019a1ab4007800106de00c4011823f047a04c4ab5921103de11b4acf805d01a23ada02ec36f014e0674ab5403b800240ac01d806b00c6312c1f1805c80c7327c07d8c990dee526c42b8013033608ac64d403b811200ec031949b10aa206c33f80d7278e33da06bd49b10aa19fc07d8f4723aa33c2031c013293621543fe881b0cfe4b1c03181a7036606ac12e801b091a16a430c403b81ae010ca4d885b0e7221543f1867f00761414a6286a7022e2f0472b80f90421045ea4d885b0e7219fc01d94c50d4e141406b88550fc60f8c6338e5718c603e6937848d0971035e0218a35008603ec94f4089808639d433f806b2936215440d86ad04ba4e4c021815b1e8a08c2035c01300d60004a4d88550cfe0a0cafa406b81ae526c42a808900d6206c33f8013022e2c641f180f92be9045e06b949b10aa0224035867f002611641f18f4701f3405c54a40d787d601aa044c089019b19fc4e140898026000430a836f1d3a022405380cc8113004c1b7833105ea3a74000808902b622e42b28007000201ac99080fb15310336035837f0cfe004c06b8a1907c64dc450a815b019903ce1f58ad481af01ac000949b10aa19fc22c825d07c6004c06b83eb00622a2206bd2af2935033607c818a80d7526c42a881b0cfe004c1b7806b2a523a72035c0430026000433f949b10aa206c035821104624dc412e8031109d01ae0008043002619fca4d80cd06de0f0442e881510a6415c0ad884f01f600f41f78427044601ac155860910125704502820f00360e6c2f585c1216e1b4c7e2406b97320f9c536403da936214c82b867f20b643b478b86a7022d004e01e80010c2a004c03580f303864754591406b807a000433f949b10b61ce4009806b032a1b5c0c986ab229a475406b406b807a0004a4d8855103619fc30a862925ea01ac079419583260f8c0ca41c387c6064a0d7c5b30035065601e80010a0e014c8ea8b5e8027064c0ad819500260f8c2838052832b00f400080fb01af0f8c5934013a936216c39c867f0dae1a9c01e86dd0682056c0c983d100020f0401e949b10b61f5c33f838d0e1a0aac30480130cd20a7422d916b0f4e0da406b8488832700041e08043007a526c42d87390cfe0e3457f80fb15f21c3415591d500262bac0c982110c12065436b86dd0d4e1ad4334829d08b645ac3d3836901ae079a0cac0430a0e038a0c9c0012936216c39c8855105a19fc1c68cd10bb6075448a416390ea006a068c1c301a2202a08bc3250035034e9a0801a80bf31146ab8c10806b06bc0ca804317d6058c0c98d3900be011c00d80351a9a003c08b8ced244632f202fc04317d6058c02f8035048a30f400d90d5047e33b428e80251a9a0a446a4801b11da2d8492c886b0366536a02fc01b006a034c86a8ced0a3a08fc6a68245187a1c0c69c82910162017c17d8b4901ce4a9c38f80b310d6123479b4035832600d46a48d0f1a7209246a6403580862fac6878009187a0ddc01a801b05f6353438081cf0d4e1a84246929b0bde227a0e7c267039b06cc9634195808600d60698193006a010c0ca88388323071495d8edb034e03746f882d1157500d669c8191006a32220d7c191191106ae1a4815283230f8c0c84035997a14146a681c5034e352460181eb1a1e4d043ce85bd0baa12348f887f5006a05f4335908c834f071417d83df1f121a9482f419f803606560e29259083a2dfa08bcced022e003456d419396d2010ca7a419180862faa05ec53f017a00cc0c88d391a7619fca4d86ab0f1621544298edd06aa20b482b83ef260e48520c8c1911a9a344465f867f29361bec282885b0f6a1ce41aa86d7241657c4296827103921ab4028855683231aac0c88cbd1a1e14140a341918d5619fc8e18919194502f605e803919de1aac0c8801b19da526c8e1930310aa333c172882d279617bc9cc419199de00e42e0879f19d902f60198403241606cc05e801b035607242cc83c3079607a4138826b24b502f605e8d391a060a2469d40bd817a35349448d10817b141c1248d0f0cfe02f20c6c191031a35320c8d08f15ce010c32c418d831a010c5fc418d99f20634088811b21a62b9a0c6ccf91d2620843f9938f25e6006c68b93d507d62b9c048820903190616321864d0de505be30186f282cf19ec16440ad9ad6531466684e1068202b209bc119111903e641f8a890232297a07ac6bb0b49034e0b18bea80d717e4a4d885b0e720e346f686a91cda3ae4125806b01be034a079cb6d16ce03ec5ba40d385d21e6204dc08d016a026c06981a11c11034e014809b0e32216c3eb80b5056a004c1638065011a05dc00a86250916121c8028f3f1f8e13440cf81930b220cf47468ed90aa603e204dc09b002a02d43129004813702340bb8029016a097400a809b02de215442d885310ba1ebc39c87b3102a03cc206803907d20fac07a837701a605340c881cd07de109c1b18ebc81eb2c1453b8137211e3022079c45b0052)))) (q (q (ReplayFast.packedGroup 6 0x4ce0008154826300045fa412f80021e6a08fc00127a504660009468822f00046124113800231c2083c0011a1103ee0008bcc81f3000464e40f580023042078c001175d036e0008ca681b3000465b40d780022a9a06ac00114b503460008b9c819f00045c440cd80022efa065c001168102f60008b62817300045bb40b5800230e2054c0011991029e0008c92814b000468b409f8002350a04dc0011891025e0008cf88127000462b408d80023012044c00118c9020e0008bf880f30004588407780022b9a025c001169900fe0008afc807b0004538403b80022af2017c001150500b60008ab4801b000401680010076006c0178d53007a34fc783800d198a14048b48cf5001e143c68a85d92072531c1758598801b0004017803d0122423c01d801b1a7e354c1b78ee3009e09f400680cb088633d201dc13300023ecc01d81c519c200ec017803f1af23b6c17b8e0e807f00bc01d81c51eee37c427682de807b0004571804311c900ee000802c805f010c00092b2805b32440218d988053000462286ab18910086000839717f1007e000904903ad005605282e08027444c00d40038a5a006a000c0010026000c02180290782083400484032606096c31a8661076209cc0af911e8003000c014801506de004c0018001293600cc1e080090806217421380bd102a088c6a58d3725a6343200ac00100862c1c009800300d200a2009c001002a004c0b54015802a526c42d87390026004415c8043023d005601480028027000c01480150026000c019836f0086000400f802d07c62f1c01081fc805b0054009800300660dbc021800118da322c010d0ab07de55ac8e440158026029c001401380ee000e009803b08f2024c01d8013000600bc08c8043002a11e40a2803c800700ec009827f2936214c82b885b0e7219fc0168479002a0c3c01783eb0096020c43f80030076004c13f949b10aa1fb401f8479002a00bc02183eb025e26da009c01500760c3c017804300020dbc03c801301223a74403825d025a088c33f871910aa216c429885d0e72415c3b980210296060c677800319d5008601d80790086004c00a812d000228ec5178165146d004e03c81d30002005433f949b01520084a4d885320ae2154046882d00f2000401d830f005e02241b895f123aa025c6758013261633a2044d49b10ba205442d87390cfe00040298c51127202b2010c08900020054010885d102a215403c809b012e28ec5178a0301a205ca04dc0890002008442e881500f233bc01c8c9701a235ac2e18cce812f1fb401d8015005e010c08c940d271e14640c8801a8113000400a8021011a217440a802f0086007c0448c0118be27c46288c8b1d5a35ac4c68c6c811b0f8c0174089802a00bc021800107c605c203cc001002a010c0a28a11007b00540d2808c802b00ec00a847904fe00b401f83c50cca005401d802d08f200f4021820d177900f6a4d88550fda42d403c401580760c3c017800107d6005456e88bb0dee1c5c42d88530e72415c01e867f00062b6201ec0010086027a00ac02f07c60fac0bb803b000202241b783cd047e109c1f780150cfe0dc4645805312721bdc01e809718a1022601783e3007600041b783cd047e109c1f780152936100c4298c8b190e415cb0e4079807600bc00083eb07c60dbc1e6804b155e317c11f842708060052025c03b08f2024a01dc03b005e0e3404683cd0cfe026a01dc67f00f2012ca4d885320ae21544168043007600948ea81688077526c01783e3008600ec1f4808910a6415c42d87391196000a025c04b002201e2044c04b0022010c0a44079809602d41428273005e010c04483e916f22c4c585807900490226584802e80970054025802f000201a458f404b805e000452a402f80860004025802f160e012c0218001005e022404fc0b900290226044802f061e19fc8bd885320ae216c39c8043042200044838002805f00bc01680110086526c42d87390cfe02240b08210812700b413f8043006239d2017c0430096027c01782110c0605ec44180890dee06b487388550fc61fb405a850704e63b8406780db0ccd00be02580890d0a19fc8bd885320ae216c39c8855105a027c0218a49079e1bdc355891521964b8c66880df0416134c06693231dbe1a0414280d506260c8434785ff020e04e498b8093005e38ba06ac67f00862ba44638112819b19fc8bd885b0e72334448a80df10521adc1268dec813f010c524801123aa4c0c108892116790226025804312da012c00081fd04fe00b4041c0430062173a025c04301062f0402584790292010c23c8e5900222e2c37e871710aa21743f6881501aa010c0d6809f0112381c5d84083809611e40218083057e012c021847901060334301817b035a035c45883ef1fda42ac0dc8bb311262c3a06bc043035a17dc06c40cd8086009415f40838096010c0d690e710aa1fb48bf801b010616f4044867f01e20842044c60302f6078c139803f0d120222041c04321ea06b2025c04300020af40fe8907035a439c42e881510862f1c06b8b9701ea020c5d48505248235ac8ed9493044616f41b7801b009609bc1514083819a006c523808281eb439c429905710b61ce4021867f04220f940014083a1ce217440a885320ae010c2f3949f09f2020c10840cda1ce217440a88550ffa1fb406640d7a1ce) (q (ReplayFast.packedGroup 6 0x1a9c1b1805720a903d617d8aab2755022e0b08027006a1a1404580a9025e09ac021857b00421fc407a809702fa1a4c02340f582c2003c66c81450329022e01384910d0a00d40b085f1040204bc1af8f8a804f009c06481ff01ea13b40c980b700c60f7446d80370836022c19b40f5819237c416f40e381c604042b24027804e09fc4a6402780be009c314812f001a17e4847827f041a1f347b5836f05ca01ec30281390d1e19ac41980f50fd25042100c505013d03d606c80f504f602a20eec50f027207747f841ff8192069c009801b087e338401b41a78192069a0fec3c10d0a09ac00f41f9818a02ec3e441f7858a1a7a0c6c18d001903561f483eb01a907ce1f480ca83d701dc438872102921a9caa4807283d301840d741e78086056a08ac0f1022a035a0f2c6ab0151078e041811500ed077e71c8fc1063e3d6a0eecffd0b423c320b2c1650171075e1f5807683a30fa405c41cd87d202f20e4c0430295071e0018550838b046404f85bf014901f628e807c838716742ef41bf8b3a12c20dcc59d03a1006e2da801a834f16dc00d41938b72006a0c1c4a5003505c6254801a824312ac00d41018baa006a071c5d7003503460e4801a8193071400d40b78a72006a031c53b00350186299801a8043020c03080350042006c03180f1035a038c2e08505001a19ec10a88130bcd018e010801b00c200d404181ad01c61704006803d019100860308035010602dc0788021035a00f403180c9a80a0332010c0b701e2020c0308035001a00840b381488043003406480b701e2018401a8083035a008497880d10392048407d93d50e1614cc88e85b30b7a05c438180cf28d6064c89b810082e3020c0308317006904860d68061006a020c38085c3062d034697880830f3a16e490584a30a3205a40b880cc804306b40108061006a020c2468cd7105621bc58180fb01a2267c90585bd16c2033a068c49d0942060a064c0b701e200840418061006a058433d80c9001a0b242bd814910de3d9c0d685bd0b8647d407d93d50a66267c2d981c7091a128488e930d04ba0402064c4a50f86052475292928043020c35386b1004233ec0b040b7810612d40d3812101a205240d681b90d4e0084aec8dfb05ea49bc25584a9016e03242b280fb047206fc2dd81ef1c1e202c48e80cf025207cc06640b7895237c42e980b6834f03c403080350106058435881a6824303c409081b980c2069c01a41718a821fbc0cd41218d4e55240104061814207340dc808300c2058400685f90d6203c40b880fb1252006c0e187f110de3d9c2de8121216a0332090c27f02424a8c925848d0a063e2a0e1c8290c6d05c600681710386006a0b8c27f02c203c429981d7091a3b6c0d6820d06de3dac3e68171209e21dc41682dd107a19ac72b41d7a75a20cc3f48f6b153a06b20e6c1b901e2020c0e68149014205840d6850503ae07743fa85bd24ca26747b541dd835a206407d41d7801e097c07d41cd8036020c0e1c1c3035906e604181cd004200348478149035a141c0e1801b0372203c41e85e70dae16f433591f504010736847891b029100f60d6803d00c716f42e085c300361a2407d403d889206b428380352b8e05840eb81dd003600f407d8255298e018c1e980d0807b003c01e83e70399077630481dc83af06b428380352b8e058430481d70036077629694410431075e01a85072b8e0584304867b02b60024067870321761a9c073829324de0c0c246949701f6112c73141d587ca03420e9c5990b89073e021810e839b018c06841c38386038c006908f01e2141491180cd001e03ec0a38e49292d038e6ab80f101c6423c0e1c03d03860f9c06840e381c603342e094050069070e031800d0386083406741c38b822d8443581b9905a05c2071cd5701e2170412480fb0066033c3818317089200d2031c2fb0106039c00480cf0e06018c00d813b0c12054c24680e310d61c7c2e081ac82770dbc0da825d05f61f3401a8161150a4a5a071c0830ffa018c00d81ad039a4ad2031c7c300c501a603d814b283203c401f83210646056c071810f00d2070c06781610e06182428281b90a1e1a9c14580352a9a4b14aac8303039e07d409d892d2116518c37941cf84820b4420e8423279d070e087815b0012033c383803f0642052c07186b10a0a06e636d90b901a72c0c38f80fb0b7a170406941a78cf6140c9cf883d0fc61af412e836f267a0cda0ccc449012b19ec01a4063837211dc0d381b505f602547008062812b066403d8095006a18240fc81608373069c0dc825d012a00d40cc929b0d4e1af20dcc2fb0c1e0f840e48c26833b4e6498492e2833306740cc4121805604820d2c0a90b862c0c9b680990d4e5524006419d87d6035a0ccc04301e1065634188972069064e29c931a830707240c1408d86f20ddc046419187c6029a0c6c5f305ca4e320c5c00d0532126c00d4183838e309c88e810080bf02840b040018002017a01ac001006905f6000818c82f700040ee40e78002039a0b9c00103c905c600081988033000400c410f8002043a0b5c001281503b600080ec80e7000403940478002011a0b4c00105dd0426000810881030004040416580021a520b0c00102f90266000809882bf000425d415b800214da0aac0010d89052e000878c829300042a14145800253c209cc0012091) (ReplayFast.packedGroup 6 0xa422481390a1e009429585750ade15cc00980279ae23a8423f8e968027533402380131e3a37846de84231e99004e0b1801308fe365422380271dca06fc9f984ef013a01d40b040139ba2409478c817f0b423d0c80f818f02de004a025c047007a00a422481390a1e3ffc02583a51b8e11fc7fd85731fd1012e8e59105008e00a422481390a1e0e1c744803d004a3ce40bc8ed3299a07b4020814a807b00a40a780470c42113c96684490272143c012803d001e406c2e894cd007201162118044807b00f42118029029e00f4224850f027218840c38047259a4d74022403d8052053c02386210c4a4b3422481390a1e00e488291e905aa3ce47b581df02a900e69ae83a480531124014402b9ed6073a014c02b008e010c0148025006707640a5402b8066153c01540338a9e010c01481770a56485c0a081050d8e010c01481488057143c09c8ffa8053001409e800f02b5007600e815a804f376c2d08dde804b00942248027001a0ae409781fc804f0044012c0430066056c019801d8016052a009c02b003a494481981bf02c50016013804300160004009800707d200140418025007a009430181c1089e111c01c400b80020094021800b005200fc01e80828017001c1f48027008600040128007006a06b4078800b0a0a020c2e0867b237e01a418e95f2804f001c1f48026807f0fa4003403990160c0c8da86a309de3b92003c007000200de28380bc800f000405e80130172170400380cb000a06cc8639346803717048a440078002009405e80070632002c00d80350c06001405c81b3298e170402587f50a5651040b0401b80020094003800b0632006c01b816080170324670800a806f000405e81570171002e064800b19e64784794401b800200940048079000e1b3402380bd002600140d987f7060e012a003c001004a002403c80bd0332004c0028507017217040e08703089200d40ab90bb02c21a9c304806b000e04fc00d81b6805300140138001039a009c00081d10002009c0f980130b8200040128009037a06cc06087ff10061fbc43883e90d263d9c03c804702c2336c1e6823f021a0fbc8f74027808600040128013007e020c06681ad004e17040048005019e06cc0de81c10e06030440188711ece034c0b086a70c120434003813f0482021c1ba81c3254e01bc2cd8f708027032400940278086033428e81ad0106170407885050002009400480cf0e061fd46b5902102c22034246860920ae1a7435380d2800b482c0008025004e33cc0098005017600a4b0581ef0b764ee400382af07ba0f8420d8417007200dc87984450d060a3c16d4037800e47f401b86ed03f20884a1c858a806f158c01b86f3005604a43018456807300040128007015607143888037025202c41cf4037901610d47e7402981760004012849f094e4ee420e8ce11161001600080270026006c0f88029000a021c2198ee48053004c0148d87038500a6013801b03e20b7c04383dd082e0774009c001004a009c0098171034e064c27a8d80804f55641f04013800200940058cf3003607c40f785bb21f6202c1f0801300c6040c058891f017e064c02380e10d3648ec2b6841702b9006e11c82a4801702dc0908192800300040cf8027006a006c00685f30002032400580dd241637c4042854500720fbc02681a7032616f428c80b700c64bbc1f0803705ca0784766802106ee00a2026c039000203246f8802720be13b40b184508073000406483dc8037000406492c680030004080800b0002009c01a801b001a1aac02680d90922508c66b8107105e003c40b87ef00724cfc9c7825d02220e041c48020809b00343558027006a17041f082e525ee532a00dd2c70003002c01380350366000402680d90036015c006401b8be60a7c3558491023251ec00d404d86de002c013803501ea4eac00682e50cf604aa000c027006a002c0d9804d00ae0034085800080bb003cb0681d2800300342e080011aae1aac5b0826710d6036c3fe800f268e03e202bd297069202ba026c027006a015c026880110564c0c004818c809b015c0d9800b256a013424681ab0019015e00585c10366015c007805d01b606948bc90d680bb4c0cb0681a301d2171202bc1b30016009c01a805701ea042c00640578b8203e49a38801100620ac43880990e1a015c006860900b9015e0f285db26121c92026c491256a458472f81070037003c01c400b801601f402b8027006a03746f8804d001a0214052801b000602dc03183dd012e00dc28d85a70b76453c335841508320b8a00dc0dd1be202140c9816d0035021603080e30035002e03e808b015208040138035001600342f984912416026c021802106ee021400780970a3a51c43f288170fde151c99f4085838a02940b485e2801701f402b82fb00160f7a03ec057037a01f417d860901ee3804042911d066501f606481b3011602a404f8027006a003403e800f0316029203ec0a900fa025a045c09f012203d4021819f020206cc04581f5028a003c28394c701490516006817d02a1022e07a8101038206cc0cf8057013e088c20e842505e23a743c880a50e1644da02bc08b0192015c0548101ac16496202bc161004e00d41008057025e0a6a045c08b001a015e013803501ea02a40b0809f04020d7c02b883d103636e412e8b4880af0bec11b86d7199a))) (q (ReplayFast.packedGroup 6 0x11d40168043002a005c11f802700661a0a013c1390a1e0584000800b204e119404083eb01f5005e09c850f0002002c00d8475005a0f340b0842707de005c813880502bd005e8b180c5018e000400587110d060b1439d917506061bcc09a80272b4e01b407640158272143c000800b003611d401683cd02c200bc00a8427241a0564018904f22ea005c0b186831dca4b12018c16103ee1a7c00b861106b90056000800b003611d401683cd048608ec0d08565002a1a0c22a805105c500560ba8be1002900be000800b003611d401683cd005e090c11d8dd30aca00c40e393db026a065c0ba40318272143c000800b1dca0714597850c805f04e428780010016006c23a802d079a05842138159005e14f48138465020d00be90680010d0607dc96291750ca900b60b080430002002c023859901d6143c09c902300b6057c231846501f6036c08381170fea1ac433a88450b7a07142e3903d100a088c116801909de42041f483f701de3cd200dc0010c1e10cc22184470d3a1de444b8001001613a427a81390d0600640e2903e8033000c0d7400f818643aa000c0430002004c0ad40018032003c1bf80010291003e00d800700020fac01780770e06008c17d802d15aa0dfc1b7813b0666552430486bf00f64a5c0a983ef20be12340f593150fd24a2c007402d80360fac1b7801b0046000403b82fb01ce001c0178703036a4a5c12e83ef1301006e06a8001805a00041f18053014e0224018908f01423dac01481610d62051c089801b0fea01842de899d035d00c6016800107c60224053805306de00d40188093005200dc02383cd047e109c1f78071022600e42de803b0b8212340f4403b9ab620c201cc5e711ea505a01bc02d00020f8c0448031012600a40538053026e50ac3f887ed0fce203c25c8d6b091a16f40f4816a806300d4016800107c6029c1bf8031025a059c006403186de3a7413e8091009e0f3411f807f2602109c92c8677020a1b2461381b9042e02dc149865d035d00b61bf803f02b500a602985050125009e6799050800f47549818009025e0c3c003804300420034172820d006200d412e882307d607ea012c00b01d5008e0068001061e01dc0398ad5004a482c0d980290076002c122802d008e010c0108027006a008c12e801d0fd61a4a013d1d5004d00a698182e5160600dc435873f00690096000807300ee00ac0008ad500e6003401282e50f9a00340008073004a0b94005802d005e01dc0ed800d000201dc00e825d006a02542838f2c804b000403b802f0e060094415886f0e3e170400e825d04fe00d433d8822804b176ca64805f0069008e000807300ee0034905930303660b9401b803b004a1ec43d6882b004653240148160806f4c0c172920b0366099c581801d01a221ac46d882d016e4c6ca648160804b4c0c172837f00160914016813107061b9c3748fa3273100760218021004a39f400680010d56007401b803507d600048ea802f0e06066c40b8e92806f00a41f5802b95aa00ec2838146805301843a3401d801a00040b085f90dfe007433a8161001a00dc736402782c217e437f801d0d560f3c0cd867b102e207407f86b7272639b436c87c500b20cf4af580df09a21e9c077916b07f221ea012c0210002075a00ec83d107620b482b819c8033010c0104013800a0722007c0f90236035a005c013006a19ec021800b0052009416682cb0032011c00e800f2486108c77a4025803200740218021001e004c01a8025005600341838dd4803300740218029008e003c187800b04ba004c01a80510a9e57d43e9880f107a00f4287813908aa122c218843700ca015401c82cd004e00640568114807b153c0058051003a010c0148047001e110c01e82cb059a105c211826f0286557c0a4403d8a9e00a400e800b007a011407682cf0081011601e8025002600d400e8043001e0084015800d005214aca66857506de109c37992c7108236ec091403d804a004c01a801d0086003c010800b0052011c12e95f5101e1dc42a782232bfe43bc01e814d299a15bc0c081630032260c0f1403d806e0e92014c00b003a09bc0a78125226a09f4021858f001e097400980352432187c40d883d004205241f580b301ae2b5403994c4803b010c00e400b8052003c0218021001600de28380f280574f1c0a483eb102e00bc03b8703033500a60058043006e0fa40dd400b8086002a00ec0130039002e005802b0992004c771801c8017002c1e68fff0b1e004c0d4852b242e21cc341400b808600a40a48013007a010c0058029008a110c023801d00420dbc7718331082e108c1c09105011e028c17b8e692abe503a022c443008e3dbc16b8dab02921a0c00e8ee3046a105c211808f01463c94aaf94148053010c00980288017010c0098035004a14ac7ff8f5b0016012c00781090d061c2c0268fdf008a0592026cfff07de2104ad480671f520134162869f083611aa026c00d051a047a025c0430292002e7ff80470086004c01a800b0d06012c74481e30b3e0c1c006404b8026002c02181270732004c341852b020a0c1c0c2919d215d011613281d4807b010c015c013003a003c0098035003a052401080e507d600342cf80768053003c00e40138052053c01e804b00260b2c94c91050055004e01492cd0052112428781390096011c022804b007a) (q (ReplayFast.packedGroup 4 0x34b718592803b000400880150782005c00e870d0016007c15592572a2a008c17e81628047072c1a59418803f00940004017878200542878016803b0ae400840178002002c0e280ab1ff9005600882b90002079c02181b10291002600482470806482c7ee83c323c900460088043021e010c0108011025e09ac00b800d02c2000400580150b7a07140b180192b2203ac00f801d01a209bc13e9076803f17e4000800b038a16f400c848d0d1a20ac437882f02c652b408e808d104e007c6bf816b07e202d49b68116803f000400580a50266155477340158086008400f8191003e010c010836f002204bc0b0800d0bf24f14435882d0d1e0b943e6803502924eac1f18014803f010c010801100370fac0114017879a0044135812f002e4adc2248000802f0044097826b079a007a00ac001001600a40b595c680230004008800b003611d400b80470b3203ac2248dd5112e1a0c0c4801502f5005e00880010016006c23a8161079a112444b86831fde119408380158a0e1a0c44b803502c200040058015017e420c813876b02bd00563418897006a0584000800b002a071481895c702bd00560c1801880230004005801b08ea00b41e6850f027200540088048802b058433a80010016006c23a802d008600541b786cd02950056000800b0036) (ReplayFast.packedGroup 3 0xa010c00083e30105000600280010016000c0e2800702d2010c1f181ad019e06ecb1140058002002c00180050022014c08980a70a0e051ca4b86a7236e05ca001c0050086056c00080050022010c005802102920f8c00480530226029c283809302d6051c2f38173101e000c3f184ce8007000c0058019290603f2004c001012201741b7804e800b010c0098021000a000400580110012552435383eb005601da004c0430026006c010400780220004005870d001a001c004400d802a04e41e0801500221c34000800b002e000c287801d0032003c07e948309ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40777 : (runProg 6 (evenMask 217) (s40777,get4 s40777 0) p40777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h56 h64 h69 h84 h89 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s40777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7762 u28 28),(R u1 Z3 1)⟩,⟨(R u7 Z716 7),(R Z4852 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1579,Z5425,Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3974,Z269,Z269⟩,⟨(R u84 Z904 84),Z4962,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1837 36),(R Z5568 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u84 Z2696 84),Z7121,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4285 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1064,Z5208,Z1064,Z1064⟩,⟨(R u36 Z2041 36),(R Z5794 u124 124),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3030 57),Z7325,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4654 u112 112),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u30 Z1305 30),(R Z5320 u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2235,Z6753,Z2235,Z2235⟩,⟨Z3470,(R (R Z7593 u28 28) u44 44),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,Z7821,(R u65 Z23 65)⟩,⟨Z754,(R Z4874 u124 124),Z754,Z754⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5474 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u98 Z2589 98),(R Z6961 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4041 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z944 84),Z5006,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,(R Z5718 u112 112),Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u125 125),Z7165,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z467,Z4337,Z467,Z467⟩,⟨(R u30 Z1090 30),Z5230,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2095 57),(R (R Z5822 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7401 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z590,(R Z4707 u127 127),Z590,Z590⟩,⟨Z1372,Z5363,Z1372,Z1372⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3528,(R Z7633 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7848,(R u65 Z63 65)⟩,⟨(R u96 Z798 96),(R Z4899 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1704 65),(R Z5501 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,Z7002,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),(R Z4115 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1005 84),(R Z5029 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5745 u124 124),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z2864,(R Z7217 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z487,(R Z4417 u127 127),Z487,Z487⟩,⟨(R u7 Z1139 7),(R Z5275 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z5849 u112 112) u127 127),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩,⟨⟨Z631,Z4770,Z631,Z631⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5381 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2404,(R Z6839 u28 28),Z2404,Z2404⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z4941,Z873,Z873⟩,⟨(R u36 Z1770 36),Z5546,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2661,Z7063,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),Z4231,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1021 84),(R Z5050 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1997 7),(R Z5769 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7274 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z523,Z4571,Z523,Z523⟩,⟨(R u71 Z1175 71),(R Z5294 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z6733,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3413,(R Z7529 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u30 Z666 30),Z4795,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5399 u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6876,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3670,(R (R Z7737 u28 28) u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7766 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),(R Z4857 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1584 96),Z5454,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2544 121),Z6899,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z3987,Z289,Z289⟩,⟨Z908,Z4969,Z908,Z908⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5575 u124 124),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2732,(R Z7132 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u65 Z424 65),Z4291,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1073 u69 69),Z5214,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u36 Z2048 36),(R (R Z5800 u112 112) u124 124),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3034 57),(R Z7355 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z575,(R (R Z4666 u112 112) u124 124),Z575,Z575⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z5325 u124 124),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨Z2239,Z6759,Z2239,Z2239⟩,⟨Z3491,Z7598,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7826,(R u65 Z31 65)⟩,⟨Z771,Z4878,Z771,Z771⟩,⟨(R u1 Z1672 1),(R Z5481 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6972 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z4053,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z950 84),(R Z5011 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,(R Z5725 u112 112),Z1911,Z1911⟩,⟨(R u56 Z2826 56),(R Z7169 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z473,Z4355,Z473,Z473⟩,⟨Z1105,Z5258,Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R Z5827 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨Z594,Z4734,Z594,Z594⟩,⟨Z1384,Z5367,Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,(R Z7647 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z4923,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1755 98),(R (R Z5508 u124 124) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2646,(R Z7027 u44 44),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4191,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1009 84),(R Z5034 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u98 Z1963 98),(R (R Z5752 u124 124) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7231,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z491,(R Z4527 u112 112),Z491,Z491⟩,⟨(R u7 Z1146 7),Z5279,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z5858 u124 124),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3357,Z7472,Z3357,Z3357⟩⟩,⟨⟨Z644,Z4778,Z644,Z644⟩,⟨(R u96 Z1432 96),Z5385,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2413,(R (R Z6844 u28 28) u44 44),Z2413,Z2413⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3881,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z885 u20 20),(R Z4945 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,Z5551,Z1802,Z1802⟩,⟨Z2665,Z7077,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),(R Z4246 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1038,Z5193,Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z5774,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7278,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z535,(R Z4585 u127 127),Z535,Z535⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5301 u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2219,(R Z6738 u28 28),Z2219,Z2219⟩,⟨Z3425,(R Z7548 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z683,Z4816,Z683,Z683⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5404,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6880 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3677,(R Z7749 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7777,(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z4862,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),(R Z5462 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2551 121),Z6912,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z293,Z3993,Z293,Z293⟩,⟨Z917,Z4973,Z917,Z917⟩,⟨Z1879,(R Z5582 u124 124),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z7138,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z440,(R Z4306 u124 124),Z440,Z440⟩,⟨Z1077,(R Z5220 u124 124),Z1077,Z1077⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5806 u127 127),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z7359 u28 28),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4675,Z579,Z579⟩,⟨Z1355,Z5331,Z1355,Z1355⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6769 u28 28),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3503,Z7616,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7830,Z35⟩,⟨Z780,(R Z4884 u112 112),Z780,Z780⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5486 u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2629,(R Z6982 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z4077,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z997 84),Z5016,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1922 u69 69),(R Z5730 u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u56 Z2830 56),(R Z7192 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z479,Z4379,Z479,Z479⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5266 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z5834 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,Z7437,Z3324,Z3324⟩⟩,⟨⟨Z598,Z4743,Z598,Z598⟩,⟨(R Z1388 u89 89),(R Z5372 u127 127),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2339,Z6811,Z2339,Z2339⟩,⟨Z3568,(R Z7651 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3854,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u98 Z1759 98) u100 100),Z5536,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2651,Z7042,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R Z5038 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z5757,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2885 56),(R Z7251 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z499,Z4539,Z499,Z499⟩,⟨(R u71 Z1161 71),(R Z5285 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5868 u124 124) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3375,(R Z7484 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u69 69),Z4784,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u30 Z1449 30),(R Z5390 u112 112),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2425,Z6864,Z2425,Z2425⟩,⟨Z3652,Z7716,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3885,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z892 84),(R Z4950 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1813 u100 100),(R Z5557 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2669 36),Z7090,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z369 71),Z4255,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1050,Z5199,Z1050,Z1050⟩,⟨(R u71 Z2021 71),Z5779,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7286,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z543,(R Z4615 u124 124),Z543,Z543⟩,⟨(R u84 Z1220 84),(R Z5306 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2223,Z6743,Z2223,Z2223⟩,⟨Z3433,(R Z7561 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4820,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1566,(R Z5410 u124 124),Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6886,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7754 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7790,(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R Z4867 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1640 96),Z5468,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6939,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4022 u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z938 u20 20),(R Z4978 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z5712,Z1895,Z1895⟩,⟨Z2761,(R Z7154 u44 44),Z2761,Z2761⟩⟩,⟨⟨Z456,Z4313,Z456,Z456⟩,⟨Z1082,Z5226,Z1082,Z1082⟩,⟨Z2083,(R Z5817 u112 112),Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7378,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z584,(R Z4689 u127 127),Z584,Z584⟩,⟨(R Z1363 u28 28),Z5335,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6780,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3519,(R Z7627 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7843 u44 44),(R u1 Z40 1)⟩,⟨(R u96 Z787 96),(R Z4892 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1698 65),(R (R Z5492 u112 112) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6996 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),(R Z4095 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1001 84),Z5023,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z5737 u112 112) u127 127),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2838,Z7200,Z2838,Z2838⟩⟩,⟨⟨Z483,Z4397,Z483,Z483⟩,⟨Z1129,(R Z5270 u112 112),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R Z5841 u112 112) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,(R Z7448 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z625,(R Z4749 u124 124),Z625,Z625⟩,⟨(R Z1393 u89 89),Z5376,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6822,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3606,(R Z7678 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5541 u127 127),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2657,(R Z7049 u44 44),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),(R Z4225 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1017 84),Z5043,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z5764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7255 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z515,Z4557,Z515,Z515⟩,⟨(R u71 Z1169 71),(R Z5290 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,(R Z6721 u28 28),Z2204,Z2204⟩,⟨Z3385,(R Z7524 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z655 30),Z4791,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1487,(R Z5395 u124 124),Z1487,Z1487⟩,⟨(R (R Z2448 u112 112) u127 127),Z6868,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3658,(R Z7728 u44 44),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3939,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,Z4957,Z899,Z899⟩,⟨Z1817,(R Z5564 u124 124),Z1817,Z1817⟩,⟨(R u56 Z2677 56),(R Z7108 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4273,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1056,Z5203,Z1056,Z1056⟩,⟨Z2030,(R (R Z5788 u124 124) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z7297 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,(R Z4642 u124 124),Z547,Z547⟩,⟨(R u57 Z1242 57),Z5313,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6747,Z2230,Z2230⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R Z4825 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R (R Z5417 u124 124) u127 127),Z1572,Z1572⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z7758 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R (R Z7763 u28 28) u44 44),(R u1 Z4 1)⟩,⟨(R u7 Z719 7),Z4853,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1580 96),Z5427,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2538 121),Z6896,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,Z3975,Z270,Z270⟩,⟨(R u84 Z905 84),(R Z4964 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R Z5570 u112 112) u124 124),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7123,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1067,Z5211,Z1067,Z1067⟩,⟨(R u56 (R u36 Z2042 36) 56),(R Z5796 u112 112),(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,⟨(R u57 Z3031 57),(R Z7333 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4655 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5321,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2236,(R Z6754 u28 28),Z2236,Z2236⟩,⟨Z3471,(R Z7594 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7823 u44 44),(R u65 Z25 65)⟩,⟨Z758,(R Z4875 u127 127),Z758,Z758⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5476,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u98 Z2596 98),Z6964,(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4042 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z945 84),Z5007,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,Z5719,Z1903,Z1903⟩,⟨(R (R Z2770 u118 118) u125 125),Z7166,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z469,(R Z4342 u112 112),Z469,Z469⟩,⟨(R u30 Z1093 30),Z5231,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2097 57),Z5823,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7404,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z591,(R Z4715 u124 124),Z591,Z591⟩,⟨Z1373,Z5364,Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z6788,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7849 u44 44),(R u65 Z64 65)⟩,⟨(R u96 Z801 96),(R (R Z4903 u124 124) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u98 Z1743 98),(R Z5502 u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2643,Z7017,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),(R Z4117 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1006 84),Z5030,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u98 Z1951 98),(R Z5746 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2872 u120 120) u127 127),Z7220,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z488,(R Z4419 u127 127),Z488,Z488⟩,⟨(R u7 Z1141 7),(R Z5276 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5852 u112 112) u124 124) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,Z7469,Z3352,Z3352⟩⟩,⟨⟨Z632,Z4774,Z632,Z632⟩,⟨(R u96 Z1426 96),Z5382,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2407,(R Z6841 u28 28),Z2407,Z2407⟩,⟨Z3627,(R (R Z7693 u28 28) u44 44),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z881,Z4942,Z881,Z881⟩,⟨(R u36 Z1771 36),Z5547,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2662,Z7071,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z362 71),Z4237,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1022 84),(R Z5052 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2007 71),(R Z5770 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7275,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z525,Z4573,Z525,Z525⟩,⟨Z1182,(R (R Z5296 u112 112) u124 124),Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z6734,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3415,(R Z7530 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u30 Z669 30),(R Z4797 u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5401 u112 112) u124 124),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2453 u127 127),Z6877,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3672,(R Z7738 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7767 u28 28),(R u1 Z11 1)⟩,⟨(R u7 Z725 7),(R Z4858 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1585 96),Z5455,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,Z3989,Z290,Z290⟩,⟨Z909,Z4970,Z909,Z909⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R Z5576 u127 127),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨Z2735,(R (R Z7133 u28 28) u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4297,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1074 u69 69),(R Z5215 u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u56 (R u36 Z2049 36) 56),(R (R Z5801 u112 112) u127 127),(R u56 (R u36 Z2049 36) 56),(R u56 (R u36 Z2049 36) 56)⟩,⟨(R u121 Z3058 121),(R Z7356 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z576,(R (R Z4667 u112 112) u124 124),Z576,Z576⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5326 u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2240,(R Z6760 u44 44),Z2240,Z2240⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R Z7827 u44 44),(R u65 Z32 65)⟩,⟨Z773,(R Z4881 u124 124),Z773,Z773⟩,⟨(R u1 Z1674 1),Z5482,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z6975,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z312 7),Z4055,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z952 84),Z5013,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,Z5726,Z1914,Z1914⟩,⟨(R u56 Z2827 56),(R Z7178 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z476,(R Z4363 u124 124),Z476,Z476⟩,⟨Z1108,Z5260,Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z5830 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,(R Z7424 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z595,Z4735,Z595,Z595⟩,⟨Z1385,Z5368,Z1385,Z1385⟩,⟨(R Z2321 u61 61),Z6801,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3550,(R (R Z7648 u28 28) u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3837,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z817 1),Z4926,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1756 98),Z5532,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2647,Z7029,Z2647,Z2647⟩⟩,⟨⟨Z334,Z4197,Z334,Z334⟩,⟨(R u84 Z1010 84),(R Z5035 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5753,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7241,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z492,Z4529,Z492,Z492⟩,⟨(R u7 Z1148 7),Z5281,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u98 Z2164 98),(R Z5859 u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3359,(R Z7479 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z646 u69 69),Z4780,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1434 84),Z5386,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2418,(R Z6846 u28 28),Z2418,Z2418⟩,⟨Z3647,Z7698,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3882,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z887 u20 20),Z4946,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1803,(R Z5552 u112 112),Z1803,Z1803⟩,⟨Z2666,(R Z7078 u44 44),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z366 71),(R Z4247 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1044,Z5194,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5775,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7283 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z538,(R Z4587 u127 127),Z538,Z538⟩,⟨(R u96 Z1210 96),(R Z5302 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2220,Z6739,Z2220,Z2220⟩,⟨Z3427,Z7550,Z3427,Z3427⟩⟩,⟨⟨Z689,Z4817,Z689,Z689⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5406 u124 124),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6883,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,(R (R Z7750 u28 28) u44 44),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R Z7778 u44 44),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z4863,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1637 96),(R Z5463 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2556,(R Z6922 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R Z294 u69 69),Z4006,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z928,Z4974,Z928,Z928⟩,⟨Z1883,(R (R Z5586 u124 124) u127 127),Z1883,Z1883⟩,⟨(R (R Z2744 u54 54) u61 61),Z7140,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z446,(R Z4307 u124 124),Z446,Z446⟩,⟨(R u30 Z1078 30),(R Z5221 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5810 u127 127),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7360 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z581,Z4677,Z581,Z581⟩,⟨Z1358,Z5332,Z1358,Z1358⟩,⟨(R (R Z2290 u100 100) u112 112),Z6772,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3505,(R Z7623 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,Z7831,(R u1 Z36 1)⟩,⟨(R Z783 u32 32),(R (R Z4887 u112 112) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5487 u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2632,Z6985,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z317 7),Z4079,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z998 84),Z5017,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1923 u69 69),(R Z5732 u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u56 Z2833 56),Z7195,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z480,Z4383,Z480,Z480⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5267 u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z5837 u124 124) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7439,Z3325,Z3325⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R Z1389 u89 89),Z5373,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6814 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3572,Z7667,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u65 Z847 65),(R Z4930 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u98 Z1760 98) u100 100),Z5537,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2652,(R Z7043 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4215,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1014 84),(R (R Z5040 u112 112) u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1986 7),(R Z5760 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2888 56),(R Z7252 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z500,(R Z4547 u124 124),Z500,Z500⟩,⟨(R u71 Z1163 71),Z5286,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R (R Z5871 u124 124) u127 127),Z2189,Z2189⟩,⟨Z3376,(R Z7485 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z652,Z4785,Z652,Z652⟩,⟨(R u30 Z1450 30),Z5391,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2426,(R Z6865 u44 44),Z2426,Z2426⟩,⟨Z3653,(R Z7723 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3895,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),(R Z4951 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R Z5558 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 Z2671 56),(R Z7097 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z370 71),Z4259,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1051,Z5200,Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z5781 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7287 u44 44),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z544,Z4625,Z544,Z544⟩,⟨(R u96 Z1222 96),(R Z5308 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,(R Z6744 u44 44),Z2224,Z2224⟩,⟨Z3437,(R Z7568 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4821,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1568,(R Z5411 u127 127),Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R (R Z7755 u28 28) u44 44),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R Z7791 u44 44),(R u65 Z19 65)⟩,⟨(R u71 Z748 71),Z4868,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5469,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6949 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z940 u20 20),Z5003,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5713,Z1897,Z1897⟩,⟨Z2764,Z7156,Z2764,Z2764⟩⟩,⟨⟨Z459,Z4315,Z459,Z459⟩,⟨(R u30 Z1084 30),Z5227,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2086 57),(R Z5818 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3228,Z7381,Z3228,Z3228⟩⟩,⟨⟨Z585,(R Z4691 u127 127),Z585,Z585⟩,⟨(R Z1364 u28 28),Z5336,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6782,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3521,(R Z7628 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7844 u44 44),(R u1 Z41 1)⟩,⟨(R u96 Z790 96),(R Z4893 u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),(R (R Z5493 u112 112) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2636,(R (R Z6997 u28 28) u44 44),Z2636,Z2636⟩⟩,⟨⟨(R u71 Z322 71),Z4097,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1002 84),Z5025,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1947 u34 34) u54 54),Z5738,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨Z2840,(R Z7205 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z484,Z4399,Z484,Z484⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,(R (R Z7449 u28 28) u44 44),Z3337,Z3337⟩⟩,⟨⟨Z626,(R Z4750 u127 127),Z626,Z626⟩,⟨(R u96 Z1421 96),Z5377,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3609,(R Z7688 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z859 u89 89),(R Z4935 u124 124),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨Z2658,Z7051,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R Z4226 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1018 84),(R Z5045 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1993 7),(R Z5766 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7258,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z518,(R Z4561 u112 112),Z518,Z518⟩,⟨(R u71 Z1171 71),(R Z5291 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6724,Z2207,Z2207⟩,⟨Z3386,(R Z7526 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4792 u112 112),Z657,Z657⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5396 u127 127),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2449 u112 112),Z6869,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3661,(R Z7729 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,(R Z3947 u112 112),Z247,Z247⟩,⟨(R u84 Z901 84),Z4958,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1824 36),(R Z5565 u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u56 (R u36 Z2678 36) 56),Z7111,(R u56 (R u36 Z2678 36) 56),(R u56 (R u36 Z2678 36) 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1058,Z5204,Z1058,Z1058⟩,⟨(R u36 Z2031 36),(R Z5789 u112 112),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z548,(R Z4643 u124 124),Z548,Z548⟩,⟨(R u57 Z1244 57),Z5316,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2232,Z6749,Z2232,Z2232⟩,⟨Z3447,(R Z7590 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z4849,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u32 32),Z5420,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2521 57),(R Z6891 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,(R (R Z7759 u28 28) u44 44),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R (R Z7764 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4854,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1581 96),(R Z5429 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2541 121),(R Z6897 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,⟨(R u84 Z906 84),(R Z4965 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R Z5571 u112 112) u127 127),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z2719,(R Z7130 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),(R Z4287 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1070 u69 69),Z5212,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u56 Z2044 56),(R Z5797 u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3032 57),(R Z7343 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,(R Z4657 u112 112),Z573,Z573⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z5322,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨Z2237,Z6755,Z2237,Z2237⟩,⟨Z3472,(R Z7595 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7824,(R u65 Z26 65)⟩,⟨Z765,(R Z4876 u112 112),Z765,Z765⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5479 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u98 Z2602 98),Z6965,(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4043 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z947 84),Z5008,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1905,Z5721,Z1905,Z1905⟩,⟨(R Z2771 u125 125),(R Z7167 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z470,Z4347,Z470,Z470⟩,⟨(R Z1099 u54 54),(R Z5233 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2099 57),Z5824,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7406,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z592,(R Z4719 u127 127),Z592,Z592⟩,⟨Z1375,Z5365,Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6789 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R Z7645 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3831,(R Z7850 u44 44),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z806 u112 112),Z4921,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 Z1744 98),(R Z5504 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2644,(R Z7018 u44 44),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),(R Z4119 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1007 84),Z5031,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R Z5748 u124 124),Z1954,Z1954⟩,⟨(R (R Z2873 u120 120) u127 127),Z7222,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z489,(R Z4525 u112 112),Z489,Z489⟩,⟨(R u7 Z1143 7),Z5277,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R Z5855 u124 124),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨Z3353,(R Z7470 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z635,Z4776,Z635,Z635⟩,⟨(R u84 Z1428 84),(R Z5383 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2409,(R Z6842 u28 28),Z2409,Z2409⟩,⟨Z3642,(R Z7694 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z882,Z4943,Z882,Z882⟩,⟨(R u36 Z1773 36),(R Z5549 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2663,(R Z7072 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z363 71),Z4238,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,(R Z5053 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R (R Z5772 u112 112) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7276,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z526,Z4575,Z526,Z526⟩,⟨(R u56 Z1186 56),(R (R Z5297 u112 112) u127 127),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2216,Z6735,Z2216,Z2216⟩,⟨Z3422,Z7532,Z3422,Z3422⟩⟩,⟨⟨Z679,(R Z4798 u127 127),Z679,Z679⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5402 u112 112) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2463,(R Z6878 u44 44),Z2463,Z2463⟩,⟨Z3674,(R Z7739 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7768 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z733 71),Z4860,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z5457 u112 112),Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z6907 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,Z3990,Z291,Z291⟩,⟨Z910,Z4971,Z910,Z910⟩,⟨Z1871,(R Z5579 u124 124),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7135 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4298,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1075 u69 69),Z5216,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u56 Z2050 56),Z5803,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z3059 121),(R Z7357 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,(R (R Z4670 u112 112) u127 127),Z577,Z577⟩,⟨Z1341,Z5329,Z1341,Z1341⟩,⟨Z2241,Z6762,Z2241,Z2241⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7828 u44 44),(R u65 Z33 65)⟩,⟨Z776,(R Z4882 u127 127),Z776,Z776⟩,⟨(R u1 Z1675 1),Z5483,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2620,Z6979,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z958,(R Z5014 u112 112),Z958,Z958⟩,⟨(R Z1919 u69 69),Z5727,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u56 Z2828 56),Z7181,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z477,(R Z4365 u127 127),Z477,Z477⟩,⟨Z1114,(R Z5261 u112 112),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z5831 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z7427,Z3321,Z3321⟩⟩,⟨⟨Z596,Z4737,Z596,Z596⟩,⟨Z1386,Z5369,Z1386,Z1386⟩,⟨Z2332,(R Z6802 u44 44),Z2332,Z2332⟩,⟨Z3563,(R Z7649 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1757 98),Z5534,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2648,(R Z7031 u44 44),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z335 7),Z4199,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1011 84),(R Z5036 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1977,(R Z5754 u112 112),Z1977,Z1977⟩,⟨(R Z2877 u127 127),Z7243,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z493,Z4533,Z493,Z493⟩,⟨(R u7 Z1149 7),(R Z5283 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u98 Z2171 98),(R (R Z5862 u124 124) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3372,Z7481,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u69 69),(R Z4782 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5388 u124 124),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2420,(R Z6847 u28 28),Z2420,Z2420⟩,⟨Z3649,Z7713,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3883,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),Z4947,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨(R u56 Z2667 56),Z7080,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4249 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1046,Z5197,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5777 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z7284,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4594 u112 112),Z540,Z540⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5303,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2221,Z6741,Z2221,Z2221⟩,⟨Z3428,(R Z7557 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R Z699 u94 94),Z4818,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5407 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6884,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3708,(R Z7751 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z7780,(R u1 Z16 1)⟩,⟨(R u71 Z742 71),Z4864,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1638 96),(R Z5466 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2560,Z6925,Z2560,Z2560⟩⟩,⟨⟨(R Z295 u69 69),Z4011,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z932,Z4975,Z932,Z932⟩,⟨Z1893,(R Z5710 u112 112),Z1893,Z1893⟩,⟨Z2757,Z7152,Z2757,Z2757⟩⟩,⟨⟨Z452,(R Z4309 u127 127),Z452,Z452⟩,⟨Z1079,Z5224,Z1079,Z1079⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5812 u124 124),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7361 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z582,Z4679,Z582,Z582⟩,⟨Z1361,(R Z5333 u112 112),Z1361,Z1361⟩,⟨(R (R Z2291 u112 112) u124 124),Z6774,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3506,Z7625,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3822,Z7832,(R u1 Z37 1)⟩,⟨(R Z784 u32 32),(R (R Z4888 u112 112) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5488 u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2633,(R Z6994 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z319 71),Z4089,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z999 84),(R Z5019 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1924,(R Z5734 u112 112),Z1924,Z1924⟩,⟨(R u56 Z2834 56),Z7197,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z481,Z4387,Z481,Z481⟩,⟨(R (R Z1127 u94 94) u118 118),Z5268,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R Z5838 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z7440 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4746,Z620,Z620⟩,⟨(R Z1390 u89 89),Z5374,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6816,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3579,Z7668,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z4931,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5538,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2655,Z7046,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z4221,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1015 84),(R (R Z5041 u112 112) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1987 7),(R Z5761 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2897 56),(R (R Z7253 u28 28) u44 44),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z503,(R Z4549 u127 127),Z503,Z503⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4788,Z653,Z653⟩,⟨Z1461,Z5392,Z1461,Z1461⟩,⟨Z2438,Z6866,Z2438,Z2438⟩,⟨Z3654,Z7725,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z895,Z4952,Z895,Z895⟩,⟨(R Z1815 u100 100),(R Z5559 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u56 (R u36 Z2672 36) 56),Z7100,(R u56 (R u36 Z2672 36) 56),(R u56 (R u36 Z2672 36) 56)⟩⟩,⟨⟨Z386,Z4269,Z386,Z386⟩,⟨Z1053,(R Z5201 u112 112),Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R Z5784 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7288 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z545,Z4631,Z545,Z545⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5309 u127 127),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2225,Z6745,Z2225,Z2225⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4822,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1569,(R Z5413 u124 124),Z1569,Z1569⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,(R Z7756 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7793 u44 44),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),(R Z4869 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5471 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6954,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z4026,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z942 u20 20),Z5004,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R Z5715 u124 124),Z1899,Z1899⟩,⟨(R (R Z2766 u118 118) u125 125),Z7158,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z461,Z4325,Z461,Z461⟩,⟨(R u30 Z1087 30),(R Z5228 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2089 57),(R Z5819 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7390,Z3231,Z3231⟩⟩,⟨⟨Z587,Z4695,Z587,Z587⟩,⟨(R Z1365 u28 28),(R Z5338 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z6783 u28 28),Z2295,Z2295⟩,⟨Z3522,(R Z7629 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R Z7845 u44 44),(R u1 Z43 1)⟩,⟨Z795,(R Z4896 u124 124),Z795,Z795⟩,⟨(R u65 Z1701 65),(R Z5497 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z6998 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z327 71),Z4105,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1003 84),(R Z5027 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5741 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2851,Z7208,Z2851,Z2851⟩⟩,⟨⟨Z485,Z4407,Z485,Z485⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,(R (R Z5845 u112 112) u124 124),Z2131,Z2131⟩,⟨Z3339,(R Z7450 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z628,Z4768,Z628,Z628⟩,⟨(R u84 Z1422 84),Z5378,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6832,Z2401,Z2401⟩,⟨Z3610,(R Z7690 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R Z4936 u127 127),Z864,Z864⟩,⟨(R u36 Z1767 36),(R Z5544 u112 112),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2659,(R Z7058 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),(R Z4227 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1019 84),(R Z5046 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1995 7),(R Z5767 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7272,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z519,(R Z4562 u112 112),Z519,Z519⟩,⟨(R u71 Z1172 71),(R Z5292 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2208,(R Z6727 u44 44),Z2208,Z2208⟩,⟨Z3388,(R (R Z7527 u28 28) u44 44),Z3388,Z3388⟩⟩,⟨⟨Z663,Z4793,Z663,Z663⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5397 u112 112),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6874 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3663,(R Z7734 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z263,Z3955,Z263,Z263⟩,⟨(R u84 Z902 84),(R Z4959 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1825 36),(R Z5566 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2680 36),Z7113,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u1 Z398 1),Z4279,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1060,(R Z5206 u124 124),Z1060,Z1060⟩,⟨(R u36 Z2035 36),Z5790,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3022 57),(R Z7310 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,(R Z4649 u112 112),Z551,Z551⟩,⟨(R u57 Z1248 57),Z5317,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6750,Z2233,Z2233⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),Z4850,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u32 32),Z5421,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2524 57),Z6892,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z7760 u28 28),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R (R Z7765 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),Z4855,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1582 96),(R Z5430 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3985,Z288,Z288⟩,⟨Z907,Z4968,Z907,Z907⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z5573,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,⟨Z2731,(R Z7131 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z422 65),Z4289,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1072 u69 69),Z5213,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u56 (R u36 Z2047 36) 56),(R Z5798 u112 112),(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R u57 Z3033 57),Z7346,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,(R Z4659 u112 112),Z574,Z574⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z5323,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨Z2238,Z6757,Z2238,Z2238⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z7825,(R u65 Z27 65)⟩,⟨Z769,Z4877,Z769,Z769⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5480 u127 127),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6969,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4046 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z948 84),(R Z5010 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1909,(R Z5723 u124 124),Z1909,Z1909⟩,⟨Z2825,(R Z7168 u44 44),Z2825,Z2825⟩⟩,⟨⟨Z472,Z4353,Z472,Z472⟩,⟨Z1103,(R Z5234 u127 127),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z5826 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z593,(R (R Z4731 u124 124) u127 127),Z593,Z593⟩,⟨Z1376,(R Z5366 u112 112),Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),Z6791,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R Z7646 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,Z4922,Z811,Z811⟩,⟨(R u98 Z1746 98),(R Z5505 u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2645,Z7020,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z4189,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1008 84),Z5032,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1957 98),(R Z5749 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2874 u120 120),(R Z7228 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z490,(R Z4526 u112 112),Z490,Z490⟩,⟨(R u7 Z1145 7),(R Z5278 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5856 u127 127),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3355,Z7471,Z3355,Z3355⟩⟩,⟨⟨Z641,(R Z4777 u112 112),Z641,Z641⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5384,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2411,(R Z6843 u28 28),Z2411,Z2411⟩,⟨Z3644,(R Z7695 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3880,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z884,Z4944,Z884,Z884⟩,⟨Z1791,(R Z5550 u127 127),Z1791,Z1791⟩,⟨Z2664,Z7075,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z364 71),Z4239,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1032,(R (R Z5056 u124 124) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5773 u112 112) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7277,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z529,(R Z4583 u124 124),Z529,Z529⟩,⟨(R u56 Z1198 56),Z5299,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2217,Z6737,Z2217,Z2217⟩,⟨Z3424,Z7547,Z3424,Z3424⟩⟩,⟨⟨Z680,Z4815,Z680,Z680⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5403,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6879 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3675,(R Z7740 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7776,(R u1 Z13 1)⟩,⟨(R u71 Z736 71),(R Z4861 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,Z5460,Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z6910,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z292,Z3991,Z292,Z292⟩,⟨Z915,(R Z4972 u112 112),Z915,Z915⟩,⟨Z1874,(R Z5580 u127 127),Z1874,Z1874⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7136 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z436 u89 89),Z4299,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5805 u124 124),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3060 121),(R (R Z7358 u28 28) u44 44),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z578,(R (R Z4671 u112 112) u127 127),Z578,Z578⟩,⟨Z1353,Z5330,Z1353,Z1353⟩,⟨Z2272,Z6763,Z2272,Z2272⟩,⟨Z3501,(R Z7614 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3805,(R Z7829 u44 44),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z779 u32 32),(R Z4883 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1680 u34 34),Z5484,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2623,Z6980,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z969,Z5015,Z969,Z969⟩,⟨(R Z1920 u69 69),Z5728,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u56 Z2829 56),Z7191,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z478,(R Z4367 u127 127),Z478,Z478⟩,⟨(R Z1123 u94 94),Z5264,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5833 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7434 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z597,Z4740,Z597,Z597⟩,⟨Z1387,(R Z5371 u124 124),Z1387,Z1387⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,⟨Z3564,(R Z7650 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3840,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z840 65),Z4928,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1758 98),(R Z5535 u112 112),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2649,(R Z7032 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z4210,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1012 84),(R Z5037 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1981 7),Z5755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2884 56),(R Z7250 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z496,Z4535,Z496,Z496⟩,⟨(R u71 Z1158 71),(R Z5284 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u98 Z2177 98),(R Z5864 u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3373,(R Z7483 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u69 69),(R Z4783 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1447,(R Z5389 u127 127),Z1447,Z1447⟩,⟨Z2423,(R Z6852 u44 44),Z2423,Z2423⟩,⟨Z3651,(R Z7714 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3884,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z891 84),Z4948,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1808,Z5555,Z1808,Z1808⟩,⟨Z2668,Z7088,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z368 71),(R Z4251 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1049,Z5198,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5778 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7285,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z541,Z4607,Z541,Z541⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5305 u124 124),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2222,Z6742,Z2222,Z2222⟩,⟨Z3430,Z7559,Z3430,Z3430⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4819 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1553,Z5408,Z1553,Z1553⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3710,(R Z7752 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7787 u44 44),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),(R Z4866 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5467,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6936 u28 28),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),Z4014,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z935,(R Z4977 u124 124),Z935,Z935⟩,⟨Z1894,Z5711,Z1894,Z1894⟩,⟨Z2758,Z7153,Z2758,Z2758⟩⟩,⟨⟨Z453,(R Z4311 u127 127),Z453,Z453⟩,⟨(R u30 Z1081 30),Z5225,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5816 u124 124) u127 127),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7377,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4686 u124 124),Z583,Z583⟩,⟨(R Z1362 u28 28),Z5334,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6779,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3517,Z7626,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7835,(R u1 Z38 1)⟩,⟨Z785,Z4890,Z785,Z785⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5490 u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2634,(R Z6995 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),(R Z4093 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1000 84),(R Z5020 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1928,(R (R Z5736 u112 112) u124 124),Z1928,Z1928⟩,⟨Z2836,(R Z7198 u44 44),Z2836,Z2836⟩⟩,⟨⟨Z482,Z4391,Z482,Z482⟩,⟨(R (R Z1128 u94 94) u118 118),Z5269,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),(R Z5839 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3328,(R Z7446 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z621,Z4747,Z621,Z621⟩,⟨(R Z1391 u89 89),(R Z5375 u112 112),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6817,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3591,Z7671,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4932,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u98 Z1762 98) u100 100),(R Z5540 u124 124),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2656,Z7048,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z4223,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1016 84),Z5042,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7254 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z514,(R Z4551 u127 127),Z514,Z514⟩,⟨(R u71 Z1167 71),Z5288,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2202,Z6716,Z2202,Z2202⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨Z654,Z4790,Z654,Z654⟩,⟨(R Z1473 u61 61),Z5393,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2440,Z6867,Z2440,Z2440⟩,⟨Z3656,(R Z7727 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,Z4956,Z897,Z897⟩,⟨(R Z1816 u100 100),Z5560,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u36 Z2674 36),Z7102,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z387,Z4271,Z387,Z387⟩,⟨Z1054,Z5202,Z1054,Z1054⟩,⟨Z2024,(R Z5785 u127 127),Z2024,Z2024⟩,⟨(R u57 Z3019 57),(R Z7289 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z546,Z4635,Z546,Z546⟩,⟨(R u57 Z1239 57),(R (R Z5312 u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z6746,Z2226,Z2226⟩,⟨Z3445,Z7581,Z3445,Z3445⟩⟩,⟨⟨Z705,(R Z4824 u124 124),Z705,Z705⟩,⟨Z1571,(R Z5414 u127 127),Z1571,Z1571⟩,⟨(R u57 Z2516 57),Z6889,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3719,(R Z7757 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7818,(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z4870,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1649 96),(R Z5472 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6955 u44 44),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z4030,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z943,(R Z5005 u112 112),Z943,Z943⟩,⟨Z1900,(R Z5716 u127 127),Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7163 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z462,Z4329,Z462,Z462⟩,⟨Z1088,Z5229,Z1088,Z1088⟩,⟨(R u57 Z2093 57),(R (R Z5821 u112 112) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7391,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z588,(R Z4703 u124 124),Z588,Z588⟩,⟨(R Z1366 u28 28),(R Z5339 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2306,Z6786,Z2306,Z2306⟩,⟨Z3524,Z7632,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,Z7846,(R u65 Z62 65)⟩,⟨(R u96 Z796 96),(R Z4897 u127 127),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1703 65),(R Z5498 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R Z6999 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z4107,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1004 84),(R Z5028 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5742 u127 127),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2863,Z7210,Z2863,Z2863⟩⟩,⟨⟨Z486,(R Z4415 u124 124),Z486,Z486⟩,⟨(R u7 Z1137 7),Z5273,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R Z5848 u112 112) u124 124),Z2136,Z2136⟩,⟨Z3341,(R Z7451 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z629,Z4769,Z629,Z629⟩,⟨Z1423,(R Z5380 u124 124),Z1423,Z1423⟩,⟨Z2402,(R Z6835 u44 44),Z2402,Z2402⟩,⟨Z3611,(R Z7691 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,Z4938,Z869,Z869⟩,⟨(R u36 Z1768 36),Z5545,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2660,Z7061,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z4229,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1020 84),(R Z5049 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1996 7),(R Z5768 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7273,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z522,(R Z4563 u112 112),Z522,Z522⟩,⟨(R u71 Z1174 71),(R Z5293 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,Z6731,Z2209,Z2209⟩,⟨Z3390,(R Z7528 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u30 Z664 30),Z4794,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5398 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6875,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3666,(R Z7736 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z268,Z3973,Z268,Z268⟩,⟨(R u84 Z903 84),Z4960,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1828 36),(R Z5567 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u56 (R u36 Z2683 36) 56),(R Z7118 u28 28),(R u56 (R u36 Z2683 36) 56),(R u56 (R u36 Z2683 36) 56)⟩⟩,⟨⟨(R u1 Z401 1),Z4283,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1062,(R Z5207 u127 127),Z1062,Z1062⟩,⟨(R u56 (R u36 Z2036 36) 56),Z5791,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R u57 Z3029 57),(R Z7322 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z557,(R Z4650 u112 112),Z557,Z557⟩,⟨Z1288,Z5319,Z1288,Z1288⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨Z3469,(R Z7592 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4851,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u32 32),(R Z5424 u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2525 57),Z6894,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3737,(R Z7761 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40777 ok40777)
