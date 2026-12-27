import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s41149 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 8560145027595900534826) (lf 90117)) (node (lf 14966579355) (lf 8633850931400998748188) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 125358553464916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616135) (lf 6125039685380314759180) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 83572212629528) (lf 8781587035567761784900) (lf 112711552966797)) (node (lf 8486285992611741450374) (lf 116559507521576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314768067) (lf 116555749523540) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194661) (lf 7969687075554907602964) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 954857686519414828) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7969624018563054534664) (lf 1728595) (lf 1728595)) (node (lf 16577798361) (lf 8560145016600784257046) (lf 16577798361) (lf 16577798361))) (node (node (lf 119307817394313) (lf 8633778871607937433624) (lf 119307817394313) (lf 119307817394313)) (node (lf 855784546461073558) (lf 116560447045686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122060489244826) (lf 7231979435594699227144) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522857) (lf 7674728328156437577760) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204363) (lf 3506533) (lf 7674728336952530599984) (lf 1204363)) (node (lf 725166411895472272) (lf 128653330300956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5839118407) (lf 15435874400) (lf 5839118407) (lf 5839118407)) (node (lf 128108608413863) (lf 6494019602851450667020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302673) (lf 92366493253639) (lf 8781623065464292442182) (lf 1302673)) (node (lf 11879653543) (lf 8412670153098246389800) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082885) (lf 1053968763756265558) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 8781415872393642328084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136316053) (lf 1026932874555457612) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 1026915280557473836) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 7453160220494521352200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3318163) (lf 8781623039076013375510) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 98966247473176) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 954863184077553718) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 7969885227341442498568) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 8781623044573571514400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3457393) (lf 7453367415764194721854) (lf 1122439)) (node (lf 15235113123) (lf 981870487116922908) (lf 15235113123) (lf 15235113123)) (node (lf 5436399625) (lf 981896874993303628) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 8191210129628363997196) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 8781650096957661364312) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 8634112146776456478760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 128650377511008) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488510795824) (lf 8781623037976501747732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615582834835) (lf 128649974693899) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 7231844327605877866504) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7969849208440028119066) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025429) (lf 119856968712216) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124061) (lf 116560715481146) (lf 4094124061) (lf 4094124061)) (node (lf 53332287299617) (lf 8781695088973470040072) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 7969849215037097885734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 352267) (lf 3506557) (lf 8781587032269226901566) (lf 352267)) (node (lf 1368103) (lf 7527082322370501181480) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593296392) (lf 1035940071998275660) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13355938164705535475754) (lf 8191291194421656813580) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 125355869110316) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 936857581996605510) (lf 5436465229) (lf 5436465229)) (node (lf 135255098540210) (lf 8560036930209727168534) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619751945) (lf 1035953267949748324) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170901) (lf 98962489655348) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 8560036922513145774088) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 7010510433512864399392) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 8634058094784834912280) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 1026922976333529146) (lf 105015844192414) (lf 105015844192414)) (node (lf 15504007331) (lf 6272568601973985820684) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 7969930279830390702118) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 7969885246033140170794) (lf 548871)) (node (lf 1318945) (lf 100066027552796) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 14630469718) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798918) (lf 7305631306099873546252) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828892453707914) (lf 10470121500) (lf 8560289157077627813956) (lf 918828892453707914)) (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 8634112170965712289876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315693613) (lf 7231844334202947633172) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 15435874315) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 1053936877918928940) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 5682263782215928414216) (lf 14698586323) (lf 14698586323)) (node (lf 893021) (lf 8560172038198548529174) (lf 893021) (lf 893021))) (node (node (lf 972861642219094152) (lf 756688306724732952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220062870) (lf 125356540198966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321755) (lf 8191210127429340741640) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 8781532972581023940640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3424615) (lf 8560181059691454447664) (lf 1597587)) (node (lf 88521156264080) (lf 918820092333621276) (lf 88521156264080) (lf 88521156264080)) (node (lf 127007486173379) (lf 128658162139236) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 8191120057635816423436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433739) (lf 11543830572) (lf 8191291228506517274698) (lf 1433739)) (node (lf 128104984289447) (lf 981877083784003624) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260804) (lf 1053962166686449754) (lf 114362968260804) (lf 114362968260804)) (node (lf 1076488969238724782) (lf 8781442893991406600212) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087250813074) (lf 112159515082828) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 91882494582086001678942224) (lf 100067638165556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 8559964864919107715080) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 100065759117336) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834533905444192282) (lf 8486484158687564480566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6376087639) (lf 7674755336560062316552) (lf 6376087639) (lf 6376087639)) (node (lf 3227961) (lf 7305676356389798494246) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1122313) (lf 3391859) (lf 8560172060188781084734) (lf 1122313)) (node (lf 12148121763) (lf 1035913683048071196) (lf 12148121763) (lf 12148121763)) (node (lf 5973352517) (lf 981896875395989580) (lf 5973352517) (lf 5973352517)) (node (lf 7584161893) (lf 7969876222341210996748) (lf 7584161893) (lf 7584161893))) (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (node (lf 129204361732267) (lf 7527082324569524437036) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 1053968764158951526) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 711652314142883974) (lf 1026940571136852058) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 8043699249423435006004) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 7969714090555602108424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211543) (lf 7969876230037792391194) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280076) (lf 128653061865496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 12986944728738332016672) (lf 6124985642184786214924) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1400971) (lf 3408255) (lf 8560289153779092930622) (lf 1400971)) (node (lf 88859811120685952419553286) (lf 810740298346299432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1026937269984608340) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 8781650055176219508748) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 704519) (lf 1543675923) (lf 1543675923)) (node (lf 33538393350157) (lf 7822338316140471222316) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223437) (lf 999913474338046032) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7969759134248457289750) (lf 2023543) (lf 2023543))) (node (node (lf 2214797321) (lf 126453166243942) (lf 2214797321) (lf 2214797321)) (node (lf 4228309015) (lf 8412697181293080428596) (lf 4228309015) (lf 4228309015)) (node (lf 52233044189211) (lf 7305676339897124077576) (lf 52233044189211) (lf 52233044189211)) (node (lf 3211553) (lf 8781415878990712094752) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 1026904285441196056) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1035930176393625658) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7969669056758351577100) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8560262118987189125158) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 8560226092389193351210) (lf 286739)) (node (lf 53328528777233) (lf 102265050841116) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311491) (lf 15704342614) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 6494001588452941152268) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385035) (lf 85771236016156) (lf 8560199086184591867974) (lf 385035)) (node (lf 2751782921) (lf 7822338313941447966760) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921869) (lf 1035947767908483158) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211051) (lf 8191075026037589147668) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321931657363) (lf 917511) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 8634058105779951190060) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 5682272789415183171592) (lf 14698569875) (lf 14698569875)) (node (lf 7449862207) (lf 8560181045397803286550) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738724379) (lf 756688307798474776) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691323417) (lf 7822338321638029361206) (lf 3691323417) (lf 3691323417)) (node (lf 6510321749) (lf 7453367386077380771848) (lf 6510321749) (lf 6510321749)) (node (lf 3522861) (lf 8191246169420499304480) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 8191291214212866113584) (lf 1409359877)) (node (lf 1368227) (lf 954848888681562140) (lf 1368227) (lf 1368227)) (node (lf 126457663250566) (lf 15704391786) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870068535266394310) (lf 7453277316283856453644) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695879) (lf 94567329038380) (lf 8781650089261079969866) (lf 1695879)) (node (lf 15637749897) (lf 981877084186689576) (lf 15637749897) (lf 15637749897)) (node (lf 114362968211596) (lf 8634112174264247173210) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856946281) (lf 8781532965983954173972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238247673875) (lf 116557561593940) (lf 30238247673875) (lf 30238247673875)) (node (lf 97318390276241) (lf 819754095744565300) (lf 97318390276241) (lf 97318390276241)) (node (lf 118761551708356) (lf 7231817306008113594376) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244301) (lf 7969714100451206758426) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 819738701508034584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 100063075106870) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610177917086) (lf 8191291192222633558024) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 7305703377987562766374) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 7969885257028256448574) (lf 92919001391241)) (node (lf 15369347241) (lf 8634103132980131954716) (lf 15369347241) (lf 15369347241)) (node (lf 5973254153) (lf 1026932871938179148) (lf 5973254153) (lf 5973254153)) (node (lf 15638257893) (lf 7969885229540465754124) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731940489) (lf 102263910219834) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 7822239236948668891180) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 936836691275677728) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 8191075027137100775446) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1053962168901124186) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 954862082821095476) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 6494001586253917896712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 8560181047596826542106) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 954846689658306584) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 7822338323837052616762) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 7453376409769309945894) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143932933) (lf 3539327) (lf 8191246189211708604484) (lf 42333143932933)) (node (lf 127004935774371) (lf 7822239234749645635624) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291233317385788735498) (lf 981901273442500692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 7969669061156398088212) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10403094675) (lf 14630469639) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 8486421102795223040044) (lf 11879686315) (lf 11879686315)) (node (lf 6510223377) (lf 1071978764957499486) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 7674638250666331865110) (lf 7986798679) (lf 7986798679))) (node (node (lf 84122774184073) (lf 6715317487938654404632) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730988573316399126) (lf 98963563479092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955625000986) (lf 7010555456314998652936) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 8781442900588476366880) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 6715371533333206204444) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 13690994764) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170628) (lf 7010456379322219577356) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490133) (lf 7010555475006696325162) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 7674701315354766327856) (lf 1138823)) (node (lf 10625756950164884619280) (lf 119857237147676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125358017388738) (lf 126458467762266) (lf 125358017388738) (lf 125358017388738)) (node (lf 131407277777095) (lf 7969741114352389636108) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 92368305569832) (lf 8560226107782356140102) (lf 647215)) (node (lf 7046832169) (lf 918826690477129768) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 128649974775894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960551) (lf 8560036929110215540756) (lf 7449960551) (lf 7449960551))) (node (node (lf 117108525670547) (lf 981896874993221643) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 1053936877919010860) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 6493929528659879837704) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014103650366) (lf 8560226081394077073430) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85232590957989897410068490) (lf 94568200896536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 171527438237720) (lf 918834387058524214) (lf 171527438237720) (lf 171527438237720)) (node (lf 6241820701) (lf 8560172030501967134728) (lf 6241820701) (lf 6241820701)) (node (lf 3309873) (lf 8560226086891635212320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3342703) (lf 8560262124484747264048) (lf 73735)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 7047012421) (lf 8412670172889455689804) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266164902) (lf 8781442889593360089100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 98965375549492) (lf 8560289163674697580624) (lf 7600842271574581133446)) (node (lf 58827026571307) (lf 1035920280117837864) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 1053967664244621408) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 8781541973183208931348) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 6443155467) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457376912) (lf 12080300084) (lf 97318457376912) (lf 97318457376912)) (node (lf 118761551593620) (lf 8191047997842755108872) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211535) (lf 8781397861293667696666) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 102264782405656) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 8634112154473037873206) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690051105) (lf 8560262102494514708488) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277119) (lf 8560081975002093977638) (lf 3277119) (lf 3277119)))) (node (node (node (lf 92369178402950) (lf 3391869) (lf 8560199081786545356862) (lf 92369178402950)) (node (lf 125355869667490) (lf 1053928082228723740) (lf 125355869667490) (lf 125355869667490)) (node (lf 7047094281) (lf 8486529206778466173004) (lf 7047094281) (lf 7047094281)) (node (lf 128108541542568) (lf 8191264172823892541452) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10805715081) (lf 1053944574500093963) (lf 10805715081) (lf 10805715081)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 855777395541000234) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 126453166162016) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 7453232278088559411208) (lf 6510288981) (lf 6510288981)) (node (lf 3293467) (lf 8560226083593100328986) (lf 3293467) (lf 3293467))) (node (node (lf 87971467575436) (lf 83569326866456) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309487) (lf 954865382027067450) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 7969660049559096819724) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 8560181054193896308774) (lf 3260747) (lf 3260747)))) (node (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 8560199085085080240196) (lf 81000834017446539126980612)) (node (lf 127005338427555) (lf 7822257249148155150376) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 981901274516242516) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194667) (lf 7010456383720266088468) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 786439) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 954857685445673004) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 5903588682303826657288) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023607) (lf 7305766419586253045782) (lf 2023607) (lf 2023607))) (node (node (lf 119307280507017) (lf 702645110525100056) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 1053941276368257076) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 7674638242969750470664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 7969849211738563002400) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 756690505747988508) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 13691125836) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 7674539165976971395084) (lf 15369789637) (lf 15369789637)) (node (lf 3424599) (lf 7969786166841337839658) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 8781505956480817807402) (lf 155653)) (node (lf 12819095703) (lf 98966515908636) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 6272613637970259607564) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774704907479523466) (lf 1053925882802143239) (lf 8191327254005001420868) (lf 774704907479523466)) (node (lf 8486322021408760414342) (lf 11274993704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 6125039689778361270292) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 15301640203) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 981879282807259180) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8559919828922833928200) (lf 5839167571) (lf 5839167571)) (node (lf 1908953) (lf 7305793441184017317910) (lf 1908953) (lf 1908953))) (node (node (lf 720660063086346376) (lf 6715371531134182948888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161190) (lf 12214517814) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489179290) (lf 7305766411889671651336) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162411) (lf 7969876233336327274528) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3539301) (lf 7969876242132420296752) (lf 1335435)) (node (lf 88521290514584) (lf 10469900316) (lf 88521290514584) (lf 88521290514584)) (node (lf 6912860231) (lf 15704342624) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 7010528436916257636364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433745) (lf 92366493253643) (lf 8560289158177139441734) (lf 1433745)) (node (lf 11342766217) (lf 8486457129393218813992) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082829) (lf 126451354222678) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411994799) (lf 7010555462912068419604) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 1035940073810214988) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 8634112148975479734316) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 7674521149379438624776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3482023) (lf 8781695096670051434518) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 810731501582188568) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834534455804051498) (lf 100062001283126) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338135) (lf 8191246156226359771144) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 8560289137286418513952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674728344649111994430) (lf 1237127)) (node (lf 11611218083) (lf 8412697168098940895260) (lf 11611218083) (lf 11611218083)) (node (lf 7047159879) (lf 112156629188684) (lf 7047159879) (lf 7047159879)) (node (lf 57731273498665) (lf 8560145011103226118156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 100064618528822) (lf 8781695132953935151192) (lf 5435957261)) (node (lf 90068884532267570048622602) (lf 1035920280788975656) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 8634112179761805312100) (lf 6375989319) (lf 6375989319)) (node (lf 13577312604388730732592) (lf 8560289130689348747284) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100615985504407) (lf 9329049686) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7305631303900850290696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 10201333784) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 12482953274) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 5534689831825006821388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227975) (lf 8191210143922015158310) (lf 3227975) (lf 3227975)))) (node (node (node (lf 614411) (lf 3539325) (lf 8191327250706466537534) (lf 614411)) (node (lf 56628540153895) (lf 7822230227550390878248) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098593280008) (lf 1053954470507790412) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13355938164705535279146) (lf 8560226075896518934540) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14027202705) (lf 14227767303) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350187) (lf 126455380754476) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223439) (lf 1071965570817966150) (lf 6510223439) (lf 6510223439)) (node (lf 958565) (lf 8781397859094644441110) (lf 958565) (lf 958565))) (node (node (lf 2214797333) (lf 1053967664244621323) (lf 2214797333) (lf 2214797333)) (node (lf 12148162708) (lf 1053941275965440052) (lf 12148162708) (lf 12148162708)) (node (lf 14564360344) (lf 8781397851398063046664) (lf 14564360344) (lf 14564360344)) (node (lf 3490077) (lf 7969741125347505913888) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 83570400690200) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 102262098362426) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772442819) (lf 7010438364923710062604) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 8560226090190170095654) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8781541985277836836906) (lf 155659)) (node (lf 53328528793629) (lf 7822239228152575868956) (lf 53328528793629) (lf 53328528793629)) (node (lf 6778691653) (lf 786518) (lf 6778691653) (lf 6778691653)) (node (lf 108203214782563847118798886) (lf 7453205258689818394636) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385041) (lf 981870490002604060) (lf 8781695121958818873412) (lf 385041)) (node (lf 3288670247) (lf 126455112319016) (lf 3288670247) (lf 3288670247)) (node (lf 8634058124478159274122) (lf 1035944470044786772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315497005) (lf 7305631310497920057364) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 15436177510) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 94565516886060) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (node (lf 892989) (lf 7674737329858134196246) (lf 892989) (lf 892989))) (node (node (lf 972865490711134344) (lf 8412471985918548705304) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 8560145008904202862600) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 7453376406470775062560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3457383) (lf 8781541988576371720240) (lf 1597603)) (node (lf 1335331) (lf 8486421093999130017820) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 15301738596) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941351) (lf 8781415867995595816972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695883) (lf 11543085067) (lf 8560226109981379395658) (lf 1695883)) (node (lf 128104447402121) (lf 92365419888680) (lf 128104447402121) (lf 128104447402121)) (node (lf 936861435992506508) (lf 119854284406874) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407344681134) (lf 8560145015501272629268) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 954862087519248530) (lf 116557292945492) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11216124826914795126800) (lf 819754093999734836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 8781325793804024987656) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 7231844337501482516506) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 7527091320773662916632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 1026920777310273590) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967062734) (lf 8191264170624869285896) (lf 14967062734) (lf 14967062734)) (node (lf 3277113) (lf 8781415882289246978086) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2751602697) (lf 3473779) (lf 8781532989073698357310) (lf 2751602697)) (node (lf 15369347235) (lf 1053928081825988636) (lf 15369347235) (lf 15369347235)) (node (lf 7047094341) (lf 8486484170782192386124) (lf 7047094341) (lf 7047094341)) (node (lf 62129454227497) (lf 8781532961585907662860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288604689) (lf 12482723851) (lf 3288604689) (lf 3288604689)) (node (lf 102815948431523) (lf 7822230229749414133804) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 666609718516678668) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 7305631311597431685142) (lf 974931) (lf 974931))) (node (node (lf 819738705199775878) (lf 1035947770391609434) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170899) (lf 918833286473154612) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 8191075019440519381000) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 8560172040397571784730) (lf 3227927) (lf 3227927))) (node (node (lf 85837127663780156267462668) (lf 10201464856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576148511) (lf 126456320278586) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944727638820388896) (lf 6272559594774731063308) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408201) (lf 7674728331454972461094) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1663115) (lf 3441023) (lf 8781695118660283990078) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 8633886966795087544360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1035944469373567060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 5903633724897170210836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 1106006) (lf 1812111379) (lf 1812111379)) (node (lf 11068532865974057410602) (lf 918828887755554860) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7583965261) (lf 1071971068376105040) (lf 7583965261) (lf 7583965261)) (node (lf 974951) (lf 8781415873493153955862) (lf 974951) (lf 974951))) (node (node (lf 5972959257) (lf 128650377510923) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 8634058110177997701172) (lf 3691307031) (lf 3691307031)) (node (lf 51133398212635) (lf 7453250292487068925960) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244321) (lf 7010555469509138186272) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 8634112137980363456536) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 8781325796003048243212) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391829) (lf 8781623047872106397734) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 8781587021274110623786) (lf 548883)) (node (lf 53328528744465) (lf 112160655638556) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 917590) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 7010510422517748121612) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385031) (lf 11274616843) (lf 8781560015069509140550) (lf 385031)) (node (lf 7046766631) (lf 918826689403387944) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1053962166686400598) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 7010510426915794632724) (lf 7584211047) (lf 7584211047))) (node (node (lf 99516071190675) (lf 917515) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 981879284283686956) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 5903633718300100444168) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 210014640652382) (lf 8781541974282720559126) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738740763) (lf 6641602569237720039448) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557105689) (lf 918834385984782390) (lf 3557105689) (lf 3557105689)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741)) (node (lf 3178801) (lf 8560181050895361425440) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 8560226095687728234544) (lf 4630585349)) (node (lf 1400995) (lf 8043735265026314502172) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 954875276960628812) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 7674638245168773726220) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433759) (lf 837768496066019380) (lf 8191327260602071187536) (lf 1433759)) (node (lf 128104984289417) (lf 8486484150990983086120) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 1035947768579670106) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 7674737328758622568468) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 119855827861590) (lf 30238650343447) (lf 30238650343447)) (node (lf 797232803100295312) (lf 102266661453876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761551708308) (lf 7305604282303086018568) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260685) (lf 7305658335394219212826) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 8412535036313332006936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 8486529194683838267446) (lf 104466155454634) (lf 104466155454634)) (node (lf 14966964382) (lf 8560226073697495678984) (lf 14966964382) (lf 14966964382)) (node (lf 3473723) (lf 7453277330577507614758) (lf 3473723) (lf 3473723)))) (node (node (node (lf 756688309946753158) (lf 3187075) (lf 8191246185913173721150) (lf 756688309946753158)) (node (lf 15369412777) (lf 1026906484464451612) (lf 15369412777) (lf 15369412777)) (node (lf 7046995977) (lf 1035940071327137868) (lf 7046995977) (lf 7046995977)) (node (lf 128108608659625) (lf 8191246158425383026700) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715085) (lf 981886982677020730) (lf 10805715085) (lf 10805715085)) (node (lf 129205167055019) (lf 819749697698054188) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 972865488294707232) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 8560009908611962896406) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619768341) (lf 119855828041818) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 8043735278220454035508) (lf 12550824099) (lf 12550824099)) (node (lf 6510288983) (lf 7010510420318724866056) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 8781541976481743814682) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 8043735262827291246616) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309039) (lf 8412634134196832010298) (lf 4228309039) (lf 4228309039)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7674737338654227218470) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217805837) (lf 702645114081869848) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 100617059377319) (lf 819747497601056808) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455107) (lf 8412697198885266473044) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 8781325800401094754324) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (node (lf 11611234445) (lf 8633995055385167888428) (lf 11611234445) (lf 11611234445)) (node (lf 7583965201) (lf 5460866824533992112136) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 7969786155846221561878) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 6862891440528599253016) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841255) (lf 1026919678603984948) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955624935450) (lf 7231916385199915925512) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 7231979448788838760480) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 92369446043676) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 125358016593996) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426180) (lf 7231817308207136849932) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3539285) (lf 7231916403891613597738) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 7969849220534656024624) (lf 1204359)) (node (lf 88521357631641) (lf 10469769244) (lf 88521357631641) (lf 88521357631641)) (node (lf 125358554259650) (lf 128657491050586) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407277777063) (lf 8191102043237306908684) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 1026913083346157608) (lf 8781587036667273412678) (lf 81605370723245044590002182)) (node (lf 57727649128457) (lf 954855485751328808) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 7516979286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 6494019607249497178132) (lf 7449960527) (lf 7449960527))) (node (node (lf 117110136283283) (lf 981896878281670732) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 94565516967980) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 8781587010278994346006) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 7822194189957278826520) (lf 87421711769747) (lf 87421711769747)) (node (lf 171527438139416) (lf 954863183003811894) (lf 171527438139416) (lf 171527438139416)) (node (lf 6241755165) (lf 8781532959386884407304) (lf 6241755165) (lf 6241755165)) (node (lf 3375413) (lf 8781587015776552484896) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3375473) (lf 8781623053369664536624) (lf 188423)) (node (lf 12013854883) (lf 85768350122012) (lf 12013854883) (lf 12013854883)) (node (lf 4765294601) (lf 8486457149184428113996) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 7305766414088694906892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 12214255623) (lf 8781650092559614853200) (lf 1187857)) (node (lf 58827831877675) (lf 1053934678895755304) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 125351842578528) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 7969930269934786052116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279848181766) (lf 9328918614) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318323159184) (lf 119858847760436) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721043) (lf 8559982879317617229832) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244303) (lf 6494019610548032061466) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 112160387203096) (lf 33537319477275) (lf 33537319477275)) (node (lf 855786745484361882) (lf 1035927977370370102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 8781623031379431981064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 8781442903887011250214) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 3416479) (lf 7969930293024530235454) (lf 1138699)) (node (lf 125356406538402) (lf 94569274638376) (lf 125356406538402) (lf 125356406538402)) (node (lf 7047159817) (lf 8634103159368411021388) (lf 7047159817) (lf 7047159817)) (node (lf 1925227) (lf 8560199054298754662412) (lf 1925227) (lf 1925227))) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 8633913991695816810634) (lf 11543429164) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 1044931878425788464) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7453232285785140805654) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 128649974775819) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557187605) (lf 8634031088580233429044) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 7674593206973476683784) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 8781587012478017601562) (lf 3326235) (lf 3326235))) (node (node (lf 86321998758028) (lf 1035911484024733720) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911309471) (lf 8412670162993851039802) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 8781541983078813581350) (lf 3293515) (lf 3293515)))) (node (node (node (lf 95118293082253) (lf 10200743947) (lf 7969930296323065118788) (lf 95118293082253)) (node (lf 127005875298467) (lf 837761896110571560) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1026937269984690260) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742821) (lf 7231817312605183361044) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161207443) (lf 1106016) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 114912791199888) (lf 6124949611188743929864) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577781943) (lf 7453340372176197894166) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954912905) (lf 702645111196188696) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 102266795671606) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 7969786148149640167432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 8191210140623480274976) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 6641602571436743295004) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 14227783764) (lf 15235342531) (lf 15235342531)) (node (lf 15638241477) (lf 7969687071156861091852) (lf 15638241477) (lf 15638241477)) (node (lf 3473751) (lf 7231979454286396899370) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 8560172049193664806954) (lf 286725)) (node (lf 14966579351) (lf 7527082315773431414812) (lf 14966579351) (lf 14966579351)) (node (lf 5704818755) (lf 128657088397396) (lf 5704818755) (lf 5704818755)) (node (lf 57731273252903) (lf 7010483400919983849484) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918820095555379338) (lf 1053925885017407512) (lf 8560262135479863541828) (lf 918820095555379338)) (node (lf 8486322024707362447494) (lf 119858042454056) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634004080183119200394) (lf 8634103163766457532500) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194605) (lf 6272613642368306118676) (lf 7584194605) (lf 7584194605))) (node (node (lf 29139004497941) (lf 15301959780) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 94564443144236) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8781280757807751200776) (lf 6107603027) (lf 6107603027)) (node (lf 16510681304) (lf 7674728322658879438870) (lf 16510681304) (lf 16510681304))) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161174) (lf 119858981978166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 120410617757850) (lf 7674701293364533772296) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 8191237162221244547104) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597579) (lf 3359079) (lf 7674737344151785357360) (lf 1597579)) (node (lf 88521290514576) (lf 7822338307344378200092) (lf 88521290514576) (lf 88521290514576)) (node (lf 6912925767) (lf 917600) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 7305676342096147333132) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695889) (lf 810742500255236140) (lf 8781650087062056714310) (lf 1695889)) (node (lf 15637749927) (lf 8634031081983163662376) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 128650377510998) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 7305703368091958116372) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 810733705035423890) (lf 1053954470104891403) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672361) (lf 1035922479812231212) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 7969669054559328321544) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 8043591147639215128600) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834534455804051482) (lf 1035927976699150390) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338127) (lf 8560181037701221892104) (lf 6510338127) (lf 6510338127)) (node (lf 3178809) (lf 8781695102167609573408) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1368199) (lf 3506545) (lf 7969876249829001691198) (lf 1368199)) (node (lf 12148088995) (lf 8634058096983858167836) (lf 12148088995) (lf 12148088995)) (node (lf 5973270537) (lf 1053954470104973388) (lf 5973270537) (lf 5973270537)) (node (lf 7584161895) (lf 7305793435686459179020) (lf 7584161895) (lf 7584161895))) (node (node (lf 2214731785) (lf 100064618610742) (lf 8781695136252470034526) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 1053934679298490408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1035953266137808996) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 8559982887014198624278) (lf 958547) (lf 958547))) (node (node (lf 100615985488019) (lf 119853210615819) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 12080513076) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7453205256490795139080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227925) (lf 8560145018799807512602) (lf 3227925) (lf 3227925))) (node (node (lf 33537319477269) (lf 125354526933016) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094074909) (lf 119859250413626) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517664) (lf 5682263784414951669772) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260743) (lf 8560145025396877279270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155211) (lf 3359103) (lf 8560262132181328658494) (lf 1155211)) (node (lf 88858040197222780681601030) (lf 810740297675210792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 981901273039814740) (lf 1663051) (lf 1663051)) (node (lf 13355929156955920744490) (lf 8781587004781436207116) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 7674638256168252833928) (lf 14227767307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 128654404042796) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965263) (lf 936859781019861066) (lf 7583965263) (lf 7583965263)) (node (lf 958549) (lf 6494019608349008805910) (lf 958549) (lf 958549))) (node (node (lf 1677893641) (lf 1053967666459263076) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 98963563397172) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 6494019600652427411464) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8560036935707285307424) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 8486529178191163850776) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 8486529196882861523002) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772442787) (lf 7305586270103599759372) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 8781587019075087368230) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 7674755355251759988778) (lf 286731)) (node (lf 53328528793625) (lf 8412535038512355262492) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042086981) (lf 15301640278) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 7674566187574735667212) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647185) (lf 85771235885084) (lf 7674755370644922777670) (lf 647185)) (node (lf 26940786663433) (lf 128654135607336) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1053958868554301524) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 15704342539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 981879283209945132) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7010429355525432049672) (lf 14295916691) (lf 14295916691)) (node (lf 761917) (lf 7969885235038023893014) (lf 761917) (lf 761917))) (node (node (lf 972865490711117960) (lf 8486258962213521129496) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691421737) (lf 128655075131446) (lf 3691421737) (lf 3691421737)) (node (lf 6241869901) (lf 8781505937789120135176) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 7674737335355692335136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750854) (lf 3359083) (lf 7969903263730184568880) (lf 873787397950750854)) (node (lf 2886000675) (lf 8633995046589074866204) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 128658296356966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 7010555458514021908492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302663) (lf 11543863340) (lf 8781587038866296668234) (lf 1302663)) (node (lf 11879653513) (lf 1035920280117755944) (lf 11879653513) (lf 11879653513)) (node (lf 114362968260748) (lf 8486529214475047567450) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407076245678) (lf 7305793440084505690132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 954862087519273109) (lf 116557561462868) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11216124826914795094032) (lf 8486322028001467220020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 5903651732698609958920) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 7822239225953552613400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 1035927976699232310) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610177917086) (lf 8560199052099731406856) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309881) (lf 7010555472807673069606) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2751668233) (lf 3506547) (lf 7453376422963449479230) (lf 2751668233)) (node (lf 15369412771) (lf 85769423945756) (lf 15369412771) (lf 15369412771)) (node (lf 5436383241) (lf 8634058123372137234508) (lf 5436383241) (lf 5436383241)) (node (lf 7047258153) (lf 7453376395475658784780) (lf 7047258153) (lf 7047258153))) (node (node (lf 5436088337) (lf 12483387450) (lf 5436088337) (lf 5436088337)) (node (lf 129204227498147) (lf 810742498443296812) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 936831193717538838) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 819742003801809030) (lf 1053962168632688730) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550856883) (lf 8412634130898297126964) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 8560009900915381501960) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 7674737332057157451802) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 918817893310365720) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 128655343566906) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683)) (node (lf 3424585) (lf 7969876236634862157862) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 3473791) (lf 7674737355146901635140) (lf 1155085)) (node (lf 96218610196643) (lf 810740299420041256) (lf 96218610196643) (lf 96218610196643)) (node (lf 99740291179273090748661770) (lf 1053958868151484500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 7010438369321756573716) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 704523) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651596) (lf 918828888426643500) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 999917872384557144) (lf 62128917192781) (lf 62128917192781)) (node (lf 974935) (lf 7231916392896497319958) (lf 974935) (lf 974935))) (node (node (lf 5972893705) (lf 128652189499498) (lf 5972893705) (lf 5972893705)) (node (lf 7986405415) (lf 981883682330198068) (lf 7986405415) (lf 7986405415)) (node (lf 52232909840411) (lf 7969759126551875895304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 7305703374689027883040) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 1035911484695953432) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 13690912844) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 6125012663782550487052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424597) (lf 8560289140584953397286) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 8191327239711350259754) (lf 548899)) (node (lf 10625473221738958618640) (lf 116558702215196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 14630518874) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 7305658327697637818380) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 11275427880) (lf 7969930297422576746566) (lf 385055)) (node (lf 57727112241161) (lf 8412634124301227360296) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132727140421) (lf 119854284357718) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 7305658332095684329492) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108257235091) (lf 1138800) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 1026915279752134700) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 6124994647185017716744) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 7969930271034297679894) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85231410240267290920763402) (lf 6715389545532692463640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405152774043533336) (lf 8412634131997808754742) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321693) (lf 7969876220142187741192) (lf 6510321693) (lf 6510321693)) (node (lf 3211569) (lf 8781541979780278698016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 8781587024572645507120) (lf 1409392645)) (node (lf 1466531) (lf 954848889352650780) (lf 1466531) (lf 1466531)) (node (lf 5436399685) (lf 8043735291414593568844) (lf 5436399685) (lf 5436399685)) (node (lf 8781695141208057757862) (lf 7969786150348663422988) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 12080021515) (lf 8560262142076933308496) (lf 1695903)) (node (lf 1044931881915957384) (lf 8634058103580927934504) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 1053962167089184858) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 7969885233938512265236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447000599) (lf 119852807929867) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318457409704) (lf 112162266251316) (lf 97318457409704) (lf 97318457409704)) (node (lf 972894631594852500) (lf 7674539163777948139528) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293453) (lf 7969741122048971030554) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 8486322012608304431128) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 8634103147273783115830) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 8781587002582412951560) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 7969786164642314584102) (lf 3522875) (lf 3522875)))) (node (node (node (lf 83572548509830) (lf 3219847) (lf 8560181067388035842110) (lf 83572548509830)) (node (lf 15369412781) (lf 8634112140179386712092) (lf 15369412781) (lf 15369412781)) (node (lf 7047159889) (lf 1053954470105055308) (lf 7047159889) (lf 7047159889)) (node (lf 15638257833) (lf 8781541968785162420236) (lf 15638257833) (lf 15638257833))) (node (node (lf 11879456909) (lf 102263910301754) (lf 11879456909) (lf 11879456909)) (node (lf 129205167022243) (lf 102266124582956) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 999887086058979360) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8781370837496880168982) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 119856096477274) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 954862083492184116) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348761) (lf 7231871349203642138632) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244315) (lf 8781559990880253329434) (lf 3244315) (lf 3244315))) (node (node (lf 720662262378037388) (lf 954846690329395224) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309023) (lf 918836586081779770) (lf 4228309023) (lf 4228309023)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7969885243834116915238) (lf 3195211) (lf 3195211)))) (node (node (node (lf 80999653353768227677749252) (lf 819738704393715736) (lf 8781541999571487998020) (lf 80999653353768227677749252)) (node (lf 127005338443943) (lf 8633895973994342301736) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 8486484175180238897236) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 6125012668180596998164) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14161191059) (lf 14630469643) (lf 14161191059) (lf 14161191059)) (node (lf 11879686285) (lf 918828889500385324) (lf 11879686285) (lf 11879686285)) (node (lf 14027440332) (lf 5534653800828964536328) (lf 14027440332) (lf 14027440332)) (node (lf 7986667575) (lf 8560081966206000955414) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929289) (lf 85772107743256) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 8634112153373526245428) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765561280206010400794) (lf 7305703361494888349704) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 7305766425083811184672) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 7822176177757792567324) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 126457528238156) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418583777348) (lf 7305604284502109274124) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3359063) (lf 7305703380186586021930) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 8560145030894435418160) (lf 1335431)) (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 125358554316997) (lf 14630649946) (lf 125358554316997) (lf 125358554316997)) (node (lf 135805324288199) (lf 8560036924712169029644) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187979) (lf 1035920282600914984) (lf 8191327255104513048646) (lf 1187979)) (node (lf 7046766601) (lf 8043735271623384268840) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939107644646129676) (lf 1053967664244621398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 7305676346494193844244) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339658901) (lf 112156629106699) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 7231799291609604079624) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195139) (lf 8191327228716233981974) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 8043555118842196099096) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 8412670160794827784246) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7453376393276635529224) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 8191327234213792120864) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3408241) (lf 8560289146082511536176) (lf 319495)) (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 5973352519) (lf 8634031101774372962380) (lf 5973352519) (lf 5973352519)) (node (lf 1908841) (lf 7453340366678639755276) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 12214255627) (lf 8781695128555888640080) (lf 1140957193)) (node (lf 58827831894059) (lf 92366493712424) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1053968763756265568) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992464) (lf 8191291198819703324692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546408279781031942) (lf 125353654517846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 12080382004) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 8781343808202534502408) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7969786158045244817434) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 116558433779736) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094124085) (lf 1053942375879884854) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018337) (lf 8560289124092278980616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3350935) (lf 7305766428382346068006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 3441021) (lf 8191291221909447508030) (lf 106507)) (node (lf 125356406571170) (lf 774711502401011752) (lf 125356406571170) (lf 125356406571170)) (node (lf 12101532535098593296452) (lf 1026932872743518284) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940553) (lf 102263910432826) (lf 14026940553) (lf 14026940553)) (node (lf 8633913990596238000266) (lf 119858310889516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 936853183950094398) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 1677910025) (lf 7516979211) (lf 1677910025) (lf 1677910025)) (node (lf 4094074901) (lf 954862084565925940) (lf 4094074901) (lf 4094074901)) (node (lf 5973385241) (lf 7969741112153366380552) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 8560262112390119358490) (lf 3391773) (lf 3391773))) (node (node (lf 87971467526284) (lf 981868288093667352) (lf 87971467526284) (lf 87971467526284)) (node (lf 860289795624386718) (lf 954865383100809274) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 8559955859918876213260) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 7969903258232626429990) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112710479126669) (lf 10201686040) (lf 8191291225207982391364) (lf 112710479126669)) (node (lf 127005875364007) (lf 8633913988392851816488) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 1035944469373648980) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742797) (lf 7305604288900155785236) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013756563) (lf 786443) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 14027440272) (lf 6493884492663606050824) (lf 14027440272) (lf 14027440272)) (node (lf 2023657) (lf 7969849206241004863510) (lf 2023657) (lf 2023657))) (node (node (lf 119307817394325) (lf 8412417942723020161048) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322647) (lf 8633913996089433210934) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 8560081958509419560968) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424553) (lf 8560145022098342395936) (lf 3424553) (lf 3424553))) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 119860995244116) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603460) (lf 8191048000041778364428) (lf 127558718603460) (lf 127558718603460)) (node (lf 3490135) (lf 7305766430581369323562) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 7674737340853250474026) (lf 548869)) (node (lf 14966841503) (lf 810733701276532764) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 14227996756) (lf 5704884293) (lf 5704884293)) (node (lf 61029808136231) (lf 7231844329804901122060) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828891648401546) (lf 10469212171) (lf 8781623064364780814404) (lf 918828891648401546)) (node (lf 8486322024707295297670) (lf 11275075624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456714) (lf 1026937270790029396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315693645) (lf 7010483405318030360596) (lf 7315693645) (lf 7315693645))) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 1026915279752052780) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (node (lf 958557) (lf 7969876227838769135638) (lf 958557) (lf 958557))) (node (node (lf 972865490711134356) (lf 756688306053644312) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107986125593821334) (lf 12214599734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999919527894007962) (lf 7969849198544423469064) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 8560172043696106668064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3408231) (lf 7969885249331675054128) (lf 1335443)) (node (lf 88521290481808) (lf 8043699236229295472668) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768159698950) (lf 126459138850916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302667) (lf 837764098019508268) (lf 8781695123058330501190) (lf 1302667)) (node (lf 97318121824393) (lf 954855487496159272) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 1026940568519573594) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 7969786154746709934100) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954848893111279762) (lf 1053954472319729740) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11215841098488869093392) (lf 1053936878321745964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 8191029983444245594120) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227913) (lf 6272613645666841002010) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 8633886957998994522136) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584825526706189451290) (lf 100063075024950) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338079) (lf 8781541966586139164680) (lf 6510338079) (lf 6510338079)) (node (lf 3211577) (lf 6494019617145101828134) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1630343) (lf 3359091) (lf 8191237178713918963774) (lf 1630343)) (node (lf 15369314467) (lf 1026906483659112476) (lf 15369314467) (lf 15369314467)) (node (lf 7047012361) (lf 112157702930508) (lf 7047012361) (lf 7047012361)) (node (lf 7047274537) (lf 7453367388276404027404) (lf 7047274537) (lf 7047274537))) (node (node (lf 3288473609) (lf 1035927978913873974) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 98967589650476) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1053967664647323748) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 6125039690877872898070) (lf 958515) (lf 958515))) (node (node (lf 6715326495144419672198) (lf 119856096346202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550840499) (lf 7822338320538517733428) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 7674566185375712411656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7674728324857902694426) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663781805736280084) (lf 126454038577176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 12483035194) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600452128) (lf 5903624713299868942348) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293511) (lf 8781505954281794551846) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1269899) (lf 3383707) (lf 8781623061066245931070) (lf 1269899)) (node (lf 88859811084653856798556166) (lf 8043591156435308150824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 116554675699796) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962059) (lf 8781623033578455236620) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 14228217940) (lf 1204243) (lf 1204243)) (node (lf 59926672416811) (lf 11543642156) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192783) (lf 972891876573773904) (lf 62128917192783) (lf 62128917192783)) (node (lf 958517) (lf 7305676347593705472022) (lf 958517) (lf 958517))) (node (node (lf 5972893717) (lf 1053968765970890854) (lf 5972893717) (lf 5972893717)) (node (lf 4228309031) (lf 981883681256456244) (lf 4228309031) (lf 4228309031)) (node (lf 52233044189259) (lf 7010528434717234380808) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178785) (lf 6494019613846566944800) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 8634103130781108699160) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 1026922977138868282) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8634112179769926238370) (lf 7453160222693544607756) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490125) (lf 8191327237512327004198) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 7969930282029413957674) (lf 548875)) (node (lf 53328528777241) (lf 8486322014807327686684) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 15435874390) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118569510) (lf 7969714092754625363980) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 253963) (lf 1053928084040663068) (lf 8191264204709729747014) (lf 253963)) (node (lf 57727649128487) (lf 11275206696) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 1026940568519524438) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929895) (lf 7969714097152671875092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83418980732527781374738436) (lf 15704612970) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 8486484153190006341676) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 7969660047360073564168) (lf 14698569923) (lf 14698569923)) (node (lf 1711431637323710524) (lf 8191246163922941165590) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 8633832914803465977880) (lf 1269787) (lf 1269787)) (node (lf 3691421721) (lf 12214730806) (lf 3691421721) (lf 3691421721)) (node (lf 6241869853) (lf 7305793433487435923464) (lf 6241869853) (lf 6241869853)) (node (lf 3506477) (lf 7969885240535582031904) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7969930285327948841008) (lf 872488965)) (node (lf 6644129827) (lf 918820093407363100) (lf 6644129827) (lf 6644129827)) (node (lf 126457193447558) (lf 15435956326) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805189808295) (lf 7305703363693911605260) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433735) (lf 1053936880133685292) (lf 8191327257303536304202) (lf 1433735)) (node (lf 15637815465) (lf 92366493630504) (lf 15637815465) (lf 15637815465)) (node (lf 112713499443340) (lf 8634103167064992415834) (lf 112713499443340) (lf 112713499443340)) (node (lf 1076488969238724782) (lf 7969876226739257507860) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 1035944471856726100) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 8633895980591412068404) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311307415701) (lf 6272586614173472079880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7674566195271317061658) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539944263818) (lf 819738700836945944) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1053942375477149750) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967062686) (lf 7969930263337716285448) (lf 14967062686) (lf 14967062686)) (node (lf 3359035) (lf 7231916401692590342182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 7674737351848366751806) (lf 79790579942186610048679940)) (node (lf 12148121769) (lf 8486529180390187106332) (lf 12148121769) (lf 12148121769)) (node (lf 7047159877) (lf 981896876469731404) (lf 7047159877) (lf 7047159877)) (node (lf 7584161833) (lf 7674737324360576057356) (lf 7584161833) (lf 7584161833))) (node (node (lf 5436219409) (lf 954865384912748602) (lf 5436219409) (lf 5436219409)) (node (lf 129205167038635) (lf 100067101294636) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 936833392740794394) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 1053962166686400523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 918833287546896436) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 6272640657369000624136) (lf 5973401685) (lf 5973401685)) (node (lf 3293463) (lf 7969885237237047148570) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 918817894384107544) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341807) (lf 12483166266) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 8560172046994641551398) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 7969885260326791331908) (lf 42333143965709)) (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385855918090) (lf 116555749441620) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 7305586274501646270484) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10134659219) (lf 1138774) (lf 10134659219) (lf 10134659219)) (node (lf 11068532865973856059404) (lf 8412634126500250615852) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096337) (lf 1044957167193227358) (lf 7584096337) (lf 7584096337)) (node (lf 974903) (lf 7305703369191469744150) (lf 974903) (lf 974903))) (node (node (lf 88520954929301) (lf 6346382606463792283672) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 1053941275965521972) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 8191120055436793167880) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293473) (lf 7969786161343779700768) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 1053925883205468184) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418583777378) (lf 6272586616372495335436) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3473749) (lf 8781650069469870669862) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8781623050071129653290) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 10469687324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 116561924366530) (lf 125358956118106) (lf 116561924366530) (lf 116561924366530)) (node (lf 135805726957799) (lf 7453232280287582666764) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 92364748423179) (lf 8191291226307494019142) (lf 647199)) (node (lf 3288670217) (lf 8633995053186144632872) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 125351037239382) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 7969741118750436147220) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626131) (lf 981896878013235276) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 1035922479141093420) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 6272568599774962565128) (lf 51132995625029) (lf 51132995625029)) (node (lf 210014640521278) (lf 8191291199919214952470) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590831888008332066826) (lf 6862963498122637312024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171527438237736) (lf 8486421108292781178934) (lf 171527438237736) (lf 171527438237736)) (node (lf 6241820749) (lf 8191237149027105013768) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 7969930276531855818784) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8191327243009885143088) (lf 4630618117)) (node (lf 1859747) (lf 8412670146501176623132) (lf 1859747) (lf 1859747)) (node (lf 5973270597) (lf 954875277631717452) (lf 5973270597) (lf 5973270597)) (node (lf 9076843046387410583718) (lf 8560081960708442816524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 12080734260) (lf 8781623070961850581072) (lf 1695919)) (node (lf 1400875) (lf 981877085260431400) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1035953265466703968) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 8560181044298291658772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84022336846697872777953286) (lf 9060483158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409680) (lf 116560312827956) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112082825364) (lf 7969687068957837836296) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162383) (lf 8560036932408750424090) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 819738702581776408) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 1026920778115612726) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690051161) (lf 8191327221019652587528) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244351) (lf 8191147093527231856678) (lf 3244351) (lf 3244351)))) (node (node (node (lf 92368641532038) (lf 3375485) (lf 8781541996272953114686) (lf 92368641532038)) (node (lf 98967590600866) (lf 1035913683719208988) (lf 98967590600866) (lf 98967590600866)) (node (lf 5973352457) (lf 112157703012428) (lf 5973352457) (lf 5973352457)) (node (lf 15638241449) (lf 7674755338759085572108) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026940557) (lf 1035930178205564986) (lf 14026940557) (lf 14026940557)) (node (lf 6862972516324592599178) (lf 112161729380396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 1044923082332766240) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 6494001593950499291158) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 125353654517856) (lf 18143619768329) (lf 18143619768329)) (node (lf 6863008549520194945170) (lf 8412670159695316156468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973401625) (lf 7305658325498614562824) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 7969930273233320935450) (lf 3277083) (lf 3277083))) (node (node (lf 87971467575444) (lf 981868287690981400) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 8043735281518988918842) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772459235) (lf 7674512144379207122956) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 8191246172719034187814) (lf 3244363) (lf 3244363)))) (node (node (node (lf 81000833945388945089052676) (lf 837753102903230488) (lf 7674755369545411149892) (lf 81000833945388945089052676)) (node (lf 127005875314855) (lf 102265856147496) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 8634058127770183745620) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 6272586620770541846548) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403111059) (lf 14630871130) (lf 10403111059) (lf 10403111059)) (node (lf 96768634470540) (lf 8043735273822407524396) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791199888) (lf 5682227753418909384712) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023655) (lf 8781442895090918227990) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394327) (lf 7822122132363240767512) (lf 119307817394327) (lf 119307817394327)) (node (lf 100617327796375) (lf 1035926877858742324) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066955) (lf 7453277314084833198088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 7674701306558673305632) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 756690505076899868) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 128656551526476) (lf 13624729795) (lf 13624729795)) (node (lf 15638241507) (lf 7453178237092054122508) (lf 15638241507) (lf 15638241507)) (node (lf 3408215) (lf 7674638261661448142890) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 7305793455477668479024) (lf 1597575)) (node (lf 725166411895472272) (lf 126454307012636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1630279) (lf 15301640288) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 8781397853597086302220) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187975) (lf 1053934681110429736) (lf 8560262136579375169606) (lf 1187975)) (node (lf 10920940892388331929608) (lf 954855486422417448) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 100344827939109294114897932) (lf 125351842578518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110620845065368920025317422) (lf 7969759133148945661972) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525703317) (lf 112159514951756) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 8634103141776224976940) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 7305586267904576503816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3252619) (lf 8560262110191096102934) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 774702705234247704) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638710399003) (lf 8634031089679745056822) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 7674737322161552801800) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 8560262115688654241824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3441009) (lf 7305793463174249873470) (lf 581639)) (node (lf 12013887651) (lf 85769423863836) (lf 12013887651) (lf 12013887651)) (node (lf 7047094343) (lf 954875278705459276) (lf 7047094343) (lf 7047094343)) (node (lf 62129454243941) (lf 7969849200743446724620) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 12214951990) (lf 8560289168072744091736) (lf 2214731789)) (node (lf 58827831861283) (lf 8486529186987256873000) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 126451354222688) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510992432) (lf 8781587009179482718228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87421443301523) (lf 126452897726550) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 7010483398720960593928) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7231979445490303877146) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 10201251864) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124077) (lf 112162668904506) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 8781650052977196253192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7453340380972290916390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 3473789) (lf 8560226103384309628990) (lf 221195)) (node (lf 125356406571176) (lf 98967321215016) (lf 125356406571176) (lf 125356406571176)) (node (lf 12101532535097922191368) (lf 8634112166567665778764) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 13355938164705535475786) (lf 7969930265536739541004) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879587985) (lf 13690830859) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695749628042) (lf 11543511084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 999903578733396030) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 9329049696) (lf 5972893719) (lf 5972893719)) (node (lf 11363716799950764785684) (lf 981883680853770292) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288921) (lf 8191102041038283653128) (lf 6510288921) (lf 6510288921)) (node (lf 3440925) (lf 8781650062872800903194) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 8412697165899917639704) (lf 1302559) (lf 1302559)) (node (lf 105015844192430) (lf 981886979791339578) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 8781316788803793485836) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 8781559997477323096102) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112711552868493) (lf 981868290979348504) (lf 8560226106682844512324) (lf 112711552868493)) (node (lf 6715398561535624495238) (lf 112161460944936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416439491) (lf 1053958868151566420) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742765) (lf 7674539170375017906196) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161240211) (lf 1138784) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 8634031084182186917932) (lf 4228259887) (lf 4228259887)) (node (lf 14027423888) (lf 7453115184498247565320) (lf 14027423888) (lf 14027423888)) (node (lf 2023641) (lf 8191210135125922136086) (lf 2023641) (lf 2023641))) (node (node (lf 119307280490633) (lf 8486204919017992585240) (lf 119307280490633) (lf 119307280490633)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244874) (lf 8781442887394336833544) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506473) (lf 7305793446681575456800) (lf 3506473) (lf 3506473))) (node (node (lf 12819095707) (lf 7822194192156302082076) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 14227865684) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 8781343810401557757964) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7969849217236121141290) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p41149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49128e0d1c10135495618191a0a4a7038c92848558f821f5642a87d4a4a301a418780b8890f01ac24351d18136474409c448b80d6122a562cac30d322b12927c045062202e2925c1eb00be492a926c36f2365492e076836f23ed49260528338a48f0a34196913d234146a68d4809a8e831d0404d52458cba11c290fc157243d490e39b809aa483026c39b885323e948fe8d18266a47b05748d9484990b62124369523b87420f5a8edc157018a0a3417e91b38072473c405877904ca004400291b2a39f00e4395874f23b547068e782688f7320d43dc51b7813646dc10c475585c20cca38ed1d30ea9005e00b809b23821c723c4c80b0f11470e03491c2a47302dc27e5237808608140a4523584b648ce11982f68f931ef43e4523190161d628f3d1e7013548be11982568e731ce404d51fba3f60852916c23104ad48ae3938730a4531624283859f0ae1465e0229196a44f07fc912c31307c5488e1de8bcca44321a43d8c85b0f61487e01c80c503c6085409b921da3a61daa90dc8350f0d486631084308107019406a82f50105485e188827ea42b02840568052a32f0c448cb521390d2200642d88008e7f1cfc04d52118ffa205c43747eb90b61faa907c2770705483637685a30e2d482e0ff83e6a4130d0c1e683a483a7034c0e9520782ea0162902c4cf0171480e06891e4a403028405380828f07214c3c151ff845a181c13551fd909e1dd28fdc76b0e4f213c39351ef807a0a348f751f982ae08528fbc03b0136474409e51f58f260cb23d7c8670f5d47ce0708226a3e302d41f351ef8062013a397c8550e5d0ca68ce8328a1d71b4c38790eb108d47b638b88658e1e43ac43251eba1ae20628f4c5ef235b1b4c8d688188f0b21543c251cfa39e1dd28f0c03d23c1479e39b88530e5947960328082a3c71cec04d47c3909e1f0a8f0c22d04cd477e15d8be8a3bb0fb42a184268e3f03b48e6471b8076031c14b815d01361cdc39d871b0e3e1c943a591db809e000c09b51cba396026a8ecc06b23af132405c51d5a3a2026a8e6d1cd0135474e427874aa3a31d2c8e7c84f0e75473639e9133026d472e39f879986561c86390879883a701940e980828e8f214c3a3519b809e026c8cd8724a35f20d43ab4771a35e1dc28e4c1e9026d01560208054a38f214c3b851c58082014a3a9c8550ea5470e11982dea383215439c51bf8ece085a8dec06105f6032c8dc51a9a3521cfa8ddc03d0516099410a877110a61d9a8dcc215013646de8cd8766835f019c0d751b581de051a3a6c74d106a1dda8d9c137009e46c63a391af90a61c923a1c215021a1da442a8742a35b219c42351ab8196467a890c06b224146a613291a78e421de28d2c869105f216c41751a38ef2026c390873e8367019c0d951a1845a09920d9c0f70365467e193919d81361e4c8cdc8530e6d4666022831d232f08c413f4059808201628cac045063a08c4140484190da1afc391c7231081464e015825687c3019c0d943df87c202cc1ef5191847608f4370518f8b2a083c2e2518d80fa12c28c5c21d03b91e7642d879ca31304748c251878de210942a25185868a0d8a8c1c20707c6460605b85b2a2e31c3c2e3917110b145fe892802ca2fb1714372850310221fb4290517b8dde1c5a8bcc11d22ef0d1c1b151758b8645ce3f5917190b6203a8b7c21d023e075a893c11f0a651e7e38791270f3d45b61a3812106c545ae3498425213545a62a9842521411fb642887eca2cf03f437051658fd21ffe43387fea2c715148b0c7e90feb219c3fa515f876a0edc1a982d8a2bb21443cf41358dea155409a8546a2b70c6416b5159862e0b628abc4150951455623e84a889ff1c4c35e886510ce20ea27ac4f5014a13fa8a9c6e50a9e140c28f51518052105a8a7c23504660ee28a6c3b5077201a4119831905b1452e02080db055a014a8a4c0410562016287fc3f721fd451e03584d107ee122a8a2c0ef0249450e8a18f8f087e3e5a8a1c45508863e328a0d1411b5e10fc6d05141a27236cc2218d9ea27f0ca489ec77110a61e4a89dc0a1014a16c2110c0a5016a088289cc455087a3692215c047085544de02080d902f6015289ac7c5226720d43a65131885a1876309861d0dc144be05580b1005944b6340912b8dc617d4894c70f103a449e428885ca24b08d411b86e0a247011c268842aa243134c245511f89b602e288ec0f50a25446e0fd85aca2331bdc382511780520fcc1fa812b06c21b8288ac0d903ee05d4110511381b201040c08054845303bc0934223845202841115111899a13f2887c339221b02cc112510b8cb21bdc37051098082036c1568056a20f01041588056a20b037c19b5103822609240165101862a1ab287fc06b09a2120a87ec4cd09fa02842d850f380d60fc487950fb899616be02383ef085916ae2d780b50b5543e602080dd00ad43de26685b0a1eb010406e8054a1e712842648482a1e3132c21550ef849a00b2876c70f0ffe43ae4338856a1d30c6c16d50e784720b5a872c67d08d2198a40dc85b1035438e387878d1086217a870c6df0dae09dc1c350df8dbe1b5c0fe81ff070943762c684690ae9436e31690cea1b316242b850d790ce219286ac0ff0359434e1e38ae6a1a3142c286802ca19f08e418b8286a19b16242cf90cb8a0e15ba864c6830b261262863c42508b9) (ReplayFast.packedGroup 6 0x1f4a425c82b109538ce06480bd018e38ca716c301061a38b298dd03505fe418298cc1fb01c2496a89ac03b0a86216c89a813ca62f00d401d80bf2626214498ac7470e594c4e0e18074a6230bfc1eb530f8bba19ba986c2ff26171cfc3dd83d6a613030424980370e953bee76d8efaa60f07f407b81aaa60b15e486a53038bba1aaa960c369026d085e03a92c1042d4c0607e834703554ba606d92e8a5ff17ec20c52fd81e207d40e681aaa5f7097c12c834906c506be0d581af01fe15fa8d4c05f007a0c240f591a8a5f307e4113527b8bca49ea847d08f0972130c846508fa15212dc84746238c4618a437052f786de4a1297ac313066d4bce1fd83f90dc14bc69218416a5df132c21952ed899e1ab2975c1f907c54ba61598056a5cf136421952e581c60ce2971c4d708654b8625c87d2a5bf1e7c1af52dd8086080c05c51bf8e8e46fa96dc5d70bf94b661448056a5af0d9c92a52d58b9e17ca0cac3a103d60652969c3e325a30f94967c34d07711cce3998074a59b0c4c103925ca23f081c88f52cb8d5a1aac964c5dd0ce94b1e077814ea4fb080c021927ca58b00a421552c3842e01dc960c72f0ed14afe921841aa57b0bf430186b70d3d447e190911e8e8b135c218410d80ea0434398c7450e614aee2ee8636a57313342d952b789ae10aa95ac5f70dc14ace24b8076a5630d941ee52af8056096a956c3ef08554aae0158418a553449412c513f85fa180c35b913f04cd4a9e2a1813ca54b0c8435652a3848a00b2950d14f04ad4a7e390832ca53b19d42eb85e504b94a6e1ce83e6a533449412e529789b216ba94ac6b906594a4e101929181de051a947c321251b136405c528b86420f8a944c02701f20d8c12e52878bf6106a936c7fd0da5497e0688056a4970784399c7330eda0852018c1e1036e00c48fd52478bf649161f7841aa4870fd41f986e0a47f013c8d891c8a3ff0c841f251dd81b205ec8e251db90be470640a85c2a3771f9c42f438982ae47221c0c3810db20e2239bc0450e6d450606591ba8e9701743a55139807a48fa898c03d2381443e0239130a1a70bf492350c985fe0cb2433c0632489218e184924a90c300fc8ff485b897e477242cc63d2281214e06f910e90a3078c936473b808e1cea427c04724bd211e0f191da9087115c89c404f8072013a2f8c6e30be117ce37185f2832b017c0ca4265807a099203cc05d00f10b0603082c0832f017c0cb419980be066203ac05d00e911b6031846c884f00fc213426b807a09aa133c03d04cd09a601e8268827b00ec09e4139807604e209dc03b027504de01d813688d7018c235446f80c611ba03bc05d00ed20e627690c886bf1b9c1af45238dca148a293c6e50a4d149637285248a431b9429042c580c20b12238c06308e1147e372851e858701841614837a1a6288a2fac6e30be917b637185ec8bdf1b8c2f740538086014a414c85110511fe642887f88f9b21443e647a390a21e8a3bec8510ef92076428881c902f216c42c47e190b61f823c5c85b0f151d7642d875c8f53213c3d44745909e1d123e9c85324851efe42987d28f6b1efc3da47a18f7e1e823c8c7bf0f211e063df87808ecb1efc3b24815902e2052403c817100d1ff640b87fc8fe3205c3f847e7902e1f9a3e8c8170fa11d8e40b87629067210c419482b908620aa3f2c8430fc91f3e42187ce903f210c40f483590ce211a416c8671059209643388248f7b1ef441c480b901620da3d6c80b0f591eae41a87aa8edb20d43b6470f90c61c3a42fc8610e1d216642c870e90af215c387485d90be1c3a426c85d0e1d1b4e42686d29097212c3694847908e1b4a8fdc0c5007247ea942c3a103d60c141eb5255807a49528e4c0ed0076472290cc4cb2431485e0229216a2b301a48ac515b80d2456a878c04721e14a0e0709110890701ac241408980ca0222043c065010d436e02290da84ff011413f448580d61212244c06b09110a1e0228286850701141414281808a0a02142c04505090b7e03482de85af01a416b42d980d20b6216dc06905b5439e03490e685bb01a416e41478086051a0a6c0430299053e021814e810b0194042414b8086052a0a4c0430291435603390d4835b019c0d641ab80ce06aa0d8c067036110be023842e8863011c218512387ee448a940c0dd220d433e02290cea4ff034402a527d864248128f7c1e123dd47ee8fd804ea36b07dc021816f236949ee2f1802ca3df031c0b081b723f647ba3c6c8430f1949e62eb8674a4ef0bfc91ec0cb064d48ee1b38774a463487410a442d803600a4216475780be1d5a219c0470865468614691a0a437474c3db475783320b1490d87568f77202c3dd51a1818e48f23bac309007a07ac91d877523411de691887789aef0a2c6bb527583d249ce1b591b28eeb1dd442787b69aef0a446bb4edb86ce0da476d52718b462c0a3eec7bd0fb949be1b5828b14dd49b60748153026d49ae033820124b949a6014841aa4cf036c02bc04100ad4996078802ca4c708c412c50e980d243a2930c0d900a91cf632284fe81371cf404d525f81c6132c05c525d81c6496e26680b8a3cf150c620474ba3ce01e239dc2b300ad014e0b880528e6f00e404d80390e6e1cec429884f0e4a1d2c027813705120d9413f52598ea61f02923c039248d48660229218a4af487410c524587da)) (q (ReplayFast.packedGroup 6 0x1bcc212892a927f02c40578047008a1bdc49bc637260618e2495c0ad016216cc0228937127e24ac2c885c3101a435c38986070c023fb2787c047008a010c787836b1fad522e05780ad008a010ca41c3810df20e1c1a683e2a8ff51fc09a433385e20cca8b0c54722c2147a766c04500860d141c348c5808601044628d2302b2351a462c16902ba3b32460c8c51186520c4605489808e0114a43c5d50c6d5216a219348a4db1bc49369186a9071644a40c503230e170ca3fc7f5101951f6335866d0c614c460f29310a8f70bf489c527382ba49caa3cc0fd01e6075aa3bc34d076951d60bc8148a8e70c2c1334535803e009401590d10a695096897843291af01ac034868d0cba509446d88d70bba19daa38c62127c151be05a80a502ee089aa36c6a10bba18c2a35c3f1090546e60f291b8a8d303ac0df81968af315e41f05467a32209faa32c56d0331518e0f480ed0279518601d81f10e7d517e0f780e902aa4b02a2ec3ff0dc1516e04f809d28b30fc4016545782de0522a2ac30304d5514e07d814ea8a3135433383ff0909513e0228281004602e2a26c50b0831512e20594498ba217b2a23c1f92771511633c85a1288a1b34365865f234a1c4aa22c5a10cf24e8ca1754438d0216442ac86492883102c9b145198d9a14642f953898b224e22a1fc83d0d8550d61e39434a87b11f4257543b8fce2082a1cd36d0bf950de2eb82c90ce150d63458073286721743f2849ea86311dc25653758d021a442e893750cbd50be2c485a10add20e62c991bb107150b60b4816d0b9550ae04082f6a59301ac03492c8a853207441f54278cba3eeaa12c06b00d21a6433988daa8471fa43fa8546a84301ac03284aca83f01ac03486d50ce939e62c886e51cf1507627586bca83701ac03385829f873bfc1b58fc2a83316a42d18946a82f13b48ed5415a7761712a09d0d70e2950461e693a08da71b4ca07c7f10a3d39e61a183cd1cf13a1634687149cef17442f74e0380d239dc70181b9037e3a12701ce7700ca01a46e581b71c05503632585eea8171414290540980d6019ca0345518a06154429047f38f421fcaa03c5090b09184630886e0a80b217439186bc8f6720cc3d9540390ba3c9e40f85ec9cef019403480671bde3c9c0e18e76a7eb0f3445f5339a67219829f5c8650e2939e61df93ea924f01ac03486790d061a044939279124122be73c896d0d0a22ba73cc6790cfe22c2702ce051cf13ca60538021029d38169fa8e87037e381273cce791e51500627e84aca7ff16842b853fd9e823de40dc8e3ea7f7019403381d8a7f3019403381da9bf3070c0db8df8a7ef1c8c42e5341a68221329b5d36b0a3d39e673c81c31be14fd60db81b91b9d4fce0df8e0e91a7168446953f1862e08e414051b1a36204da9f7c31104620a841404aa19542102454853ed8cfe1a6440b886927a94fae33f82bb10ae1ebc1d153e9847e090437053e78dc209041dc53e5901e17129f1c06105f61cfa9f0c231054a0a029efc5b3014213ea42ac4bd07da109c42a8470a7bb03b48e853db80c612fc3e953d9861207cc8f14f85a7b216ec2e08f84a7b3420c2df8f82a7af07fc1d781aaa7ab1bac38a53d381be07e405c53d183f602e29e7c4d908614f3626584f8a7970c3c17893c784660b5a7dcc029276643440934d7da78e35f41488fb8a79303648e253c785320a2c14b8d60a78b1a049cb53c38ba217ca9e0d2130ae14efe07080d31bad4ef67888f130c063b62915c62d050d0026260865d060e030c24880770e5a1e0c3df846d08de002400a931d03260b1203ad22b00e94eee40a885ea77301a418c80b8a76f03a40768dc4a76b03f41f051d1807647429d9c5df27631bec37053af814a028c35553ad814a015a9d5c1fd01ee053a9bbc4d126ed47560f191d502754ea61d7915aa74f19849d2c3c9056e0eca9d1c80710de201441986910cbe1b24389433b81aa021a19ac33b01460cd29d0c2bb0d22400a9cfc08103b94e7686b8712a737154c859517d8e1a15348be539986d23b729cbc5cf0bdd4e56281854d0a414e4e3059391904a20629c4c50327114e3e43485cf103617ba8f4c5cf23d14e362e2938b902a21ba9c4c54d241a14843f6886aa70f04741b1538581e206aa9c1c6910e294e0636d85fca6ff0c641f2537d8a1214c29bdc6e310b94de626d86aca6ef0fdc21953758bda4dce40e8830a6e34dac293536f90ba1c8c361536d87e2105a9b5c7f110bd4da62d085890b894d9e28485329f7f19ec7df5365868e0ee29b1c7eb103617b4366851e8cc719e433153618a1214da9afc1a503b54d7628484150a6d4d6e36d85fd07e6105a9acc1a526af11f42c25355859e0ee2331c6910cc54d4e2eb866ea6a30f241da534f88fa15fa9a6c82d0fbd4d2e3f585a32693203c2e15347880614c29a2c1a50b014d0e2d08572a6831fb4290533f86320f8a99ec4ed0d06126a99dc5db0bb200b299cc82d10ad4cde26f85c2a66b14242bf53218b164c82999c10b03954cc61678670a65f215c1a087af074d4cb616783b2a6570b3c994c34707654c9e1a083a6a64b08cc16c4efb80c6017477d4fbf80c601849914efb89da126a76dcefb1db60dac7df53238ba219921d4c343079a0ea2990c5050ae9482e18c83af24151f1e01e87c70f86469c8f1931f801a099a98ec0630982) (q (ReplayFast.packedGroup 6 0x18c2ab9cc310d2630b2ab8c3c5143155be1e28a22aadb1094852556b8d263222ab4ca8f071a2e3aab3c6910d3232faab2c6910d32322aab1c5a10b463192a97c6912a5d5586282942e9087147c2a284350b8501d603a8842a2cb14148b29320aabf50bc8b2d1650a3d55760778386aab716a47e155598ffe2032aabd4fd031555560598226aaa7109430455518816454aaa7c42b0c7555360978546aa974e246085549870e0f92aa3c69327a955160fa80b8aa870f1450d51d580764752aa0c54b0e0954fe4df8425138d4dce9b985eeaa7b0f14510553b88164f0a8e1c31b238554e610789c4aa6f2ccc1e08a02aa6b192489655338aa631b2a98c239062e0b7a5bac0f102552d8e5bc8b7516c613bc8b5552f8d322dda997c3bd265d54b61de83c514213a4618d86aa8a37152ca9685bb0b823e1428d8e90aa5b54b483e85bd1f0154b628d8ebd0b7a3a32a95c1f5044950d62cd9434842f02fc10b5529840a053a93ac29124e94a260779288a72718fc9c952c3817e4b0aa50c6eb294149ce1489272a9e7033c94a53d9807a4f629efc4cd27bd44d60f89134a27f0a3c89f51a185fa4682869c0c721a5526e26f94f2a917111ca455499a932526aa22c691288951960f69464a89719eca2553a38cf24e8a959c0c325654f3607193cca7a70c4c9e9534383f616ca989c03526254b060f792c09df716249a141618d063bea018c1610061432606590c890cf12f44334861860e218242dc03f10b548b6151922ca9b712d4a6d552783024f22a68c20129a152ee10094baa95b00d4a56545783ee515a9e1c67b27854f1631f93c4a4570c7c9155525840e47fa9cac5912729214601d88508e77036c39d5327877a4c9a2bcc2010af1532630a94c8a60b080498250e7862e439aa8cd519010d548e243848500560ff49a282dcaa430b6405b8484aa3f06942c1551d834a546e2c086df07714c9e02f8061264d546605180a505b200ac242551789b6545618d80b8aa27135c956551189da170a4a7c3c3115525060318941219a253aa87c1a529c954361a683828aa304242a8550b8dda1c4a321c6430d124e5aa84c02704b5541e1188282aa0b1a042f655038dba18da3b8c2690ee2013aa80c6df070d53fe1a383b4a32f0a848cb54fd829a4b1c0c65455845a5152a7dc3bd13414fce9f994fb0d061a0462d54fba7e6331c3438c62a7e719e433e867b18b93cc657f8685191937ee6fd93f31e61343e4628d2502aa343aa7cc8c502be059e0b38d06a9ef4bcc21554f581aa0bd419b54f3888252c242cc6fb0baa18c203ac07510b1525e06d8338a91f0ee4178914c908701d46d988431b7101d6a4b948e805f00bc03a54f18d0217d4a77d4290d7d15e607f8578a9db1d3409d523182b203b40dc80bf246153ae0778171024d53a615782f10bf6539e1198258a9cb14242c054e384024e12a70c6e12486537e2f0802ca9bb0fbc87854db87d6123c23554d987720f9aa6bc61925cd456611c9158817b0c241b3913080eb02f403a804ea9ab03fc2be83e0a9a705a4062804ea463078c91892c0a9a3134ca67c57b0b6153362f1847b0cdd532e10183e48d4f08c414346a58d4a02dc35353938b9e4f143499392a9931b5436d82a923220c4414054c79a1e057473854c58d0e17b2a39c60728e5530e21a8db0a983073c04254bf8b16141428f52c3806a4b0a9ddd3bb0b9552f62b285aca97715ec0d654b983c6032c8e854b786ca482aa5ac1c30e6702fc3994dfb838606dc6fd54b38816153c83754b1a96211342299098a96341b422c9072a95f07bc31c54ad838602fc03b52c383864b0a087c035017e043aa55c5fd0db614daa54cd411a8e10d46a154a7886a348aa45c43f291552961b78846a94717542fe54a18d261822a4fc0c7051a0bf43e991d10e4a000c027549d8886113c6c7549ba93641bc22d9072a9371144229909ea93310ec22384452109525e2228441088e42d2a4ac22d2271478618191e0a927369421b8d98a923056c0f18218a8ef0694a3b540b8b16502aa47d48f08ae116484f548fa12a116c84c548d8f8a1f0c89991e3001604e2a45c4391b25520e2e8867b0bdd4f763ea8772a49b173c2f646398612493231ac6390daa18d2981c00f084d37d62bf81ac821f070c0874d0b9a163cb40df8e089a17070c0db8df49a131d1c09b4cf988fa19ba67bc081096124fe0f493dc918704ac0c147318e62342c67981b91a111cc63988cf9037e34b2398c1c3036e33da087c0770e62043a43cc8c30e0621e449f9302826708240c141318d1217d200bc1330262005a981c04700823f5c85184591b453f5e220843f1b79230e4618879008e010449f8db71e1f110484e4e6b8a06147a461c879127e522c46184571cd5230e461843d1e1d3b3637c8ecc87170f241c54e6b808e010c0208db71a4e15046d1487990f202bc0568047008a010c020893f1cd636dc6938d5f1b460dac2a09483118539ae43c893f008e02c404f84fd2166111484b493f816202b42d9492b82be344a483c1591a0d231e68981551a1523160b4816502ba39aa09ec26b0e9a04f243cc87902a202c4056809f044e13f446248c191823fb47eb86011fdd230646090a30c064292460c6050c0e431243cc70310f215842a5948b127e241c46088c6920f24fc05680b10b6615842a58f0f120e) (ReplayFast.packedGroup 6 0x141c40e85f31939278665096930dce308cacc85370a62152cadd8cb5162232bc2b083c3192627842d186ed0c9213bc27f869319621bdcb4b968d148a5a8e1079414ad2f0464b4b969b80560972b4bc01f00d645faaddc54b2d26168437384652d16162442f9679102a141c2e184ef19495666b4984651836140437385892d1659e2650cca1082a0fc42444ca1a28e1194b4b95bb090e1354b4786e7194232d458896a12b1656629cec8570dd61a4c2d1939c99431b9cb4d96a12d163282b50c6830d0a2bca650c85721ae1ffc866958b19425a762d0957aad371b9c6318b2707861a2cb3c8507194956eeb4b969b0dce56ec65a8b1129461a14accc3c31962215c375869321ae566438955bbad36451c232969d0a6e14c408196a12b761a141e196a2ab77528c3528b232b762c22b51c6e710ae1ffc426915d08ca5654a1756a18a96528c2d08cc9194a1bac2128507219a1514b4fc7f910055a7600f806b0db6142c2fe848b014a132425891e521a2453c0e887030a715a6e8a38589196a528c65886a50d265a6ca518cb10db617f4649870322d15a5ea518cbd198232a48a386a50d265a5ab4dc5312cee5a6638185fcad2f528c65e956d19315a4eb4986850d022c7ab4ac301233d5a4e6638689164d59de20a8537003e1b742ed83ff2cea122c07880b5099259dc0d65691a0fa425c21d8db0ad1f164c2c48c4cad1b16542c48a44ad170f0c5725347823e14e20e3c20f038d1b3e2ca86e7109a217c8ae881d0ec6142461486cf020604149b3856113911b3e2ca81c706be083c36789c90be615849a35689878a0f0c500449d98aa292c24e8b18ad0f0f0c571568587862b7ab41c05703155a062d1964cacff1684b1b560bac160ecab3ec6fb0bc21b82b3dcb4b0b1a2d9ab3cd0ed285d57be1a695ef01e20ee2b3bc06b005a0fc425881d10a6d59d61dc83b506320b62b39d67117e2163460a56718b1259be2c98beeacdb305c2c48c1eacd728642c48a1aacd30f241db566788aa113c221906caccb16a464b56638dba0ecab30c58f0b2a3052b2fcc1f2cbb168460b449d8b361272b2dc5090a620fc420c449d90be01cc3b187e7093a072c20181030a6d59661a683d907655956b2a8bf12caf166c50d56558b2616545094a078b462ce2502ca051696166c5034a058b26165450256538d32548c8d293d4aca30d3437c86e0946b2bdc2c48af8946728cc2c4858f146928ce63885951465593e33e964daa464694b1b564b8d12205aa25c40b281f512ca078820aa3354645015619878a5862b1fc5992c7d591eb1886e515e63154b238c4cac931b946578b1f1972591e1e19584ac8b17342fe56438b16164465456418ab2102c28f563f8b161644520563d87e2106ab1dc58b0b223052b1cc86f2c6f1a643758712ac6b14149b5560f84ee583ab19c58b182958c62c585970b223122b17c18f076d57be1a683b92bde06b2968c1ad25a20edab16c81d272d57eeafd8820ac57168c38956298df20e0ab13c33f0de620d2421c8150ffa1fc437685030b46210ab12c1a50b02588e36f914cac431b748a6561f869a587637d8386ac3715f4370536b8dca4daab0cc3c313f9585e2c88a1aab5b01f40ec95ad03b558561c98998ac270f241d9560ba2b25432a2ec3fd28b9552633d960aaa47174c34c865eaa4319fc33e8ac8aa330f1c563423faa4254648ac806b2a4606940ec80b7016a11fc897858103b6457c11f86d728ae5522b08c3c315b1583e37d950cac1b5834344868715e5583658f868b18b5582e33f867d15dd582608195faac0f1b5c2c050e3a1c60bbaa90c02700525482b02c07310be1f9c24e560397fe165450a4a25ac02580c51285931469580e2ca859b186d58062cb85910b3228a2afed5fd06bd57fe04282f6abfb1b4429255fb8fe2149aafcc51103521602afbc5a3282957d61fb84d1090957ce82d9051086a4112968c1ad25a157c62828503191d57be1a683db076557b61d981ff035957ae2e8867b2bd344a42f755e79be237fc3888dfcabcb0ff407f912f0915578e25084c90a62142c284848aabc3132427e55df8dee18eaaeec0a50915576e27785a12ae642eaaecc1190059575e2d4856eabab21bc90655d38dda16a48f655d1a716170aae7c48b099212c2a9cd5391439573605a83e4a4cb01ac298853307e24992a9ed53d1685572e014848a906320c440e9448ab9314c429b856101e20492ae3c3bd178156468ae9590ab8b0ef45e755c3804e00a416f80b70915567605980b52b3957060ff83e2ab7f20049a455bd805204a2addc6932ad956e634c8cacab5713bc32786bc803f007cad555b787921c5aadac5270a32147a991c67b264556ce2818c08ab630ec437055af843602e2ad6c21d02514c869908103031e076aad5c0b1091556a61ff848aab4f13f407081d8ab4b201cad1c86f0e2554dea969536ab431fc4410559f89aa0c6cacec2df0056122aabccb532af22d6aab7d56f1689566e0858a20ab33168c64955978896170aacac6d106bd564e0fe80f703595646367835eab1f038427e558d89aa1aaaac5c6510baa55d2ac4c6811851528e32894a2ab0f13bc9dd5585a1da5582ac1c82f2b0320f435e557f89de1af2ab6c5a92ad955f62d09561242655ee37586930e2555e65ae944516a955aeab58c8caaef0bc415a55758dee)))) (q (q (ReplayFast.packedGroup 6 0x24cc0e98a4b2d323e824a9c06512a6542e52593470bfa0744654d14f0cae095a4a6ccb5129a528c5258c93196217f42d186ed2a15204e2b3823f0b121684ac283c32d16204cabe944508d22b5a409d1571952137c4078813101a20bc39190d715ce1a4438987190d7a1b241e4863d0cc217f415b9662ab0b16842c486e710ba215c42f883321ae1ffc40a8ca92b0a1994b1b84692b3656ee34887130e321b2436583c90cc2436415b962eab37528c63055858b121b9c42f881510ae1ffc86b884d0ff21684ac2957b2b3613b48b885c30a9605ac29885390dae047c4f595ad8ca21c12acdd4a318bd56162d08ca50a0e48a4906818f079245ac1da8bbd0dbe04d4298856113dd32a68ab84af09be170c2a58531195214e2569c67f0cf22b4aabec5a115ea11a427a955f89d242a2aa5c6fb04ee17543298632aa1718f434984fea85f327433e867f15ad4e061e18adca6a3168c604520f88d25932872d63717e92c7e37d920e8acf159c60a4a4b8db6176c2ec95d90a6d159e611823f0ace105427a8a4b07862c6c576846909d62c142d490a89497159c20a8c2326421b9c612869121ca1054b394567984608fc2b38a4b0e1a0f0c58d8aed08d22c7a525d3210dce292c348967321cb217442b883321ae1ffc24e8c430b52542a24ec69108d2439424e865f056e0f2436683b7031e43727afc6f91eab15843824a4b98ae11a42c6885719361ffc52545678dce5a148ab84af01ae15a426f932127021a449a8856710ba1c8c35e863d0ad758842fe4569899e13f22b3c567216215a47aa45678ace15ac7af5381a946326c3529567197e16a4b26963710d2205c2b58f5f26a307449a3c5390a6e1c0c9c053218cf219fc58d515f8b52302a75ec3550dc1328631b863318971364215423f80d608fc26994d10b622ea6059820722bd08fe1ac823e94b317543288a58945b0f248b5423f847e1194a879147145a2ea4579848709aa562c6258b1316062c3c33c968098971684a228af52c9e2c925d4ca2d2a1e451c11f86e708ca0f0c33f8ca115e6121c26a958b0cca312c2c9885d10ae20cc86b952319662ea464886910dde58aa625cc412d02312a579c41515e617f438195e30a6214e42588ca983a2588a332c58910ae1ffc42e88330b423beca17818f0d9a1b2c33291ed056e59a2650c67f0786543c8a386e708ca45ac1e483d92b1a562c650885d10ae20cc86b9653241a12746514ca18b12451cac5867f08ca594c60c4a2d945a08fa58fcb050adf141c2d493a30add2bce36d9676945b2b7ca8786e708ca0f0c33f8a2d10ba215c41990d70ffe309460a86910cc6127432f82b707921b341db8575831e15d252cd58b0c6e135418f86aa9497141caeb4a2d8cfe543c2328a2c948b158488c4a2d982a59cc60584150b52528cb268c2093c310543cfc561268d1276348865f09131b2438a423f893a122411f8c0518465a4c61485912d121b9c426915d0fda2884085840b2bf9126e32a9118847f1224b49849d08ca308c602849b047e0ff41f89345090e27843cf84c907862c7c5798b1109da10342d0907c8f3f16442449693093a11944f0879f2c921034b23449bad16308c24e8c0509360694a8e95f908ea160436f83b52cea0f2400e95ad288e075c081954a8937119424e84892d26308c602859109361e7c2c8840b2c911e7e244969308ca1e7a500c63d0e091e7e2c896490a4b1924895449b8dce2c9c4f083c3034a215c2c08ca521ae1b7c9a8920c89131224b448ca10806127437384650a4a327424d8c7f1632292c62a96012c0914962448ca10806127423284a10a4a30143cf8a2d2bf204ac61886851402042c2778a451d791e7e60296890ab21644373884d0fda100cacd85268a4b5a243738c7f19822c6452586850b32042c426879f0fda57f2244cca107e2100c24e8465047e58942448525145b20e47988a2d0d0a2c4427785590b4256fcab04a2d996a1564282955e8a4b11944f083f1091613548a384a12b16576c60d4489893a32841f8823f0dce2c641e18524847f122411f951c8a4b330458c868518fe100c23284a52c4a32a4b218505109a215c3f687ff2642149224dca59193a126a3f3c5a30b85126e51696890dce217c3f3846514422b945fb84ed00e6126a52cc6e72d1228b464e8b2714b2318c039885f0fce13a424d4ca199425386618868515c93286611849d19425a2460285910dce21343f6959b272a3042650d625093a3282432c3c310c927863738b2707862782650cc2319423cc4a51846518621a14588957d164545ae1a686f92c15328637384652d16528c4f0968b10721b9c42b90d70ffe31dcab08c1a98ef31dcb4e8c8893c320e46469585196920e62c8858918ed1b3e016835329c112764f0850918461274b49950f2d1216040c786cf13c2543c510449d93c2543cb4485090b021b9c232849d2b76100c20a83f12bea327424284f51942135441c958b09de31148b58c5eab772784284950f2b7616028c7c5a3231d56ee28495c8ab331094a50449dad12063c28486e708ca1274a1ac4152b9132866318b2714b213a4a1a4c9dad42318c3458b26945b16542c98a2c893b3304b50849c948b168c58449e193c243cc2018ca12d261194611968b148a32d46578c930c9213bc2d1855321721c0c8594a458b121b9cb3c884d0d9a) (q (ReplayFast.packedGroup 6 0x21a4403882d195658942ce9637184132aeab38cab0d7e56fc576849d161932ae6558c57197e11a4a91484183a6195c32886a52ace573c31e91c1186a58942ce859715da315c62995bf108258daae7c4f5066a2be461b8c812b7e13ac81a55c9a2be57242b5914d193a10441a68b6b815a02bc1f28b6aab93457c6544c9d96ee3272adfc325150d566e1a6914ca74f0c3c1d9515f834a566c9d38c23182a5a14373932110be201c0c7850522be15c2addc4032a8258d2acdc1a52c664e9e0e98bfe8e3320f441d882f21ae1c4c38c86c9274d56162c98591168d55f634886ef0e25557e40b88690e2555662698484aa43101c8a9550ba8724d6c2c2541795ba4d2460c53ed846625329a4d3ed0d32174c9d34c35ac6230d25afc505080e13a4a0b94bf08d21fac5af9348a82f101c274851f09321f943f754018a0a43629ffc1d703b6034c04353fb8056105a9d8c40717dd30d69d885930b1230d29d8cc370b1a31c29a3c5d52761483e28293fea383470433e867f15d9470662a868b163145be2ed85d91965327673085fd0822453c65946538ca6522464e4f319e6219e433f8b00a2cb0c949b75157864a0baa86ed22f04ae42a61a983b298ef31dc6464e618dba176cb3a4b6b876a0edc5b5835305b132761238cb2975353e46874b79814e2ea25bbc06500d60274055940096db140c9b54b6b80ce00648b84b638b1645925a4d0b51f3e16fc85f46cf969232cc00d85130d9d2d2601385130acd2cbe62683b28d9f159c367912f008a011c05786ab0c750b6616c8cb28b6f019c01196748adf03848c640b18b1229aa00fc09f0162007c174c4fd09510b4699280af05a232ca0e9ca4b05d2105427a942f16d6104c0e985ab0ade16dc57984ef10f22cbc4d390b30a5214bc9fc8cb30ace1bdc352842f21761a445b14b2f9692047c2b08b2f0a66063c28090dd101e171c10481dd010e03440c64b6b8a12543c0d2858509a61c7a5afc5a116d52cbe08f916f010e076a535d2290b3e56fa457c5890b8655642b942e9915e0ba2530c4d30b65296631b863104ea1aaa174c2e914970d1c091836285d3292c3cf81d30ade0ba44d3c55f0aa6268a174c9a703a6292c2b78af3169250bc3cf85ab09ea16dc277907d0b8633a421c8453101e425c6d8881721fe49fc02a80db21523984818849305d22b222dbcaf316ee16dc37b914714b116de5a78b6d0b6e2de24d3c1d3149615bc579942f0f3e16ac27a9157134e327427790b8934f13d42b786570ca229ac35285d92ca22ddc5308b5f134e0e445974b7796ca2d3c5b68b7916ee167c90751579496074c2d586db0a1629ac2fe4c9d96ca2d3c5b685a909d242e2535c4f50ade1944352842f16c629ac5afc4ef0d2242ec579c5a30b422d7a535cb6516da2ddca97956c94972bcc9a39157095e470403e853109fa1c0c0588a4b0bf9299ea908c9c94c3299c530823f14d52dbe0ac85468adf2d9c5b08b4b16de59ec5b884690add0b6605782d8a70331041da81f903ad470636f850b229a074458950b18b421a6423490b0a1bb20045a18b3521ba2cea5a4c5930b122d228b8c3b5076e01a46264f7780ce01a41db4ebd813a029c11393fa9967313401681a12ce9324e649905d0b823dea649c5bd0b763dda648cf7920b616fc8314c4d86a60d540164c45988a0e3c1c98a6e988b26a41c68984949717645258065162531060eb81db01a6089a589d5cf095d2c46257895381ae13f248bc917170d253618782d8922f0e3c4e141d383a622be28481a50b0a543c2699409175216ca441c593282d1c7e20a83f10909074e2d581d28acf0d4c2ed86e0847f11a4a2241d383a61054a17823e88cf00ec38f423f83a610542b3823f0dce119c27a8883270222bc274859310ba1c8c48b8553192a1a4435e863d0a96191488c8c90922f22bc2c9885f102a13a42e185a3115e164c42e87230826100ca1993bb00da08240ec81dd00ce0684296852f192a1a4435e90b70c7a1a9437b94890d9d22be2098415189e245c48d869109de31042d18553217642cc35285290baa1bdc75e86ce9107105437385890b42220c1e1957d288a1a4423484ef15d61bb42a995d10e25220e2d0858910ba213442b885f0cca20cc3fc90d70ffe205423488832b76154c20a8c4691071684b1b85890b8613bc20a8c61188e1bb428387130a8a1a3420f958a88cf074c20a8567047e1b9cb478467196a313458884ed0786324c409c85f0b46154c8e04467882a13d420186e7036a1684b45885710be435c3ff8815102613a4a1991712152170c02e806d017e082423381d903ba063c08f85710d9647b4389830d02d6220c8dc4813882a318c27785c30aa631122dbc4692abd074e2b3823f06b2074c2db85b98b7232d433f8b128b7319e43428b108b6f4d1c45787090b4221e452585fd0cae1c0c12b853106a6453c1198501031e07441d98571095e0f244038c9d10de19f433f920d15d5074e40993811026159c37381d30b6e16e43488c090b461bb438988692cde205a2dcd68f10ae324c86b85a32af6528c65845b78dce313c65a859310ae325486b85a32c6e528c65941d3847e0d64257806503a621e4a8541d38dce08fc8ab84df095e01944a6835912a61a442d181d310ba1c8c35e863d0bfa24cc52541d3847e455c257807d0ad201942db85b9268e) (ReplayFast.packedGroup 6 0x1624aaf4b03a41a2c0aa03c591146949c62d09270a7cf047c9d8c5610a654dfe8a6834706a6007412e49d78b42168c4eb53518b424d429a5c5d10cc14d261e18ae0a5434f9cb3a528da25251228e0c5910b1231ca8b7d4290d85457e2779484a1cb510cac050dd87222682866d69f0a8d3b3626985ac9cc31354a2e848a996b011c94642d18a0a436440187ed0ab214141684cb38c824e5a658c1a5280d32763e5846298ef20843e8846298c75524b064c4fa5e610ca5dec6e32bd52de6ad085f496d70c7ca334b638a06508a5a9c6f50a8d007600e8b47834a58945bc8cb119521b7c57bca610b09299e07d814a92671b3c2e148afa8fe170a38cd69f21991b061928a848ccb0c9435f45f788ca127620184a885a32bdc29041d390761af200fcb4714ce2d4a00ec01d0ca212740e9801f0e062cf459b8b3b0b422d0c352952f0ab2430487e90b7015f13bc5a2401f803a0d1c00f86fd06c617dc12685fb229a074437095e5095d007e00e86510d4a195c0e980af003e31fcab295ce803f02bc60a80af17e202bc00f818f22f222ba057c01d03a6195c1a38651015e2ff4a178c050b42559438c86c108d2511460340af83a6007431e86570ca230d400f818f015e2fbc0e9801d0c7a195c3288c35003e063c057840709d22d7c60440afa85e2ee49078805100e1c8c4378664803f0d1c8a6401d893a02bc5bb801f0822007459e80af16ee007c208801d093a074c59b80af16ee007c208801d0806127459d85910a0a156428f87e90ffe16849078879031e327200ec2d1068e4ca41dc81ff03420072057c0af12662fc2535c7ff0ae124ce0e980af17d602bc5f780af093a2cd40e98c35068e45e48a685ab0ac6063c2ac85a1241e42fc40188010fda203cacb94be815f12740e98933068e45340c780af17fe45e460a88af880e0b645b1846918450b662a7855d13b102be24681d3093a24cc1a3914d031e45e461a8b6b05b213a42db88af14d611a4636401da1de007476680ae915f16dcab188ae8b6f154c2af89d085b3074c2468c3517722daa057c3470b6e00b416c80af07ca4ca25dcc5a111e52dae0e98bfd091a074c24e8933068e45340ce81a122f2101c274855909ea16ac2b1814918123c5483d90b3082e150c1f7909496bf15645add34b22a52bde081836292672cf459d848d186a24cc533cb5b08d255e2499c48d14ce15645af449d86b21272479c40709d215648ba94be9153200c3f694be908b168cabd46cf902a2112332c665196a313cb3f8c608d83559454895ab187d199654b8c5f22be318a2dcc55317f515ae283859f026912760e98bbd093a0694b12859d10f23274730449d977a12742b5870b07865a2c56e85b915ae11a4a228ae68ca7100ca5f45b995ba168445488ad15ce45bc34885fd082232cc62682470e3256ac52d456b977a12740e985b911e61bdc3678653186a1b9ca17856b17fa30743488857105a205c41e8add17de4ec42ac84ef28664dac36086cd05ca19822b5c6e7285e217c403881710d22ee433285a1031e11a42b58c3f2afa2e42479c5b9177a127447986e7285e074c61a881710d224cc60c84f50d4a1a6460e8bef09da191485e49338cca168423490e491e716e45de849d1266074c5b5818f2382019c00f8af70822437463b88f3189931de3738857105a505a57bc6e70b12205c42f8869100e16242d0920f2c6e300a499c5b9177a12740e9834d229a063c8e08932803f007c8b785fc92670d348a6818f0b6e1b9c0e98c7721ba215c4168af7254224cc8b752a18df217f4b2884030a0255049b54af795ee4d2463a50dd83a616445fe4c77869a16dc2c485a110be21e4403916f0ae21404b284bb98cca483c2348bea8b732ef424e81d30b721bdc3678653107250bc602937f031e306c2b5d5bb0ad5194e37b94890baa32742fe8b77033a10443298cb321ba08c48ff86328d9f1bdc0e986cf0baa59440e9935a8d9f0d342db85d50bfa104436745b983a620e437392a10b7250bc40b8869183616845dc45b983a62dac0c78c7710723cc42dc85a1241e484c5dc4b6b8ad632742088b6aa5431b9c1a6914d031e16dc37c81d3107231dc79885b90b42483c43c880322de1fb42fe84032a8252fa63bc839102e217c4348807254231da9bfc6e71072217c4038c052543483c60d4bbd893a18f43288bbd0e160f0cb458ae715c61a4427786eb09fe16742d0962515b932d6348957e977b195c5de81a5254132a61dc937f07692ef65de86510cae12740e98ca9031e32d41a98256aa1707e4b41493390f2168c4994cb5996a47063848f310b7219e433f920f0b422c944039638996b32d4373859110ae20b442f8807241e505a65ac6e7196a2b6442b882d2692300a65ac58917f932c60d2959a977b127437381d3180a32c40d296250b3a53842c88651102e21a4acd8bb997721bbcab9871297732ef4abd8bb8996312740e986570ca23014658818f254132c62c886e7196216e490785a1100e21bc65a8b272af62c8a65ac685186132c62c8881710be20f44038591241e32d46588ab522bf1a4cad54841904a20ea24ed5c923825a148af86e718462104a85881710be215c4348807105a12740e98e60893b47046128bf1093a3052a85c1d3186a3986730950a9957165c62b4841a38218f432b86511082205c42f8857107a))) (q (ReplayFast.packedGroup 6 0x874b6356358b1658d2b7cc6dd0daa0e12b7bc14307c51cce01a81e50e655bd631586e0ade7081c1f156f1a5d6060ab77c6fb0c6d4e066269380addb037415a566f8df64344b3756eba67e07e40ff81d8add30a041c056e7a7f2047c75e5381a1a24e0401656e581ea076ab71c0a32aa95b860fa83e0adbf07640788128adbb0d441f056db8bf633dab6cc02d034245c2b6bc4e92dab168c8ed56d3a9fe5b460fc8ca8915322a4ab056cb83ba076408b96caad9f0d149d956cd882a12c2b65c06700595b260fc9647044d4056033806907713ffe80a8ffead775aec82256c787c20762a2cc06b28b1462e08e918aad8b081c1da56c395b2164456f56c18b22164c5f556bf8bb210442fe56bd822e068c0ed56bba1061c4484356b98dae32824e8c1a313a15ade18783150ce15ad60fe8148a56700dc95956b384660b72b58c23504ad531ea63816502aa3492b57c1fd01ee051ab56c02704ad5aae05b82d6ad5303a409c508f897e423ab53c31905bd5a9632e82c0ad430ff4241569f824614dc36f8362ad3b0e1c1c1820302915a5e36d8584ad270c741405015a02e1c4480a568f8336075c0fb8100ad1b150c49f568b88f212a2b44c48126a549d60ae9274ad0b05241c05681970a59fe2d08b86acf735e4810843b204959e621c8da0890b14440d184852ab21612242c57f0b0212140d1912ea70357f408c81a10202075c0bb9380acef1becb37d62f0dc159a61a49386aca70fbc1a45625ac4a29bab27d529030559361c3964981f61b82b23c0a301420f8ab1cc34921de045c1b15633a1463f5c85c5631822e00b2917c5d7245e19d21a4c349069600b2b17c34f06a200b227bc4cd09ed58961e68a76ac470c7c1405621839e07440c6549f807a527aa7cd4f918812776ab189dcac1b2e3434c8b8aac17067c10d81d6ac03141c2d49186abfb434401681190a6557e60ee81db04360f82afac08109594cbe36f838298e31b9c99749dd98ce16a463849d793ae27742d489d88b6f15642db4aa98b46168455455eb9902153c64d4d7d97820f345c0486b833e16123d1c7a310d535466be829d05320a4c6a855e3988a297aad7c6f92b5d576e07980f50dc1576605280b5044d56be1a88382aa370874ad754f983f6075a969c1d902fa076a687c6f90e0a0e040b9817703ad2ee661a89d2934713a44d149d3967a2cec59a8bb9166d27462888580934b2ca41e68b328a37175c16786710a360694a8d83b70642081c96949a3880e156483d451b8bae0b3c338867509aa576c24183fd07e217f4aec825504a21a34a5187030d5a4404952853109ea028c05982f7076e30d402b85b1031e073c0e8818d2756146c9e089a51a1e31144d149a5a9f227642ac89d08a37063428d8d0f188a269228dd4f913ba146c4e955db8bae0b3c33a806b0ce20204a15847b062a09441258339013e037c01681a103b15766167834d27664a941d955d7a68a547c2878484ab9f1a4427f55c9878644aaaddc5050b1629aaad9d325265156967828d1d08823c0aacdc1a50b09565e05180a107c956061f7842eaaff174432f557d80aa0ad21c5c6ed071555e62818aa8aaa70c4c1f255498a0a56caaa0c68f2aa553c640d958085a3102c1684a6b94d6215a3fdc82b0ff5537e3208c2ea7831bb42d4850727821c4a109c63f0d1e084aa6dc6bb065152262ef94dea90b17841388636a8ff59f4016438b8fea435c28385a90a8e1c5c097838aa82f06941da5413881e14da9c6c02b04b148469088546a6ff040c2018538a34b10e42a250cd87ca0c8418e86349cef1a44abe91a50cc115c63ff940084271a2437195eb042615c441e483190624d2a2b8c81b1ced0ae63fc8546826b141c8668570803b04d400e82b9183d4dcea09883a85730ae409a8c22968f53bc73b483587222a1a3cdc5d10dc6140c41a88190f364f0c28e835e857304d45a3867b182a302c61286ed0b521a4415c8712a41f5a1459e516b8b52310a8afc2a521db158c3824a2d8ab2457a478c64d009a31dc0984865a71a1c5a401d27107862bca365c4ed277504d600e820d0269084e2e886bf05c64dcc9a5420dad2619e433f867b164104d600e8135185604d400e8b4726fe063c10691792cba2b8460b8b3f10061b9ca0b420dacba30341098c16826b4dfc0c78b47026a45e410642d18c9253c2106c6e3041a2d146098ae7183a0f0c876420da6a2083456d8add0d962b92106d3510dc608342c8858917fa306c168879f10d2100c40d93c2841b4d44106880310ae1ffc91490d9241e14049f38bfa90070f0c59c8b430d971bb491486912b4908361688865167504d69bf818f168e04d49388adb15ce084c56e4135a6fe063c5a39351026a08342c48c1b05a20ae6434881b0c9239da106c13526a21b8c106881710ae21a43ff82d10426436460886cb05710b466048c1b0dda0ae63488712841b04d49a883c3041a0ae41098b38826b4d446098c1d1396141c9148803100e1fe44378135241a28b45c742b9868e4d44106821305a20d8c0918bfa84271bb428392291006201c3fc886f241a1c4c1e4869122d62e3409a89c8841b4d444788c091836270447a86ed0aaa1744348871310d221bc40d882f102a4d2c32f85c50b860ae4106821309ce4f0c39c87d529b543b62c490ed2451505eb2e8c29181a30ac60b86ed0d22) (q (ReplayFast.packedGroup 6 0x16ca15fc0ab015201ac03492ca832f25440128197057e01c4a0484390836347215fc1390c7a02ac053806b0042019c0a785b506f25a5cb774197827218f40cb80a7219a02ac05486fb06f224da0cbc5ff12a201ac032802500ce344467a8d271a4215b426181ed07da065c23587d70fb21f0c8d7842728d214f421c8d071a4a347415ec52f0835065e0358d2100ca33d4012848d0926106468e413992a25f0c46b40718156029c2d8401783d203b41f684bd0a8615b489a885b10aa1f043e287530faa44cca32819708d604e415e82bf00de01c400b48d7815600942ff80a9014e0064035806500d2008c033863d25924b2c2d991710c6a160c13f82a105ee235c6b38d8d1ae21adc45848d79e52345c035806711de50646d58d391b7e0e8446b4d1780d601a40338d2f1ad6345c6b780ed06d244d2be1c6f7015202740328069004618f4be0833905ee0962be0c2770c6e1b741c1536580d2019c9b2525990b64964a32577181da44d46b748b1916225b415d88dc92a3019c69980691ad201ac6ce80ab0152029c96585b30b06369c33997710cba25424b0c9610c9225a2bdfc02b00520d5abdec0290a1e5d9e2c297670afd59ae2ca8591146d4dd625884ad080611949ba5661acc259aabddc40f08f212babdcc5d700520b3c1aa933124f20ee426a81a909055ede034806b24f1035606a8084952f192454b57b5878e165440b57b38c76448c33757b189aa4a925b2c4ef16c95ebe957841aa8771a1c24f943b0be9128e25180d7099213e28d6d1ad0bd95eb6392804eaf57129c04256a983de5aa2bd4c5cf28054a3633d928c947f042c51f519d819e46728f5d38323d6520abd3c5dd0ce15e9616782d504b15e8e31d97a306e61b82bd1c31d28cd5e86aed802caf3f0e0c1c382032c9a0522bcec5090a66538e2c294e30afd5e6e20f9162af3311348115797882a14c2bcac681052e45be8b785f4aa3f11f4a8f56c589b6134c987554184025b127d8c6452a8138565718c2d05762f2a003cfd31fb63ec40038e14af270c1c18182fb1f75484637692110e2d5e4628186ed241a168c2a69210a2c739ac2819162af1f0f341a183a2ac37586c1dc578d8c7e5e2e34986eb09fd5e260f081e703ca3d0a6f6c1c3036e37b2bc3c30904d14cbe36b932eaf0b2f2c1e68b8aaf070a8c1188379063a09fabc0c31b05bd3f7e26584309fa31024a624f2b8dca166440b4e079c0e3f443008fde9c0f181430190929be737cc0df81b71c0d37ce6f981c31e5539f673e8dd29ceb39d46e452bb8d564aec3564e819bb23a040dc8e8e9d0739ec0dc8e889cfb3a2c0dc8e7c9ceb39d40dc8e82aeff00a40a74e1d851a3872bbec3210d555dee0ac816902d63492bbcc02702495dde0128418aeeb576c0925773a7d20b5abb8cda30ada3672bb7c61b05015db62b281acaed70fd420c576988ca15fabb3c2010355241e0b18209118a241abb2c02d08260972bb1c06100be37babb0c4bb098a393abafc5f904b94676180919d29e55d760148418aeb700ac01483572485495e0f19256aeb3078c0ac9257a4ae04dababc2fb06595c9e1b59726aeab17f412d4a578c92295aba9c38d1679324e10290f69923324c648575184720c5c13f574f81de48540a34c41988207dc0eb56b581ee5ad2ba6c0d9044d5d2e0a6974981420152ba3c00f002a44e2ba2c5a32e8726fc1078a16a2030c549249100ae83131c25d85c2ae7f1a542d28712ae7b03bc0a5573b8b2a5052ac1c349005a044c1b15559824646129ddc6db0b0216141ff9558a3af1a44a789482952f13ac20486bd28525312425d39306ce1cb2415c84b0c111f6e86885308f7f0f2413083828f1320ac4364783890215fa1e9c1f307a6197a396d3c52a8d197e06784b9233d1246ac1865e85a7083c1e093ba8587010c8b880f700590b063418a9680f30b4c163801c801307d403380e123ad001e32e83010982124400482e5000e001423682c10f121f6a004c49105ca197418080cf0982002403c872d0f061efc161819108dd5ce631085aeae6f095c8bb915aae6b0a8cb99c23104fd496e06e8041040e496ab98c069062e02e2120c2db05ae090433754ad81ee52ea953c1f1254d4c56a56931510a113de06e84f6ae5f19ac748572d8bae19c2872c4ef0d024392b95c5dd266123ae1a6838690f321e42d188eaaa23164ca885229832248a2b94c5030a895c9e1b48fbcae4b10ec83f4edf86d20d9c76f57238b32149ab90c6dd0daa0e1ab8fc7eb1cd54f16434881b27895c7699882cf2cc55c6e3169622ae33461412d53938dd64e4aa79c30129e546861b591a0ae2f054cb8b508f8b3a423ab1fc081095d55fe33d957ea69719ec9a54a33ac7e28caa8cd6192a31567e335959ea89319eca245313817e4c4a0b0c59302c1515e07794569f7300ac7dc40178076005a8e6c03b23994c360f2930ca2830bf48a0548d80765232b8bc1e32d515c56027800504cd24fe02f893eac971b8cb2557138b864e2c38b57118dc6205ab87d151024d54862cb9520ae1b0d2c1b1564581c24812875c84d0fda14849b5835b08065914875570b8b4245eab84c0b3016a1aaab83c06500d612bab3cd4991b2a59e46dc4b5f8b222d7ab82c141070d5c0e36b86d902015c0620a85fcadff1bec13b8ca0adfb034404356fb8bb2104c2fe56c78142) (ReplayFast.packedGroup 6 0x862731c1791bb138de0a78dc29c3f08c415182808af3130c2bc8dda9c3b110421e8cf322263762708c2a700ad381e18b8e0381420ce2700d1231ba536fe0ac91c89b5700f43a091390fba00542384da780c252526b8c1df03ce4ae46ed4d6f80c2018c6e58dd509924ee26b5c2692262471c00097ac9ad3359c1858607098a1a34130841f250203746ee86351212110c02a8dd9222605e46e38dc30196078c1b591309acf0a3c1468ddd19e6353c9408dd69a9f0a2c21f8ddd088233cc158830b0c0e10f402c8dd902f2370c1b594f3227a09a269ec0cb03ce0ca22bcc4bd096e37546eb806b24b50eae1d58dcb23c21dec3de869f0cb619746ea857b228d0eae26b820700820c649dc83af01b215e46e381e31b864c1c9d5837d1a0a5dca194c6b70c060a3c17e832900c2017c0068dcb1b8a44fc13383af06320b843bd82db0f7a196c34f432985fa00f489c873f065208ac116880b05c2372c34f93a922b6196c1d596749a730fdc8784d2fa342370a690cdc503ba52b268ed2ff1bb9345e15192629a23080c0a68d1119e605e46ec843d0886375c9408ddc9a23080c22092b91bad342e3888dce9a0f001c35a86b71bae3734189884e8c2f1c446ed46118c2e1842682c07b03b9340e6818d95088241ea681c435087636ba67ec127230933ee50083bf16652b2e5c483cd179127fe56783cd15a924ae4958d4902ba3b3a495c16d125527ee5c383cd178d266e06291f89327264c4cd89ff021227ea4cdc105020e2b2a4c9c99b12de042c4c94cf58c5a4f3a500c3c3077a2b524b3d4fb137125960f185410275258607491cc92af3b7c7e14951877207fc1d9494b9296254467e828f19f5254614a829b1c21252e71b8e1d1a05251e4a38984929316442ca89f4928f2a1c10789f2920f16c424980b8918f03f40d548c5918a241c4634923888210d46cc491b9eb2417c78c8f992462398a485c44b21292386a1c841c916700ac20d48ad9b62111c84b48a582464fe2038c07111660efc4524889911222b246dc11d27f11b2e2c986ca919b140c87548899112243c47b88e1119a0aec035806500d2019c0398e271bde11a40c888da914f37ec740489b913e5edc44d488d882a5c1a3ecc7d9123e162448d47d98b1a164c4a34071877a0f0c453401982920e1200bd4090032019401280210046049cb658128800f001c05580250855001e3ec8071000e02ac05480a700d601a403382530d5a16cc33985831119001e3ec936500e2001c31e801704ee4b24127890f119a02a405383e527ea242c15d88ac921701a42238ffc91871b6436e8630911709dc15a47d9800e1f64038449f80e6127a3ecc63d009202a405387d911620f8c44586f92f822454322890a911722c446680a9014e0f8c05580231e5222fc46183cd0dee222c14385b511de556c47b48c3814e0274032802100ce1c142b092d3044a230a458c0a9014e01a403382bf07ca0eda3eccebd0fb1226631e844729611f66053809d043e1f6244ac6f90e091f66010812500ca019c4448447112101c603880068f8b02a404e806500d21f0619c82f680e30a7444a40178dee1f02003c89900e2248c00b87c5015602a4bdb86a916ee008c05482810156027427d890b000e24f46b14071924622643ec80172f6e02ac053806b00ce16cc2c182bf16ee2154bdb825116ee02ac04e84fb015201c435480691162252430082a31ad12526034900b087e404a458d7b70c8a22c2038c06700d6160c05580a90d520a2404e806500b601a45bb84fb10aa381c4a49793000e01c44a5803f0c0a12f479c8e1f1fde3f9406082e503da536a4a5c06500b6019c7ed8f531caa429484d803d01820b940f684bf29b5001e034894900d6381c03280670c0618040038f329293252430186011f51252680586051f55248e46b8923002d24f63028da6924702a404e8251066d24860df8e0091af02a404e833891331f6400b863d10b25edc05580a90d5522466858e7c8fb3224400b8f77119a22fc3ec88ad2f6e243c05580a900d601a448a92cb28211f6645f825504a222dc1c6889480e33eec302902a802f005c3ec8070912302a405383e4911f1b64a814071813a01c402b488b80d6019c36b858480e301ac033888b0dae223c2c28070911f222c03586d700ce161ca0f86f7111b2ddc3528898911702ac05480a700d601a403392cb0ce616cc5bb85831132019c05480a70c7a0f9400c802522e202ac03585b30b0628045bb8069259619cc04e80650f820a9c17b8055222605fc969888b12421924494488b91ae223c4468891047e222a46bce0311621924482487d917e0e3c43e47d9802e1f1437c80ab0152029c035806900ce18f496585b30ce6160c3ec8b771133215444c89210c7e24a244cc06b1132257c4b690b112a9226631f895712ca08fc4a4485592d225644b3894b047e248a3ecc2770f811f1604e8056802f005c4b0864112090afe1a69014832f01ac03486748273353c32e8d62802f02a4053806900ce04e400b86d90df6536200bc49300e2065c09c85ff12a202a4053806b00d2019c31e87c1057e18c436e85dd29b20d9413b87c5002e36ac2a189431132192c49e401780ca016c03387d90cba34146df80171a791f6603480672ee234ba3e2c89f12ca192c4b647c1815602a449b449380d6019c2c180ab014e))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc6e1820303fa373c6e2830900be46da49fd7e31bae12e4bf88cf3127e374c05a97f303fe373c69c85ff08615fce0258dc92fe233ccbf982fd2f915fce6e2805f276e5f8c6eb84b92fde012c6e481df06d64732bf8d7e31bae24fc6e980b524a534e60258dc92fc6375cbf797f103be0c241b78d3922615fc649f8dd3016a018c6ea83f708555fbe06480cd2e3524febf18dd7127e5fb62208cf2ae9317fc356493f927e370cbf681792e915fb6bf18dd72f2710f46ec493fafc6375c25b804b1b92077cbf68dc7019a24fc2a18ddb040e08046e78dc5276e0c241b7805f239a05440ab974919e524febf18dd72fda371c06684b72f26373c0ff8dc52fde056449f57ef8096372417e8dcd2fc6375c22097eaaf275f8c6eb97ed1b8e12dc066844119e6012c6e480a106125e4c30291071bb95fb6bf18dd7096e012c6e497ad03ea07ec0fc8cf31b8a376c6e780c90a86218abf5d10919e55fa61fb94d6afcb37349e58dcaa7d34fa416f57e3816a028427e57358196031cb8dcdc72f5a33ca95ec2a529f50516be68dda8097012c0a28987854633ca3d6c3012fc905160259461016a114c6e88447255a374a056c4311ba5012e3d6804b2e6a33ca025c7ad03ee371c0b480ad0f5a07dc6e380c5009602cc02787290eda5ccc3d681f71b8e08146ed804b03be050c4c385a3043102b63d680b3015a029c0198dd104620a0413f86fb06ee05147ed47adafd61eb23dec62105011eb66e187ad0f79473e0ae8cf2a36305646e347bd9b8e07e46e781fb1bb61ef4b8d97cc8f7b371c0fc8dcf03ea3714025823b0472372c1dd83a114ed1eb63d68ddf04625c6a3d6ccf302ae03140ef90eb2fc646c40008003239a0c0418387ad1b9a1ef46e551b182ae012cbf180c503be473c027800b2361473ebf480390096077c06297e3247e466c6e2830d03fe373a025c289239e370c95e973500954af614480a102a24af4bf3d1c519e54af6bf391cf851234e4679815d0095381e14c8dcc9a730a24bf5404b81665fb46ee93e12fda377430d8ddf0096370c1018205239d012ebf68ddd0c36377c3108dd3098a33cc95e804b1bb6081c0fd8d391b8d012e6e985431bbe17fc0ef836502761d443e484270096003c00991cd06020c1c6e68e071b955fb614e8cf2ae3702cc140861b2e36374c6ee97df2fd7028402b5735816648540a19734afd305a46e381f702ba370abf3cdc303ee05a46e350eb898a13048755461854a377294fc4c705560a9c6ee8dcd06021adc065929f28c15f8e1b292bd81665cca69cc2890f5b1eb46ee8cf3016608c495e94711ba610ec6e885fb2e311eb669c8ddf19e61eb4947c4471ba534e667980c51a72371410091cf8c2e373a3d6d2bd06ca33cc062823103be5c6c14491cf0f5a0e6a69ccdcf1a725f8c6e984c5251d5f8e6e78d39251e1304bf18dd4afcb1adc19657e387ee02d421552bd841204bc6e7818306d226a2947c0ed00be077c1b491cc9a730c1c18683011b96373c6e687bda32e0f6c9e5477b808e001c05c93b905f20c741898dcb1b923734116928f04ce1dec3de8459257a375c32e8d391ba95f868cb8dccafbf111c67957dd85f60c1c6e68ddf01c6133c9274e1181b63842bedc04506ee1b8492180fb21a2144a9d6c2ab27595f6615597d7887e3772beac4351ba15f4e1b48dc2afa30a24be7c0d900ad5f363888ddeaf5b5eb46ee97cd2226376422a84431bae53746e957cdaf5a37746e89113089e3762be5c2ad1b995f268848dccaf8f186c9f757c5a6ee3752be1c45308660fbc6e857ad81b2441a947c0070c0a180c6e9928f1bbd5e4e0f7803b06de04f48f191f723fa0044135413d8016003409e57719a9e3722bb7c289051a015c679546384d61d34a3156cb83c60794b4bcdc306f2373ab24c379029e556e07c9648aa0705440ab81471b8538de2a18e36a9f7111c6ee54db840e532633585850b6952c632d82dea75b18849d68432a95b010406d80b89b7f0d941bc8dbf1b8552561ce947b836a06aaa34c23128b1506607192371bad4bfe0f282ff0fa50c166e682970412012407280bb0146534c0028d710bf651ec6e48231054a5c6413f408d80c20c148f14043808633cc259808d1bae12dc6e99253a55a48de2268dd0811b010c679808d013212cc0a181510ee2374c26192318b66376a3b8c365255a3f7c2158dd10bfe1bec979803306ee37241488770808705e402151f9888a376289fc2fd060637349298dcaa27b133c2d9404382ea44f46eb80431b9e0dd41be913f1ba613148adc5790642377a89fd2f321e144f625b84b521d7374c3bad1231ba9010e02180dd0319010e0c68dc70282050c021815106ca025c25990cd1ba612f426184c51baa376c6ef806b01720c7c18d83151b92372c6e6822d051645043ba81b529763712866cfdf0936015a858c297053a3734a648ddc9fdf05dc91b4fdba48600b27e1c03f096a018c0668435087a37446ec92e91b9a3b7c7d587d30ece1e4c8a48e7d09de0cb4195828b05c237242fd8d169f57077c0f181e11b8637140bc80f702913ea66ec8179246d3ce61bc8dc89e670ebcb234e8180c610fc6ee92e91b9a3b7c70e8dc7019a12dc01f81e70fa63a0276fc2f905f60bf41808dcb1b92377c11c82ab2edd3a0670e8dc70b7e079c21f8ddd019a1d9c8a48e7d82a2) (q (ReplayFast.packedGroup 6 0x448630b878701ee37140f581451b9200f402f80fb01f2022c04d9121096e12d46e98dd50c464dda890c02901f203ec30b80f71b8a07ac02f808b028a372401e87870136008400d804b096602e49428ddb0eee0f240138dd724ba03746e68cf3051a44846e984bd1baa1ab42ff91e11b9619ac34d52858986374c890c62325cd1e1e00d8021009602ecbf780b9099e375a30bc01b0042012c6ef861701765fbcbee80b88c4f196c34d8dca8c2f377c3138617028a372407b8dc500be07ac3c3802925c6374c30380bd2163359c14897eb1b991e1e26284c12f8a374a313cddf0bfe1e1c37d86271bbe1c446ed8b7dad8a47d2313c0f71b8a0f240a28dc901f2022c013869b1b960d9c31347879bbe03dc6e281eb079205146e4803d00be03ec07c808b01ce00a401386e10bba1a6c6e5822d07421e1c162865d1baa2df404d91af03321594890861696fb00a44c3c4bb098a375c8788dd28f0f017c04580e70f0e1e148d787390332131426085651ba6451c6ea469b876a0b7a313c1eb079200f402f82b7074251541dd8b7d23fa1a6c8f1414581ee371402f80fb01f2022c4c3836506fe05041bc86e11b9e07ac3138dd3007e051413b94db0bba377cb7a9531098a372c1d090b1247b1cfc3dd9284a16354c46e5801b0042012c05d97ef017247146eb84c919e63754858865d14f905164c383791b9e006c010804b247a02ecbf780b91bae133c2668144a47b009c14086271ba600fc07b8dc5130e0de46e781eb01f203ec1bf86e106ca017c045923d1bbe54fc6eb84b70e7e1eec0f5808b004e4a141eb8dcb073a19a4bc0553f81ee37144c3836506f2373c3138dd3004e0a0491e8ddf0282006c010804b2c8a133c6e380b901ba33cc0b4953ea47b0a2401f81eb00be022c00d8021004e012c262873f0f761c84b528dd72fba02e49df80e31b8e373491e931105c24a141ce82d71b955f766eb84cd0c2d5a96bec97ec8c4f261c1bc8dcf01f203ec1bf86e10052189c97384331bbe135c30b498781f603e40138287130e374c317c6270c5e1b824c3c0fb01f2009c143827f01ee37140458986a96311046eb52bd88e20e74a584987a9b6261c95e8cf2930f377c262803f083e0a2402f97ad2d4a0aac6e38dcd1bba0784065873f0e421eb2357c04b254e48c2045c02105f2006c02586af2ff6377c013808b130e0a1c35080b90c363774bf28dd3087e53ee6eb80dd2fbd261ebfd8ddf2fca374c357808b01ce0084025836506a2261c2ff861b0d42536c6ee80fb0a22370c2da8ddb226a37543358dcb087e5f746eb4987afca374c04582f9004e0a044c393e129f55feebf28dd30d5e022c17c80270d1a0c046e697fb261e0a0415382a929f633cabfdc30d1b9e0be402583e50d5e0c1c6e5866d060237341868dcf0d1a5f946e9808b06f64fbc31897fb25d233cabfdc43b29d23742bf2d7e51baa134496257e581165fecbfe8ddf060e0c04bf257fd80525ff2bfdc08b22ee119401497fb1bbe5ff631692e6aff71abc013868d060e4d4c6e582cf04b91abe04586af1bbe0c1c1808dcb1b9a0bc48ac57f99bb651946ea46af8d5e133c26c84db09aa375c6e98e819bb637542208e8119e55bd61a880f706f20ed2357c08b05f20084013804b0d5e0b7c6e582fb1b9a52b467986a90c3618b492cd28f1bb91abe01082f90036022c0148c4d24b21abca6dc6252de94966014839d01160be4073804b01f6144407f8dc3091637146ea86af0bfe18b46e992590eb716d46ed408b85f237241858ddf01161aac6e483031b960c246e797f9075e022c1858ddf00961d6c6ed94db0a2216d23adcdc90606372c1858ddf0cd6375432d83091b9e5fe41d78dc5073a026407380290ada51943ad87dd08e20fb46258dd2aff3372402583091b9e0c0c99f8dca8117006c6e497f71bae0c0c6e583091b9e0c2c6ef808b05f2039c013804b09b6376cbfc83e725d60b7c1b283511b8e19a42df964d06fa5d646e157f98616377c26a8dd509b2374c1f684db1bb6006c1818dcb05fa37341848dcf0132039c0148021073a31341d78dc50ada51943ad87dd08e2196ca4757f78616377c02584cf227d5f76bee83031b91518e18585430c0e518a79cc03b007a3ce46e157f583de00ecbf7872500161f4c18482ff1b9237347088cf327de18b4bf9c4411ba55fc62268dd12486110422c8dd31bba188421751a983de00ecbf78001000604dc8e993ef0882374c3168ddf09760c348f14fef807a08b403097ef05220d9c8d492551b8a47f49ec808d1bb607940f78dc71b8603dc7f797c988ae376239dc4d900960c54a5680070e763772bc3c315240947ce0bb91f2ad4b0acc1538634a9db0c1cb5253b7899a47d602585b289ef4adc1f783f7276e377427b8fab8e7637341fb8dd500c60fbc6e88dd7096a3eac2248dd89f573b7cbd68dc701961d147d586190c42377c6e486b9007a1f4c14591f4a76f4adc1f78dd1276e112c6eb53b7a56e0fdc1f784f7895e13da8dbc04b05f20c04a568dcc9a730dbca769786927f0a3cbe4404b83be012c6e497e31bae5fbcbf88cf32f5a371c49f8ddb040a081c1008dc31b9e37149db830906de017c69c91cd09c6495a69cd7f119e6028469c493fafe233cc050893f1a73054402a493fafc6375cbf88cf32f5a371c2df84b92fde012c6e4803d03be) (ReplayFast.packedGroup 6 0xa6c18f87871b8607a402f8dd30076022c073809b22660df49538ddb09b61aba14dd703118618c436d810083d7188c0f5837d1b9d07ae00a8dc300761dec3a68d4f1b923a046e281e90116017c858873f10161ce43a986211bba18b46ef829b04ea17fc311836501ce00a400d80210096341c1f3839d189a18bc28881990d3e07ac32d91470b6a5fe2858c29b0e9a353c6e482750036008402580bb2fde02e42658dd69d0303f407f862e9cc700541b58dc28537188c00a8dc30536199a688c313063237346e59735051a369a14dcd1119e61dec3a6862306ca00546e1803b004e18b431092172ea209fc6ef8ddd1b9a372c18e86b72e6a0a6c6e781ef27c61c84bab4d119a22353c6d5c2a31b91353e00a8dc306d6188a688c62306ca00546e1802700ae028c13f8666930f0a446e4477b89664b123bccdcf2772372a3acc0151b86006c010804b0eb11d36014874d08651d6696680e31b9e493c1b78dc88e9b188c1b280151b86009c05b82870ccf0dac6e44623a58a135c6ed80151b8612cc0f884cb1bae5fbc073808b09a2375403191cd02a2029402a91ce8c2f115c679442d8e9a51521bec0152fa507ae26b84d11bb615b46ea40c58eb21eec97b4015805203146ef842d250a00540628ddf062a373418f8dc905160c846e7831b1b964b5c00a80c51bbe0c7c6e4803d01ee37141908dcf0636372c1d0822d062a3734b9a81eb016e017c04580e700521dcc8fe87850ea6478c1628199097a196c1be442d802a03146ef831f1b920c6c6e5822d062a3734b9a83211b9e02dc07b8dc501f603e404585ff0c4618446e98ddd051e5bd43bc8266818b00540628dcd06260c3c1888dcf1b96372430b8773085a17fc1b39454885b185c3b98015018a37341888dc90626373c1878dcb085a374c1b38860885b005405b842c8c2f03dc6e28015018a37341898dcf061e372c1d083111b9208b40f580b70116039c01487850ea60b140cc865b0cba0df62b2848b1ba9031600a80b701f603e401480c51b920df46e9862f08650df60628dc906fa33cc14b803901ee3714b9a81eb00be022c262873f0e42185cb9a87ad28c1185e07b8dc5002a03146e4831d1b9e0c5c6e583a106fa33cc07c8297077629da1bec0f71b8a00540628dc9063a373c18b8dcb074203e41dd80a325b20a8c53b40c5802a028cbb780c48653353c6b48dd6818b00a44c3803d2e6a07ac00a80f71b8a017c07d80f9011600a439f91a7018a373c0f580f71b8a017c00a80b7005210ac6e9860701790316b9a80b701460c641948dcb1bba08b4883947319e603146e941eb802a02dc05180f71b8a03ec07c80290036008404b81ed03c207ac6ed8dc71b9e447cbd693d3063a377c6798dcd1b920a340628dd30882051627e8dd6818b012c3bd910f1bb9005601480c5002a10ac6e9401586fa377c6d580210036012c06280b90176185c6e781451b9200f407b8dc500be022c0738607098a3a046e381e10136344489887c7227246bc6ed8365002a109c2d4929b03310df606286ad009603dc07c80fb0c2e373c858837d1baa17fc3118e631ba50df6333866b06fa1b82858c0c50d55398e6d580210036012c06280b90176185c6e781451b9203dc6e2808b01ce12f47318ddb1a2207846e38e819c3a4efa688c05f22620d946884e63807a017c0f6913101360d948d783e7073a51926d5c021018a05146e480fb01f200a4b628ddd1b56443c6e94dab8042012c06281451b9236ac6ef8d671b9a52b45594dab81f203ec0628021028a3724b628ddd0c221ab21bec37d29b12ad67408dd6818b031414481451b92029402b8ab3852233ca062c1451b92031495e8dcb045a12cc01e80f71b8a017c07d808b1566374c26b84d109b2376c2c38dd51bbe07b42b6865d0e8244e489087dd0c062ad46d586571bb92ace73180c5257a372c25980a50c2e373c0a28dc901ee37140458021099649f42668dd31bbe376c30381ed1b4d03160a28dc901ee03ec02597ef0f0e375c6ef84cb099a13246e9858721622acc67980c51b8e47cc8fc4ab39b8a5fbc6eb84c91baa13346ed856d0996377c55992810c692acebd68dc7019637346e497ef1bae132c6e98607055a2aca95ec0f71b8a4af40f681e11bb6371c26b84cd1ba6532670e8dd6a57b4af426884c91ba6398e6eb80a5088210f46798e6300a94af607b8dc500be022c25981451b9200f404d91af0e821f7431380a50c2e373c07380271baa448416f839d28ca376c26b84cd1ba6375c2208cf31a22050402a51219baa377c259805f011600f43a087dd0e7e202c32d93531b5615b46ed84d7099a374c6eb860707da1a7c275846c9b5712cc014847108de0fac24684191ba1189e25980e7004e136426d84d51ba6376c6ea856d28ca0fb495e4617828a372401e80f71b8a017c07c808b01ce009c1e481eb0c2e1e1c89091af1b5612cc26c84db09aa1d046e98ddb1baa1f742b6946507da0e8431384709b5744848d786170f0e03dc6e281eb079205146e4805f01f603e40458021004e012ca9f85ff0c4618446e98ddd2d8a5bd46e5869b2992196c3358ddb1baa130c2b68daaadeb07ac04580e7005208b41d08da723c2066425e87730aca37543c2848b0cb60b12b62c04b051e0a546e694ad19e55326a64869aaa7f1ab430b52e38b02122a942d2e71ba5))) (q (ReplayFast.packedGroup 6 0xdf403194cf1ba90df61be8dcd014606646e480151b8600ec04580e723c647348fe815107ba377c18d8dcb24aa0a2414697e687bb07ac6e9808b0c0e359c134437d833237240f58dd3002a370c01d808b062a0c3c6ef8dcb0c0e01848d19454833302346ed8199062e372c18f8ddf00c2022c1888dcd2e6a00546e1803b063a373c0f787410fba0aa405b804b0b690aa60628dc503d6374c2b2857b10ce37520ccc199055233cc0628dc501fe07ac6e980290036008401397d904fe0a04b3b86152fad0aa60f58dd30882066214dc4db268506660468ddb027a03146e281eb1ba600546e1803b0116039c014801b0042009c0258dd7263213346e380b903c6037467981570b5a15942bd8dd500c60fb439c87370faa00cc23594fb1ba2123468e413d8036008402580bb2fde02e42668dd6811b04f46e4819906ca0234b9a97e0811b03146e2808d03320d94013813d1b920c74143920b1b9601842ff827f002a370c0f881eb1ba6150c01d808b01ce006c8e887412d4a1f246eb885b1baa05640048dc6833304f46e4808d063a00546e181f103d6374c2a180c51b8a03fc07e808b01ce009c95387510f9206648fb806100c6003c6e58dd5084e0ebc2ff9531050e19b41bd86e0833307ac6e980272e6a1e1c3118dcd0332377a046c13d1b9207ac6e9801b0042009c0258dcf06fa023405d97ef2e6a375c6e697870622377c31181998c0217fc6ee82a9050102366e781eb1ba6039c00a8dc306fa4a9c8e9813d1b9207c42a1803b011647dc0468dcb062e0ca4be6413d9cc606646e681eb1ba60a6c6ef860707ba00546e181f10a86022c0738623027a47da1eec1eb1ba600546e180e7061e0c4c6e58dcf06de10b4953429b8332373400a8dc303e207ac6e98543018a371404580e700960c543c3832923a247dc14d815106ca0dbc6e38dcf01be0f740d0821e865303146e28029004e01840318dcb0652375214dc1991b9a0c543c380151b8607c40f58dd30a86022c07386ae833300546e181f103d6374c2a1808b01ce5cd414d8cf32f5a371c0cc8ddf0af21abe0ac91d08af3009c03080631b9637542bc866b2f010666b9a80151b8607c40f58dd30a86022c3038d67033115e60628dc503d6374c00a8dc301ce0e741d78dcf06de4a9c90d931085375cd414d432989aa19ac16f81a909150a6e00a8dc3011607c493941998f8e5d1c21340c5818a0ca46ef829b1b9200546e181e90116008402583150f0e0664a56927319e506661948ddf03d6374c26a84db099e2ad2062c0151b860a6c6e4836b1b9a031414d8dc903d6374c00a8dc30036008402581991b9e1abc25984b70af202e49df8cf3108e371a357cdcd2e6a0ca46ef80151b8607a402f81eb1ba6022c073804b23ee150c6ed862789b616ca0ccc0c52e6a0ca46ef829b1b9200546e181e900be07ac6e9803b0116006c01080270096066439c88630e9a1dec3a987d50a86372c1ce8ddb0c4e0b7c05c865b0cd637541f684710aca44ea0ccc1eb1ba600546e1801b0042012c25984b70172375c06e93bf19e652946e340c5ae6a0ca46ef829b1b9200546e181e903d6374c073804b016e0c8418d8dcf1b960dbc1d080c50e9a066426185650eb50ca614d8dc9002a370c0f481eb1ba6022c30384c516fa21846e6973506521abc679836f1a22373a430cb7d016e07ac6e9829b1b9200546e181e901ce012c18783131b96373c11683a106de518c4308ddb0ee61d4ca5e819896fb07ac6e9829b1b92181c00a8dc316fa0dac3114b7d802a370c14d8dc906d61abe0f58dd3098a00546e181e90116017c14d8dc90c0e039c8e691311ace373402697ea8c4707ac6e980151b86039c00d8021009602ecbf780b91bae13342648ddb226a375214dc1eb1ba600546e180e700360084013804b0536188c05d97ef2e6a375c6e68311249e5e1c92e8287050213246ef8ddb06ca0aa46ea8ddd0c0244d2311c18f0536188c00a8dc30d5e0c5c18e8dcb1b9e0da43a646af80be00546e181e9011600ec0c7829b0c46026c89981eb1ba6039c013804b050e0a041b283512d4a4a9c0808dd71bb6144487b462383d6374c00a801b0042009c02584b3098a130c6ef8ddb063e0a1c05c83510202144489d429b831e07ac6e9801500360084013804b0c460c745be8d4f1b9a0a6c13f836506a2040428886af0966130c05c913b1bb51abe00a8dc303d2017c04580e7239a1c6c0ac971a8537063c00a81eb0d5e0a9414d46af9b7e375c311831d03d6374c00d80210096186c26786af1bb936fe0f596a51ba5353e8cb805f002a370c0f4808b031e188c18e8b7d007607ac6e98d4f1bae12dc04d913301ce012c1b28dbf239a371c0a88e8181be089a6a7c18f0c460c740f580150036008402580e32f0e0a6c15492e496fb17fc0f58dd3002a370c073801b0042009c02580bb2fde5cd43c380b91bae373414d84cd09920aa490b8ddb1baa0d9489a4623802a063cb8180270c4637745be97351b9a0aa490b835107092df600a8dc31b9e188c6ee861b1bbe0df40f58dd3098a07a4045805f01ce47dc2a18ddb0e9a372c3bd839d16fa54c23bdc0151b86017c0f4808b00764c2a3a6c0151b86017c0f4808b007648f2311cdcf031e07ac6e9801500360084025863d05360c7c31184b3096e1abea7d80b88c4700540f5818f0c7a) (q (ReplayFast.packedGroup 6 0x37340078ddd0c5a372414782fd017a03746eb86bb0535004e009800f1bba09942ff86031b92387c051805684cb099427bcdd7002643e2132c2650757374c00797d684cb099405280bc84cb003c6ee82651c0e09940078ddd000e012c06d924f127e3722132c00f1bba001c02582651b920eac6e680db249d0eae1328dc904625eb46e384f71bb60eac6e781e5276e375c25d800f1bba1adc0098dd7114622848ce43ab801e377435b8013000e5eb46e3831d24b609fc6eb96cb1e7212ec1d544f7801e377435b800700265eb46e380410096131c0f387111b9e0c7405c827f01ba3ce46eb83ab91464672132c2651bb6342c263800f1bba001cbd68dc7009634f46e68313295909960078ddd000e46dcbd68dc70096099404b81e503c2373c6e28d07075509960078ddd000e46dc1328dcd2e6a1adc14d803d001e37740038041002a1e5c3c991fd263a099c6ea822b07ee00b2132c0db017b015c009d7cb0512003c6ee80070082012cb9a80131bae037405e84cb01720be41328ddf0546372401e86030ea613dc3d68ddb0f2e1c8426391fd263e1cfa132d7ad1b8e003c6ee80070082004c6eb80dd009602f426580b90642373c0f2831f1b920c6c6e5822d05f20a2400a805502a20d9c91d8265228237143bb81b50f7210862d681aa817b004c6eb8dd3084202f40a890f4884303740078ddd000e010402586050c0237246ef831f240902f66e980bd1b86004c6eb80dd0512003c6ee80070082012c333842100c2018c4848dcb1baa132405c9731063618d2333c4c30e991086bd68dc70842373c01f80dd2e6a003c6ee92ff0f261eb42b48dde884300fc06e9735001e377400397ad1b8e01040258d6f24fa377c35b8301098a0a6c3ca87930faa1f4c0f381e11bb6371464984cd29a215949dc8dd510ce372a05ed7350cce0a8c6e783692f5a371c0f1812f0512003c6ee8dc90702181445e80bd084234e2333d7ad1b8e078c0098dd701ba5cd4144800f1bba01040258d6f0cce3724bfb860506d635a48ad91308ccf012c02080dd1ade0a240078ddd000e5eb46e3831d24b602e46ed84cf253e377a009cdab001e377400a804b0026370ca3a84551bb10a6eb9a832c8027003c6ee8013087e374a009d7ad1b8e078c17e803d001e377435d97350512004c92084b50ee9004e0318774801f0ac49408dd72fde5eb46e3829b1b86078c01d91091b9a3b7c39b8ddf001e374c30c94d726ee3eac6ea80591bb64f6c2df87671cf9003ebd68dc70536370c0ac829b1b865eb46e392811bae003c2a18ddb0e6e377c7e18dd509aa47d2007d7ad1b8e0a6c6e192811bae5fbc8848dcd1dbe12dc0f1948d001e52e48ea801306ca109c02b85ff01460a14333400fa212373476f829b1b864a046eb84b72f5a371c0f197ef291a1cdc6ef8fc31baa1354030800f1b96109c18d866b0bfe1aa239bd1091b9a4a046eb87591ba65e4c6e992811bae1ce46e48d670e6d1d669408dd7097644246e68edf2fde5eb46e3829b1b86078c01d815909ee376c2df87590ede1d9c39087d329e60184005828b1b96495c6e483652ea11d66b9a82188ea75eb46b88dc68e9b4edc6ed429b802a012c0a492811bae5eb43a68dd31b8e3f0c6ea829b1b8e079c0f08d211bb51d360bc97ad1b8e13dc6ed81e70536375c06e90cc85370a6c9748dcc85371d34bf787531ba60a6c27b8ddb09725eb46e3815104321d9c76f88fd11f21f4a3a9c43d1bb205e48a4474daf5a371c00a85bf0b823ea46ed4739af5a371c7e18dd52faa010400a94688e6f374cbb897ad1b8e0c0425b803f2fde5f64a79872100b205e46e181e311261cfa357c1f103e65a5a311c29d2f8e37722d6c39d262115e611d8377050d10b61fd866e85cf43ec6e842e386fa37346ee84cf09be012c2b4809d013e028c9df80dd1b8e33cc2168dc905c6372c173857903ce44f46ed457986ca0bf414b81692e6a1a3466585791ba200cca6991fb0e521cac3b687ab0e4208641ca8327065a16541e28685280915e617e81692e6a0d941198297002a51640168dd507de374c25e97491ad50b9e6e68dc719e637242bc8dc3002a012c0a742e386fa373426f8ddd0ad24efc6e380dd19e6133c2168dc90af2370c00a804b05c60d940a742e386fa373417e829702d25cd434684df19964954869877723fa1db43cb832705ce0b8ca028d71042a165410c457986d6211a216c0a30c361ab21eecd2f19e50df6267832981c613f2154c3791a1507ae679928f03d633ca14dc015009605220f5d7ef1bae114ca6e8dd08333066421d8dd283330c4402587bd1bba38440038cf3027b213c22c8dd6818b0f846e2408d81c65e1a045c4b323e900560f58dd3018a371400a84c3097a376ca688dd4803752c46794015833237240468ddb03d6374c02580152fde5cd409e8dd71b9a02dc3ac8315061e16b46ef8dcb0c0e51549ee82a8802b07ac6e980151b8602346ed801b0042022c0f18dc705364c64a64429b816e4d0a045c0151b8606646e4836b002a370c0468ddb0116039c1be83dd1bbe0ca414d91b123990f761be81991b9202346ed80c51b8a07ac6e980151b86022c073801b0c0e0f748e6913102a2359c6e6926b1bae11048a58cf287bb02346ed80c51b8a006c010804b00c63754269857b227602e21bec08d1bb603146e2804b016e) (ReplayFast.packedGroup 6 0x12c05e93bf1b8e055c09b921f0e9e06d43dd8420818b0d940098dc303de006c05d800f19e600e43e991e30ece474c06281938026370c0f7801b0176003c6798039002a012c6eb93bf01c6371c6e68389261a3714a4a899a818b004c6e181ef001e33cc1b280c50e3637320a2c2311fb5031600d80bb001e33cc01c80131b8607bc8f191d306ca005402580df27de371c37d815707125fc46e2834d28f646e2008c0c523c647348fe8011089a09ac6e8813d888217fc2d78dd2818b006c0718dd7001e33cc03087391b95010e00982610701004e00d809f013a003c67980150096053c0098dd3008637241bf837704623f6c33340438026374c0078cf300860aa4a584043818a373417e800f19e60a340098dd3002a012c0a78149008605441b2801b017610ec1348d6b088e374422091c7011e37749df8725060a371a062c0131ba6006c0078cf301c652c204bc5fb0cb1004e00a804b003602940078cf3012e0f2c956801328320392009c015009605240a8814f003602ec052809f001e33cc07187711b9a43c47ef913f05fe177c37d80131b91025e00a804b0292006c0078097277e063204bcdd9001e185a00dc00f19e6005402580971ba603146eb801b027a135c6ed81e703e2371c6e183cb2f9104f60628dd7012e374c007925319e5006e0628dd7001e33cc91b80971ba60fbc04b8dd30856003c679803900365cd409e8dc905fa025c6e984d11baa0a3426b8ddb27b61e4c0628dd709b24a546ef40c5828a025c6e98047003604f46e482fd001e33cc14697350096132c06282e3000e02e418d8dcb0326369c2ff845305cd064e06280971ba6011c265804b05c6001c05c8321062d031604b8dd3097a08ac6ea8ddf012e374c265804b008e0f7418b93b91b96197409e8dc9045a051400d82fd001e33cc146801523c21dcc3c287d5058a0e7427c848d08de15940c980c487bb08ac6ea8063012e374c2658145008e006c09e8dc905fa003c679828d2e6a012c2d68da707ba1de22d6c0971ba612f62ff8fde87bb051400d813d1b920bf40078cf3051a5cd401c8015009644e4898800506ca0dbc8cd85ad1b850c5e6e784cb009607cc918422b812e3802045c08b1bb50516259808b1bb612e40a240bd801e11346794097802a012c05e809704560524021814e817b02f46eb800f19e60c5c2228dd9002a012c6b88dc70796370c0f892831bb50f2e0bb8148862f04f46e480bd1bae0aa400d82fd001e33cc1469735002a012c115814f02920d940a88d6a8553181c30282e31bbd08ae00d813d1b92003c1ee413d8552375c09e82a91bae08ac05b800f19e60c5cb9c923685530aa418bcddd0462003c679822b0152011400a84531ba200b41f7928e85530aa490c8dd285530a9418b82a9046217ecb8c9506862f003c3338cf2855308ac18f8317063a373c17c80b70152011400d800f19e6187c30a827504fa09e439b8ddf098a372c030800f19e6119432e8677055229d421d8dd12e6a003c6798039002a17ec7ed825b04b20d1c1708a7d0796467a154c00f052e33ca115c0450036003c679804b0456375c8ec8dd5097a374c14b82a8897b08ac6eb80450096132c05c8025000e377431092ee855308ac6eb8045009611941548ddb099a5cc405c8dcb000e0b8c6ef865d000e0b8c6ee8673054a227a154c22b1bae006c0078cf3002a012c22384451bba0b8c6ec8ddf05521abc0f381f11b8e370c0bb814685530c041f684bd00c65cd40078cf30072005402591e30f86184c42d84271b860aa471b46138bfe4f82115c00f19e608ac14dc4591bb908aea38813d9ba602f600797ec8037373405e8ddd003604f46e4862127dd04f60078cf305220a6c6eb8dcd0036011c09e800f19e6012c39d8dcb23c21dcc3c2874d0456375403580b9062a0c4c6ef8dcf09763fba115c73b1b96373409e91e10ee61e143a6822b0536375c00d8047017a37740078cf30096119425a8fef1b9e0c4c05c889d0c26186433b8ddf0cba227a3a6c22d0456373400d80b709a213646ea8ddf0eaa53b239dc29b1bae373405e8ddd001e33cc39cd4e9246d08ae6e680bd04550a6e14d8dcc8e6f3754199866788763742199c4a109f1006e00d829b853613f200dcdd3001e006a187c30f06650eae0078ab2853702f411580b7067108ae1578ddc827b02f46ee82af027a37242ff81eb1bbe181c6e993770456375c9e690fb095d0996a818dc6845707ac6ef813d1b92181c6e985ff001e33cc22695811ba107ae18a8338827b17fc9f740bd817a17fc13280bd000e012c30186051bbe374c18a8cb4817b02f40078cf3008e4a3a05ec00f19e60a741158ddf000e18f4007804b075602f46e486350536494405c8dcb03d60c4c03091e11b9e47f40078cf308a63744a8990eb27b2376a05ec13d017a374a2d6c151028d04f60078cf30622001c025813c89ef464414043ab801e33cc14d928f001e5f0c679429b800e003c679804b016e111c09e8dd28457001c0078cf30096023418a8dd7045602e2132d3ef1b9108ae26c97f2817b5f7c007c4f7001e0eaa009d6491b9d003e115800f1bba004c6ef80bd01ba375c26c829b086508ae0078ddd0026377c39d8dcd017a03746eb8007008200542ff862d1b920bf414782650f2e47f4133822b005a0a6e1f7844b1ba109960098ddf0e76)))) (q (q (ReplayFast.packedGroup 6 0x83c510422b8b9e08ac31f95a108192afe27a8ce8956b168cb894ab38b460f348f64aa18b425c4a54ac6930f7529f6280954d060908860fd82209087164442144698d0611a253ac40318ed28b62c88a2c94d74f14abd4a618dca4d024ead453258e14ca4cdc58f032229aa4c3c3c70d0a2132405c6e30c82173c34391291fa11a7e405869e927f1becbe0492b8dda140c2a287fd2b450b161629094913f1424954489d8d0a455a433c787219e0eca431c10b2e451c7623c8411095d0656960871d032921862e986990c15216e50e8681144511be192846e85bf17742f082de909f1a2cbda48478b9e55ec3c494a08f8f1a0434894f128911f0e33a866f0f7b0c6c35647bba6e61af2150c69305410b662db82d913aa155c63347b98a5e1cea154c58d05511ece297915102511eb61a083bd06bd1eae2ca96a28f2b0e141c3831d09ed1e1e18e82868f0b07fc1f241c5900e200442f880f038a17123bdc34310911de62ac8ad88eeb16442ac840b2b691dce2e686c91d0a19c23b8c13d0db64d5a3b7c6e70b22156c084876f0dce164408492de8edf1b449a0475b809e18ca115c54d04551d6693d86748c5709dc31594db23220d5a3aac40b081230fa3a9c5890aa6167c8ed474d93fa0efc5084747878e2b7a023c0472ca51cde37293708ccf199c39b8a948e7756f420d4739804e049a39bc40715411abe08b94888ccf102c55046618d224d2a321c0d9288d18e604e80a70449188e285850d2545187e33087b30745185e1a296cf28fd184e07881ac8c1f4bcc21745af8a22143c87745ad96ca2d822b9c6450c922afa27cc02b05ae0b7418d94cc897f179409e44bd804e0962237c64b0d0a1a4ca77864288d313b435e4421ab7232ba206c40d29890f760148124879701ac26993d087571adc81843898b4232fa1bfc34d2db90dee05b867109150c5e18b8ed102ba352a18bc16902b2349a110c2210b650c1636b86df07090b9e212860e85c702cc14042c59a0611346d042a988d24e8c2b942a18d0218fc2e786bd285217b20a2c04502890a6ebbd892a852b0f1c345960484d30f1c34580730b36438a0ccc34d0331099e20184652c7d099615d8343079a0efc1d1422d880617d2115c503081a165c28f4199a68a566caa08a608327081c2d94167859e19d20abc02d0bca0b5409ec47d0ce9031601690d1282502f625480ad895e027e06b91e481171b94add404f8dba1b541c1404ba98e057c0b68166808712e40f987d2803726a41e689b8802b15b48f34013819a4b82008c6a50d5a135433a400f80ca5b62002c477261d000e25280868003000c1b280051b92465c0078cf300960004008801a8007003c679804b0002006c00180119b9a039418080111bbe374c22382e2800700146e480010036027c04e800f19e600549f780031b9e004c6e583071bbe465c11882a10c560dcc02140138006373c0028dc904720a8417897368007006c0718dd7000a372400180131b86003c679804b1b8e055c0008099012a02ec18691a91bbe013c39297f51a1100160258001002a0c241818dcf1b9600146e281dd27ad00160098dc306d600041818dcb0036027cbfb8dd705fa3734001800f19e6012c6e38157017648fc0198dd129d20a6a001c00f19e6261c000800f19e6000c6e782ff061a37343118dde80070014001404b80364efc0078cf301be3734bf9801180020bfc6e782fb1b960c046ef82fd1b92006c052862d21b60dcc1bd8c4e800300040258dd500223802025c4bf01150046261808a800b006c051823105120a0437d809f013a003c679801506e63f6c14b8dd103323732000c01b013e02740078cf3002a00440028dc900020a24001837306f60a5c6e68231008705140cc8dd080070a248cc40018026370c0078cf302ba010c00880051b9200040098dc3003602ec0078cf30072466c0018033239a37441b2822c8003004c6e1801b0176028c0078cf30096018402f808f0002002c6e58dc5009e0ebc3928747256204da002c00f19e6004c6e1815d0756004405e80050087006c0098dc303c6371c9df81f11bb6003c679844d1ba23874a898dd2800b010c6e683ab0026370c00d80bb014a003c679803923c6466ca4f91fd000a099c21285ff015902f60098dc3003602ec0078cf300c2017c0478dcb1b8a52dc8d940438026370c00d80bb001e33cc06f8dc703c649ca008c0131b86006c05d80a5001e33cc01c8dcf03de02f46e680e301be375c6e38157008637241b78639052a00446ee4043817a37340219196817b010c0078cf3017a0a3406282311b9102f600d80bb001e33cc01c80131b86373c0f7822b23c6474c3e987670e4a010c05280bd1ba209946e4836f226204f40c942658086004c6e18dcf03de003c6798039003602ec11587d30e4a02f46e8822d8462006c051809f013a003c679801504fe00b41f782a524b102f60078cf3006602f2115c0431b9e004c6e1801b013e003c679801500c2018c000800b1b96375411994591ba2031405e87250e8e057496040c58036028c0078cf305120a3413f8dc8817b006c05d800f19e60054025844d009e4efc13240439b9e006c04f801500863724062806100c6372c6ea8239017a51646e840bd8036003c67980bd1b9a038c2268dd6817b031402f8dc500160d940098dc303de006c0078cf3002a) (q (ReplayFast.packedGroup 6 0x37ec1868301042e3a6cbc1817920353a6e15180570146387c0208059013a08c4890885922123bcc739c17f1fe1085e6fd83010546015c17080dd2212085c21e8ef0842f0c041868095054601640a8805701ba4424be7925f2f0605c471690191ed63a8c2e080350386085a6fdc2a300ae016406e91091bf63bdc81a8179087a40ea6fdc2a300ae0164170809501ba4424be7925f05fe39cc6fd8e9b2f0610f498d4e9b9bf60a8c02b80dd087a3c6a739c15102f205fc76a8deb1ce600d4a5a4dfb9e425e0c833409385c2026404a80930546015c0518e1f00b20544118912106ca028488497cf24be5e9c8058e9b1dca3bacbc1817102f20ddc0a083b31d8234147d0903b202e06ac6fd91bc9d373a8418383011ece38847fc931702fe3a6a750ce3905f6405c7158f6902fe4c5c7504e39a07638e47b8817f262e3aa2775d1091dca3baa805c2a300ae028c70f86150462448437d85ff00b2054406e80a5013a4424020900b1dca4034775ceeb05f63bda806c2a300ae028c70f8231224201640b88ff18ca25c62772d109061a0c1c1808ee52f063fc2805c099012a0d942a0813b0ea21f2421383e907da10f4b1791f5091642b4183900c9feb402c81583071fe9402e17d83012015490683697a2a47f0da47ba4caf819e32ba6fbc05d00c637da233c05f08cd48f603586e107fa443a2bbc57709a65a8291dd237087a421c24b8e66a46f41d424b8e54a3ef0dfc1d983e0a1bf19bc8fb506d80ce437c8fa8612995f03347b6476ba46e41b21cac0cb195e0a643b587a907293cf60659758891f029c9b283e2802b409c8119037205a40bc79e848f002948de01d90251c9e42347c683010982078c9844e0fa12a1ae481340c3818603347075231a1a214da85dc3cd179d0eae85c83ab2175487e71a8f6f262e3a9a261c05f0985486e90d85430a7e414290dd0530a82418a90cc31f04fd485e37d920b868a0e12902c50717f947ee0da94baa3f301ac8f19582a3ef54c417b51f58dc247ce288850f0059479e12d85d52ea9478e1fe96ce9cc71b6c73151e1a62e3a92849c1f90449216637d823110b218c412d85df2b051e8e25b84bb096a424a1b8c7a306e1473e0b880ef242a05228e3c1c3237146de7d28f930c0e3d928d9d2e5016e0ca28d8c5d7142728443e14469943611a42a98a1688d3286c50b8469142a284c50f8a2309de46c45af4a139446286c50b8469142a216e421886f108911a650b8a1b14461bb42d184690a12598427785c32e2620441e487f914f911a637c856114461c1431e8a17143614c420191b3143e2114349886910da206c39184691426105450e885b249946ce2b086f90a6604843828d070936194412d51b18806102ca518a1ca35f059c26a9330a3532cd41e28a12a34f164cb2b51a39976168c64f519f884a22428cec0a5014216ca8cdc5e5059a19c28adc15d02aa34328abce6d02ca346a8a2c2cf05ed4506ab38cc0a27f1444080513d85564eb4310802b00ae028c140513980d2545a62ccc3b0816316289acbad084a2e8a5b0c5a916c143ee2f185e51b89401684590050cba41e22ddd0fb1f3216ec5a4512180ae028c13f511f86d63c02887c0412f4143ee2de8b489d3f000474f82e51d4d43de8bb918507bd1ade85b86b7205d43ae1ef8c4d1951043601a80c105ca03ac0df810ca1cb0d8c127925f00b2015c050918b2601438e370836301ea3f6a86ec345230a1b8429692be808b08c412d804500d25d441a291851fb6046c95f4e2580c2017471250db8a7a14fc77c50d98db21b7431950d3a3ca12b2866c081162542c640685c29fa319042e78fd09fdf11f49874fc3a9ee18ea7dcc5530a0e167c9364fab8b4223ca7d4c38d17011b46371928c874b1ec440083a50da2436279cc64921c93cae33c867d169d3b7e3488679280939de014812a94231a8c987446b9cee28421f5c3eb08d53b46121802c9cfb45440954e77879a2822731c101291138de795880f0dca101c27485590e6e172c0e194329c3b435c9ea4e078dca1b9c59b4e018dca1b9c5314ddfac061664b0b4ddd8d022d3a6edcdd90d0237426ecca8f168a0e4c4e54dd78146591cb7449ef985619ec61849e793ce27a433d89ee93cf1a0433c89e69bab19b4370440d881a308a6e9d0cf050e0c7cb9647f38fe60d7a6e8cb3f138a0e4c5444dcf8db21b7c9f44dcd8a0e16a42a24dcb879a48326e4c3cd22f5371e27784eb1891371608a802c90c31bac43048478c7e211a421c54f108525961c690dc82b7056c4b24dc38b2259026dfc6ed2c55248e21f89229b5711e4bde4da78d025e32242c0270909344636d8d109a17166468546438082190a67dc2e119f535c60b891449adf08dcbaf4d6b82e25d3a6b4c4d52e5d359e02e9762836707f40d94d4f81ae5eaa69ec0251f7134e6020917e8f371c343cd46d38dca1b4a261c4c32d1934be1a8964c9a4319e473b4d1d8dee553a688c50f2d7123ce2c888f29a170f149994d098b264cf2418c67b1061341e1a7967c9a0715f4af24cf3a24653742564ccb8cde19d426c9514996b034ca604caf83c6056410c473f807607bc39f433389920cca649c1ff277131de36b9500858b0b146818445087a10dc6c942c5858a31dc22884491b3d31de83684571b1d0b16162906e96fb1b5436e860e96cb0464a44440d9392) (ReplayFast.packedGroup 6 0x16404e823122422164049925f0df6185409d801308923912009c0410546015c0518e1f00b20274118912110b2024c80686fb0c2a04ec00984491e05004e04982a30462448402c80570146387c37d8041013a216430a813b2f9e004c2248f7e802700ec02e80930a960a8c92f82312242016402b80a31c3e1bec020809d10b2185409d804502a20d9405d81e30b820bec04c923b20ea3ae401b95db2eb2524407687690ece3d4c39787d3002601dc3d191fb2149026615180570176011404985c103c600ec02e84bb012b1f4c3b394908127011415180570146387c0208059013a08c489088590c2a037405d91092f9e497c049803b0132085c086817f1ca2409c7c790a100ba078c70784bb23960b8417280952011043610b809901260a8c92f82312242016488480570146387c020809d10b21854022815106ca037405d97cf021a382472a8e2f0002078cbb086b901d221448e6874f1c4a1c8404a82e10655043610b80990126011415180570146387c0208059013a08c489088590c2a1bec0a8836501765f3c02e83011d163e5407484bb239a07bc0f88f75021a3e42180c2170132024c01d82a324be08c489080592212015c0518e1f0df6010404e88590c2a04ec022815106ca02ec0f182fb1d723ab475284bb092e00dc3a582e105ca025474e42fb83c601740749315239a12ec91b42178132024c15180570146387c0208059013a08c489088590c2a0d9406e91092f9e497c8128e4f212a3e340bf8eb3262e0b841728095200d026615180570146387c0208059013a08c4890885924be5f3c05d80dd06ca1bec30a80450276024c04c8ff1007605440bf90b71f2e397c88795db098a078c02e87d308ce47543b38f570a86085485981b529764c14200413b846217ec86e825a813310d411882a32242016402b80a31c3e12dc020809d10b2194404c410d86e647d489d4099812604bc02282a300ae028c70f804100b20274118912110b2185437d815106ca02ecbe7825b2e320d148c4921702fe49047c18f4903c6119a049c04500820a8c02b80a31c3e016404e82312242216406e9109012602640868ef11de605fcb8c85fb086a3bb2086c0410546015c0518e1f00b20274118912110b201140498e73013200fc15180570146387c30a823122421bec06e80bb013a5f3c02c925f1bd23c8478a8ecf00ba131435c8187221e04341b99243086a3c1a086d2171dfa095c0f282e12395026601f82a300ae028c70f86150462448437d805902a2037405d80a50142027488497cf24be0104bc1817102f20ddcb8c91f50bf616d404c821705f604ec72f810d1ccd0bee760810d1d75085e7cb810d1f4104ee02e803f038604ec8609067216e12e48dc413b807e131408691b920b5043635c8c25086a3e1204cd03b1ede38d4817901b1d4e12ec02e91c681274424151805901263bbc0bc902681270a8c02b80a31c3e010402c809d0462448442c86150df6054492f809305c248b404a8359068a46248fa809902e205e4ac98eb51ca240240868f4e813337941728ee681270114151805701ba02ecbe7805924be024c7868f131d963794785817f0d7239bc98987990e69024e151805902a25f3c92f978302e205e475a8e5120a23e3c0e18732808b0a8c02b80a31c3e010402c809d0462448442c861506ca4424be7925f01263fd404a82e1008a04ec04c978302f2414417f9026827704ec1808e5521423e5498b817f1d7104ee8138f6d1c5e05fc8f04045a212024c7fa82a300ae028c70f804100b20274118912110b2185404a80dd2f9e497c09d865104623fd417086fb04b601148fc82172136112483a421786021dac224901e8277024c02082a300ae028c70f8059013a08c4890885922121944b8c817101333c4c1808eee81270a8c02b80a31c3e010402c809d0462448442c86150126345c09d80952e5a402c04c4095808208c4151912100ae028c70f86fb013a48b41a291f500b2462405090e7012a1b8486a83b48133442415180591dca3bac0bc80988277010411882a300ae028c70f8059013a448442c86150df6024c916834523ea462468b85fb02a2037405d80a122125f3c92f812f242e5e8c86a80952e5a402c09d830706023cec7108ff71ece3fcc0dc924b256504ee04c817f2309026681d82fb202d025615180570462448491683451a2e028c70f86fb2e6e456491e93528127010415180570146387c02c809d0462448442c85ff06ca037488497cf24be0b8410b80931bf60bfc04a809902763e840bf97190bf610d47c4413b8546497c02c97cf00ae0374118912106ca0b8404c80a31c3e185437d809d008204ec0bf95db20ce0dcc7ed8435210d04ee1b297190bf604ec98b84351c9504ee21a8eb0813342dc7cd8e6502fe4c5c75f4095813202540a883650a8204ec3a887c9086e109c21e908107d217ecac1825a9bf740d421e8e388127010415180570146387c02c809d0462448442c80930df6037488483011bf610f421b90210bf601126fdc301042e010415180570146387c02c809d0462448442c809305c2185437d836501ba029405091092f9e497c6fd83732f4647d4716921f221e48f41f990df09560ebc2da80149c5b0a8c02b809d046201040518e1f00b2448473988589bf70c041868e2d1ed6406c98b817f1d45085e15180592212))) (q (ReplayFast.packedGroup 6 0x4a62860c11b0059185e37d827706a2185a856c5a90a0e0e0c1c383c9025e4842852c5990b16290a3adc6fb06260c543ad435186a25c12846c41f111d421e13d96eea0f3068c89f50758b26164461c46cb8d061b2a836cf271ea540ae1e28b3ea04b3d3430b501f828200b280bc5a310c9403676986e0a01759ac2cc8a469d633ac48c25009abea58f467b5007868e45348bb80f1024d1f261e48772874b12040b34207834a0d1c3e48e1f040e32a20c8c3c1079a5c2c2d08191074a21a228cc81f0a314006240866e9f1302040ec4661857619827c2cf8501023e227fcd289029d3fde35086a301713fd6350946d09a24c3a7f9c6e328053fc6bae8f6a9fb72064416934a9f633a942994fa382424612579caf307013e86197833101713e5e051910c9f2b07dc0a64f89a6ce14cc2868e0d9c1a076a7c2c5331f03513429c4f75acb64cd27b8c0812bf13106b5a8c409edb5efca7b47698db61b7c7e141bf8ed206fa7b5c76924613da63b49138808b1da40224f678ed241b27a9c76923e93d363b491f29cc71da47314f4b8ed243ea7a4c76922fd188e3b486229da31da47684dc58ed2371279dc76921d5332e3b48cca96cb1da45b24c938ed2324a2d7c7690b5d0f2e3b483ca9e4f1da4a4446af8ed21aba30bc7690c2d003e3b4800e9e371da48ec4f138ed23f6a046c769011903163b480c49e0f1da4b3b4f058ed24cea483c769120d3be63b497648fb71da43ed4b2f8ed22cba77bc7692c8900263b480089de31da4b344eef8ed2560a776c7692db13bae3b4951a9dcf1da49c04ee58ed25162770c7692c713b563b495fc86931da41a44ed38ed258ba626c76918993b3e3b492649d831da4a234d3d8ed234f275fc76927713ae63b493d29d671da498c4eb18ed2440a754c76921dd02e63b480b8805b1da40164ea58ed24342751d6b507093a8672593309d3b06bc2c145758ed202049cf8cf72c7e00240ed4571852e35520e2c34529ed0706040963f03b611942ba41bb8b3e0704a05917d0fd206ec2b841c183820714a004e9b8102076a746c68118e139ce84490790ada3d2a0abc40f02ad1d663b49357035211f41d787589ccf0b3cb31816699631da40d28cb1090245c272fc35305aa0eca2dac769034a16d49a247838ed247cc3c1802c82af1da420c93570352055a727c6e11c971da493d4e45822638e63b492a29c6b0894aab4e2d80f64512710c7dd08e10ff616580811c420fcc1fe84ae9c431da4b6c802d075e5b9270fc7692a3a4d1416591f29c1b5b840ee4e0983ea073410f4dfb881e14c268bc7692c612dae3b49145059e059c33986dd12a202325b3c0df061d2d86077814895e7556c0a44ab388763f2a51dc5d31f61277669481691da5274e0ae81591a99248e2818a608ed70a5c3b5490b857620c247dc40b0b9e5544ad0950490f3140c36948638aca120a42cd06b1f8e181482b4851a4363bfa3f9c7ef0d0218fc2e78f268f930d1ca0b47a38b9e1094a82939129411e66b938ef88ed70a2c6ad476990f223ea3b3c1591a811d46bd293288e9f0da41b38ee08e97447c7e24735ae4e3be41b38ed88e6719e434786bc8e5f33e436d934e8d7719c400e46b58a863c82312d21b1df916f62e7863f0bd916d636f91f30af70b541dc44c7859e4d541db86dd069a081c8ff9330898b142486a44c18dea2aca25cc3951b665c9484c44978dba1b6436f863716d6230a213c66f0cea0c6cbb94395a936248c6d2432b89d213bc5ea4307882a52aa180d12326a502661e2809885f71a0ca0e42a3a0d6416432e9000837f576c296917e82b7056c0df81b91d19056e00081b71c1904ee52085a9147501de35a86bb20750116033954480832bcc5b08b66806f1c4482d40159f46170485c401384620a8c02b912100b2028c0528e1f002644f495686fb013a01048f3834525e6560a009c2310546448402b80a31c3e1bec02c815106ca0374050809d22125f3c92f80410026186c312804500ee0d641a2918923ea1b8486a8037227604ec8bb90e323f205fc2558015021a450c0ad82178872242a0adcf0720f63e141ca413b80ae485c050928a821b421484f84352169005600a8ef2812b3074612859f182500de11882a3224201dc01b805880ef011488482a300ae037405280130146387c312861b0462448437d80a1013a5f3c02c925f0082095c12d91e7080601dc04a91190d5605fc68282f7059e51f42d981af267e12b42c18385144a0cf44e984690dce54b404c8bc117d6301c5fd8bfd13ba1a0c283899a8133218c08587f2812b104cb374093a13a42cc21f90be808b0a8c02b80a31c3e004c30d804480ef0ddc8fa97da808b152c88c403782e24612009c2310546448402b80a31c3e1bec02c80dd013a5f3c02088590c2a011409d8093201a004c21e8037086e3e0201bc5ff02a20d9405d80370a82056c3a887c900ee131498191d480ef10dc8404037886e3c12009c2a300ae024c06e80a501425f3c0098f8d006e16f42d99096806f0a8c02b80dd0026426cbe78f8d0082028c70f8059013a08c48908859201a3c2c0a88365017602940508037098e130484b908d0b6a15ec92b80ed1e9900de02082a300ae028c70f8059013a08c489088590126403406e80131e165f3c7c681e324be393c02e803b008a02ec04a401380820a8c02b80a31c3e) (q (ReplayFast.packedGroup 6 0x100295ec6dd0bbe4af28efd1df1649279632289e4a8e72f6c15d8afaa8e35c2431351f1816e47c2499c9330d8513ee07084fa845308a41b1546f8e5a322264cd46f0ab2153c64c546faa6631faa36c6e30816140c8d64b7988162de4aa850a58a561b82639c6e510ba207c20585ed0d9a4daa169c4ef05a5290632585728b37223420a917e8b1b164c2c6859b148117de40d882f289217dcabf4a37a14a31cc2c78a36a8d3163c2c68a28a8cb0d346d58ed2a7674ecc7938f06a4b71c2492d5463834600b253bca7714bd4ee69dc8b2898ab16445c34c3d987a165c2c88c54a8c30f34aa35459882a092c7b541c1a81652fc08181c0a29b4c048a65455843a3412999d5711675329e99991c10b16329a3ecd4090fb1291e653858f148d513608f901528523712a23c09d01520cdaa1bc88d04963a94bcb5433911a5e5c1238ea4a40b5524902535dacc24d74b2a542986a60b2c309c3b912a2184aa0ed6bf1d512d565aa8adea8333004606952117e5505e1a48362a7c7500c9f15413841e2b7aa03c4e9169d500eb4f88a508263b8261ccc3909da31eaa00d1992ea24ca29f4ccf71dca57d29f1c12325f530f661e859318fd4f866448fd118794f7633f867915cd1cce2778732a7b72f0415d8ad8a7b32b5c1df8bbea7ab13bc62853038296053407c968e944f4c0c51353d38b9e56629e8d539183d4f3621783f90a614c6698c95188eb70c443ad45b5a83616d270fd41b1c3d37363768dcc8b7b1a042de4623914a188a242c029090937de02f8df6a78b142ca0942d38b2a0b4a14ac59b0529124614e9794832b19e424840ed81da065297fc0cb25fd2a5e3438a96a77f1b9cb1351d78d02475a161cf7705852cbe7bb8b2e94771bc451d53b987862b3a9dbc20f170d4eb64ba83c713314e8e50483c7159d1d1e3a38a1aa7032dec1e08a08937325d41e089b8a6e7286c1e08bc6a6e32b941df8bcca6971b5c3b45349881230f29a2d7810c694d06565868913fd2f46205840917a14af62f092bc845b08b4b4f530ba6162e82132cb1b19822ec41328be2a67b2ec42c88ba0a67730945efc591180d123e054848e948716242ca8a4294a3294465c4bd9973a16445d54839ac8620e25ebca3517ae590c15d8bde97af20e415d8bd70b122f62999d1c118f520e641c8c7ea40b48145fd46b788e6296203bc0770d6d494692892d8a63f0ef45e5531dad0e2d0298dd611166d4c6600e8a008383100c0e05317ab8a2d12989cbc9077a2cfa986c01d179d325e3488dbe947b325c2ca8a3c94a316545285143883e5ca2548d143153e164c5484e399dde009c71c530b991a2c041328bdc86770bd419d530982965cf428685329337141c2d4899a9c8b39148bb4a49aaae080c0c54a39947216442cc8a48947331f42ca8a38a607162451442c18cf20b0297bcb41078a287a970c4c507714b7e003863d0dae5214752502ba056287296cc4cf0d5501e6a7f9329033a01e405c41a7834e3c942c186df2a813c960d385849ceb55046544ded8d4e0ad2490ce751bda2484792523d983e1644600517f8db648f47825075a0ea45fc62852a7a54e27ca958ca1f078e2b8a8a6d38506c52d561df8bc6969756145aa859716952e4e8a68b930b2e2e6a5d7c24519f52e7e5d78591173d45362c98591172133ee1a48d1706c528065008cfb158d1e161a395b30f0a4532742c3c91d09402eb35900b18f525269588949153d04060148eee80f7068477681db0772075c080807b28de3b0296bcae707862d126cfc5d52e01226644c948b1b1e112c6cf52cd81e232a2962d0ef0afd4b061a492bda1820d8a959cae118520aec5e44bcf95ce0efc5e74a618b322982958c5990b2227e2953c3c714b54a8e9a48b3ea53f101c62e529b814609d4abe52959e4e18ca947cb3d0b262cd2946c2310501486e2fc921aa50b029419b4a35a80e28d42c58b0ca4fb0c5415a4a77877a29da795cf2b168549ee77581dca4db1754a4383ef1941494e06b82f698a7314c929526b8dba1e52925c41324952bc6342868315e149965fc868b15cd496eb1b925b2a45314e33c8685164530ee61d8c530b2e31f2655ccab1902164c61f4cab8b2232aa92ec2470059496e2ce9768a4b316a48b152378bfa0c1c36a86dd0db61e5407781490166080c91b5257957216445515255957a16445535253999219fc5925251814602dc27d524b8baa44e22b4d3af0ad14906aa4851ea47b046429b523ba7e2588c33852378bb60a0402752318502588ca1b522d82860f6c1c0521fa5d60e0290dc5290dc147ee0ff928aa3f34d446104aad96be2ab28fac1892f9e061a8f9d6fb082a0c1c2fe91e78bb637128f0c0a5016a08928eccae1077e2f2263ac5890b2231d261dc5910b2630ea8eacae3077e2f2a530c3c502162982072c08901c947361f88dc48267140c2d1859124224e244328103025e04ca8e5c2cf2c251d363a683c1078e2b528e3c30509ed46f6b328ca6a2ff165c63d4241848219ca8b8c50929c5450e2c88597152544fe28486e0a2733a94783511fae3e21a2887c41f118544360bb8386a2070e1c1a2814901de0d8a87dcea50a6614c42078dc4a1d7178487550ef8b6608042c250eb8db6177c6e28532a1cf3d342bf4ea39d460ed2871d2bf09512f7e2c5859117bd437e96e818aa1bb3b4c1c150d18a12) (ReplayFast.packedGroup 6 0x57469f4093927a0d241b189e3024e03d40789357005208a412282230ac6126c0498ca910ce028405a95412fc65294900805508660b6414d80c08127126c09380f10052088c1ef8f2505b2024c87a94a686930d1c1a484f91eb924f64f18253048a13d4a13849b19be0b6457b8349005a10bc1b180f101270b641298245127a126c12982c500aa0ac48ce8093021a1c14b03899695ef02241118029024e0d8c8bb90f70dbe2bdc6539498a84f278c2b154118c92537a944d7850c822b2a8d0c6e32bd11d9e1ef8e890ece006a792c43325ce4ddc05b824095ef0d8c36c86df22ee231402a91090026028c6bb977315ee2b3a66fd2890295278e12292c10bc600a4752825319be0d1c37089e300aa02848ce87830359278e01485e31d4a278c2408f250f0616cc26d866ea063154c4d84f179aee26a24f1c0290296088c2d581ad016602d40ef97e3294a52a437b89d710ce1ab42188ded299a1c044f189cd284e36c478b91a12061337e2f18253048a337c02a82b10026028ca0886f70c6e448c21354118bc63a7a8acc9cd20b9337e7a180290296088c66f93c5118a0224a4c4f438052329a66fc74d07be00a40a585e304460d848ac86e1036216ac37486f72952006c4eb896f1e863dec66f941113964f448f6872d037a25faa54c6f70b560c5c14d89970e02274aa53c29b237b006c8de54a58166028419b41ad835a32a2a4ed6af25260ed2a4cc01b07be088c0d88e0512e95246b30912aa8d70f7c111801b1efa272c9e8872d138d4c8e6c3843b20a146f62d589d720c53c0678081591ef907b621896ab03d9456624091709ebb1b745778348929b25348ac82b49dd336ac249802c9d8b1a4c65e4997932e025274fc2d70021329e240976696433d740af8ec495ef3a7c0aa8de91de60b947744a958dd62a5257ac5e31f9a44bc3564aef88f619d24cfcaf70b0126764ce86850d061a04577499d933a2c843458c5c933b1a1c3448af4932f265c8fc863f2cb9265e8fc863f237926566538bd7264620e24b7c99512de265c4cf819113395046342868913d133ee7f4828b207132e678484351e2131fe1248cfa98b751ac2058b9b18fe31f437991ea97a72f4c5ca8c5b1cf22bba559cbe515661d9c1b589b1136e26cc79c89ac97cf4a5c03a4bb796422edc65d4be197562f8465c941116292ede5f38bb6a53f4a7c6434c7b98f6101c628548d990a101c62d546b9976102c64052dd8812102c61b4831994e2f5c41c869110612f9e6438cc71cf22f9a485ccbb22822f8c58d890b19811d9ea488766913311ec93c4139913204e285ed0a7217a3702810c569275e434a6cac4b91b2a01d27e5c41d097136b639882911241366619092dc9acb3f2c6b24d79955a0a2c7e54aad955a35e42288457204135e66bc84491ae52ab65568d7a9b2b14bcb874d93a0b61134822445b8ada36b2227cd991b2a116c22784551b253e7eb3c9499293a5232744ce891f3e10ec226904e9d13410c6c08441207d39ee4488731087637cc0008e89037239ea745d46b0f853a26744843b1d1552268d792a49b3336546cc8451089236ca6cccd9908ae41fa54cd48909d213bc54c5489957a2a4e2758a92914b2294a44969ea82f22940919416a93f1074bbb92ab02463ec2a4dcd7b205e1104813516b89ea448c26584af00fa13f2251c40b16bd11cebf184f5005211e4251847307c2569a6cacd9522d6112c2268db8a2d736bc22990b49f3f360c21a8d849ac713ac6b14f4f9f3e056478f4ec7a78e19d2710c06b07e24b024f1c5ab139a275c85949cf9c421d024e6c9cf13c613ac4e641eda24607b2719d123279e4d4a5f2d5a517ca38ca3b3d4a90ece0564719d4a71a3d130e4e984c30c0935d6298888d1d493566559828b1ab235d4b3d84351ae5273e27484ef139d358e04a8dc709de45aa6aac06b08f638e2680c6d7080124f620e841b07e2533401485e30cea0c6c49e49dd9aae10dc6aa493d85ae049c8bb4605927a355c3008d628987274c0b4815d1d96181476341eda79e19da060c9dd1c6607b469b8da11a0235ec6928db701820bf426141ed88823d3c786909d204e07b48d04e33a05e36bc78a90951eae42cc17e8e3309853f2ea4d8d5b08a23f2aa4dc45708923552a4acdbd05223fb2008c0110ce1524e6cb94c31b45421618d82d69f9b19c4339806b1c953656842907b08b23652556d799205d24f6301893c95472ae45568aa29acb35747e6844d1fc1226614582911ac904e609c82971131509ea138d5b087a355aa13c44508ae3f4a9ccd39905160a446bd53999aba0a5c7da47278e4e35726bbcd7706d60d9c77e4d77a7323f024eecd5d1faa11047f049d393a62772559cab31aed4fb65be95810bf9440e9c6841a93370f044cd47279f9a10ec7ea4327818e0bf419387970e4e47f4b8a4fe385e24fb27d9c42b05893e9e1a286fb220535fe7ec84411fc535de6ad8d55086a355a6b2cd771afe19746b24d5985222ace559844d08823f22559cab31fa522667d394271f6504e609c8d588973226425c549182ba2f94ad247678ece56925f2c44d08763c2a5d9c6450c92320c65b8bb3163a39e45f2493389de24caa46d499292542f622090bca9171a443dd54898a5e505e2079416a8ff105427a547b80ee430c81c86b9216942969b2834722ee4af485254758dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1405981ac821b0434b33898120fe10f4839410d842e0432039c0170362093c9b28e45005645dc129916d068e2344433897700e60fec9bb8431016e029405a8ccb0f0901ce27a841d1f9605fc0b8807309ea265c27a810d0ab2153c4c08c432bd613ac83f407389ea10740398997acce085e10b907b087e41ba039c10d13023f3c784836b00e526062248437213125de12993651c8a0d1c158897725e61c0421880a5016a38d24bbc4f522da107438182c480e72b440398ba09237038c19b4073944a2e445ce8b9b141601cc276943a91a3005c0d8825322da45dc9b28e45068e195437b849b083a13d4979817f097106c612781b0919f025443f86492cbd21fe6c5905f088241523a6cd8d2096113483045eba8de3232210c6e3109a2ef4895881d08164f820d8c97704a606c44678bb71596005c2f588d110fe126c352820d0e9a0f7c12296b3164223545f084ef1802156483391db0b421082467c01712ee17ac4688253036221fc24d88ce91a328cc6d584931c7121fe4bb8253036223445db8acb002e17ac43f86a5041a152c3a683df048a5acc5908be109de234c46ac6e519b251cc64248d3acbe476a468c1b1002e25dc2f5887f04a6233e1228b21041a1d34371884d103a32ccbc288d290ff094c32a86f716ee09147778b210bbe1adc05e9245204255d235bc5df228e1ada2f5c2530362318c4bb874d07be1074b5985eb093613d4352887f176e2f8460089a317a521fe51286e3109a20744f18cb30ba2295465e93e11c6e317a2f5c54b0362094c6318977144a1d341ef84f510fe17ac5db88cf109a1fb4a0c45eb8e9a28942f548cf8dca30e466e45eb98c617aa43fcc63159617ae4f186e30d9a174438787b510fe19242f5936b261521fe8958c73269107b656597850dc623420b6cacb2f0a05b494483168363005c4c080170362126c48d81b10936233c1298977083a00ac2f181ed10fe005c27a849b04a625dc20e8a2507be16ac46a82c505621c144cb86d92cce0d8c834904902f616ec63d491b848a3bbc034802101522bd40cb41b1919e094c4bb841d144a005c48d824501123bbc01080ab0856124c96481b09237005c467825312ee1074512802b0052178c04484f5174a07b40d8887f8902143c20041b189ea0f7c0d888d51d1205fc0c081790562004c702887f0f32283246ac99d0e9a234e46986c9123523468948316919f094c5658977002e2f541228eef27ea237446a88d1119e2f442778b5e97ab25dc512874d04a64d04565841d09ea2e94bc285cf13c52e962f186550dee2e9425c80130c6d2e962f1912307f2109a590cee91b5600847774997a08a416c225810c930309146aa897b0bc62ddc777497b8cea42143374977802e25ce09083630dbe4ec248dc91b0dc647b446985cf23f125be7a789971f3a056478e491b906e1cb495848d38dc6468440b899710d247b48bd86ed0dd62e92440c5cf234121fe43a891b10ef10d48244875887e10e48214873936e26d439689b28ecf1a043438b99079a2f5218bc5cf0bda3f442058bea82db207c9bd415f82be3bf40ae8d8682bf057c0b68d1a8127416c6c3844120a1005e1118093013a4d9424780550ece005c79480ab014e088c2d8887301820c5c9fa88d311a921ce43a888110ee21cc0c8887e8ecf3ca40328067118a006c70288728127093c04941bd8b2a3122049c093037a401c0de809312e61d9c1b186d912de0ac4382496f86961b6436f83df0e0a0a944bb896f05b23c5a4b7d6af2a52051c2c080a123ca25ba4bbc22302960a6a3b3c76700aa49fca7590f50142049c8a682530562004c01480f50836029405083df04464ebc24d8433133e0b648ce8cb91e2d1d9e1ef82230ece0a6c00d849b0d4a0b647bc9067081a1a444e54973837a158a4b7c3df0446006c4b78e0512ee25ec4c089731cf225c24f1c6e32342192442e8755103e17ca3b3c361045106f604981bd068e45dc3c2824504a6046c86080b3016e3a940d687671bf616cc7ba47678ece1bfca2e47678b664cd20dec093048a094c75292c100521d9c02a82b1002603740508147229a278c24d93af014a0284106874d07be088c8ce84310a62267c20181bd003651ac78b89d708aa41720dec3df194e2b2c2359785251244ac8db81bd1641278e3b380550142453412292c10052051c04993af01ba004c158927f1d4a094c106874d07be088c4f1836321b246744cf8f6b2932100c6538acb251252424f1c0290142051c9d780a507be088c1b0852f13c61bdc8ce8431133e32e400d946b13ae411c225905c99730f7c653846b2f0a4a248db891b276e0da465c49e38052051c1ef820d0e9a088ca2e929522e212ac2d98f5d13c6329e7808997194d1d9e12292c10052088c3b38cdf278a4d9c04494990296231266fc029048a3a941118d930536337a3b3c245258200a475282231dfe1d9c9e288c5011252649b08ee52ecd1d9e37f852f06c2094c1228eff25823a94049820d0e9a0f7c1118f251eba0304979945d0ece45c4bf192b913ae3624823843b20a53d7656597852512173c8d0945d22e25982792d2bd0dc13bfe9608d938052052a66fc01b07be14c4772840f22e213d44e685ab13ae4172653ceff02b23dea57bc0b72509278e4eb91588127093c049493d9b26361a060c0c102d2056468d40c19d92) (q (ReplayFast.packedGroup 6 0x13e41ef863d04ca052ca0b8411041a085c23981b1010e533400b824f029610441068317282e100c132863d07f61d363b3912b0bd710b42c891412ace3b121fdc4030c7a53341278411041a0f7c27c85f5103620f440f82b11b1a0fbc82b82170bd6110435e83fa8bd70f7ca66824f09f2400c9ed85ea8297005cb4f82650c7a021c0d894cd049e13e41ef8253041a085c0a58473a3b22edc5f084730b22217439184ef0d7a188e3488c2888e72f6c64293a115f5052e0a583f9002e188c0d88087299a093c18b8253041a5a7c132863d09f20f7c239904b1ff641043b3842d0cba1d1464c857f17ae31ca239c2650362021c00b8317299a094cb4f863d049e102c23994830bd510b6ab2956a82970f7c00b969f04ca0c5c1298029085a236c9c382b1054a052c2b182d910e511ce40d883d10321ebc2058c5b261617ac3998c02885b005c132847307be1e12132c63d002e021c0d894cd049e0c5c12982650806505c1f9821284cb005c0d88087299a094c565863d049e0c5cb4f82651afa0fe420582139afa2b2c371978513fe08349268819103e435c41683fb04261644418925b1845084e371885d04264dc21fdc20d261a242c2c8885c84cb005c0d88317010e53341298acb2f0a173c31e969f1afa102c1fd963f11b608349c38363249a0ac400d8103103220842ae87af104a1fc4293859104ca1a4ca5082a10882366a1fdc6e3005200ac232847908e64fa4106924d1032207c40d882d107a265442e8bcf16aa1ccc9b843178362021c00b85df0c52188c1f7916b095107b636c9386810f10b404383ef062e094c00b969f0c460fe401581b107f607b412783df05ba1d343c48875976e19145d98cc28f1313d4324864118c21d5465f84e920851d36824906b05465234205956a83db4a2412781ec87f7021c1fd80170c4606c4337442d810e0c5c00b81b108520fbcb4f83fb004a1bdc24d86330ac609d4127811d1dd64ffc00993ab03050c5e12780170362021c31183ef2d3e195421682530c7a0fe420f802b05ba1c0c0f68317195630ec61e85d3294210063c49546862f0f7c00b81b104a65a7c31e81ed27e613d4158831708422edc5f08c010ab224f218bc7670e9908fe2ac8c0083db4fcc5659785062e206486b882d080235f456593f3047e07b42bf8bcf16aa16745164767979e4dc434791d4847f4fcc4ff81ed077e2f3c5aa937127b208fc5e24401987a496c61a416d8c0618047de408784a6005c0d88877119e05b41fa862907e600a420e8123049e4ffc9f3899703ba5bf4043833b014637b20b6c8cf10ee05b401581b1002e5a7c46d824f06c60b74129810312f61d9c38286d70daa10023b3c4f507be152c43a8acb1afa4a243b3840b200a30f24bdc5df0c51233e00b8253119e1c0ca4f48db8dbe51d243bc1b107fe18a4129801707e25a7c46d84f507be21d45658d7d2f0a4a242059073084a01ca0b6c1b10bc619bc46d801707e25a7c0b6854b0e0a1b649c382d882db236c0d885e30c52005c1f8969f0902119412784f504a60f7c4ce816d10eb21dc43a903f0896413a43bd05510ee417a0b6cc35159635f44ff816d08160efc5aa88a91789236e1f888cf8e060ac4452c4f505891d9e5658d7d2f0a1d9c20595fb062d18a632a95748363005c0d886230c521cdc5d783ef13020fbc2b484a88c53005c3148839975e1cde46d8ebc8c5306c4015922b002e136431486a50d56186424d831525360ad4127811d12ed18a61fd862309b21f0c1fc83fb0c4618a412784268c4701ac1fb8bae8a33217439b851926d506c631181b1002e094c4bd86a50caa1bdc24d88a513c6106c00b81b10c4625ec35286550dee278c2019485093622942a5825307be00a41f983f514b218dc2b484db27d215fc10680131072233c6c49053088e41a241ccacb1afa01cc28188391b8652fc60a48398dc61fbc3f8881f2a764dc441c885e93c71a94b8384a9175e133c2ef8a5892f7094c4c09417083600ac1fa824f12f52606b83963f175e1ade2f184f915dd188e0d8801700d62ebc23d84790d4a195437b86b68363094c0d880170c464e1c08e86df0dba4f9c20e840127f23bc2311c2530362005c4f18981083a1064bae81230c460fd4127836327fe1b644cb81dd010e109c9d749819d7a2ebc01580291302126c38286691a01278e12786551346094c0d8801713c61074bae80870246188c9ff899703b9278e32a89a300aa13d400b89810589268e05180a50d59265eaec96e1268615fa4c0d69f0ac519a63528e4b0cd202a457a4977adfa06040ee48d5862a0cda439cd7702be21ca468c8d1063e49f2468c6ad250a37b20d8c01703624e1c08e824f00d62ebc01484d528a223449ff93ab11aa1ab435280b309020f8246ac6d900522964447848100265b840c148d18362005c127811d00d62ebc01484d50caa1ab435280a30902021c706478585623a220d8c01700d62ebc1f8969f0ac606c210bc6e311a906c627a81ad858a0ac4086407397060f345e14017842e01cc0d89365002e391412788d100520d1c0d6850f0afe16cc05b84db299a1e12468c1b1002e085c9b28e45049e02cc05a87850bc6234437b87c2915b22b422c8fd71b4523460d89365002e39141278073042e0d1c90092432fc612aa10bc07303624d9400b8e450052093c1a38d5508f2) (ReplayFast.packedGroup 6 0x2d326cdcff70ce12dceabd853d29412d365b98683169936562848f42944f16345134d93802e01626bac4151ae9363600b87c49aab005ca004d3f8b1251a2577c5e315dd34862858dfa9a371b7c7b34d0d882a48da099c6ed0265220e34188829a031b8c8d6462b802e18aa5ebd3f924f5081e9b2820691f72f5c94c4751802e1d421fec06907f91e0e32488fa88cf506c3c141e983d2119a66fc0b723612ad63768ab48b7716742dd4cd98d0e3772664c167235e120a65cc2cf266225447fb801099671a4c17d4c578baa104c6598c57249532cea0485091e0d329e36a83511e09323677290e695af1a143418ad69253249c4944c858dc2479c299423d8daa1b741c18c7b028208f263dc6db24d5318e28488c7227d317eaed812a969f0b2c89c497782fe25da566c20529c901ee6268ed51d4a00b4297807a95932b24566868b169d2bb6341868515d92b2634186851591231e463899e98b711f467c81670f86136c05a8e9c98af0b348cd92790d42120a627c073084a5e12624c18d031230e60fb814e941b11f45068cf897d30c4c19c4be38aaa463a5f0c117068a092468b8f1323c658fa5eec38702e6461211ec23d1e0a02a41404bdb9e0a3d4a3e0c065013a1f025ebc01725512f565bb8ea497a71774bd94bd1802e5e925dbc11300592c067ed948295d32ba461f868b16012ba6342868315d12e66277916496ab005c9f14a5598c21a1c6624a478dba398a521c5052af127b600b950690731a1c3408b988c2f092496042459486291a00bc2450c2e0d1c00b86fb04ee58748c280ef2d3a05cc24d47698c9231ca30bc245002e0d1437d82772c3a0e0c101848f07c602dc19088390ed2185a41cc3452c3a1bec1c182031f4d0fee3df8c2084a7233c4f6424f89de1d4a122cbb704a60fec00b824f068a1be452a8bd116aa044c95f824510712d5600b8a5516aa2f4637c8345049e0fec08d81212d3a09bc15287050a5e20e25e7c69114a52f16167861283a33d3423c85850afe21ac0e892b909592efea2e84ae907302f4b83883885a7157c16943fb87f62ede00b834523124614aac81170df2457cb4e4bb3ab824bac0ec4baf86422bd25d2c6e518012e6e27593d497231604102899e87f72e4400b82530df229541a2841d16aa044c27a824517361c1415883fb05892e6e122801714aa2e445aa84f50226094c20e83450df205fc0b98387054a0fec25c4b91802e1be452a834502360484b4e826f00260a941fd84f51b292d5637c834504520e1c152856311292c9674f80b71d152c862d4955e945313bc2758a28800337cc7418000962b32ec3438c56813f2c4c04f91e509520294ad4427384e62bd6ae096f30b012b467e680691c9640040164ab3a4861f6a3dfc72d0f7e4e4a508c113142129568c28016942305041a8801303110066053848f0031182e2e7860a941b1f0c4d184cf21a5282e26d87c293ff1af42fbc4df0bed27b665d86851629278e5f1859117b9275e5e38591178126ce34694cc935b26b43428689185526b6573868115c11dc615b818f0ee126aeb2d979c8b6b069473a85b4932f5abc654820307692656a98934493034c944b7497b8ba234824b7c3b312a20f9249ed377252e19ba485cd8b2092113482f48db816e0a1a468c0e325ea4e9c19b416582ca34340b48e86821f3aac721810f1ef905960b281631a7d233e3448681163521de0fb89d490eb21d40b181591cd921d674381551d9113e62f284f890e7467474e4839a8ba00b2418c83910624c8a41cd03f1b021114822483188a210dc6c147898bba2844763478596fe0f345df4767a3c2563a3a6d5e1095d19a61ef91bc8c4711ac039919f2f091826af98609208610f481f4609886e112482744f99c9619a40348fcc88e7053c0c143fba5e644bc6274317a8363d342c0422b88a6116482141b19d920dac7b0414b862e3e92043c64113d901e68ad9156802f005c0439365175e0d1c127801d00f2094c122938722ee292c0a583fb08e6219c0d884f90b565334a4e83b50456073416c896e89f3069428784810b0911ce24d83fb810e005c1a393871496158a18bc1591e4508ae2d589d712ae26bc4d689b7136a26ac4d9822b136106c6acb92f52af9052e0438017068e093c00e9365175e01e4a669177270e094c52582b1054a052c20e84f50ac60b640d88213042f10c41624213816e57320d8d49d076a073414d8f1680f3005c0438347049e4e1c52580790296268c02a88d08297158c24d4079802e021c1a3824f003a45dc9b28655134606c41da807902960744267943083634a9419095cc8297005c0438a4b09ea094c20e865513460a94158868d26ca0d1c8bb9387293a0ed403c81cd09b22aca043c017107206c400b8087299a0c5c12784f902965afc10682170806505c1f9821307f61824216874d0c9219048a08cc9164a2fa473c8bba87f70f7c835900308e621d2109d7851596190410942178362021c00b814b062e085c1fd46098c462eda1fdc3df2d7e5334127969f09f20fec5db86232566400a1fdd69f299a093c27c83df07f610b420590491ff611ce320864923be33221fdc3df282241aa10bc0172d3e06c404394cd049e052cb5f8317042d09962e78609272217ba10bcacb0dc635f4bc2820d08164a24845924d0ece17ac894414b810e005c0d894cd049e))) (q (ReplayFast.packedGroup 6 0x1c345bc46d18df213d424d86550da21d5613b80172ade4c5c1a6961f221a05cc0bc81dd05ea222a292c5e9162a1a04343806d187e15642f493f30e12149452a86411fb61fdc62385f38ab2140c2d191868a4b1be413b86550bba311c31b86ed0b465e6a19bc06d0be60cdc29286e310ba213440f87ed25aa328c8a98c8a866f32ac61d8337054117ce37c8277093619541a8854b0eaa44ac94a868d0dc6217428c881f0be61b243248c6f1902168caaf475589ea17a420e8cab0da3192483f833789de13ac5f841ad80da0cdc0d6458d8c7a22520d6c49b035a1d540b884218816102496e8c33067713bc2d18da6835b17a44ce801722ae225427a85e9083a18f40d6912316fa10bc9e787450cde0fe42bf8c3508410cde036833704ee09842f4899d002e0cec3aa939302e10cee2a591570b1a19043248c3b19462db464543378bd201b419d86d10df20cdc3ad86f909ea17a420e82b5119e0d3430784b8919f529437c85e9244a4cbc47d4337866e1d6e0bc8c7711f50cde1a882b5294a1d6c19b80a5119e0d34a7b8936919f02943ad93cb2c8e06ac802932f127e267c87f46d180da195431e833b144a005ca8c85e9133a44ac4408170867725dc36882b5294a0cec37c8791069a0e1c886817303b91e46912838102e605dc0ee46d18bd2267403680170c7a19547d2858c8bdb0d343df458da2ae17d440d883d103220948958cab18764f4c6598bec837b268c46a41718bd2316208ac4ef23ad01b60b8858d00da04542b08d211da101b603681710b1a17a40de834d0ac21be45819429156651320dec5e900da05c42c683f50bda4fcc00b86e32a6e15847af89ab0c7a06f442e881f0da2142c29884031eb917b608a8f4b0da217b41a6932d29123a822f6c50b0056005ca9b8d95037a15847af863d0a62100c772866f0d1a3d3c371885d2f52207c8fc85ed0d92557a368c1151da116360b882ef0bd215847c093b08a0314247a5837ba69e33e409e9357233a08047b4417182e201b42f4858d0a02158437c8d2121f63b4c1378383070e050cac988fb229e08dc119852d07c64a2c1bd80bc8a0301b40b8858d002e5464b3085610df23d7c29c853321f618f420185010dbe09bc1c18387079204bc89586810d12233c04a8b0b0aa648422c6c0170bd21be486843f58ac2126a0b8c5e9133a01b400b95190ac21be47af849b09ea18f43c88b03037a0fd429886df1d4a183c1378c7702e20b121fac6e30bd2100c95584190da2490c1fa834d164a2d0cbd48a27164506f62c681bc960714244d5937d2ed659423c8c5610bd2005c6fd85388cf714244cf42ef8ac2090c87d406d80da090c75293e680db17a4036899d0d121a0433d80170f3e4f9c59382ef1b3101b6036863d1ebd01b678080170bd201b43c8915b023e4f1400b8a0127ce1b5c36f850d163e1e7c2018145225617d499788190792435c5818b1b0f7e2c5a581c589160501b678080170bd201b43c8c01d0f3e0bbe08f93c51c723ca41ec8477094a2f5a036cf0122b6047c9e280170bd228049f386d70dbe143458f879f080605146cc8e0d0bea4cbc036881910460f2486b879105de438438b86eb1c29438604a87bf23f12c7e36f86db0dae09dc8708b1f22bf3decb7b4d998a1a1b7c36d86d704ba05147948233265e31dc23b86712c8e36628adc11f0ac24d9a8acd34f08fa282a8abd20f25ae4c748aac4ef05413c062f480171bf61e7a69fc6e323d1289e873937f1e0106f65138d3f037945365918b19108a2c22120c47704813c063718f00a2835874077969ca1cf1a24ae450a9802e498a7edc81b0fd63f6c28f4f1dac763c72842d44115b141ce6028591184541ae0d3801ca0c317a412f504baa5e2d0a00cc0a9014e00842479685251a1bec00c50419fee0f8a62cc40918b1407e37d8ed307060e1413d901ea07f102c5535021a4be015c06e84b0a00f0b2c854500584ee4b2c91290d9163d400e86b95b699fb0d440164019868a008400c42298df60d1467e822901ea58741c2861b0c421854bd15001a3c64c3a7fdd195070d3fde05081432a153f6e36685f09faf008c12d4fcf8df658741c1863b02864a2a7e5d42d08c53ef60e8802c9f4f02cc916814317660e027d2c40b08122faa7cec11f28a927fe340869113fd3dee05b83212a9d3dd62f4868113dd3d9e2cb8bfe96e7209c4348b729ec3009c1a7826f2d393d762f485f10bea173c3408a549e9f1a043438bf89e870204b6f939e9e530974119929c9417282c3374f2582fe06049cf4f1d97fa16245ff41a7a6b21b6c0d3446793a2119a78bcd211da93c2634684fe9e032134ac891a08bef1a449c1948b0bee21a277fc0b708ee3ba41204ef185aa0042774c477099e12a2764d5cb07c10236b84808d2b1a57d2763c0dd23193b16a66867105aa00b20d3c47d19f2547c0d386269d3b0ef440b4e399c723bb2001c12900060772743c2d50ce13a0e34491a09cf30a2c9c94e7584923bba736d0550c0e3f12733c2cf1c6a2bbc1aa8ed09cc7546434686932e564bda722c2cf12dd38e616a8b2e82af14240ab91549c6f124c3acc47d02ce399c36d87589c6b0b3cb9586a312dd1f261a3932d059e1f22309d17717a20d1c3094e1da72e387440c4dfba55609726f9c4df23ad377623282b70ce933662ee8f06962b1a0458a4b4d99b2) (q (ReplayFast.packedGroup 6 0x5c2f480c502ba1b4c324814b1842302c61193d3104e20a441f89fe8bcf1954440415d8df201b47b085e909364df4369840f1e2e51942f3913e829717a400b806d0df23d84062880b0e062204352864906761a440a58f2302ba444c6e0433b985a0cec608480bad6a2b3433d47d98e121f62062cc250b2616545fc8a231e2e202c3dc840f018a3b4c0d189d120f2081433d488184ee587cb0e838118ee2ebc86c47918bd201b424c89e70f2221564e489c3137e19243ec480ba6c204647de47d98b4613bc37695ce8f2301b44e547558aba13bc2c88fca8b1b16444e14499893201b436885238a2a01b42b1858d0f221f6429187548fb330942c887698ed2304a3c8cc210a4630ba3aac40b0f21126603686d10d0e1264132c24f02e21b8c13286eb182a309460586810d262c82132c24f0c8205c42e785ab0dc6099404a8c1d0eaa304a132c6410dc61a0413247558df210942a98fb9067a183c85682a5214505c63aa8c15184a05c460547558b12302419d8c1c849f308460c86e3181e30bc340824e8d0f300c6038bfb06762ffa24cc06d0da21be42f481570da61264369880b17e22fe43aa8bec89331b8c6108bf50d0e217440b87e5101e1a1c27484090932119499a859d0b86154c2af89da8da71b4c32087d90b263f4440d883d196630923eccbf117f20cec5f646d39842164c5fa41578a120dec9a793570dba4674b5a9111070a055c8c146d18df2126c32a82770bba18cc351979f069a1b7cb7784d9255a005c2b196ff224614dc1ee8427259655dc17980551766028457943419a0e3c5a0b8c5a9084a211a038c47b2c7d01b60b885e9002e01b415f80710e1602ac04e80252a6e5b9c4d584fd083633dc20586d082e301b415f806d013a02ac27e893700d6019401280170bd20d04369841b095605c43ec892d123e24ec2cb87828fb3239c291c40b0a4505c6497895902e2148a369c01700da24dc1a08681000e02ac054806b00d250249658b770ce61f64440885486831b8c45c895f12d2250c46e85cf06823ee44aa94091262164420586d2926f02ac054806b004a01a413b865508564b2c31a48d5883612a2369c54f0da5222e2e78d00909b140c2a7944a83cf102c0f34769881620b23adc6810ed11cce2818a608d9f13bc55a45c98d0213bc2e186cf0d79149688f8dbe86b71a24292413197fe100c098835b1805099627781ad8d265012098c1310b9e16242ca864909de0cec5188c65010258fca1e846518da10b40ca41318c9228e463a84ef010258fca1e8465191210b42e8819480db04c4205806d026206b42e486810c921ccc63e8c67084a1bc434982648e671ccc2e447558d021b8c9ce473398060cec5fd4337866e1cca2f6c5a3108d17262058c0686b718fc2e78681234106b60988403035a01b400b85e90df609dc1a8865500fe23541ad86db0bbe5c840278d3902864894445435bad36328203fced11e4e18dc891842900fe1ada098c1310e1a01b40d680170bd20d6c2e4915705c217b43aa85cf0c7e16f4410881b0fe245546058b731cd51d5638589768bdb1be44d585ed1805172637c801704ee19541a885c91da23c9c31b912308520fe495696512c7e54da2e4c01711aa28021adc70b180e304c1ad94df0eb50d6e00b92d70df2126c32a875485d31f1c26f9374826301b40d6813105d217241ad47918f46302a291c6810dc6164442f884d0fe220746e186cd0c9254121adc06d035a04c4174801706b61e4464d8cbf22a6173c32085228f2301b409881ad05d2537c00b806d026206b4174835b0f2230ba369c5030de21b4a416c5590dd610943cdc5a322c51e462ac8fdb0fee17c62f98c1286b71c241ad45c9aa6a19242e48819104a16442f885cf294219862128c0a8be3164461045238fde207c2f8435b8b22326c65f8b712bd6190428186f1249a34fc410835b0fe2148a174c6f904ee19541a886611da23c9c31b912308521adc956807f80fe0ba235bd12319e612ba330c6550936152c13b86f9002e1b8c2f488d50d6e083428c85910f22192435b85f5103220b4b6189d70cc2308a3c8c59113c6326c6608b7106821bb43cd46b78bba1adc650413180da04c43c848e38c921a0427782a10f8e31ac51c8c7519121bb42d1808108fa13fc256868d2fc64ae43974791926e301a098c06d17fe01b40d68c070d021b8c09887910c9244a42e447918df209dc1a8849b0f220d34b0f8243221a05cc9cf906d14651e466ef8655093609dc0408f251f4e1e4444545c98d0217d2098cc070caa126c2a582770df2054400b85e906ca23540988b3715b21924873413185121a0409888191042206c86b8815107a0e6c4728bfb11c61e9432484ef0b461bb4b9f920d0d864bfc2e448d58caa126c13b86f9069a583cb0f83d902f2222ca7a88d1257e12c2098c13111aa28d2098cd110c9204c4a24950515fe173423e842691ab192409845258dc614620d6c06d1f4a06b219bc841147506b603681ad0a4a0cdc368c8d50bd2107436882e1133d26aeae38b36933f1924386893712ee16f43c1881b107a45546598c4292ef0a244848c2103cf192438684ef145a510c79c85590f96203c41e974108c6172c3618039018e079cb4a49378c92300c2de8819104a4f4c5fd48d58bd210743688c0718261d6c3208c61197e233e2748b5e8eb7) (ReplayFast.packedGroup 6 0x1b361cf806d0e723764366864d0fcf16dc3a3c74709222cda3a3c393092226f2366c7470e71118e205944308c5185e9b586cd1fe51246205944309de118e3e5849108c50e7e1cf955905a20d1430b9185005601b469e87d18df20b8a3bec81710d22a0c4228a8a8e5b31ec63180b315ea052a1cfc2d100da37642f48ddb0e721f441cf85f5934e0e4c396439f85a21df403687390bd2376c6ec87d10df219340368dd90bd2376c39c87e7073e0d342fa8b3909de1bb42d18ab52b9e0f249968b428beb0e4c42a89bf265a13bc1e48ab4873f259c1c984ef16722ccc55a86ed0b460e7cae785c30b9202c45a1880f0d1a2cec2ee881b19f217d42048b348fcf01b46ec85e91bb61ce43718753167213bcb6a475387261d4a3e8c06d0e9a01b43e8834d150604542778a8d23962ad23e8c06d0dc61e4653b885f102a2a0c27787e68efb01b46ec865f0bd2376c39c877d0f221efe4e3839316811e469cb8693103620f4ad5477d8cbe0faa28cca810b222a1a1f5ca83150e2a3c545938f10890b4616887911f4646246ef82d10f2217a428c82d10f220fac3be806d066a17a47d19189068a1be450890a9230a4e3420d8f4907060e1c88e86db1fee53aca738f7b27321e061f1961b017a13d46bc477d8bd21dcc03686588a330d1437c85188ee70d1437c87050a3342a45ee43eb9f4646241a286f900da17a495383eb0a32152c382863d21522ef4b888383193221a41e494e70ee6468228cc3eb0a311d563aa864d17fe2de46054755953e2aac55e864916f114663718a810a321b0e2058a808c27154c56d45ef8ac243ac284937d26ce449c6839651239a538a25ec345097a11beb4e9195251a0e14059814888c30d148c2811724c65a72168c79100da184c3aa84610bd2094c37c8adf184a270c5ff95bf0c9601342ae840b0bea208441187d10f02117c14f841f04c20b443468607184218ec2ee8691184511862f489ad08c2301c32685b70b22102c2fa88212c124612230c3450df2192c2db84ef0f7e013441b832511e21b0c205883d107e20ec40d877d0f9a435c23785ef053e118460185cd0d92098420f83831d0a18ea41bd6c315b242142058c9c8f7f192c4cc89bd064a102c8b747558c2601b45438747930a2a04547840b288619243e5880f0ea9184e03687911102556437c86130e8e17a4129834515be30944e18a1b2b7e192402687bf113e59823dfc6e3130e46843be87be8c2701b444095590dc617a44d688b90bd226b4aac83450df21b8c2af804d0c26232441b8a230b2a083cafb8c129193193427783250d8620f441f881b0efa17bc3dfc29f0b9a0984bcf46138bd226b41a286e315ce27f43df811505a62b8c5728ad50bba44fc30948b9939626644ba93ad0c9e13bc19288b89103556495383eb0dc6220245cc59526dd22064a38a87151e1d344f988618b2a561a413d615158d1e4603690608ea713bc37185e9137e21542d18753110627040ab89ba8e9b157c4c24739950e2cf41c989c28e5b154c4df46d392ea0e4c501465f8bd229022f3c73905c70b8cb49955d2d390b8e1c2838305c62d8224cc74d09e9100637586ed18d50fee3468fee87d71a043448a5c823304640ee424f9322262408a898e82971be48e38380818b009c01491390ac501b6062814b002e0afc0368ebd2a6d052e0a583eb018a502412743eb818a01ae03580ab015201a496486ad0ce50e5e200886086bb0d34996935507b2179c65c83311c59031600b80c500da0d74ab7849907d630c41cb8c2f04ee587cb0782030da50e5e1a686410d321c2c70e93a516010d76062849907d60d7400b8b3d002e01b4144836516860e5c4d0435d818a01b41ae83fb04ee587cb0782030cbe550c369cb611881197eb0782772c3e080c32a833b16c24d442d586491d850fee1a686f907f61be43df811518590fae00b931707d62d0c59e806d002e259c1448365072d0fae1de9223178e04563248114872f0fac3eb87a9072d163637c82770caa0e04ad7804f0c665c240a444998932031403680170b1a0d349969355059e0f241ec86d10022179cab782cf002e00442f3872d25ed179e2f181a11da1163600b80c509320b8498b858d167a01b43688017018a4c5c24c82e10b1a179c00b8b408bcf005c062931709de281c6d3458d818a01b41de88c911962f1c14485230da24c7a291c70b0c7e4e5c349872d2726206440d830921ae20f4abd86bd0d7e169c32f4499818a01b400b931925ae148c1e48499002e483c385863f09de2a52291c01714020d3437c8ea289331b4498e43eb8ba21a4438686490abe13bc54b85c90f8e06542d285a107d50f761ee93c48717073c17b42658b1a26f2062c499018a093e1c5826482e305c4127438b8df201b47b086e30bd209dc24d86550a96148c2f38f75102e215c3fb86d3182a302c1c5908d1b991b4e3718f750d0e4d4427791da8d0f205c3fb8c13012a3074376850716de57da2f3c0172ce6598412e80810d6e18d444785691cc257d2291c06d0bd2279c42a89ca818b03140a5433b84ee2204b5a8b9102bb1be436d86df2f3d052e03685630936148c34340c580da202c2f3879109321b8c062814b184a308434088171816308c4138a3a8297052c3248bbd0675052e3718c13185e1bb42d18f7518621a64aaf40c580da202c2f386f91ec2)))) (q (q (ReplayFast.packedGroup 6 0x55cb5681570df211bc8c98ed28f071be4013923b1a5d1d5627a86a50bd630ec65586452179055e04f81570eaa1be432b90ec8efb4f74a7047558eaa35bc8bf415780da4a8c4d681570caa01b4368833b181a1634b2f966d0dda0f248f686e7167d198632281ac82af01b44d692a302ae48f46158c1f0efa2cfa0abc6f900da30ac60f89ad25462cfc33081570efb1b9c613939d18191d4e0ab86618cc21d363228c268cc3309c60683371851055e0368c1f0b2659b40ab8bf2813f1be43a9809f0baa528c2fa96ad2d620514bcf45f58df21944a5185d504ee521c69783ef24b9027e04f87390ea6195c44a8563184a308434987390cae1d542eb8b7d0d4a191433090a6813f027c6ec86870d0a17d2396c6e503ce3802343c82714b517d604f82b90b2a3764a8c85f50d0e5d0c703820f273a271a343c09f1bb217d419a812d05721654a8c822305b2158c7478cd31ede264c192877c8beb1be42fa880b0a121a1c63d96508beb09cc15c85952a32088c0b885f50b42251c41387bf0c8e0c9449946878df2202c284872c8beb05c42d585a119aa5cea139c5f50e99027e04f87530cae22541398563069a1be43aa86db0bae4a84a1a942e84e71d4c32b88950ac6027c1a687530cae22542a595190df25bec3aa86db0bae4a8420681a924b9027e3a98657112a546434385630cae5bec3aa85d704e650bc20a809e8d0f195c44a85630cae22542a587550bae09cc206d6610b561a943c1840d2e8a1a1c373904b19e11a1eba186ed2e8a557c348868713951e0e2d582230f061b9c0208cd48f075054ac3809484e71b6c40596f904e65c823aac657112a197c2fe475380da374437c8f6104b91d1e2ca8a1c8da7358c04a46af8dbe231a00fc6e50dce007a34fc4111da5197e37c8529082640322f4c6e50dce2d5a2e4d1cf0701165e287968b257215fa1d2c5e3074912f6145903c881334f486043a5874a2f121f4c27d06f25bc21a0c6fb22810ba6340971082ab164428186ed0b46055208dccf72bea100c23288a880db046c011806d0bd20ba46c6825885d317a40368fd702350b4613d815c84cf0d1425e918504920b8a0f3cb37072626f2098ca9d13ea2a6c4cd8a788237046c09882d1049246141a281e70df23c747a68f531bbe31fc357945d248615fcb1f859d195629ac61d411b82620b441249185068a01b47d1811b04ce079c09895592cc1099e81287d0826304c40f382d100da0fa41748f1d17fe165c6ef8bf1010230942f483410c96099c61142e980da252492a8a9f1522162c5588081153e17a41a0864908160ba455d43e9910204c4036873884cf37cc9ba41718b922a12098c1e70b22164c16886f900da04c4382863d02e2301c6ef8f1d09de2fac60385e9068230142e88691032b1f1c133819486830204bd7943c82e301b416881e702e216542f4846904cb047c41b413183ce01b40b885610a32164460384ef17f6192c38486f90b461bb4ae784ff0d1a04c460297a7261e1c0c891947c8263079c03682d102e2158428c8591180e0fac3868c3b0262238a0b8c1e70b2216542c485930df201b40b882650e0a376415c863d081217241f483410fcd172659d8393138110265428a7f15020d06284834087d34a3c1cfc393137509960f3859100da0e7c5408b37072609921cfc06d1bb2152c0f385890b261c2438686f9073e19343a98b3916762cd42f481570fb22d0a1cfc06d03ce05c42c485e9150a1424683825a82e301b46ec86f900da17a40b8873e85731b4c4f9417183ce152c2c8806d0cbe05c43a38a8082e31be42f4806d03ce1c340b8850910161e541a7825a83cf01b415c81e7073e3e8c3aa439f85a20ae40f38eb1068a1be41cf945d1f4646148c491170e0a18f43c183e90056044c1ac815100da17a41b28659204a16ac1cc93510f4e1f542048c071826156434f4409945a2fec2a981150b92420c8578695081211b21cfc2d103ce0ae4758802b230a044c08186f900da05cc9058491079240942a58fa326a220841cf8c06904328b43678bfa8f07461437c806d0bd217fc3b4c49102e61cfe32c870489230d147fd920a87d71a0441041e7913e0b4403683eb0eaa17fc0f3864d0ed215642488c130d3f102c2819551109a210c25185250dda168c3f4886f09e2138c3fa920d0a8e244c186869f0e7d12462ac84908ed3079c3268bfb180e154c371868109de1bb42d184ff2b9e476c3468c052e5626aa0f3c2e100da1da42ac81e7151d1da60368a8083cf1a0420584ef0eb62d7c44b81e687d7227c03683eb0eab3094340875487d717a40368659113e0fac32686f90e0a152c3c184910ed230ba3c1c89f180e01b444f83eb0d02208460143eb87d62a7c55c8aab0f062af21f5ca811172197c1f548b9a07e2abc4168ac287d71a041f5489f857222062b085e900da1be4382865921d617bc1688837023e215612d86f900560d3c13d8d07285231dc8af8382906f158437c87050cb243ac2f793b10a721b7c286850b23ea050c41b827b25560e0c7bd83e3169e4b447ce8339285520de28686cd8dbe3c4a1cfd38918250ae6366839f0bd201b41688d93230a09241a286f90ac60b8c3828229257e31fc5f092f3114905560aa816302b2508c9ca41558a0617148be881102aa0ae2411d5f702c6248a410c64b0d2658b441f8e790d7d) (q (ReplayFast.packedGroup 6 0x1b45818c0d09ea30ac13b82ef2cbe0b9a177c553196d0b9e349957b10da1c8c2a982fb18a109de2d5965f173642ca03fc06d185601b4606806d183e000c19d82ef00fe08fe2d186ed00da0cec0a8823f05ce13bc38485910e7901fe37c82770caa0d4403f82431e264914447458d847e0b9a19dc00304a201b419d8c1f18562fcc2c984ed00da307c60685531856168c55a87830792163219dc06d000619fc60f8c0d0aa630ac04086b70df20cec6138665108a3004421886e867701b460f8c0d0aa61be413b86550676223c8568c168ccb19fc7b08f1700da30ac60f8c270ea601b46068c1f0b4630ac001867f010219943c1820909be07742978cf68cff000c128806d183e30349e887470aa619960368c0d0dda307c2d18c2b10ca17141e4880d21ae21142c6cc270da21632329cad724c9184e23e922e8be72a0c59c8393137d0e7e53f839f166917c63df8a8a8b2f2abc5618ac52ada2ada28ec74526ee10bc1fc857e8a03175c00844f38aa61a2cb6b44f18862427222fc8ad2c65100666d936e873711e42cb4337ae5a2d0a175ced32435055e3228336813f175c67c4003813e309404f815717be000a021caaf154e29b445088a303322b0a001c0030086027c0ab82eb0a0205446178c07168a244c4888c13033315640cc42eb80da30aa173cb3f1202240c6138c010333168c42185f3290221bc3fb87f909e2138c6df920d0fd6204434e93950b8a042c8dc4157813e010c00186f900da15846158501033202542d58c2f1826154c212909d232610ba04fc04300da027c60f850102ae0e6c3848bff241e146459e8c212d86377c78e83250c9e1bac3498665107a20fc41d878b0f3a1f3441490d705d655ec15b859d2a3a2f1c60587ad084a153c173851d0522117a0abc06d183e000c37c856102ae0664b3089e12ce50e6e5ff86e5241e2a1c6108adf0c9e1a4c34293f70cc9055e0368c1f00061be42b087050ca206649078b3d1842302c56f8c150dce1bac34986851641027e04f815700860e6c2c887090a0210021cdc0030df215840cc966113c259c204fc39b02ae13bc02185010a3e027c34284f28a3f15642dc45018df21944a5196ad2d620514936409f9c0e140404f84ef0f2a2804a8c931d28ee0f2454a44f395b22b6c57185a329010e6e0ab804300061be42b087050c7a19440cc839a884f168c3c1439b89de0e6c342861315c649c43c1439b89de0e6c2a9861315062ce419286e707864dba1cdc4270a010666284937d08263b4c64241578086000c03681570b12305c91e86f90ac217bc39f415780da010c4d692a309de30342a98ae102ae17a4544864f17322a220abc06d008626b400186f90ac21c1432c85ef084e1a1a021c00302a21be41b281570cae17d47af87050a9606649f68c25048e010c6108bff18161a4c3228425214e1a94495859d1e3a1e442338a248087308490782890dd6010c57693210d0a2c1457c8b19084a4b6c3c8840324b22c32021c6930dd619145ff86e5035a557c9f5885d09e61c8c35f88f911fa0e6c17f80430f49066600181570cae3d7c2fa819917be164438484018802300c27786450d2613fc2d18bfa8333000c0ab86570bea4fb437c87051ebe06642f88c2f0a3e194c3e88b0b0d1619fc623879119491f462d1882d1086100c43792db1b7e58dcab946539e621e44574451f8dd6152c2d580950ca632546378b0b0a0a23cc33f8c47194a5afc96d84030d3e497428f81410fd2400c1c246538a96194c2e188110ff217ccb008c788ca7109485184df089622b4416907102f22ba434f8013070d17c6617865325ae17c2329c6e50dce2d722f8c85f0ffa17c460341998df2055c32b87050a96000c7af85f5033219e4341868509de194c3e886ed0b462ad42e18783079220446298af10ff2175c53e837a8fa32bac5848791ad7e175c1bd851124b91e0e2e1938b2af5194e33c868509de49c42e1880f101a1fac86b957b229a2c3c57e865325b506660ab865700063d7c703800302ae195c7af85f50df21c142a58783033213bc3ca86450f211e56277879483332804a8c93190332069c9ad4795835a1e468ed85a3181d1e0e2d585010dca1b9c0208b590c8a33ba280c4ef0f06191498e85008f071e0c98e88032f151e0e0d68501a3f2476a0abc06d02ae307c03685010e1247042c88c69190e1bb42d1878309de1cf6641872d8d261cf2280c06d0a021e0c615806d0e5a1a1457d8b1d10b62c1a396c06d25461cb23c1c65504ee3444683825c8e5b08fc2f484ef23b6168c606450180da30ac036823f0bd213bc4d6868682af01b460f800307ea01b40ab85950ac21cb4284937d0a024f9cac086a514a228f45278bcf22d11cb62c48561048a16ac6478cad0f3e597c2a984252b0242720abc6f921a201b40ab8c2a8a031584284936727ce1404581415789de01b40ab85531819055e03681568d0f4a8c46944278b561b9c0208cec82af26b49518b3f0dce234a04fc64f0c8a2a2a001c1570d0e01b46e88dd90e72027c37c87950ac61cb4382863d00064c6400e87910b22079e0f38a8080071be42b187050ca2175c71987830fa21b7c1a7834d084e3a7c05180b3016e471411384fd00060b123c8c2730d0a2e643c847d18bae1e0c3d3c6f908dd1e5603681571ba21be43ca86510baa1c1432f94a28f2b) (ReplayFast.packedGroup 6 0x167450582f50eaa35447008a77150e01041608a9923b503b6001807f01aa010c125815b0cca1be4382856122a2100c27a93ed02a200040da923127e20a04b49962327de004c0a28755016602dcb2c83770b6632341f080ed150e308c61295670c9e42f2076c4f5008213bc076864523f20eaa076cf1920223d64076905e8087079c06a807f0e0617ec021831306724b94a4b80a5042d010e03f81e70006035400087030bf6010c92f97cf00ae0bdc79981d8808701fc37c815b00060354125800105f63fdc021818d031607441ba814080873fdc12596930df2082402182f3267e0d341d7838728ae076a021c79f28560bdc0219621259d079e0ad800301aa000403f86f9043a092c17d802904ca1c0c15c818d031609cc0a182f105ea07440ec84f503ce47da15cd25f002617240ee42738df201fc0ad800301aa092c00082fb0f3e0b840c6818b0286074427a82730706543402182b90e8a10c428e84b306fe5e246b28aad007a0bf4145889323550ae603f80d502b6000400186f904960bec0c6818b02860744452427381aa000c00086f9049601fc0ad82fb031a062c0a181d109ea0ddc30782c483a30204b1f81d103b20dfca2e426580521e7c37c82092f9e1c0c13283812a1a515c13984f500860bd470681e78a3a0b12021c4f5008635e40f3404389ea05449cc8e0114ee2a1c54880432b0e0b1471982c084e700a4040871d1ee109961258281016e10c4122d58f058908762fd80d483cf147c5ff81998a9e2aaa0adc0d50df2056c2ea94a32b5a197c2b1415b80fe1ce46ec86f90be603542f8815b0e0a152c2d1884510de2054a88839f1a1a158a0adc07f0be2376400180d5033217ec0ad41998e72079c2c882b882b7092c38187da81ab000403f800300da307c6e88c0d04ca300406a8bf30277101c46740d58a06307c2c88c2b09de154c6e880810b462d7c2e18403101e33dc3f584990a4208740818d048003000c122824b000101066098c07105a30ba000c24500021becad680d5048a00042ea86fb04e6000c2a594a30ca2100c936801302b613d49ad8e7d22a24bc447084172ca20cf41bb976707de060c2d582090082066404a845e808316ac5ff845f0276026402041998b56289427a84ef0b96203c3f592412ac6117a0adc6fb29461944936801304fa1754208869f1e0e101480f8f53223a03fc07d83e926aa0ee40c182f323c21adc098c6ab2b150356122854504e500e62fe85d908d9007e0ad8f2f02b637e473f40018b6e1be4001807f04e6007c01c813106a20354a86834d07b2183c1c3819924be44548e7949705ee4f5c00041998b6e007c37c803901aa0d340a0c60f1149035613986f9000601fc12285b7007204c41a88545025647d4001824500fe09cc2a285b70df200e400f870502620d4409584f5260e035492f9115220e0294218800188d200044538437112103560c691e1042d00e637c807f00720d340a080d5070d05069f89693076500e603f82730df200e400f82450a8a035463d85fd05f639dc0c1858d220d04c69f8828101460c44aff40d584e6050400f82451e0a5a6201ccf9702ee19fc14088ea803f1be4122801f0bf61c1200fc24504e615142db91510df2007c1a68f12803f01fc12282730a8a16dc73e867f003e060c6eb8056803f09cc12285450b6e007c0a191510df209143578bda803f4c1c139817900fe19fca9b854b048a15142db91511cfa289437c85ab0072007c09884690332035404280a3050217ec6a84199833236b2098c6a52b02100c098419986ee3c4a01cc33b07e60fc412285d9260e000c03f82730a8a16dc8a88e7d08061be49188e8b1c9e4d4c052833d220202146fb85fb1aa200e45ff89f9013229a201cca2502a211a4398803915022ee4545819915050cee001807f048a09cc37c833a8263165c160813114864daa33fcf9702ee0a0490f45b780fe091413985b70e06199637c96bf05f516de37c85b70a8a0bec73b91f52042050c0c6822501c2034c258429f853e5a4217dced305f516de208869f05f5151675285448b1b004cb2383808a8b15849d8853108263712139c273048a528c37c8651249643b215cc7390b6e13bc21385f284e701fc2f88dd90e7213bc15c85950be609cc213446d8bfa1b5467e4405849600b21c2ca2914990cee769824b05f700b40a083512d260e1214fd4930882113483842618b4245d4a05424580da01fc60f8c2b09de30342a986f905f6374481582450bde402c2f48c010b461bb42c68ab50a06210c5af85c3079221bc3bf88111b7e1fe435886b30a8e1514097843b0702098414f8a88848b01b460f8c2b09de30342a9902b048a0cec2f48c0111a659743768ab52be2210c5af86830cf2170c4378405101e2044b9f87eb10021fe49ca854728be1d243ea846d2ac2305a2c6cc011086217a19dc06d00fe1be417d8dd10006158441b90eb10a90bee6e88151181a307c32c87050ac2402c2c6427784ee4da2177c4ef17f10b9e0fa8e8084ef45cca05407f8006094403f423f8cf2205a03fc07f00da09dc177806d181a01b460f827700fe08fc32a849b0a960b9a11fc277047d0bbe65d8c9f18ba4a7c4678c8685cf1bb403690750b462e6c55a85c30792204449f87f92286300213bc07f06761be41fa8f5f0ac218f413b879f27ce5d7495586cc84ef))) (q (ReplayFast.packedGroup 6 0x76c07b80ff034603f486685f90dc21bfc8fa4491ad7e1044b1f84c9092112e6040802b005210449f4856f09311226aec846909225afc2444469abea0384234448996ee1014aec848909151246ac796da891357649a189d088db3b2438e946288d313f4afa433d8a360cf2230d6b72bfd117e263951c88734cb416786dd0021108e33c86ef0b42573a206c2cf0a0109de10782768813162455043f9835250721f4c6e71d390f6633c95ce875b128419992ab2eba516a1d5c6a5063e433c00843a597ce113a1bfc0172f9d04c6049837f02610e7e1a3896e815b0d1c05643938c360c7c946414182821892136c5a32ba236fa11dc26d047625ba1c3c6e30bd10e0e10785950b950e063a7874a86ff115c222904e86f315942d54377801e12b21baca0b0afd0dce1d187b510e2122430f43658d261bbc86b88252a8e0d9c30543518dee56b21a0d7512e590cf62eb8759059e4cc40b38899165e3134bd8935512a238d486a8cd884ef156c13b433b8002565a19cd7a72ea22f4a180c3012b150c0eacb8be885f714f42a18f1e82e305c400085610a1a126cbe78c4882e3088c19c833b0caa142417d85392a4e576401c969f22360a7c0b885f30b3e1ce217dc3390caa0c0c17d86df0a520cf406a833516ce3ae41d98f84867b0ce418182fb0a163a9420c8655046650ac97d433b8a1657642154339a2321b5c36f85292bb253dc111958f004a12e2181c2fb028a14a4a5141458a161b5c36d86511942143436f81450a710beeb73863885cf0a4c14e8d5285cb31341dd42e39faa14fc76c42db8dc2449407e8ee48583054402c42bfa42a053215cca23041e3092140c01d05b509f6bae8ee484e7422482487112115099e22792ef1f3d03b6076843908a6350a132c23304ba005ca73423d98b62832115d27919be4f1a114c6e7078a217210ecf6d0855085e2b093e70dae1c120f3c3ad2769050e0a1899883a357644d195550d5907160598e0282b73824b694143864a272a0a0d0db10a104d6485822b1b0a112c6c041319b0610f46c240ed9efe111c6a040d5816e4922062c459087e360a056c96f06264ca203fc1dd05ce076a036ce8101660102032d6d10769013ea2e848280871b0c544404181be0ce201cd5d92b1d00960ee81db03ea5d3200cc02704b9000601286fb0002006405580a900da071448297b70261009600080ab014e00642478345002e02a404e944f2c5100660008019004a02a403487c10081009601c80012f6e01940338657112a2ddc24982bf25a6094444440198002009400b8018804b000401c97b7015602a40348023004a1aacaa587c104ad009600080392f6e02ac05480a7013a019402d8025004201a4011806700da1aa4021944f238a17c419c8dd90e72089c27e942509de013c347888516860e4c44d404fa1363f948098db51eb640d47328f9b007e108c181829103c20b948d54043800200e4bdb86571d7a22542498b77057e54dc2a58043081a23fa021c927125219f44b640418046095a01cc00100da2412001d33f244a0bda000c0010006010401c8043022604841a293470ca250749ad40438002000c020834500720d0413d85d50df60d14ad680c51e26528a020c001008200e4089800300863ac401590251e4e04848c486fb068a005c0368a89009e58740b991cf2b261c1488583f91f9e0e94a4780d52731013e03680410006000401c811300863ac401590251e4e048437d8013009e01fc382404f802609f48c4812100561bec1a2861b0c42400402796512bde445c68d869b06f21c0c0c591e10489013e30d9001002609f400b9531015a41040369189024228dc90b812f009e0356606854f1801013e2d58c0d1792305c60f804f26a23ffc37683a1026902b6009806d024201fe2a58173242e0f24027cc0d180204cc60f40438002005c19a80410072044c0018f270242462437d834500da1dcc54480432c3a0e0c0a18173239e442c9cc938d29ce440c7bd87812239010e8548000808300040208345000646141a08013022e1bec00b84612ab2158c3828621028a2f842b188a48083000400b80030df600e4020822921d901060018001068a0d0413d8408800700041a28017000646248c281170f4d000e000800304aa000c0008039002e1be402083450bce044c2488ea902e6473c38285fb0c1e517416280ad09e9010637c8345002e3e8c8c2824d05c500e68c280008007000400186f9002e1da48c24003802e1be4133400181aa00e42ea86fb02b6000c000807f29461944ad6824b24da158413e8013008250e4978841722a24d6c1a6837706e60fbcac580ed00860ce417a96c6808716ac27a8365009e117c04a86d30086193c55885a91555010e22f887f03e6010a076cc8d10d6189a027c5ab09ea4d4422f4043a1723c646d990ab2066417c847806305fe1c6a020c5d501025afc969840501fe3c1a01cc15b0006035403f80430082092c01c85fd2d2608f2020c04302b61be4382856101aa000c03f824b0cca4d6c0768041009e0c4c19c9647194e5942027c04101da000c03f80d50086092c0ad86650df21c142b0915126b613d49f685f92ca2591c8c18057191a35445438aa908bd0106076800300fe0354021824b02b6199437c87050ac24544201854b27da0004687804f070254340d9943902f205dc0b98c8d03ba) (q (ReplayFast.packedGroup 6 0xa4c7da405387be02148bb815b2b2e1084029816f040653f2210c3df010a0d1c210896f02b64e1cacb846f80ae3e5c0c5442182b6565c1098ec12d05093e2108ac482b7565c1ef8085061e45dc1a38213072647140ad929305364e644c1849108de0d444c597a5049d11be4c892a5131a1a4c2374491810a0f7c8bb9597238a4a4c1a3815b05360e4c1879399130625bc190846f13221a4c348898d131e1774aef91230ced11be7f5836b1e410c3e18780ac810b02141aad59700ad0c4e7f5828b2075021625c849108de125412d808500ce3e5a042c46f062612541ef8319092202cc25c825b05ee0c84b96835107264e64acb8213010a32d4654835509f6124cab48421153242da25cc39308de0c4c9cc95e30166555a24ac49104ad124e1c9846f06264e64af18c49072611bc18993992bc629a41e4811f14c604cc532449188de02cc013849102a2051c025829b09260492248c027072611bc1899399130a29242488c48892700ac01181cd1e751246015802301663cec0e68f9688df0f94a6581f9031611ba1c9d19907265ccc11895070026028c05b911906a2188427e80932c4a355412d4393a32e0e4c0248297053a40e4b999507014602dc31084fd29350e4e0098d7b053236e4b9991990462541c1c980a3016e361c1a88dbb09fa36bc35c825b171e355485d446f853631144d0446da6422c643428cc088d345dc75480f12ce9117e7839466802b16ec00a8b4888431a4c3488ac088230ebcb5343fda1924bfc3c943b7a1de16aa1d1c66b21d10e6e2b2848a86e71594879421581960852096c361025503d6096812501ea14c216fc1c3237e5c5a164c23124310ade371868110ad06562e8808126ea137c0ca42079bbe081c17082b7003a275c99d839b0686377c10382e1056e007483982df06e50ade164820705c2377c15b906b1e390ade78e839b0592275c23e870d079a11a4346872f0ce6167415b917b24425e3a1cdc00108410d16328841085a31be41a2918905a211ba1b9c2bb0d221c2438683a30c3e1ed436488712705086e040943d043633e48cd86dd0daa3c4a1a6c1a5059e117a103c2072d850b461a293b305a2409210dc1a30a224d5a103cf1d1bbe086c16480670926081c1b981a507361be41a683b9255e54241fe8f4886e73c741038ddf0592124c033821b255e5424016821b040e377c164806709264abc1b98233046e08c411a942b097e0c8c06a81c5244a023468e85eb2c521c245ec933d076e2e7c3258b4686e7081c10d83732ea614621cdc067034a3e2403292af18990dce2c88519071a2cda103cddf0592019c91e846d1bbe0b24249839b040e086c383849524aa58941b9859114f61bbc2488abb0ba24e0c434881b0ef6145c9e143739bbe0b24249839b040e086c24a962524aa11b404096bd0e121c3453c86ef09220d0c0468aa50d2217dc1b9863d0c7e0adc92b942b0dee465c94a4495a67611b46ef82c909260e6c103864b1bbe1c244eb82df0dde17dc839849181025af423482490d1a2b42236cddf0592124c1cd842198aa2e021dbca710b2229ca1cdc0812d7a1be41a282491e2631fc23c963e85935b047b38bf084370b2410d8caa85bf0f344eb42c99bbe124c164421b8926377c10d82c985925f8c95c89d105be0e6c76842df80ce12842bf86d70dbe4afa164c06719ee57d493483f11da1086e16f82c90d4a17ac0008017187a2e4c5a58c3b09ea1bbc19f85d3187609443229075083a108454b908109de30dc10d8c4285bf195412886f7059200046ef8493076e11b4a9884910bbe0b7c05b8495016616ca24ac9d11da11246319863709b23a42236cddf1c3e0adc6ef859d08da30f483a8cab12f62e4a236c2c7059606942498f8900ca3acc1aa93e8876f00046ef846d034a54741db84898426064a236c4930592000400b8ddf08da274424497bf1da112266ef8001059211b44e884930dee090c836446d88da090c24986f71ea6177c24481a31da1122636d93bb1f121614a1581fb08ea3e82236c6f7002e1b7412183570346576c74d84848593000400b8ddf04a2124c23686f70caa17747fa8489059204f433886750d465494a688577076e1b8412184908593005c16482cf059a3d4c248c35701fa51e4aed8eeb29f112262448dde88db005c6ef846d0913090c233446d9bbe1674236808108fa50f450585e3083511b6384870720ea32ac5c98b4b18761bbc19f85cf0c7e369cabd8869103621249268517092a2faa046c46d062a0232236d1c3285511a6377870d079a1c5443487b12f1e1dc490444118df2528c2ea869f0dc23d4c1188d1084371c24a3640718572272a033c071273e3e2407880672856092c12891b327d1019e10d8071273e3e24078848900ce020420284110e3a58fca2e83b12b3a4ed210dc071273e3e240788067080a1bf4b5f4071843611b424485d72bb601c437e92da80e311b410d85d70912576c08895d908d209449e48071094217ec21586ff00e9122603897b7080901c6208807088db12e404081db04365edca2c851b0bae094420280f701fe068c07e97cf0dc21be437f818900960b64334421b8102122410d849119ee12b4a108411098e076c1258251080a06840d1846d2b8602dc020942a898f12242488cf7082250840888404892312445bb84050912124412880810222) (ReplayFast.packedGroup 6 0x146628c859509de07042a98ab5079a00045cb4519945607062a981c088c3175c33885011346118228bc555115d1436ab38cbc8a17009c01090fb24d10bd617a92fa8a0b173c74144ff89de1a04a21943e80df01bc10881c889f7005c4c240f581ea14e227cc0011f51131e23e83b7269d07f62129094838313bc37685a3038103b607681fc81075edc041421583ca085225fc0012bc512e60bc8058896b50242f7449f8002245a096c0012ad103ce079812c892b17848434493911a47ca248c00110f907fe0008c4483cf07fc0f340058d420012234c017150506ee2c581ba88772f5429944218a9635e2202c41518ad0feea0d8c8c87f3177427c43d78cf2522a193c28d064d071e9ae8dde820b04141e28595038d0b9e1738d8b05223f121e9c649109900f63f5880100790f3e103875b17fd09a61348ddd05290e86164926c87332a1c1b6c0012ea62e1a1a5c6e707860d26342885e865b4c14ad843138c2611f43c48fef069216bc30883f90b090c36b5f8404860f16f440d883d1032435c34086932a8e0a84abd83d30d7d0aee346830084ef09dc52b8a4e84ef19043228a5284333114af18391165107f67c98f87087635320f7c69104d9078638c856a818f031c27f8b430d1a17747fa8629299a10aa0e0c4270e121cb20dcc649032b1a0434993d310821af20b5c6490f45059e284935a82c700041f3415b8d2206520acd73d14ce4c0a0aac001122e2cf44e18017106a04860008b87017a00040b3810702b61b8c09081b9159e155437685a30d1205545c0815916aa28249d187aa82b3000456786890aaa1b8c59493b92c96505438787f702b2058c3d095950a8d04860dc82e102ce05ac2d186ed017a15540b38001171e13bc063826d02422e320b5c6e3000205ac45d88bd171e2e2c3408523273905be0008b2882d700045c783eb1715055e0008b80820f059c05e8001020e055cb5f816902d62e04594855b1706168c376855102de1fac0ac93e482d71cdc770415782d6041c00081570dca1b9c5c09403165105ae0008b7e82af059c000816b170600040ab416f96c615420b5c001017a05bc0b5810702ce0954a018acf17021a2c5c1815582aa208a0b7c16f037300045c1416f820e059c05e85550b46171440787eb000254845c0940302af2ca46228251277213cc5674107820e088c0b380bd00022dfc5048b83041e2f8c2aa85a30dda13a440788110fc21fe40ab8b2904aa2b3c345884f093e1b148d28cd682af0004504820f0dce0f143658b8e820f055cb5f8167017a00045c08a09117e1b940838277170a05bc5948255283a4e8c5678027069614440dc85cd0baa175c5c6960d08d22b4c99c82bb16f506e62fe86e108061bdc5c5882d170505be00080bd1412055c5c08c45078a0944567876f0d0a2e3a0abd6bf02ce00041838d9f2e0222342ed85d72182055c3738c4504a22e0c5c58b8f0efa58649ce415796562cb45a181571661059e00085930b2a081c0b38a0900022dfc0b4c59b2e01059e0ad85890b261c240008b7f170a2e0c2d186ed02ce2e3c2778649018e13fc1fd8b8c82cf2e0c5c584250bda2e3a0adc0011711048634685dd2aea448c98740c789de19241ec40c58dda168c281854d0dca57dc49196d510be557c8f681e5019a1ff425d830d12c2151a05ec0011351024e43f80c5209e111c6c240858afa4352041c5d702ce092cbdc84810059014e58991e52bba02f201ec505038100ce0ad805307260214b128fc1007a361c04191b503fa057c80d81b90065020e0ad80852c4a014c01e8d871ef205a4019811d130900f60428053072635ac6bb82c113060474019c05302b60214b12803303de361a019c0530726056c04296251f8200f4041901b05fa031c0fe8f7914de224c4f989851aee0db4090930715023d049fe859903c200cc39287290e561f4c3b6872104320cb42d284e72e2500ce02494d3006641146a7905b012611649239064810702140298393010646d40b7408380a6056c0429625010638fc0e28335270a0b849fe802e83fb031c17e91b525fa3bf493a8f4083df014c1c98d6b02df35dc5374085872602149cc816f03de214c0dcc11d00d905be1c98053010a05bc9cc815b041206e408e801b0536071494841b984124e6423581fd1aba05a400d80830316386498381b91e6907f61b3829116f64f2c6b683a11a6e4c1c14d818b135102169338053072635ac6bb88bd1176056c5bd91dd06b2021467d90f903fa0f3c1e883d71f6a3f847b18edd019e0e6425a84b709763f741898fd487af021467d88bd11760d641458f6f1de640bc0668399096a12dc25d902d204e0c4ebf48312873305643e987a5073107f67e0828b203507be7b182911a9105be7e082911b0d056e029932902b60bc419a415b80a60e4c0ad901b1f6a0d9c537805302b6406c1c98fb506120d9c8bb839d06b24e648ee8d6b1ede3bcc0f2815902de0f5a0add177073a0d64029839302b607bc0fe9399051603646b58f631aee3b74988815902df05bc3db41fd814245dc029839314de4b1c6bb41ef8726014c0ad80a122ee3f0493792c71df9056e0f7828b22ee014ca7f839314de056c6bb41efa2ee014ca7f839d06b20e4c7e082ff02b6014c1c98fc11aee3b7453781ef27320f5c8e287b702a205be3d4839882b707f496340858532))))) (q (q (q (ReplayFast.packedGroup 6 0x2680381a10752000c02780950012028c7728504801306841d48003009e4fa40d0809500ba128426480091e363b1c26d942b228a35a41d89147219a56a4681945d2ca2053c37b86fd0dfe24248678ded1296130caab8984812b016c031805d00c212b47138df716d60b2c163841125b238f472e90fd022d013e1d4805d00c6013c0308e27059e37dc0ce8003012a16742d882a9099a237c72b84ed12250256027806300ba0ea472c80611c4e0b3c001809503a623f2027c04f059e02e2027c0030752359c0ce8001009e068c05c404f83ce084c243804f228a1be4aa941fb80ba01847158e290e22388a0d1c05b228a146c167971d2656359ca2884d5033a33247d092ae833f397408bc7111cb102e600188fd0a6a237a001c3a900b6017c02e8061000606941a68df703b237bc16582c70172121408b95d900b606946fb805f00c201746f782cb058e02e4aeb934303b1045e775847f225d02e60d281d926be019c23a84791dd6345c29080b903f63acc483841b231902e69af89d10251000e1d4805b05a2000cbdd85090a424f9c0d1802d246601fc09180c710f5000e16883a901720b340cf80030436005c02d806300ba018423e8117095a389c71e9751279643e4b128e171c620a3467f42cdad7a016c0ed8df7023a11e42a8421b80b6023410d847918fd086e031805d0aae397205cc20705a2019c1d483870ab6067c2aa805b00c60174030847d043612b4713831b099e0b3405c919d08cd155616883a900ce016c031805d011a15c42b585551cb915ae16880670ae20ea423c856a8ae3017c030896312d623647468b428ad7016c033855b0346018c03089130cf2198c419885d2626056c3258ed114ed156e02f805d00c237dc6f7847d1ad237fc2abc90d0aab1a4448942d192260b4447e455198fe04a2290c1d929ca07ec33d43a981020ea42a341d380c6074c48c944512490ea647e891301021484168c05b00be018446f88cb0b2605843418c710fbe22d43d78117075222f208bc017230a045c1684521869a148446f454780c6017447e85470fbe244c68488de8a8f23d43ff805f00c63bea154c05f123a256c4ae82a9128914d648981d380c6017468481d30fbe1ffc4a0452183a6243228bce1b1cd2181c7294241ab3a570c1f04219818e26820e9c06300ba0184684934d0cc505be05b8240818f145c290816f071e2d1410c81510a6a2cfc324868109de1bbc0e98b410dee195459c85a3018d14d629a85459682070459c45358cae126c6cf85628a2f05bc1c78b390a4215540b7838f168a2cd434184ed251e168c13681ef156a544428b8b4307920f3440786c50a06141c5998817166e2cec6588e628a4738cc84c41d38d021a4c1b281d28a4305bc1c78b3c82df0544290816f024200040ff8655171514860008b8700022e3c28ec1c11705086600081510431142e37783d68a0b020424c8cf689b7038c24c44c7a00e0072260c3c30a0908d611a82332bda453a25ac0a3247111c62ab90308707157c277838288a317ec95f444f885e560429a43ed80ea560422743d18a165d721cec36906d641443c38fd486931c9c4ee8451088a3f22179c42f086200ac46d42bb9a4a36dc2a18da080a7348420a937d00a50a46342936a8443301c60989ad16f230aa108c9cb07222e3a105c20b05160a4468c420b9a2a0a5c76b42019dc60a4469541e9a7962f447f141cd877e0d22093c0f1039a049a0c9c999282627f2062c0c51ae60a447d740c5851615c2037c3c10b4603140378553110501be1e080c5091a1a0c27682f30d2e1a5437685a30b2a0aec1ce85ab27be1594037820f0422082c11081930b6633741008205079a333c0f48ccc8443134c26b8ce519c2018c01f83ed139d01be1ce85ab0aca031424693df0d8a0f0434184ed05e61a5c34a86ed0b46165415d81b50b8e33444078811101a4d0c110875d0fc21fe486b84d309ae05440b087171b92339467083d1007e0fb423887d70fba474c3a0806f0aa647242a3439d818a123427685a3157d0bce2ca82e98aa609b215dc65b0d22557c15d93df28e233aa15dccf124a233a2062c3c10b2a168c376851d018a0aec33c8691098e1b8caaf40c5818a14741e085950b461bb415d86790d22325caaf886910de1b8c3738801102a48a45f189df12e62da215dc0c505761474ac48c2918361b8c4cd40c585e60aec1e085950b461bb41ce86e30d020ba4aaf84c1101e1a445f180c5139212d45c640c58b2a0f0415d839d0d021b8c26085a30dda557c34882e9101e2f8c48680c51809131e2ca85a30dda19e43488ba52abd0e7615d851d0b2a13bc2a981ef156a0f340008bb485e707041e082bb0a3a16542d186ed05e61b8c340955f0d2255ca179ccc309de154c0f742bb85e60e7437b82bb000a17742ca84ef0aa609b434694cd085618a40008338873b070428e8c270dc61a044cd8c1885e70aec28e81b5073a11f4290823d0db64d3c263919d2222136c86984ad05e619ca290c47d0bba001437b837b0dbe142487184fd2fc621ca28ec2bb0b2a168c28e83cd09de07042a981ef04da170c407880124521a34290890f2ae6306c1a28b8c8a43027c1808c188a3b165428cc5530d9d0aee15d83c10b2a168c2778553156a170c1e6880f05d200045ca42bb8b2a06d428c84ef0aa607bc13682bb17ed) (q (ReplayFast.packedGroup 6 0x45c08041011e00045bf800109d6101c5c38b5f170501360008b870172041408d864f0512000409081170cb213bc05e80c7009a2e2437186810122055c09b8b7b05a628241168a752d3d04de37b800122ee4294019411b8002046c23881170abe26fa08dc11b020b0104082411b8002045c2ac8b80822f00045c3410580020452047c08f0002041408ac973165104160008b87017300045c4800101222e0200ac0152269023e1448001011e1bdc32885d5294649b4b5f8b772ea24664b99823105922cbc05b8eef043a18c2047c0011706023c0008b8a811f00040e08b86809f1a0c1e281ac8083023c1c682890002013cb4080b9171219345c784ef07d61a0408a8b8b171a1bdc5c18041067102e61c6808f000202e2027c08f071a000414481ff020a2e243268b8f012213e42b08509224e14c45048403078a013a082c001071a02e605c8b8f17061bb42d182890c9e13bc0e083d917162e3437b830107424b6a05cc001071a19445c780958a3a2e2a047c35906d9023604782930119023e7f6829d0532357c8848fb6810700045c2808f13820e3459d8973040e2ff460a82890ab230743278091182e095456e80830d0a4d44499409189de193c2ac8462811f00041c88b84811b52547f691090979020e3608adc80d30fdc1ff863a80c71a949528321081a47c2030cd611b4a181c6e0405f863201a476090de80bb13b40f7404f8b2a44b2020c6ed1e1100f601e811b101e4cda006c4771dd219ba005c2cf067a1182001c913000621ec046800b0f1e20541c188fc8017002c449808d001a22ac1e3805d00c21a1419282ec8017000c02d887a8007000c02088928007002c45a8003071a22f2020c00b009e0104046805f07ea244c484869300c623d42c793c111d9018e005804f0082244c1fa89090ac222d4373808d001a22ac031937d08060a5446f9433120605ac476404f801622d4046800d11561d8c47e8595009d002e046800d11560f1c03080171126002c3b0878d113a244a005c8fd000622f4046800d11560f1c02f805d00c216540e5810322ee232c005978f0f6a21c490688ec8007023400688ab078e017c02e88fd0b2a020c0e5810311da000c0209177119601bc4894003811a003445583c700be017447e85950106072c08181c90412000c2b09367030e06342d593512b26480c6fe40838ebe1fb404688fd0b2a023c45a80831f4623943728763011a23f42ca800d115645dc46581cd1225023e3b1800d009e22aa041c10311fa3e8c472939511d9016e00b80c68083000c02f805d110e22d468588e4801b23f400188870082000c02f806300b60f041e288cb11ea22d41a38efb100a20cc041890d26562f141e49185001a22f2041cfbf04aa240a02dc0830082000c02d805f00c6017445a88f51df6201440487e50eca1ed46858105264e239443d88cb0ac2023c46f81611225023e87d80270469020e2ca804100be018c02e88f51df620243b281cb020646148bb88bd0322232a020c003008223f44438913010638dc465806f11d9020e48988fd0006221c2ca804111be058434187e30fbe1f9440e90d70f5e08a445a80171126023c46580830f925034481408f8b2a017c03083c1074e1b1c42e408d8006221a020c00300c6018447e8887121a244c2ca86790cc61a44419882f107a08a445a80172b56224a006c05f00c63bec909970a8007000c006801d115623f4000804111ea069c46f868b0b26023445a86e7129e244c8dd8160811b0d1c2da4041800222f447e800311560034031804122f221ec0f088ec8083010445a404f8696244a020c58900be018c489834b100e3bea006c0010006017c45588cb11fa22f41df92090f6a21c46e588ec80170f34465400980024eaa001c08d075201046fb805d00c601847138009000638f4b238c928007018c020805d0752000c04a8e5c80070ea402e8063008200246fb91fb1c7a023400181b31bce013c72c82e111da150c72692ad1c8e4f3c02e806300c2389c006800b011e02442ff862d0c32385c72d836f04d61ddc8fe93cb22661e5c7188137051e114c0a8927719fe49847054095809e045a046c00300120ea4020804f00ba018c05b8df70366379c72c95c11c7a023426c821b1c990236031805d033d0106027800900060ea402e8041016e02d426a84d107c6068c0e981b304824ed4a6a866d0dc21be437b80951212433c05c85168083013c0048003075206740d18d6703ce016c146942b011a01040cd81fa851b018402e8d670366378471490ff1c4a086e2a188ec83f711ec76881c480830f847d0802901e201049cf848283cf0c5417b41a38752359c00481a3244e0bda0d1c3a9009e07ea0cec04f0012000c1d4805d2b3e067437c86f707be24249bb90cf03a6145c0d981a2833b0024001959f033a4cfc0e993b529aa375412041d3809e0ea402f805d2bcd067602780090006567c1d4805f00ba56740ce96eb2bce53348cd805b033600b20d1c0b9012906760018546817323b402e87111caa150c6f5409580ba390471d8de30a8624e42d08934809f000c2d5400980060ea4027809501723b3400440b9812a017c02e8061014202d40ce8def059e122c1f8850480130ea4001804f012a017c02e8061001237bc6fe82c71ad237fc00083e50e2237c2004c04f00120ebca1580012aa5) (ReplayFast.packedGroup 6 0x1a4acb830f0426002403685fb09fa1082036c05f006a01a405e80b880bf017c034c035051200041aa405f808201341c889a1006a0f2402f854b0ac22ce459b81331679017e026804100d22d041318b450722268401a83c9001218f400082132b2e017c95283eb072e0cdc59f40698082013445b8b450722268401a83c9001218f414480010ca22cfc59e868109de01242b083df0dde1eec28590eb0d1a2d0c998825e806b0024026839100820a2401a806d134202b404a91dd010601a45a086510092047c4294069806a0a24056809523ba020c06f81eb009a01040368b4500d20232056c04100da01341c889a100121584024865101590256026804100da0e444d0806903125f4401a406d806a0a2404a806d2792020a04ac069018a02540c4837f0069031601a828923ba020c062811d10a5031601a828923ba020c06f81c5043e048c06a40958e06002201ac069009a010404a80350ac235dc4b9806f967a154c59c4035812a002431e8035040e012403789151856301c612840b0ab2304c110813b109a149473a8bf9136630c2037c0350092081c0628069009a03cc5ff8a1509de04142a58bfb00de07bc5e08751180904165ff85b91aed03ce01a8049018a01a402680f3020a35dc2a78c0a820b307c103854b079e302c9b983d326522f4461140f3806a012410380c5012213bc2ac8a1d181a01bc0f78bc90ea230a2024c041168a2cdc59f8091167900d60048651015a0024034804d006a309460385590e0635da01ac289012a002432880f3010601a40268049006903ce12a833480931944144817f00ae35dc06d89a304aa04dc192804904c61a4c7dd4049980615646104035812a03140348289030645dc92f8035143e2f2c610806f181d00d68bb804d0dde01a41c8804104c603cc1e6804903623a4c01a8e1281e72f1c0e08bc2812b01341c88009012a19444e380010422270c0e089be812b01341c880c512ea02542ca89c2812b002431e80c5051201341c889c50002084434086e312ca01644e1808309de0c8c04a89b926dd02e60268391000202e410840c58512013406289651b26020c06a940302460bd40ee40d5809a0e444de8289066a0004108804d12ca0e444e1809104aa2712062c00900d20314381818a818b0a24034804d0082497c02b919d12ae462c59c85a316790236131869304020da47e3408380d20134105836b06d20452034c0d5011a0a240268391000201a410896af028e53fc0e2801b0106270a05cc9c507d6271a041c0a105124714bf184ef0ed64062034c08d0512000403481c5029d01a6144806901aa03cc3e28e750012041432c86f7017101a606a80f3051201a4995800900020d8c36c82550cb20ce43508083240e05e494090e500ae497c05081d50b66045a041c009011a00043818c4880d3002414480d501e6095432c86f70f8a39d403480b922ed01a6000828901aa03cc3e28e750012095432c86f712e6023405c83630106107427a811b00d2053c05980a1038a373c02b80c502723e94614411b851218649d781eb00ae3562041c0f301aa002414482550cb21bdc73a8001017202340418f712c16053a041c0f301aa002414482550cb21bdc05c8363011a4c1c6d58083240e05e4940805724be44ec08b4083809a020c08d86f7051200040a780b3038a5c246e780690271046e6118bcd0322288205cc0d512e6013414480011ad605cc08e911706c24bcc05c41159aa60a5c7d640f381aa046c08e8289066a00046b5897301e6045412c823702e600cc00482890002442c88184212fc6514a09bc77915bd046e14492fb022b0a2419a80090ca202342fd8114822f013408b8e051922286a08bc00106ce24842354115851200040a780a1016a5f8c02b84311ab10416004865101aa0a2402680011ad605cc01985fb01723f7c21040efa0b60d9c7f040d5808201341c889a1167a02340048001168a13bc0568651167e024459b8561029e2ce410297e30b464e6a056c041167a15145a2408d81de03dc07d80f9004e04bc0048289076a0d8c12d92b5009a010437486f7168a2d045998263009351841a183cd06e10026026800906d60d9c1318391008201244d08b4122322ce459e85612f222cda024c04d00120dac145829305120004024810521ee35446b58ef480930134004836705160a4c144800107020b9c80e8d6b22960d8c0bc86d90e09002600480491aa20a2400081c52aa6002402482e7009a0a741c082891aa203540e2833511ae0e4402080ad167216cc59e85a31fd90026026839100820a24000808d1ac200244d08b39167a168c7f685ab09120e046b581791fd24d9c2a68b36801302346b0804d0512000408a8009011a358402683910512000479b8117240e35ac7b291771d320f7c0db8fc5003611ac0bc81ed0e09045e0468d61009a0a24000811586aa0e0201ac1e301d202fc0e180350e85023608a828900ae193c8ce8c13184a168c0464115809a354408a82e706d23454003804d072201041448335038a02b43278b44815b0bc40008249015a006cbbf8eee822b35441448001060504161ef9597061d02f600083df2b2e084c02f8a491f2e0e7a05cc34906ce20c204ac1e92651023e37186e5173901360268001171d01360008041011e0454026408f811e01360008117009a04843288094811f))) (q (ReplayFast.packedGroup 6 0x91ca518adb08060f0c342936b0132476c9028a170b3a27441fd404f809a1914609404d9816304c0008b83009e04e40268c0f00b6212c606405b80022e0c605804f0272013460786f30b12304c0048a83002e2ce437386570b564d4434990c50d4a094404f8adb1fda0f0c342836723d901362c48c1300122a0c00b8b39023a26fc0008b8311de195424d83f50a96025402684ef1f561bbc606842304c210245f68c1102160f2403996bf1c72285a027cc1318160024541801716721b9c0b38c0d0cae013c103816b00b630442778ede82d70024541801716720f0c1288ada809f04744df80091506195c6098c0b002e2ce4373849307ea085c5f69655181e285c277804e82cf304c0048a83023a26fc0008b83009a02541fa884b181d0136609868100122a0c00b8b3900022e0c47485911096303c24d854b09de3ce427f9443145a31cc34b8695101e169c1e1804d0b9504f604082cf228a0d74577832f189a391208ec00908d2031a08bc3df020a01cc4fd97850b3e230206ad47d132903161069319102d014ea1b8052817b1adc2658952813f08c46e9409b80b604e203ac0092c49016e02d92db2f6e175c03a809b018e16bc126915906ea388405e409b8bae4b6c37b9119022e027c2409439018a0e8404d40758bae4b6cbdb80750dee446404f8167224a1b8408b848101aa0b6ca1c80c5189a261402c801b062e026c164952505cd045e37b809f02ce3fd4962409f8dee3fd496d97b708fa0c4c04f834519be0c3416492bb0a22544c9a74075a5b65edc2eb893d022e04f408e805700ea158405e837b08fa08f42d795f5245d02f62eb935b017904762eb92db014602944d185010f865a2404f8233023a105a09ec5d709ea010404f40bda8720dd202dc017018e016cbdb85d7048e3d34128813d0dee02f42bf85850f1249e40d2832c817b175c12397b700b604f405e849b0dee3d34128801725b6120423e82db01aa31343d98999134226fc4dd89c314024ffc37391a709e504f6bdb85d71e9a45641ba89c7023a50e202dd7b70bae091c7a685ff22b20dd402d9439023a26fc4e181c11395047624097b70bae035408e4139983a04e460c8c150382302209cc16b06a205ac09c89c1027a158ca0180c6827330540c8809502d6307427785590b2230242d194810b86306440794a30fd604e20c8c16b183a23dc09e856127ce1e7c08f8c09082a30540a2844f0aa613d46e381fd183105ae0b58c1509de30720b5cc1d0322270402d816a8323305c6048191183205ac1fa8095094630520c8c1b9181105b620582a0827b30540b5816d1676064419f86e7033628642ca813d033a195c60e8c1b0bae094496d8add0806261c134915d17de0d7c20a810b0129067660b8a19032206741c789c0833b165460e86810452207c373813d0d02217c3f88c09273a30641fa87750129066e50c8595027a066c3738c1d047e21a464b8c08833705b459d419180022e120b6c01702d70024542413d80124ccc00b8a84826f179401382d506a604dc09e95ec82c30da45a941478d32051a0abccc30d2233120a3c693198d01ae52494fe807b168401e400b80d6146c0054143806a2cf209dd123199617745be41398806454a03ec07d0ade076209bc3530af5022e2cf808b124606dcb9d41358fe639aa099d243177d04766e293668237002425f411780122612030c60500c1045629e86b4820b050460780ad815a2162079c1f92aa503562b09438818b5edc17540bd8baa1bdc7a940b99f2e4784022822500ca0f6c1da40ad82da39b204ac001012902a62d08da6813717541a08632812b301c04a8c0117f6081c5ff8553038213bc601826d03de1a341808c04812b002454080171c0e301c34080951806126c2a58bfb040e2ffc28c84ef1afa5b5413681ef26361a34b958c04812b301c4258b8080db079417f82150eda01b2018c0311ea1024650080672a6d000e0018306811b000c1fe408380062582037c00323a101b6001809a80bf000c898404d800646aa024c32b178d01064d186a525da133c1998a1280130104004828900025cca020c001001201044f682892ea24664994804d072202dc18f80490422006c377805e80d31c0c418405f80be1754ac58651255a17f202fc9c50c9647acbd389c880930024000804113da09e405b80b3014602a437b82892332013427e805f06c6044c5db801324864bcc0a7804880bf002418f80a9000201044f686dd00be562c32880470bf9017e0008009008227b405b80a309fa09e405482892332448402f80690c42011c09a4069892e1c0c098405f80020024020897305125d448cc9329009a35f485d89fb01222b2a024ce8906d22f92020c049009a0e4402089a10ac20024000828900de0e4a024c041168a2cdc02f8b3d009213bc59c94a308062d7a02fc2890002541c004403589de501a004c0350792002431e804d0722000402f848f2b2e0f7c1a3806900da084432886ef138a47ac4e485dd17a225446cd406d80d2017c01a800107be084c004806d06425df41cf865117a101b6034805f006a123c00083df22ee044c793834704261bdc7e1406980be00d400083df00da45e4034406d80be00d40008213254a565c1ef8289061e01341c882110172271c12a82630d26050c7dd406980121c0c02f803500020f7c8bb82890066) (q (ReplayFast.packedGroup 6 0x374a0e810d1166516c256406b81320d1c000806b01125b4c070952a811301ac0e982a880d70004044806b041d074e8bb8249013200240c580011aaa4d9400b81d32fc608844a38a6f258e044c1c0941d04ad0aa68bb82490132079c0c5834726ca000407680fd09425f8c65492b901e25074bb6811d02d5092627a809903ce062c1a38001002e45dc0448973022601ac107805702fe02848ce8705021a32a436b936d1be901ae8bb817300d5083e0f3818b0002355412482a91afe083c163cf1108823c62154c18b000235546b0820f1a5109260008d5504920aa421f8d5b041e348a154c1e7000235546ab820f1a3d09260f380011aaa111c22c8fd31e16083e1b5820e8113026400481e703160d1c0008017132e364c27d8223128e274c0448d47088e3e3204cc00922f213ec6c983470002265c52580990ac60a6a0f3c34722ee062c0008d5526ca005c0f386f708623f7c05280570dfe0fb20f3d2f30c1e53dc62580b5259a4a520c5c18b0e060004035d177002e35ac1a3949d236a4eac035418ba2ee0aa4089917900021c0c01983471aaa4d9400b82cd12de08cc5db818b220e0284052959719525db40f3824928ba16cc0b542498dee083c2d9843112ae1cd429e804c831745dc9b282a9068e000400b870322f20b344b78233176e0b1c089818b2da64784a95824901c2079c162861d08610b36051846e858f0aa44b983470dfa1142154c7030012364c27d829b000202645258222841f0024000801714dd064e15480172a320b1c0c982cf0d0a0b340268017041e16544d086e7102e21a424d8845138d0b3e06389c2859b005c0638974858f0aa400b80c704460aa400b8cd32a322664342897510c2270a154c00904460aa452d8cd3064a1a14adf89f3254e2182154c193064a251a150c5a113b108d61ef8234853b01d46484299a12e42cc2228db0852f1bb42a99016852b1b7c4a892e0852709e41e54005800a032c0f583b7051f07ac108419f848e374c0cf428d87da17ec162428b847e032c892427981664602135c1eb0ce909a623288a903d5098e0b0920c84b708c412d4261a24612a405ec0bd09e909662d48c0e84af193c3248a8884ab1ccc04a424d83d612a2124c1f52ed909067ac90b90ada42aa11fc02706a6453c11989512ed908d603a8234847b36a42b68db0847755bcabd92f6846b32441cc422d8cae225210bc0270056085a10fc18f0162069210bc5e5005a0b547e6867509aa218a0eac5530161072e04082cb1eee3e241d881331dd906fe0d281fc828b36f422d8d3a81fb02247c68f99088e351a044c089088210fc6a640899a8611647c94007800206fc00381450baa1bdc20a8413024e18f40e583f504a2088c044926d04e200b437095db01fa03e400988c5139a007c4ba41cb800e0514209863d042e1bdc0e541bf800e0514a0193e7037e094408d41bf83aa001c0a286f7082606fc0e5c5d5000e18f4215926d016e072a0a2c52d0a5205120dfc5d50dee1b842ea86f7082a104c003925d037e087a0eac6f7082a104c003863d2b16521c0ea8217290a4b7c76a802d0a5e536c10fc0fd27fd085e37b94870592562a0ead403000e18f42fa849504ad049ea3f80f7042e4f9c31e821f0dee001ca6e81d5014a02d426795751e4e2d940938227273e23ea0eac0f7043e001c0ea8f2716ca049c253958f03b9075607b82170c7a087c37b80070c6e46449f3822d03aa1b82116c40f09e9075601680fd2bb600e409384a703a9085e10f86f7000e18f436d80cb1d4a53741b98495290a18c431b9751099e0c7c96540f781ee1334bf185b281ef53743b380f7046a18f4522821e81ef03dc31e821f0dee08b40b38373042d08b67aa90f4842f08ec10b84471f1615b479642179a5a15b46a240f7a9ba18f427a87672fc608b410b976d004e03dc078843b0ac243d411a823b047a111c6898543009908f676580010242088491f423b9a96111c7c8422dafc613141d6822c846b4f443248070845b4ae40b5421fa8fe087c114cc2f0c8230aa110d597042613f210fc4f5082a19243a6421d819614ca10dc6450c8e2a3a10bc4cd29790846065816a841707ac0fe42018aca144a0ffc56507c104e62c0813883fb160c09c41fb8b0a04e20f6c587027107ae23e813883d315f409c41a9835204e20d2c1a50271079e28781388393144409c4033802e00ca0e2c239039102fe05f81c483c300041c94107820e055208ec3f30239074e00b8a8e839b1b9446641cb88be13da0e4c26f047507160a982de8383162c13041bb9cc654da0dcc0c7139506de31f8364832f065c76241b1af6e1012045c5890376022a08ac115036e06c49de41b78c020bea08ac115277a14fc85041b3a57204120d8c2e30a7e180c84f41ad80e6313c6be94b31595069e2b0811a8347543c09c419f8bf60ad20abcf4520d215b482c4147828e055a065c509027101b6065806c833b497c8849234833712bc25884c9065101ee207807a83235c1c7b5416b8afe04e20b3d4e50271049e0138ff0823b14b420d4099868e45dc09396d280b734c42b68d90809f25e4283897112f225f44bf833f0dea222a026c11d137e302c026863d009e081c2ca8217142d013e08e89bf00122a0c0268c13181600045c1801716720cfc373804f181e126c1fa854b012a19242778c0d04a2) (ReplayFast.packedGroup 6 0x4a9418f80ee81d700045c581eb185e013428186970d2203ac82d81c51fc20dacbc88c20838b0f7c0e2878681d707ec67380010e220f541b48367079a05848598f151fc21fdc9d58205258e433c4248f57297a3aec807822f01d61d5a0f5c001016e084c82d978506d20d9c78a8fe1275615e486783ba806f4f3c3a28431216e42cc1098036838f05b40048001151629bc54781e10d263f8485b836b06ce3c5482d820323fd05b600b816d09360e642a9804c8377212c60f416d802e01342a9854f012a06640dd816d0732309461086570c8a42620ddc04d0aa61094610416d809a153c04a81990002005c67081698aa62cf46128c1f170e308432488470dde1a4c19f85cf0a7620aa090c0010a96158404a82070a0604845c48c1f02b3095c2d190b08243140c2058e6b0fde1fa43e780070c82431a003c0011842095c5c54005802e046c0028655037201a400389c5138e04840b68094824301a400b811b000a19544e38007138a06e4000804d084a04840cc9309212a3c2c29f8da682431c0c002c069002e268400389c50372046c000812102aa1bbc0028107078a212c4ba89c70936152c02681590c922ad41b48f18820f055400b81210dde001434089a10dce046c15b81b7138e126c2a596d5009900162c98589040e26ec02686490b460f646d389c9000a271a003c017037201a44d086e70922046c0008657020e05543778007138e071c0dd86610b26081c2ca89bb02d225d20ddc6850375071e00b811b00d226841e181bb84a22662003c657002e268437386f7093609442ea824713320f0c34280070d1a1a4431989c904ea5e9c0dd82d6800f09444cc8685002e26841e186570baa17f437381c70f764fac0038206838f005c4d0825113320f0c32b824709361b9c00d81bb8baa17f40268563102614bcb7d8ee7038d06760ce825e828f051c205842c8363313416583b282bf02d405280b7099a057a0d3c13d178d0666ac093cc80bb017459e8595009a154c2d18b4509de066417485c303de2d04346880f16864c3c4008465219607aa02ec05d04321584000814309ea2cf4502804d0b46154c1368ab50b8642cc673904b0792203c40682790e8a435c84a823b189e205c21c8ac880bb01741fa821880bb06ec02e86510dee3cac56494a3060206c41d0405d834e01720ddc11b169a158402eca05167a13d40a1820f05d2154c67396d5235255bc0dd805d1685098e205813484af1fd486b85a304c50926379868f0ba610944154241818e27320fdc6eb0dda303a0a2c29306f206941da86df03f50406143810081830514120843f018109066d18d9d0ada34ca11ec0170235083e0048a6483a713bc213419989de1e0a043c199010e27a20ccc64913c9057e78d82108203031c090816512ad026658884f4812f0a14a3386db2ae9024e1ca8459089610fc6c7405b8126025c02d809908a6030611e8d34813341dc2b68f4680b71164225805a812f025c22c844b1b2d025e6d8845320f9024e0a28e73089a0902047c4ef152501e668f83691b0501d60d283b480d3031c00bc00102020304bf1808f006601d406080b50862024c0348033011e057c04c897300f2002403a80170806560404b814f24d217e42fd809309be01040568aa2812f023cac0803300ea005cbf180970125023e0af809912e601e49d5800900ea00cc06080b5040a07dcbf181d303ce083c956841d0332023c6c49053088241720ccc0b50331083e0048075002e3dcc82190470b7e2a1a0f3c6f70ca249b4a5141d3813225cc20194a3002e00240214199841604e4b84934a8183030403c418b850a0a0c0598181804e053a04cc079001201d400b89852e7a02620afc01700f25ccc05980c1829e4b1cb8640798182013400b807500f200244c28973040e0a5c00b812380122a1a060c209002e002403c898512e601d4019818302062a1c04a9389009901e600b82c100ea05440af80790182088c091856282cb16a41504113981e168c5d6410180d60f7a04cc099057e3e540b2409980f24f2443a408f802e16a42d08aaa811307ec09c84d32686593a023d7e30ece11ca019c01721f2364c00b925f0066462c02b4033802e015c8ce804701b225cc00b80010112023c5ff8009033200ca047c00100d60f7c00b829c811705040048aaa8113036402380a1013a00040c3814f004e0402023c0d90142028c02389730e0205fc8ce808906c605fc0008017097225cc92f806b07be1b7c980946700ea381404589570f3200244fb89f513f2150cbc8408b8002005c00489f080eb01ac000801700e902268ce8001002e12e4380854b01b2497c05280a100d60f7c89e912329ee10c495686df2602194425581ed0112023c08989fb1afa2b2c039846b1072022a044c4ab000201ac1ef801712ae3b6c2b680092c4a199c79f404792e6005c92f800100d60f7c103808906c61b6436e8705097206040098057013a028c05080a5233a4c0404c80470d6e17f40c5838112ae095c547864d2345062e000806b07be005c9c081132c4a35f4565864d081620e489541139c0a282204cc6d90dbe223c95d83df0c4604e40568e0504b2255c507408980d6000400b8d6b022605fc02b870522320284052919d0dae268c4f681ab0862045c09c406b802e4d940c581e7049245dc035925f00b2015c4b9811302fe)))) (q (q (ReplayFast.packedGroup 6 0x91c028849b083604a40128433096206ac00f804e810b004400680dd00fa029405080a30056009c88c8705085616cc36c86f9021a053c20d8247046625bc0424011814a0284051802b004e008c00885b30116059c0d58c4d01ca2254acb8e5f03622602072c02b0046009c050800d0022087404580a50b66059c0d58c4d00665de40288211019614c405180e51e0a1c7c1a88ef081cb009c01186591e4e442a045c011043a047c0068059000200ac052842b043202840138149014616cc3569597034645240098053820a5e14039811511810046006801100a6022c08f824700b1022e029800d01a2037400896cd00665de4028800502860024047812c810b028cb23814b053a022a029c00d01a2037400896cd014a01f4050802b085614cc0ee84c5003e0014027c38509d213bc517401f914e224421e801e8023008c01380a50056003406e804f25560344256839b1c9601f405094bd0856036c01980a301ca014c29981dd246604dc042801104320672042d6470142021401580a508560034068807d004e08e41d195df265e19640a7862300a2050443a8e0512f1039601180271c96029405094bd0146446438286ad00221be40cb82390133053c08b4053809e14b40118027014a00ac00680dd25560344256839b1c96028c0298c4d05aa0264308801080a7013c296800d01ba008c01380a500564aac06884ad0736392c03e80a1297a00cc029406b818e06e44d084ef093d014e050802703fe037406886fd03b21b84bbc834f00a208d2027c0a5001a037403e80a1297a034401980270a6214e4258804f2c8e07fc0ec80f51ae201441828234809f036c0689233004607ac10b801d052a35c411c8c76801b061400682d50046009c725811d01460042006c1850056008c19d81b1003a008c027833b030a00ac0d8800d046e01f402980e4809f0cec08e81850056008c0d8800d045e18f4035807d0142009c0c6820d2aae053c2639519024a03d410e8ba908062684027858f225627120c6c22f023a1964006802b00460614626807d004e1be4137969d031a047c14540e589ea039204cc0270046392c743400d845e0614052802b023a10cc013823b0cb222cc162824b2b2e1be427a800d047e44948a781e90131092e0158023030a313411983b284931b9404a423b814a00ac0c2811d045e08ec21982c50496008c0138f05014a028405186fd0132453c27a86ad0ace065c00e8084847717ec1174237823a08bc11b865904960cd211bc2af045f047411784f507d908be013822f030a092c0118f05023a029405186ad032e00ac6268895130108be08e802b04ce061405280a111664aac1f680e301ae12842d98211246622540f5c02b0046313405080a3004e32a44b7976d05aa0a020c2c001014201f4aab8027029e028c1f380a50056047421985b30536057600d81ea823b061413d802b00463b4cb14818504f600ac0528023004e3c9c68e811d01ae038c00b91190ca21954052977d2c8e451412f411d830a09ec01580231da6446432880271e4e1bdc03e80a508560b14370811d031a05720c2c02b014a10ac11791190ca2195403e80a1046e22cc08e89d5030a08f211bc2c501c6035c9198171a232194432a817080bb0174501422f8dee4492107ca8f09de2a1a0b8c01704bd01f601580a508560364070807d041e0e940b8420f80fa44620b8c02700460fb4793957482c72a3c277839880fb038406c82c50bf601f2069c29901a6368c21e8db681a7115c787407d81a601f432c40d381c2036416280d30dee19444599125023a05c203ec0e101b200ac052807d08560b1410c83ed0cae106406989a3095a4d0c00080a52b2e08cc01580271f9a2cbc1cd821d01964bf409c407d81c20364052802b048e22cc7d9400d82c6091c00688b309fa035c19486550dfa0264919807d134600ac11b823311f619c41cd81e882c7091c00688b3005613f406e849b04cd003627a88b3099a132426580b5016e00ac011963f001a00740b1820f0df209bc86e420f816a08640a7820e84331bdc32a9484841f02d405b88b32c7e003400e8163116658fc006801d035a07ae0a0804c801b0fe4006408b87be27ec04541c794be0f144f941c59afa102c56541a7812a102c2038bf282b317ecbd7412180ae028c89082850ca222ca01bce39098d00160d38005006e158404a804d0a06081c2a58121038a00040ac8b8e838b00040ac84271715048600281a7006e01340908561012a140c00b8e0700020e6459e8c25170e308432b833f0c8a092421285231845069e00280370ac202540268503040e152c00b816d0732309432a81a729460944201920f05222b7a0d3c8ff184a2cf41038095183e102c32486810c2e503c83f9543077a483c61181a7083905b60268001001203ac281815881df19541289319039903ae0268b8f14de2e1c13681ef0d1a2e342ee930f224618a203bd791183d00de004800102da00dc24d911906a229bc54781e10c7a2a243778fe10d020d9c1b587bb20b60f5c78a868d2b2e084c54682031d7e5e9a01bc16d0002071c01b8199009a42542128c2f171603bc7f080eb07da1c1485a82a70daa0eac03b40ef80020d9c1b5905b1e2a080c4ea4037806e0252075c2a5038d00de0e3816d0002005c0268037212a10945a08b8b067e07ac07590b70d5a) (q (ReplayFast.packedGroup 6 0xb14069800124d21cec7ca804b00923b940b281be8023088c00080572d924d0cac7849b086200547ca804500220364162804100da14b40b5809d1e2e09f2022d6c926865b8c022816700aa01b609880d30b5201ca02bd58f0446000402b959725f1015e4588005002e00dc78b824080930f7c00a849b002e010439d81ad10610106025815c807f00fcaec958f007e126c93083ec807f012401f87050dae225400a849b00820fb427a8fdf2fc64ae4070958f0ece016428280b7099e4f9c1e888b3050e0262020c7050092225436c803f00821b5c00a849b01b205ec299804d0146015c1bc85a920c64a2485f40578e0a1b5c44a801509360164002806d00ae2b2cbc28c4f0c82427a036d1230e8a05aa02cd7e3257213f4264816a8093225438286d9007e010436b80150936005c99683b5202a0ecc352818f03ea433c165957701b25d340bd80b91dda14cc0a281a1039e0694024841f07de1adc1c3804d02d2069c2d490828093005424d804909be016446080658b52013202ccc0f03aa3082024c10d27d21072020c3df2b2e084c76080f300ca0e2c05c403f8e0a1b5444a8041007e0f7cacb82131d821aec849403f80821c1436c8015007e09941d9404180821c1436a86d7112a005424d8017037a0eac4d186a5056a507cb4d801902f64b9c0168f290a66008c26a84fc807f225400a849b0092529457b80df288e493c9a18ff9086200fa029c019029d012644a8015002e006461c8017002a5a6c02087050dae225424d825d04620ad406c817b085e14cc01f91110045010638286d9112a005424d801703a23e54b7195d9220a4d0c6f680d925f201141da969b0d4e10cc01f40158cae091c24d822d0e0a1b64024886700b20ed49d5804100de5f8caa081f50029010632b822d0e0a1b640248059076a4eac02983b309364fb480a824710ce1b542fe840304a21ba400b831b008206f44d187bd0d4a4de4002828d2afa026c038818701e23be41038085009a0254036925880e3054404d84b3000a4eac38286d72a5644dc9f3808500e2022e6bb909d1faa3c348138eb503e60c240678082810b001421e843f1aee59fc85f406f80b2195c24d93ed0e0a1b6402490150daa17f4128824700de02143b3822501b20a32042c01d1dda0fc4337406f8cae08b438286d9009201641da93ab048e126c43386d50bfa094403780b7014a2bdc4c0957d0cde061c0788ee480df195c11687050db2012402c83b52756091c24d886704a216cc00a88d12dda13f200ad3ed000a01bc21e843f1aee0052037c04d00da42846bb909f213a3f54301811280db154c22a8381170d016602486570e0a1b64116805904064eac65440598cae1c1436a849b27da08b4110828d0bfa565c02a8151000a094497a8213254a122436c8049202a091c43386d700b204e41dc8ca92cea190c0ef866f030e0fc47728863094a3714073806d00de01c6051804c80df4284a3d909f213a3f54301838880db10f421f84b71fd23c7c06190c3217e0c2c2a1806e80b3405400b93a92e5a25bc00e8f97030e03c477c8b7480a7195c24d93ed048e08b438286d90092219c36a85fd076a015c9d5800500825f8c0d940498cae1c1436a85fd045a126c1ef805327da015c002947f0cae08b41ef805309361c1436a85fd27da015c00297e32572010412882470dae0124250935305ba05ac02c806d20ca419c831860104b101b664c844305450166828904d20ae3ff432e8c9880af015c22a843d20a9015e832843f20a1012632b8207093608b438286d50bfa4fb402983df04a21ba400b88e109ea08ac002828d0d4a50bc0a1804900260fa40568869181e1c54906850c80a7195c38286d50bfa100c374822d093627ec02982071afa01cc2a68c4f0f35014e116865713f61c1436a85fd048e35d4a3f8785009f13a4002403f87be014a01dc00902c500ce07f91668047003401188b3048e015c1464023801a0b14883810c803f1a9421a8449028e4282006c001001a037400280a10302008c050807d001a007c0088033030200ac04280a5086619540c380588067009c00680330256565c01b40238046003406e803b2b2e182201dc02b010a0044943402380fa00340158085002200cc011803b089210f47bf841b048e039201dc085002201f40158f8f086a4a1c7c14023804e00440068033003e0f2403e802b004600dc09581b1010a034406d804f00da13bc59e8bff0076054408481931d4d00ee00680db01a2009c03e80dd003e00ac1e48037002200cc0958085009e00ec21a80bb0116106c123803e80db036c068803b086a037401980bb00e20ae4028808b007f048401f403b9e1a394475a90270076054c0e1806d1446139c50d404f889210f42e081e5079200cc01380a3167a2ffc2ae80370256013c07a80bf1d5a0aac09040378056008c01b40f597fe079402780bf1d2a0dbc5c340bf83ca02fc08596a91c5e487410a404f9e06379473793fb091a4b0a01fc04f1ce237a4786803f1de5013e01d80f51f6a3a5c70c804f1fa903d60f2830906de03d47288eb5262a138404140f5886a056404540e5889210f40ac8f7e8147153c2a98bfe811741ec757906f20463e0c724803f807e013e25b81c300d9007e00f800d01ba0014012c009041d007e00680dd000a0044068803300fa0294050802b004e) (ReplayFast.packedGroup 6 0x5c277800509ea2ddc016902b25464c4c09e8c2903de0132025c0391e8500b6324800d005613bc00284f516ee0f0c1e28017005a27f4a9b8e6723ae2882016c02b09de00141108017005a0116500803704b900b632486f7001a1954277800509ea2ddc11083bd000e005c0ad8081008a2dec91183811fea09c4ac78f89273e03c401683570265011627a808116ee12d432a86f70a96090c09e92d9008a012604a856100f6066c01c81cb28550116386870b08164d8c01e87cb00ea443c22e402b801a005c59e802b2a860ef460f920f184a2f1c324804509ea2fc42758004808b309447f815b027a308a015c00d000e152c01583f5040e2ffc612875b183d00ae006865502a90056956958a801b005c1cc8009002a1bdc0038a8f001a13bc00284b5047a158400f80bd005618d495d86a125b100ae37b975104fe519c04b802700561784100826b25b10096b9981e6803f1c0c0034015800e152c00b800902360e6402b8561040e01340e98a8e8017001c2b084f5139a0012003c015001600040038017009a015c21280091fbe0e642a985a303c2007c828804b1fa9002e0058170802b0094002400b8002001c00a8057008a01340048a8f00921a4c218821b084a427c850865900c61a94828800b2c49015e0048a8a8093001c02f804c808b001c0268009002a011405b8213009210e4352824f00ae017e00b85530731015e004800720ce3fac025c36714dd012600480072c4a084c0528017000e01341cc803b0aa6168c002911120c500560038017002a17fc02282e1000e005c063804d024600ec2d18553000a5f8c87c92b91b6e3f9c1939036808b000400380172a0e0d4412d400fafc6003a012c0070049010600b8015a366003e01d8004801b023c27a8004800f0004020800f000a001c00a849b002e013411097e3257200346108c271716154c2d18649217e418c0638367138e3f9c1559556801b003c00297e3009a126c7ef8041002a005c32284250d26012402280dd09fa133c8508ce300190126020804d084a1a4c00780052fc6126c7ef800729fa514c96380dd0a6613f405184cf214101160268041001e001c00a849b2aae0a6c4e381951389010624d8c2f001e0014bf18c251fbe013495c855300e5000e1038b3d17fe309447c8c1f170e102c2608002804713bc615401d802e06e2007c001000e005424d800f002200746128c1f10962e1a00ec01103f6137c277804d084a154c2d1801f003a2e3c615822906ce0da42e7860d0ff6152200fc213091213c200ec6090e8a3242007c49b001e01f4008c041185d003e00b84df002a001c24d80010806015cac082891f1e0334007801120a2079400e82af07d900769748e11213e3f54114830906ce1394322805e80230a2424d80150002100c0039581002e015c7c7800f00d60f441ef959704262924aa9848925ea4a949748e11014e427475090a1213e3f542df86030a19003e00790a1002242742df8c21183e30945c385bd036e2062008c27926f1003e81384df0976383c61289110b7e023484e848920a100360b4804c800f0004003849b0022100c00686a51dd2008a006c0110806001c8f08213001a005424d801f0992132c27a963f001e051c00e8045038a10dc82b400f89ea1324b1f80a50cde533477f84990bca003a022c147003a0714833401f8022001c006801509360014011849d26ee11dc00f4023801a004400a81a68023001c8f0800d0426005424d80170022012426f804509d213bc5fc802309a2136426b95f52d7622cc12e4023800e478400b804909360054006804509d213bc5fc84df0022084c104802300961354afa825c8097081c1c3804b0b3a134c2e2880f2bea03140b794cd06ed012e26e963d2d750126008800d0412005424d8207008a172c40787eb009a00fe73580948023003400a849b009100360008877000e084c008800d007e5764025821d03120de4155804d1aee14f44ab404babb2047c8f04011801a126c0cc80070156000410988770022012c89b8fb1043a01348f08379084a050401b978480230004006849b002a11040268425184e00445dd404b800221dc006804b1a4a10f4002804d250614f4693404b800221dc006849b0332012c0029283009a150415d404b8002003424d807d177601062778c20801b126c00a8017001a000402540118002001c002815f09362e2c02685a91b4d003624d8199000e00041099051001a001494184cf213a1c44850400d807e126c0cc8001000e21dc1099051002e031c25991e12bb2047c0c4821d05660aac1bc808a800f00fc24d8007033201b400080112b1e4d0c0028041213a019406581670422449c767800d2a55010643b81990882013415882ba800f563c003849b002a0044000806d00de10c4020807d1e1a0e7424d80150002001c002806d086201c203ec425009901c69a18071174e2ec4039c4250b464272038c20709de2ffc5d182631755001e03680150936303c61380950816140c1038e6b000e1fa2037c43102ea07dc0a783d1048901b600080150936005cac7800500af10f4025c04d0aa62cf437381688093147c022cc25170e06ec6104041805610cc01140118936005c218958f00225b8c9a1820705b201040fc81f70002008c1438d77018e26bc4da89b703a626c2020c223002a005c113974d00fa))) (q (ReplayFast.packedGroup 6 0x5f8c029402d800e002c00d84df049a01342cf8379053d00ae4d685fb0025008e0a697e30059006e0bc974a802726b438480070a96005c026877d0ca64b6c2eb97010806025473585030fd21fc4009801b003b095c5c7401b8e1213bc5ad40138e122cf4612834b15bd003605280b50275002e006800b0cae001c00e86f70baa079c2fe82750026008c27a97e328fe02f4b5f8b770ac6562c00d925c8047005c002806b001a002c32b804d003a17542fe80232a26448c37b8007255a02ac214925d006607f42d481e719ea4d4c1098251048e004c4a68b2f083e100c2a583f5040e1bb46e691630ffa2ffc6be95d480470014005800d0cae00742ea85fd0806013412880070a96005cac5868d00d60fd4376820700461c4c43487eb007d008e10386ed0cae001c2a580170b52168c04d8b3d17fe11b4077401d801a002c32b93ed003a12d40158004803b0034011801d00a2002c0098247009a195c015800509ea5f8c11092b909fa3c6c97696bf225e00bc2d4895711822e2a017c1c902d500ae0038023003a05fc006800b2226004c1568561040e054402686570a96004421286f1005619142258c250b46458c04a402b995e3c448148fd91f263adc1b582fd03c603a404184e31e79007600380230ac20544005800d048e09440268657051200ac00e80050126100c00884250de200bc22c80c9058e00d41438ded1afe06f4a529553295e02b201ac0c9040e00340058251009a195c003854b002e0be413c90a303e2168c9398b3d241e2ffc7ec81cd013e1df2017c04d0de21094103800d0016195c003854b1b4a191461285a31b46458c244807917410076006800b04a2195c00e4023801a002c1288657004600d400ec4b5003900ae006800b04a2195c179843115ee0ad2011c01700aa0374016401d923637b200dd5db1dee060a005c04d003600740fd800b040e001c2a5802300560044613840b16b500ae2d181d3084a00ac61540239842307c0118b868057102c8b1401b812a002e003856100d2005c4d089c5093e00742a58087001601ac0dc80050d025f8c95c802b003600bc01b80cb02ce08440d483ad024a14da01bc9a1138a127c05489c6805f001c2b080690a96007400b89a1093e021c005806b0372271434080052fc64ae4015801b044212d401b81a30e060402015c1fb152a0f5c204828f13d5008e28180070a96005c2e7840b026a39ac5a293bf0fd10076015801d09ea001427482ee803b1bdc0068655000e2ddc00e80230ac200bc04086b7043200e467b95f500f614bc06a807f285500e637b800d0caa008c00e802f01021adc003856116ee12d401c805f273e046496c84cf257614ac733862a805f005c01e80bd005d00f60038561006b005c016c06b0009008e006801d0046137c8048017005a00be10c825c805b49141304023803a1bdc006865516ee005c00297e3096a0884011804b017a00bc198837d005a1412017c0810dee19540038017285648cc017939f039604441ab81331da100be37b817d1dee15d4016c8c3257d008e002800d017a086400b825c803b00b4015800d0caa008c017801d040e0254003854b02d9007600380170ac2007401a80c7138900d600b80c7020d00760038561003900be003801709de30ac017856100d500be2778095040e2b9c20580070a960d6a011c02b005e008c022800d000e001405e8219006a01740278562806b003432a8045000a02f410c97e325721d9c25a802f15960f7c5bb802b000e152c96c89950c52018c36d80a5099201640d78157006a02545238103038100d62b080f727a243d4076402f808a003432a83df000e00f42b0822300920014bf180bd2572086402e802f132a00d432480630992057c87a81af02ae274c00d40638652494c27e405d800e1584111801707ba1454006865507be1bdc5bb848d0bba3fd427e80dd01ae3b44bba819101ce2314093801b021d01260038561002e01aa01ec04500561bdc003854b002e012426f8095081600f413484a92eb6235201ec03d005d01260038563005a0034002804f005e00d410380070a960122027c7670dee195400b85dd1fea13f406e8c5f030501160068b770056399c017803d001a195400284b516ee399c96c8221000e152c05e86291186177c1da818f008a02c402640498eb60252022cb7703523b4201ac00d000e152c01a403d80560034003854b09de00d64f7804d14462e3c1c789cb07ea0952017c02b002e02bc00b8b43168a003432a802d002e2cfc00380170dc6192476f8207018e1584083402d8056003400b802d006a01245bb84ef005e5464a9b902b1cce1924a9e87c70816017404a402f8056012427780050442005c02281b5001a1954015804909de0014110802d006a1c341448007002e0b84040803d262626943248e43018e00bc4d08f251b1500f60038035000a013c25a8b770a96005c09e92d9034a087c02f83f5007a2d4202fcb77000e005c01c939f1e862d943dc82610c51013e04092d300723e22024c02d002e2d1201ac01709ea00d4002402d80561bdc0068007002e00b4ab7931725ae2e3c121833f009213d40278bf880932e3c3778c2b122a152c09e80811862174402484b12bea100c03d846507e2025445482bd034a076a024c0810a960884024870d081621e4026402d8e1a00ac00680070a96) (q (ReplayFast.packedGroup 5 0x2454780050082000cbf1814f01f213d411084df0ac2081c0bb81732756003400b80671952071cb1284011efa3aac7a28d8b23de3f12002c003001e001c00a84b525da002cbf1814f04424ae42b09269000a00245478573008609ca002c00b000e005400197e3029e158493480f928a613d411092b9096a003c009801f02ee05cc9d5801b002e0ad400c80e329ea15d46548f1b1cf6188c0f6827702ad000e0058007002a003c009801f02ee05cc2b0801b002e001407e80090076004415a801d016602d410294a50d5a230412880610b7e1164001401d8012004c04993ab029e49a412881bd00c2110422c80311d6d003e00f8007002a158400d800b0dee079c007801d0c6a18dc2ee97090ad2053c0029269012500760058007002a05cc00793ab02ee075c00f81e70ac2006c00e80232a52053c05a8024801f002c00b86550042003c0a740218caa005c00f81e72a11007e005801f063a532a00fc00b002e007c37b80210c2a1954013800f28a5009ea3386e1016603e40a74021803e1bdc003800b002a05dc0b985612756006c00b81d7004254a40a78047016a001401280930076009c04481fd0db623841058a58804f086400280931dca030422084592122428c2b68f50804b448c956805b03f900860058007002a05cc00f86f7275605dc0eb85610036005c013802901f203ec09f82c30c5e1b84a9b85d524d2024c00284b52572519c09c8289000e00542b08249001a081c40b87f7000e00542b08249040e00342a5804d01d616a428381612ba5007e003800b002a15849d5801b001a152c00b82f30316433c00f802528a6053c013802100520a1c17280b704f212d418880050126100c934819f22a2024497181ed2c6a0252012c0070ac2006c05997e3050e001412388b30125006e005801b000d0036003800b0036002c003801502e605dc9d581d70019008e891802901f203ec93492b703da187402d401d8016001c0b990f10052011a006c00b000e00549d581730ac20034097801d000a011c11080f9076a008c3408095159601dc0264023801a1c24003854b012a30ac2058c2516b6013200ec007002a1584006870900460254615840b184a001c2b08095001604bc2a58017003a009451f85ac804b1bb428185a322c10076003854b0a4e01343f485030039008e34084ef183d005600580170045003600682510056528c0f38025059202dc00a402b801a094438480070a96005c0048399009a00ec02b8427151d004e2178431005202d40a7400d8056004c01786550cae2674106802d2e0e0034218402f8012296c3428a8e805b00ac005801704a62674106802d000a) (ReplayFast.packedGroup 1 0x1000e1c0c00f801b000612d40028009056a094448d4009801e0024005821b1515002e005801700065f8c0a796ad0016001c00a801f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41149 : (runProg 6 (evenMask 217) (s41149,get4 s41149 0) p41149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h82 h94 h96 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41149 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7658,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z4933,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R (R Z5611 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2619,Z6933,Z2619,Z2619⟩⟩,⟨⟨Z293,(R Z4024 u112 112),Z7811,Z293⟩,⟨Z966,(R (R Z5117 u32 32) u96 96),Z966,Z966⟩,⟨Z1914,(R (R Z5771 u112 112) u120 120),Z1914,Z1914⟩,⟨(R u62 Z2783 62),Z7064,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z436,(R (R Z4445 u32 32) u96 96),Z436,Z436⟩,⟨(R u7 Z1139 7),(R Z5274 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6727,Z2083,Z2083⟩,⟨(R u124 Z3105 124),Z7263,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z590,Z4747,Z590,Z590⟩,⟨(R Z1388 u92 92),(R (R Z5433 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6848,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3515,Z7463,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,Z7707,(R u65 Z28 65)⟩,⟨(R Z806 u112 112),(R (R Z4987 u32 32) u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u36 Z1770 36),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2649,Z6971,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z320 71),(R Z4177 u120 120),Z7829,(R u71 Z320 71)⟩,⟨(R u82 Z997 82),Z5151,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1951,(R Z5807 u107 107),Z1951,Z1951⟩,⟨Z2863,Z7117,Z2863,Z2863⟩⟩,⟨⟨Z482,Z4532,Z482,Z482⟩,⟨(R u71 Z1175 71),(R Z5300 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z6758,Z2159,Z2159⟩,⟨Z3326,Z7289,Z3326,Z3326⟩⟩,⟨⟨Z631,(R (R Z4786 u32 32) u96 96),Z631,Z631⟩,⟨Z1461,(R Z5470 u120 120),Z1461,Z1461⟩,⟨(R u63 Z2404 63),Z6865,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3570,Z7485,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7770,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z5029 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1825 36),(R Z5717 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),Z7006,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,Z7850,(R u7 Z337 7)⟩,⟨Z1046,Z5183,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R (R Z5847 u112 112) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2902 u64 64),Z7169,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z522,(R Z4607 u107 107),Z522,Z522⟩,⟨(R u57 Z1242 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6785,Z2198,Z2198⟩,⟨Z3390,Z7366,Z3390,Z3390⟩⟩,⟨⟨Z658,(R (R Z4830 u32 32) u96 96),Z658,Z658⟩,⟨(R u62 Z1510 62),(R (R Z5511 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2472,Z6883,Z2472,Z2472⟩,⟨Z3644,Z7601,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,Z7790,(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,Z5077,Z917,Z917⟩,⟨(R u36 Z1843 36),(R Z5744 u120 120),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2741 u61 61),Z7028,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4428 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,(R (R Z5241 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u36 Z2031 36),Z6633,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7225,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨(R u82 Z1322 82),(R (R Z5383 u107 107) u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u124 Z2284 124),Z6816,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3455,Z7414,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),Z4879,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5566 u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6905,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7623,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7669,(R u1 Z11 1)⟩,⟨Z758,(R (R Z4953 u32 32) u96 96),Z758,Z758⟩,⟨(R u36 Z1724 36),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2634,Z6939,Z2634,Z2634⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z4072 u32 32) u96 96),Z7815,(R Z298 u66 66)⟩,⟨Z970,(R (R Z5121 u32 32) u96 96),Z970,Z970⟩,⟨Z1922,Z5779,Z1922,Z1922⟩,⟨(R u62 Z2790 62),Z7074,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z456,(R (R Z4451 u32 32) u96 96),Z456,Z456⟩,⟨(R u7 Z1146 7),(R Z5281 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6732,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3191 62),Z7270,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4761 u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1392 u92 92),(R (R Z5437 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2351 62),Z6853,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3524,Z7467,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,Z7716,(R u65 Z32 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5005 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1803,(R (R Z5639 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2656,Z6979,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4202 u32 32) u96 96),Z7834,(R u71 Z325 71)⟩,⟨Z1003,(R Z5157 u107 107),Z1003,Z1003⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5819 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2874 u120 120),Z7127,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4544 u120 120),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1205,(R (R Z5314 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2164,Z6762,Z2164,Z2164⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨Z644,(R (R Z4800 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1473 u61 61),Z5483,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2413 63),Z6869,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3583,Z7571,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z7774,Z141⟩,⟨(R u82 Z895 82),(R Z5037 u112 112),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u36 Z1829 36),(R Z5725 u112 112),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2678 36),Z7012,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4369 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1053,Z5197,Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R Z5863 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7193,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4628,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1270 121),Z5365,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,Z6789,Z2214,Z2214⟩,⟨Z3424,Z7373,Z3424,Z3424⟩⟩,⟨⟨Z676,(R (R Z4834 u32 32) u96 96),Z676,Z676⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2479 u64 64),Z6888,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3651,Z7605,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7794,(R u71 (R u65 Z232 65) 71)⟩,⟨Z942,(R Z5081 u112 112),Z942,Z942⟩,⟨Z1879,(R Z5755 u107 107),Z1879,Z1879⟩,⟨Z2758,Z7035,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1090,Z5258,Z1090,Z1090⟩,⟨(R u36 Z2041 36),Z6677,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3018,Z7234,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z563 28),(R Z4700 u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1347 28),Z5391,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2299,Z6822,Z2299,Z2299⟩,⟨Z3470,Z7433,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R Z4891 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5578 u120 120),Z1659,Z1659⟩,⟨Z2560,Z6913,Z2560,Z2560⟩,⟨Z3707,Z7628,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7680,(R u1 Z15 1)⟩,⟨Z773,(R (R Z4966 u32 32) u96 96),Z773,Z773⟩,⟨Z1744,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1744,Z1744⟩,⟨Z2640,Z6960,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z309 7),(R Z4112 u120 120),Z7821,(R u7 Z309 7)⟩,⟨(R u28 Z978 28),Z5138,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1928,(R Z5791 u107 107),Z1928,Z1928⟩,⟨(R u63 Z2827 63),Z7079,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z467,(R (R (R Z4457 u32 32) u96 96) u120 120),Z467,Z467⟩,⟨(R u71 Z1161 71),Z5288,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 Z3231 63),Z7276,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z609,(R Z4765 u120 120),Z609,Z609⟩,⟨(R u28 Z1402 28),Z5454,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2360 62),Z6857,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3534,Z7471,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z7724,(R u1 Z37 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5012 u107 107),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5647 u32 32) u96 96) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2660,Z6986,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z329 71),(R Z4244 u120 120),Z7841,(R u71 Z329 71)⟩,⟨(R u82 Z1012 82),(R Z5165 u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5828,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2879,Z7151,Z2879,Z2879⟩⟩,⟨⟨Z496,(R Z4580 u120 120),Z496,Z496⟩,⟨Z1220,(R Z5324 u120 120),Z1220,Z1220⟩,⟨(R (R Z2183 u110 110) u122 122),Z6771,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3375,Z7303,Z3375,Z3375⟩⟩,⟨⟨Z650,(R Z4806 u112 112),Z650,Z650⟩,⟨Z1490,(R (R Z5491 u112 112) u120 120),Z1490,Z1490⟩,⟨(R (R Z2451 u112 112) u127 127),Z6875,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3591,Z7581,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z184,Z3861,Z7778,Z184⟩,⟨(R u82 Z903 82),Z5043,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1833 36),(R Z5732 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u124 Z2694 124),Z7018,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4388 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,Z5212,Z1060,Z1060⟩,⟨(R u71 Z2016 71),Z6329,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z7199,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4636,Z546,Z546⟩,⟨(R u121 Z1277 121),(R Z5373 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z6807,Z2246,Z2246⟩,⟨Z3430,Z7381,Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z4859 u107 107),Z683,Z683⟩,⟨(R u63 Z1569 63),Z5532,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7612,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z265,Z3886,Z7800,Z265⟩,⟨Z947,Z5092,Z947,Z947⟩,⟨Z1897,(R Z5761 u112 112),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),Z7049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4437 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u82 Z1103 82),Z5263,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u36 Z2048 36),Z6705,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3032 57),Z7243,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z574,Z4736,Z574,Z574⟩,⟨Z1367,(R (R Z5400 u112 112) u120 120),Z1367,Z1367⟩,⟨(R Z2318 u61 61),Z6830,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,Z7443,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4906,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u18 18),Z6923,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3713,Z7634,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7700,(R u65 Z24 65)⟩,⟨(R Z783 u32 32),(R (R Z4983 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5627 u32 32) u96 96),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2645,Z6967,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),(R Z4156 u107 107),Z7825,(R u7 Z316 7)⟩,⟨(R u28 Z988 28),(R Z5145 u120 120),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1945,(R (R Z5798 u107 107) u112 112),Z1945,Z1945⟩,⟨(R u63 Z2836 63),Z7105,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z473,Z4523,Z473,Z473⟩,⟨(R u71 Z1169 71),(R Z5294 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6753,Z2145,Z2145⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7285,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4771 u32 32) u96 96),Z625,Z625⟩,⟨(R (R (R u28 Z1417 28) u32 32) u60 60),(R Z5461 u120 120),(R (R (R u28 Z1417 28) u32 32) u60 60),(R (R (R u28 Z1417 28) u32 32) u60 60)⟩,⟨(R u62 Z2367 62),Z6861,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3550,Z7481,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,Z7728,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1821 36),Z5711,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2664,Z6991,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),(R Z4304 u120 120),Z7846,(R u71 Z333 71)⟩,⟨Z1027,(R Z5173 u112 112),Z1027,Z1027⟩,⟨(R u7 Z1986 7),(R Z5839 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7157,Z2888,Z2888⟩⟩,⟨⟨Z515,(R (R Z4595 u107 107) u112 112),Z515,Z515⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5343 u32 32) u96 96) u107 107),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6776,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3384,Z7331,Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z4813 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),Z5499,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2458,Z6879,Z2458,Z2458⟩,⟨Z3610,Z7586,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3874,Z7785,(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 (R Z913 u66 66) 82),(R Z5051 u120 120),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨(R u36 Z1837 36),Z5738,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7024,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4407,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1072,(R (R Z5237 u32 32) u96 96),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z6457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4656 u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨(R u36 Z2253 36),Z6812,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3447,Z7390,Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4869 u107 107) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1590,(R Z5544 u112 112),Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z6897,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7616,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z270,(R (R Z3998 u32 32) u96 96),Z7806,Z270⟩,⟨Z956,Z5105,Z956,Z956⟩,⟨Z1902,(R Z5765 u120 120),Z1902,Z1902⟩,⟨(R u62 Z2774 62),Z7059,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R Z5270 u112 112),Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u120 120),Z6716,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7258,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z581,(R Z4742 u107 107),Z581,Z581⟩,⟨Z1384,(R Z5412 u120 120),Z1384,Z1384⟩,⟨Z2334,Z6834,Z2334,Z2334⟩,⟨Z3505,Z7457,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R Z4914 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u82 Z2596 82),Z6927,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3719,Z7639,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7659,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z4939 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R Z5612 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2620,Z6934,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u66 66),Z4033,Z7812,(R Z294 u66 66)⟩,⟨Z967,(R (R (R Z5118 u32 32) u96 96) u107 107),Z967,Z967⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨(R u62 Z2786 62),Z7069,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z440,(R (R Z4447 u32 32) u96 96),Z440,Z440⟩,⟨(R u7 Z1141 7),(R Z5277 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6729,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7265,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4753,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1389 u92 92),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6849,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3517,Z7464,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7708,(R u65 Z29 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R (R Z4988 u32 32) u96 96) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u36 Z1771 36),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2651,Z6973,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z321 71),(R Z4179 u120 120),Z7830,(R u71 Z321 71)⟩,⟨(R u82 Z999 82),Z5152,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1954,(R (R Z5808 u107 107) u120 120),Z1954,Z1954⟩,⟨Z2864,Z7119,Z2864,Z2864⟩⟩,⟨⟨Z485,Z4536,Z485,Z485⟩,⟨Z1182,Z5303,Z1182,Z1182⟩,⟨Z2160,Z6759,Z2160,Z2160⟩,⟨Z3335,Z7292,Z3335,Z3335⟩⟩,⟨⟨Z632,(R Z4790 u107 107),Z632,Z632⟩,⟨(R Z1469 u61 61),(R (R Z5474 u107 107) u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2407 63),Z6866,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,Z7486,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7771,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z891 82),Z5030,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u36 Z1826 36),(R (R Z5718 u107 107) u112 112),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2670,Z7007,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),Z7851,(R u7 Z338 7)⟩,⟨Z1047,(R Z5184 u120 120),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z5853,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2904 u64 64),Z7170,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4612 u107 107) u120 120),Z525,Z525⟩,⟨(R u57 Z1248 57),(R (R Z5348 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6786,Z2207,Z2207⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R (R Z4831 u32 32) u96 96) u112 112),Z663,Z663⟩,⟨(R u62 Z1518 62),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2475 u64 64),Z6884,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3645,Z7602,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,Z7791,(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,Z5078,Z926,Z926⟩,⟨(R u36 Z1844 36),(R Z5747 u120 120),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2743 u61 61),Z7029,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4429 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1078,(R (R Z5242 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u36 Z2035 36),Z6649,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7226,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),Z4679,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5386 u107 107),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),Z6817,(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,⟨Z3456,Z7419,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4886 u112 112) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5569 u112 112) u120 120),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6908,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7625,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7672,(R u1 Z12 1)⟩,⟨Z762,Z4956,Z762,Z762⟩,⟨(R u36 Z1726 36),(R (R (R (R Z5618 u32 32) u96 96) u107 107) u112 112),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2635,Z6940,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z305 7),Z4092,Z7817,(R u7 Z305 7)⟩,⟨(R u28 Z975 28),(R (R Z5122 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1923,(R Z5780 u120 120),Z1923,Z1923⟩,⟨(R u62 Z2792 62),Z7075,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z459,(R (R Z4452 u32 32) u96 96),Z459,Z459⟩,⟨(R u7 Z1148 7),(R (R Z5282 u107 107) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3192 62),Z7273,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4762,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1393,(R (R Z5438 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6854,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,Z7468,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,Z7717,(R u65 Z33 65)⟩,⟨Z811,Z5007,Z811,Z811⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5640 u32 32) u96 96) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2657,Z6981,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4203 u32 32) u96 96),Z7835,(R u71 Z326 71)⟩,⟨Z1006,(R (R Z5158 u107 107) u112 112),Z1006,Z1006⟩,⟨(R Z1973 u118 118),(R (R Z5820 u112 112) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7143,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4554 u107 107),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R Z1206 u32 32),(R Z5318 u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,⟨Z3357,Z7299,Z3357,Z3357⟩⟩,⟨⟨Z646,Z4802,Z646,Z646⟩,⟨Z1484,(R Z5488 u112 112),Z1484,Z1484⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6871,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3585,Z7577,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3839,Z7775,(R u36 Z160 36)⟩,⟨(R u82 Z897 82),(R Z5038 u112 112),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u36 Z1830 36),Z5727,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2679,Z7015,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4371 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1054,Z5198,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6029,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z7195,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4632,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1271 121),(R Z5366 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6790,Z2242,Z2242⟩,⟨Z3425,Z7375,Z3425,Z3425⟩⟩,⟨⟨Z677,(R (R (R Z4835 u32 32) u96 96) u120 120),Z677,Z677⟩,⟨Z1565,(R (R Z5516 u32 32) u96 96),Z1565,Z1565⟩,⟨(R Z2480 u64 64),Z6889,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3653,Z7607,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,Z7796,(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z5084,Z943,Z943⟩,⟨Z1893,(R Z5756 u107 107),Z1893,Z1893⟩,⟨Z2761,Z7038,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1098 u18 18),(R Z5259 u107 107),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u36 Z2042 36),Z6685,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7237,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4711 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),Z5393,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2304,Z6823,Z2304,Z2304⟩,⟨Z3471,Z7435,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z4894,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5598 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6916,Z2563,Z2563⟩,⟨Z3708,Z7629,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,Z7681,(R u1 Z16 1)⟩,⟨Z776,(R (R Z4980 u32 32) u96 96),Z776,Z776⟩,⟨Z1746,(R (R (R (R Z5622 u32 32) u96 96) u107 107) u120 120),Z1746,Z1746⟩,⟨Z2642,Z6962,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4139 u32 32) u96 96),Z7822,(R u7 Z312 7)⟩,⟨(R u28 Z979 28),(R Z5141 u112 112),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1931,(R Z5792 u107 107),Z1931,Z1931⟩,⟨(R u63 Z2830 63),Z7098,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z469,(R (R (R Z4459 u32 32) u96 96) u120 120),Z469,Z469⟩,⟨(R u71 Z1163 71),(R Z5289 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z6749,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7277,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4768,Z615,Z615⟩,⟨(R u28 Z1408 28),(R Z5457 u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 Z2362 62),Z6858,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3545,Z7472,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7725,(R u1 Z39 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5013,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1817 u107 107),(R Z5708 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2661,Z6987,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z330 71),Z4260,Z7843,(R u71 Z330 71)⟩,⟨Z1015,Z5167,Z1015,Z1015⟩,⟨Z1977,(R Z5829 u120 120),Z1977,Z1977⟩,⟨Z2882,Z7153,Z2882,Z2882⟩⟩,⟨⟨Z499,(R Z4590 u107 107),Z499,Z499⟩,⟨(R Z1229 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6772,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3376,Z7325,Z3376,Z3376⟩⟩,⟨⟨Z651,Z4807,Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z5494,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6876,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3594,Z7582,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3866,Z7779,(R Z188 u66 66)⟩,⟨(R u82 Z905 82),(R Z5044 u120 120),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u36 Z1834 36),(R Z5733 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2696,Z7019,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z362 71),Z4392,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1064,(R Z5219 u120 120),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z6333,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7200,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z547,(R Z4638 u120 120),Z547,Z547⟩,⟨(R u121 Z1279 121),Z5374,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2247 36),Z6809,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3443,Z7382,Z3443,Z3443⟩⟩,⟨⟨Z689,Z4860,Z689,Z689⟩,⟨(R u63 Z1571 63),Z5536,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7613,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z267,Z3976,Z7801,Z267⟩,⟨Z948,(R Z5095 u112 112),Z948,Z948⟩,⟨Z1898,Z5762,Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),Z7052,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4438 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u82 Z1108 82),Z5264,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u36 Z2049 36),Z6713,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3033 57),Z7244,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z576,Z4737,Z576,Z576⟩,⟨Z1378,(R Z5405 u120 120),Z1378,Z1378⟩,⟨(R Z2319 u61 61),Z6831,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,Z7453,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4908 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R (R Z5602 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u18 18),Z6924,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3715,Z7635,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7701,(R u65 Z25 65)⟩,⟨Z785,(R (R (R Z4984 u32 32) u96 96) u112 112),Z785,Z785⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5628 u32 32) u96 96),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2646,Z6968,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z4168,Z7826,(R u7 Z317 7)⟩,⟨Z989,(R Z5148 u107 107),Z989,Z989⟩,⟨Z1948,(R (R (R Z5799 u107 107) u112 112) u120 120),Z1948,Z1948⟩,⟨(R u63 Z2839 63),Z7107,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z476,Z4524,Z476,Z476⟩,⟨(R u71 Z1171 71),(R (R Z5295 u112 112) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨Z3318,Z7286,Z3318,Z3318⟩⟩,⟨⟨Z626,Z4774,Z626,Z626⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),(R Z5466 u112 112),(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,⟨(R u62 Z2368 62),Z6862,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3563,Z7482,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,Z7729,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5022 u107 107) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1822 36),Z5712,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z7002,Z2665,Z2665⟩⟩,⟨⟨Z334,(R (R Z4317 u32 32) u96 96),Z7847,Z334⟩,⟨Z1032,(R Z5174 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5840 u112 112) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7163,Z2897,Z2897⟩⟩,⟨⟨Z518,(R (R Z4596 u107 107) u112 112),Z518,Z518⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5344 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2190,Z6777,Z2190,Z2190⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩,⟨⟨Z655,(R (R Z4827 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1499 u125 125),(R Z5500 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,Z6880,Z2459,Z2459⟩,⟨Z3611,Z7587,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7787,Z194⟩,⟨(R u82 (R Z914 u66 66) 82),(R (R Z5060 u32 32) u96 96),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨(R u36 Z1838 36),Z5739,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2719,Z7025,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1073,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1073,Z1073⟩,⟨(R u71 Z2023 71),Z6525,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7221,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4659 u112 112),Z553,Z553⟩,⟨(R u28 Z1291 28),Z5378,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z6813,Z2255,Z2255⟩,⟨Z3449,Z7391,Z3449,Z3449⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4871 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1591,Z5545,Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z7617,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z287,(R (R Z3999 u32 32) u96 96),Z7808,Z287⟩,⟨Z958,(R Z5108 u112 112),Z958,Z958⟩,⟨Z1903,(R Z5768 u112 112),Z1903,Z1903⟩,⟨(R u62 Z2777 62),Z7060,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6718,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3059 121),Z7259,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z583,(R Z4744 u112 112),Z583,Z583⟩,⟨Z1385,(R (R Z5418 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2336,Z6835,Z2336,Z2336⟩,⟨Z3506,Z7458,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),Z4921,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u82 Z2602 82),Z6928,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3721,Z7652,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,Z7665,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4941,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1714 36),(R (R Z5613 u32 32) u96 96),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2623,Z6937,Z2623,Z2623⟩⟩,⟨⟨(R Z295 u66 66),Z4036,Z7813,(R Z295 u66 66)⟩,⟨Z968,(R (R Z5119 u32 32) u96 96),Z968,Z968⟩,⟨Z1920,Z5775,Z1920,Z1920⟩,⟨(R u62 Z2787 62),Z7070,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z452,(R (R Z4448 u32 32) u96 96),Z452,Z452⟩,⟨(R u7 Z1143 7),(R (R Z5278 u107 107) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7267,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z594,(R (R Z4755 u32 32) u96 96),Z594,Z594⟩,⟨(R Z1390 u92 92),(R (R Z5435 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6851,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,Z7465,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7713,(R u65 Z30 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5002,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u36 Z1773 36),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,Z6975,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z322 71),Z4192,Z7831,(R u71 Z322 71)⟩,⟨(R u82 Z1000 82),Z5153,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1957,(R (R Z5811 u107 107) u120 120),Z1957,Z1957⟩,⟨(R (R Z2872 u120 120) u127 127),Z7121,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u66 66),Z4539,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨Z1195,(R Z5304 u120 120),Z1195,Z1195⟩,⟨Z2161,Z6760,Z2161,Z2161⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩,⟨⟨Z635,Z4791,Z635,Z635⟩,⟨(R Z1470 u61 61),(R Z5476 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2409 63),Z6867,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3581,Z7488,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,Z7772,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z892 82),Z5032,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u36 Z1827 36),(R Z5721 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2672 36),Z7009,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4342 u112 112),Z7852,(R u7 Z339 7)⟩,⟨Z1049,(R Z5187 u120 120),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5854 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),Z7186,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z531,(R Z4623 u112 112),Z531,Z531⟩,⟨(R u121 Z1265 121),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6787,Z2210,Z2210⟩,⟨Z3415,Z7368,Z3415,Z3415⟩⟩,⟨⟨Z664,(R (R Z4832 u32 32) u96 96),Z664,Z664⟩,⟨(R u62 Z1519 62),(R (R Z5513 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2477 u64 64),Z6885,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3647,Z7603,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7792,(R u71 (R u65 Z221 65) 71)⟩,⟨Z938,(R Z5079 u107 107),Z938,Z938⟩,⟨Z1871,(R Z5753 u107 107),Z1871,Z1871⟩,⟨(R Z2744 u61 61),Z7030,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z386,(R (R Z4431 u32 32) u96 96),Z386,Z386⟩,⟨Z1079,(R (R Z5243 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u36 Z2036 36),Z6653,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7227,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4680,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1341,(R (R Z5387 u107 107) u120 120),Z1341,Z1341⟩,⟨Z2295,Z6818,Z2295,Z2295⟩,⟨Z3458,Z7421,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),Z4889,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5572,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z6910,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7626,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7673,(R u1 Z13 1)⟩,⟨Z765,Z4960,Z765,Z765⟩,⟨Z1729,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1729,Z1729⟩,⟨Z2637,Z6941,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z306 7),(R Z4096 u112 112),Z7818,(R u7 Z306 7)⟩,⟨Z976,(R (R Z5123 u32 32) u96 96),Z976,Z976⟩,⟨Z1924,(R Z5783 u120 120),Z1924,Z1924⟩,⟨Z2825,Z7077,Z2825,Z2825⟩⟩,⟨⟨Z461,(R (R Z4455 u32 32) u96 96),Z461,Z461⟩,⟨(R u7 Z1149 7),(R Z5285 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6739,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3193 62),Z7274,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4763,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1396 28),(R (R Z5439 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2356 62),Z6855,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3531,Z7469,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3801,Z7719,(R (R u65 Z34 65) u66 66)⟩,⟨(R u1 Z823 1),Z5008,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),(R (R Z5643 u32 32) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,Z6983,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4204 u32 32) u96 96),Z7836,(R u71 Z327 71)⟩,⟨(R u82 Z1008 82),(R Z5160 u107 107),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5823,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7145,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z492 u66 66),(R Z4564 u112 112),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1207 u32 32),Z5322,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2171,Z6764,Z2171,Z2171⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨Z647,Z4803,Z647,Z647⟩,⟨Z1485,(R Z5489 u112 112),Z1485,Z1485⟩,⟨(R (R Z2449 u107 107) u112 112),Z6872,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3586,Z7579,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3840,Z7776,(R u36 Z161 36)⟩,⟨(R u82 Z899 82),(R (R Z5039 u112 112) u120 120),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z1831 36),Z5728,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2682 36),Z7016,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4372 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1056,(R Z5205 u120 120),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z6213,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z7197,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4634,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u121 Z1274 121),Z5367,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6791,Z2243,Z2243⟩,⟨Z3427,Z7378,Z3427,Z3427⟩⟩,⟨⟨Z679,(R Z4852 u112 112),Z679,Z679⟩,⟨(R u63 Z1566 63),(R (R Z5517 u32 32) u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2507,Z6890,Z2507,Z2507⟩,⟨Z3654,Z7608,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z7798,Z247⟩,⟨Z944,(R Z5085 u120 120),Z944,Z944⟩,⟨Z1894,(R Z5757 u107 107),Z1894,Z1894⟩,⟨Z2764,Z7044,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1100,(R Z5261 u112 112),Z1100,Z1100⟩,⟨Z2044,Z6689,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7240,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4712 u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1350 28),(R Z5394 u120 120),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2310,Z6825,Z2310,Z2310⟩,⟨Z3472,Z7437,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R Z4895 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z6919,Z2581,Z2581⟩,⟨Z3710,Z7630,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z7682,(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R (R Z4981 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1755,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1755,Z1755⟩,⟨Z2643,Z6964,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4140 u32 32) u96 96),Z7823,(R u7 Z314 7)⟩,⟨Z980,Z5142,Z980,Z980⟩,⟨Z1935,(R (R Z5793 u107 107) u120 120),Z1935,Z1935⟩,⟨(R u63 Z2833 63),Z7100,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z470,(R (R (R Z4460 u32 32) u96 96) u120 120),Z470,Z470⟩,⟨(R u71 Z1165 71),(R Z5292 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7283,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4769,Z620,Z620⟩,⟨(R (R u28 Z1415 28) u32 32),Z5458,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2364 62),Z6859,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3546,Z7473,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7726,(R u1 Z40 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5014 u112 112),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u36 Z1819 36),Z5709,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2662,Z6988,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u32 32) u96 96),Z7844,(R u71 Z331 71)⟩,⟨(R Z1021 u92 92),Z5168,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5832 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7154,Z2884,Z2884⟩⟩,⟨⟨Z503,(R Z4591 u107 107),Z503,Z503⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5341 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2186 u122 122),Z6774,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3378,Z7328,Z3378,Z3378⟩⟩,⟨⟨Z652,Z4808,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z5495,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6877,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3596,Z7584,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3868,Z7780,(R (R Z189 u66 66) u100 100)⟩,⟨(R u82 Z908 82),Z5047,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u36 Z1835 36),(R Z5734 u112 112),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u124 Z2701 124),Z7021,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1067,(R (R Z5222 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z6337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7201,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4640 u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1280 121),(R Z5375 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2249,Z6810,Z2249,Z2249⟩,⟨Z3445,Z7387,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u94 94),(R Z4861 u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1572 63),(R Z5539 u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7614,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z268,Z3992,Z7802,Z268⟩,⟨Z950,Z5098,Z950,Z950⟩,⟨Z1899,Z5763,Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),Z7055,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4439 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u82 Z1114 82),(R Z5265 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6714,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3034 57),Z7246,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z577,(R (R Z4738 u32 32) u96 96),Z577,Z577⟩,⟨Z1379,Z5408,Z1379,Z1379⟩,⟨(R Z2320 u61 61),Z6832,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,Z7454,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),Z4911,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),(R (R Z5603 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u18 18),Z6925,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3716,Z7636,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z7703,(R u65 Z26 65)⟩,⟨Z795,(R (R Z4985 u32 32) u96 96),Z795,Z795⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R (R Z5629 u32 32) u96 96) u120 120),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2647,Z6969,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z318 71),Z4172,Z7827,(R u71 Z318 71)⟩,⟨(R u28 Z990 28),Z5149,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1949,(R Z5803 u107 107),Z1949,Z1949⟩,⟨(R u63 Z2843 63),Z7111,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z478,(R Z4527 u112 112),Z478,Z478⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,Z6756,Z2154,Z2154⟩,⟨Z3319,Z7287,Z3319,Z3319⟩⟩,⟨⟨Z628,Z4776,Z628,Z628⟩,⟨Z1447,Z5467,Z1447,Z1447⟩,⟨Z2401,Z6863,Z2401,Z2401⟩,⟨Z3564,Z7483,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,Z7730,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1823 36),Z5713,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2666,Z7003,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4319 u32 32) u96 96),Z7848,(R u7 Z335 7)⟩,⟨Z1038,(R (R Z5175 u112 112) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5843 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2899 u64 64),Z7164,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z519,(R Z4600 u107 107),Z519,Z519⟩,⟨Z1235,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1235,Z1235⟩,⟨Z2194,Z6778,Z2194,Z2194⟩,⟨Z3386,Z7349,Z3386,Z3386⟩⟩,⟨⟨Z656,(R (R Z4828 u32 32) u96 96),Z656,Z656⟩,⟨(R u62 Z1507 62),(R Z5503 u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2461,Z6881,Z2461,Z2461⟩,⟨Z3613,Z7598,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,Z7788,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 (R Z915 u66 66) 82),(R Z5070 u120 120),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R u36 Z1839 36),(R Z5740 u120 120),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2735,Z7026,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z367 71),(R Z4412 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1074,(R (R Z5239 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2024,Z6581,Z2024,Z2024⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4663 u112 112) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1300 28),(R Z5379 u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2257 36),Z6814,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3452,Z7393,Z3452,Z3452⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4876 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1600 u96 96),(R Z5548 u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2544 121),Z6899,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,Z7619,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4000 u32 32) u96 96),Z7809,Z288⟩,⟨Z961,Z5111,Z961,Z961⟩,⟨Z1905,(R Z5769 u112 112),Z1905,Z1905⟩,⟨(R u62 Z2780 62),Z7061,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6720,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7261,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z585,Z4745,Z585,Z585⟩,⟨Z1386,Z5427,Z1386,Z1386⟩,⟨Z2339,Z6837,Z2339,Z2339⟩,⟨Z3510,Z7459,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4924 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6929,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3722,Z7653,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7668,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4945 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2632,Z6938,Z2632,Z2632⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4071 u32 32) u96 96),Z7814,(R Z296 u66 66)⟩,⟨Z969,(R (R (R Z5120 u32 32) u96 96) u112 112),Z969,Z969⟩,⟨Z1921,(R Z5776 u120 120),Z1921,Z1921⟩,⟨(R u62 Z2789 62),Z7073,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z453,(R (R Z4450 u32 32) u96 96),Z453,Z453⟩,⟨(R u7 Z1145 7),(R Z5279 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3189 62),Z7268,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4759 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1391 u92 92),(R (R (R Z5436 u32 32) u96 96) u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2347 u125 125),Z6852,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,Z7466,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,Z7714,(R u65 Z31 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5004,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1791,(R (R Z5638 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2655,Z6976,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z324 71),Z4200,Z7832,(R u71 Z324 71)⟩,⟨Z1002,(R Z5154 u120 120),Z1002,Z1002⟩,⟨Z1963,(R Z5817 u112 112),Z1963,Z1963⟩,⟨(R (R Z2873 u120 120) u127 127),Z7124,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z488 u66 66),Z4540,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R Z1203 u32 32),(R Z5307 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,Z6761,Z2162,Z2162⟩,⟨Z3353,Z7295,Z3353,Z3353⟩⟩,⟨⟨Z641,Z4795,Z641,Z641⟩,⟨(R Z1472 u61 61),(R (R Z5478 u107 107) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2411 63),Z6868,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3582,Z7567,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,Z7773,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z894 82),(R Z5036 u112 112),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u36 Z1828 36),(R (R Z5722 u107 107) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2676 36),Z7010,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4350,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,(R (R Z5195 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5857 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z7189,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z540,(R Z4624 u112 112),Z540,Z540⟩,⟨(R u121 Z1268 121),Z5363,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6788,Z2212,Z2212⟩,⟨Z3422,Z7372,Z3422,Z3422⟩⟩,⟨⟨Z675,(R (R Z4833 u32 32) u96 96),Z675,Z675⟩,⟨(R u62 Z1520 62),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2478 u64 64),Z6886,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3649,Z7604,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7793,(R u71 (R u65 Z231 65) 71)⟩,⟨Z940,Z5080,Z940,Z940⟩,⟨Z1873,(R (R Z5754 u107 107) u112 112),Z1873,Z1873⟩,⟨Z2757,Z7033,Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z4432 u32 32) u96 96),Z387,Z387⟩,⟨Z1080,(R (R (R Z5244 u32 32) u96 96) u120 120),Z1080,Z1080⟩,⟨Z2038,Z6673,Z2038,Z2038⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7231,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z562 28),Z4696,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1346 28),(R Z5390 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2297,Z6820,Z2297,Z2297⟩,⟨Z3469,Z7423,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),Z4890,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),(R Z5574 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2556,Z6911,Z2556,Z2556⟩,⟨Z3677,Z7627,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7678,(R u1 Z14 1)⟩,⟨Z771,Z4961,Z771,Z771⟩,⟨Z1743,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1743,Z1743⟩,⟨Z2638,Z6942,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z308 7),Z4108,Z7820,(R u7 Z308 7)⟩,⟨Z977,(R (R (R Z5124 u32 32) u96 96) u120 120),Z977,Z977⟩,⟨Z1925,(R Z5790 u107 107),Z1925,Z1925⟩,⟨Z2826,Z7078,Z2826,Z2826⟩⟩,⟨⟨Z462,(R (R Z4456 u32 32) u96 96),Z462,Z462⟩,⟨(R u71 Z1158 71),Z5287,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6744,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7275,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4764,Z599,Z599⟩,⟨(R u28 Z1397 28),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2358 62),Z6856,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3533,Z7470,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7723,(R u1 Z36 1)⟩,⟨(R u1 Z830 1),(R Z5009 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5644 u32 32) u96 96) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2659,Z6985,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z328 71),Z4240,Z7837,(R u71 Z328 71)⟩,⟨(R u82 Z1009 82),(R (R Z5162 u107 107) u120 120),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5824,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2877 u127 127),Z7148,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z493,Z4572,Z493,Z493⟩,⟨Z1209,Z5323,Z1209,Z1209⟩,⟨Z2177,Z6767,Z2177,Z2177⟩,⟨Z3373,Z7302,Z3373,Z3373⟩⟩,⟨⟨Z649,(R Z4804 u107 107),Z649,Z649⟩,⟨Z1487,(R Z5490 u112 112),Z1487,Z1487⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6874,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3589,Z7580,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3854,Z7777,Z162⟩,⟨(R u82 Z901 82),Z5042,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z1832 36),(R Z5729 u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2685 36),Z7017,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4384,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1058,(R (R Z5209 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2013 71),Z6273,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4635,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1276 121),(R Z5370 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),Z6806,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3428,Z7379,Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4856 u120 120),Z680,Z680⟩,⟨(R u63 Z1568 63),(R (R (R Z5518 u32 32) u96 96) u120 120),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7610,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z262,Z3885,Z7799,Z262⟩,⟨Z945,(R (R Z5089 u32 32) u96 96),Z945,Z945⟩,⟨Z1895,(R (R Z5758 u107 107) u120 120),Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),Z7046,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1101 u18 18),Z5262,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u36 Z2047 36),Z6701,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7241,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨Z1358,(R Z5399 u112 112),Z1358,Z1358⟩,⟨(R Z2316 u61 61),Z6826,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3473,Z7440,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R Z4898 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R (R Z5600 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u18 18),Z6920,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3712,Z7631,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7684,(R u1 Z18 1)⟩,⟨Z780,(R (R (R Z4982 u32 32) u96 96) u107 107),Z780,Z780⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R Z5626 u32 32) u96 96),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2644,Z6965,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),(R Z4155 u107 107),Z7824,(R u7 Z315 7)⟩,⟨(R u28 Z987 28),Z5144,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,(R (R Z5796 u107 107) u112 112),Z1937,Z1937⟩,⟨(R u63 Z2834 63),Z7103,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z472,Z4522,Z472,Z472⟩,⟨(R u71 Z1167 71),(R Z5293 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z6752,Z2141,Z2141⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7284,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4770,Z621,Z621⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),Z5459,(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨(R u62 Z2365 62),Z6860,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3547,Z7479,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7727,(R u1 Z42 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5015,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u36 Z1820 36),(R Z5710 u112 112),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2663,Z6990,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4264 u32 32) u96 96),Z7845,(R u71 Z332 71)⟩,⟨Z1023,(R Z5169 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5838 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,Z7156,Z2885,Z2885⟩⟩,⟨⟨Z514,(R (R Z4594 u107 107) u112 112),Z514,Z514⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5342 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6775,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3382,Z7330,Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4810 u120 120),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5496 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2455,Z6878,Z2455,Z2455⟩,⟨Z3609,Z7585,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3873,Z7781,(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 (R Z911 u66 66) 82),(R Z5048 u120 120),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨(R u36 Z1836 36),(R (R Z5735 u112 112) u120 120),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u124 Z2707 124),Z7022,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u71 Z364 71),Z4404,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1070,(R (R Z5236 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z6341,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z7216,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4652 u112 112),Z551,Z551⟩,⟨Z1282,Z5376,Z1282,Z1282⟩,⟨(R u36 Z2251 36),Z6811,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3446,Z7388,Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4868 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),Z5543,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2538 121),Z6896,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z269,Z3996,Z7803,Z269⟩,⟨Z952,(R (R Z5102 u32 32) u96 96),Z952,Z952⟩,⟨Z1900,Z5764,Z1900,Z1900⟩,⟨(R Z2771 u125 125),Z7056,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4440 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5269,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6715,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7247,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z579,Z4741,Z579,Z579⟩,⟨Z1381,(R Z5409 u120 120),Z1381,Z1381⟩,⟨Z2332,Z6833,Z2332,Z2332⟩,⟨Z3503,Z7456,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),(R Z4912 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R (R Z5604 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u82 Z2590 82),Z6926,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3718,Z7638,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,Z7705,(R u65 Z27 65)⟩,⟨(R Z805 u96 96),(R (R Z4986 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1765,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1765,Z1765⟩,⟨Z2648,Z6970,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z319 71),Z4176,Z7828,(R u71 Z319 71)⟩,⟨(R Z993 u18 18),(R Z5150 u112 112),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z1950,(R (R Z5804 u107 107) u120 120),Z1950,Z1950⟩,⟨Z2848,Z7114,Z2848,Z2848⟩⟩,⟨⟨Z479,(R Z4528 u112 112),Z479,Z479⟩,⟨(R u71 Z1174 71),Z5299,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,Z6757,Z2157,Z2157⟩,⟨Z3322,Z7288,Z3322,Z3322⟩⟩,⟨⟨Z629,(R Z4777 u112 112),Z629,Z629⟩,⟨Z1450,Z5469,Z1450,Z1450⟩,⟨Z2402,Z6864,Z2402,Z2402⟩,⟨Z3566,Z7484,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,Z7769,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5026 u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1824 36),(R Z5714 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2667,Z7005,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4320 u32 32) u96 96),Z7849,(R u7 Z336 7)⟩,⟨Z1041,Z5178,Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R (R Z5844 u112 112) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2900 u64 64),Z7166,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z520,(R Z4602 u107 107),Z520,Z520⟩,⟨(R u57 Z1239 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6784,Z2196,Z2196⟩,⟨Z3388,Z7362,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R (R Z4829 u32 32) u96 96) u107 107),Z657,Z657⟩,⟨(R u62 Z1509 62),(R (R Z5510 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6882,Z2463,Z2463⟩,⟨Z3620,Z7599,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,Z7789,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z5075 u32 32) u96 96),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u36 Z1842 36),Z5743,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2740 u61 61),Z7027,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4427 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1075,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1075,Z1075⟩,⟨Z2030,Z6589,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4664 u112 112) u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1313 u18 18),(R Z5382 u107 107),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u36 Z2260 36),Z6815,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3454,Z7396,Z3454,Z3454⟩⟩,⟨⟨Z705,Z4877,Z705,Z705⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5559 u112 112),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6900,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z7622,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z289,Z4020,Z7810,Z289⟩,⟨Z964,(R (R Z5116 u32 32) u96 96),Z964,Z964⟩,⟨Z1908,(R Z5770 u112 112),Z1908,Z1908⟩,⟨(R u62 Z2781 62),Z7063,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z5273,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6725,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7262,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z587,Z4746,Z587,Z587⟩,⟨Z1387,(R (R Z5432 u32 32) u96 96),Z1387,Z1387⟩,⟨(R (R Z2342 u110 110) u125 125),Z6838,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3514,Z7461,Z3514,Z3514⟩⟩,⟨⟨(R u71 Z745 71),Z4927,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6931,Z2613,Z2613⟩,⟨Z3733,Z7656,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41149 ok41149)
