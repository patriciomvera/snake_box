import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23429 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981884780365135883) (lf 155653) (lf 155653)) (node (lf 11074289796) (lf 14227767348) (lf 11074289796) (lf 11074289796)) (node (lf 114912724033677) (lf 12751405118) (lf 114912724033677) (lf 114912724033677)) (lf 17248805055)) (node (node (lf 7527046280383705464964) (lf 1671307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8265042170506912530496) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 693635712381304852) (lf 121510330671253) (lf 121510330671253)) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 10469408796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 16442818572) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 104465953390654) (lf 1843297) (lf 1843297)) (lf 3211631)) (node (node (lf 2214846491) (lf 1008922871206674472) (lf 2214846491) (lf 2214846491)) (node (lf 1459205866317692932) (lf 127553416003606) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 131407411962027) (lf 1105960))) (node (node (node (lf 1597579) (lf 112162668757003) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 8265006136212335362102) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 122059750096976) (lf 7449731143) (lf 7449731143)) (lf 3252619)) (node (node (lf 1695879) (lf 1117009263874179079) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 15705047104) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 828747003898052630) (lf 66526426865737) (lf 66526426865737)) (lf 3391803)) (node (node (lf 10738647188) (lf 8486340029205837201436) (lf 10738647188) (lf 10738647188)) (node (lf 106115691405471) (lf 16443621486) (lf 106115691405471) (lf 106115691405471)) (lf 1153045214564941984) (lf 3219847)) (node (node (lf 14966579355) (lf 12215222326) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 96767761055776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055) (lf 116559776374868))) (node (node (node (lf 13221798021) (lf 954868683179196480) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 9150539923744552026166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396644407632502259728) (lf 8781325796003048243212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260687)) (node (node (lf 14027071633) (lf 1117015860944044043) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 1035947774753685594) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 747685504979615776) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227973)) (node (node (lf 120409073885339) (lf 8486484144393913319452) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 84671790792716) (lf 175926222913568) (lf 175926222913568)) (lf 108203214782563847118798918) (lf 837755301926486044)) (node (node (lf 123708011454623) (lf 1117015864433901664) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933703852101) (lf 107763280150566) (lf 48933703852101) (lf 48933703852101)) (lf 1666396739890462770) (lf 102263641554996))) (node (node (node (lf 1663115) (lf 954873081225707592) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 109963645616186) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 855785093665898508) (lf 6107586627) (lf 6107586627)) (lf 3391773)) (node (node (lf 1220629) (lf 900805692213231644) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 136353669906516) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 7674638259462424887334) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440987)) (node (node (lf 1279039888305586188) (lf 426024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 91269397528596) (lf 4765294659) (lf 4765294659)) (lf 1908841) (lf 10469212171)) (node (node (lf 2886000675) (lf 1116994970222805044) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 108863462883376) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161176) (lf 15704612916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 14630469684) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 127556503011396) (lf 936861435992506508) (lf 936861435992506508)) (lf 17181687998)) (node (node (lf 647215) (lf 136353133191288) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 13691781184) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7453205263087864905748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260721)) (node (node (lf 10256632915856606773254) (lf 7379517370382741323804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107357) (lf 16442982432) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 1071984267011932264) (lf 53332287299617) (lf 53332287299617)) (lf 3359091)) (node (node (lf 2080595991) (lf 1008926169741606952) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 91269800181786) (lf 117111747289283) (lf 117111747289283)) (lf 130857656139946) (lf 136348770959400))) (node (node (node (lf 7158066364012550996100) (lf 954865384912748602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8043681236124437119030) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966989007) (lf 15570108504) (lf 14966989007) (lf 14966989007)) (lf 3482023)) (node (node (lf 7600842271574581133446) (lf 14630469643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 8043735289215570313288) (lf 3959840787) (lf 3959840787)) (node (lf 50033349713947) (lf 6272613645666841002010) (lf 50033349713947) (lf 50033349713947)) (lf 3211583)) (node (node (lf 12349341844) (lf 8486367050803601473564) (lf 12349341844) (lf 12349341844)) (node (lf 12953575583) (lf 1103503965234642976) (lf 12953575583) (lf 12953575583)) (lf 1859683) (lf 85764591550475)) (node (node (lf 1318945) (lf 1116998272247857216) (lf 1318945) (lf 1318945)) (node (lf 13490512067) (lf 114359947362336) (lf 13490512067) (lf 13490512067)) (lf 7449944113) (lf 119858311290970))) (node (node (node (lf 581639) (lf 981890281211904064) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1053962171786674230) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 7010456379322219577356) (lf 123709085556937) (lf 123709085556937)) (lf 3162391)) (node (node (lf 1543675923) (lf 15436177510) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 15436709990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 855785095008075808) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 8043492070650799079562) (lf 15704752156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 93467883945996) (lf 106115691323553) (lf 106115691323553)) (lf 128108608643271) (lf 900805696709787676)) (node (node (lf 106113677893777) (lf 837769590141796404) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614661) (lf 11140792358) (lf 114912455614661) (lf 114912455614661)) (lf 1859795) (lf 105562444922932))) (node (node (node (lf 1206973497100812292) (lf 1008916276754251848) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3154468903) (lf 8265096210403906191418) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (lf 3211553)) (node (node (lf 46732801187861) (lf 10469310492) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 1053965472737525850) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321423) (lf 1044926379995103270) (lf 15101321423) (lf 15101321423)) (lf 3211615)) (node (node (lf 86322065875085) (lf 12214255656) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 114359142055956) (lf 13356277955) (lf 13356277955)) (lf 66527500755017) (lf 128653330571292)) (node (node (lf 15235063971) (lf 981890277923356724) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 127555160834096) (lf 129207314784459) (lf 129207314784459)) (lf 140754200461496) (lf 837769590141796363)))) (node (node (node (node (lf 1335429) (lf 128655074705419) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 15435874356) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 13288276038) (lf 1695823) (lf 1695823)) (lf 2105569)) (node (node (lf 1302673) (lf 1008922871206674439) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 9150539929242110165056) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907031) (lf 765693306419363860) (lf 14966907031) (lf 14966907031)) (lf 3473717)) (node (node (lf 1499287) (lf 100066027552796) (lf 1499287) (lf 1499287)) (node (lf 1564735) (lf 2007224) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1044946171204403274) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375481)) (node (node (lf 6375596055) (lf 1035951066443415592) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 108861986488346) (lf 117111747289221) (lf 117111747289221)) (lf 1957999) (lf 100067101990966))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 9150485880549023481910) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (lf 3178765)) (node (node (lf 5435957261) (lf 128657491288154) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 720660608680460314) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408193)) (node (node (lf 50031738740763) (lf 109961632350236) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 134705745166440) (lf 12819325087) (lf 12819325087)) (lf 15504007363) (lf 85770967089180)) (node (node (lf 10625612834976808796176) (lf 116561924161620) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 12349374500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 663601) (lf 1409159))) (node (node (node (lf 1138699) (lf 12885426187) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 9150593966940080570422) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 8781343810401557757964) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293463)) (node (node (lf 10403094675) (lf 16643981323) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 7453340377673756033056) (lf 15101305037) (lf 15101305037)) (lf 3293515)) (node (node (lf 1286173) (lf 119858310889512) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 114358605185036) (lf 141300197695665) (lf 141300197695665)) (lf 131407143526599) (lf 954848892238331932)) (node (node (lf 15100813457) (lf 12214255668) (lf 15100813457) (lf 15100813457)) (node (lf 1044949476249747652) (lf 107763548586026) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2040053) (lf 13691346996))) (node (node (node (lf 112710479126669) (lf 13422911560) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8265123232001670463546) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 5903633724897170210836) (lf 14698569923) (lf 14698569923)) (lf 3178789)) (node (node (lf 14295408787) (lf 819740897712701468) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559987) (lf 136354072559706) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321375) (lf 1044928579018358826) (lf 15101321375) (lf 15101321375)) (lf 3440993)) (node (node (lf 121506840682637) (lf 1116994970222805032) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 87970996813846) (lf 13624729795) (lf 13624729795)) (lf 7047028777) (lf 11543863336)) (node (node (lf 12013887651) (lf 981894675969933364) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 13557497930) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2105565) (lf 900819990092513334)))) (node (node (node (node (lf 1335431) (lf 864793387331960843) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 7822257256844736544822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 13556711498) (lf 7449747535) (lf 7449747535)) (lf 17248821441)) (node (node (lf 1433739) (lf 14228185172) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899789974) (lf 101165002588180) (lf 14899789974) (lf 14899789974)) (lf 3408183)) (node (node (lf 12416376981) (lf 918836589034422300) (lf 12416376981) (lf 12416376981)) (node (lf 11732417495893935505438) (lf 16443326538) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 141302345490593) (lf 3473785)) (node (node (lf 12819112095) (lf 13691617332) (lf 12819112095) (lf 12819112095)) (node (lf 954873085387358340) (lf 127553684439066) (lf 954873085387358340) (lf 954873085387358340)) (lf 131407411994831) (lf 105564660129856))) (node (node (node (lf 11074117765) (lf 1116994970222805003) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 8043735279319965663286) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 8781316788803793485836) (lf 1712209) (lf 1712209)) (lf 3293453)) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856932) (lf 136352864600136) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 855785094605422618) (lf 122610245001371) (lf 122610245001371)) (lf 3522881)) (node (node (lf 102815008792731) (lf 8265096193911231774748) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 134705744511064) (lf 1581121) (lf 1581121)) (lf 1053968771877191842) (lf 819740897712504843)) (node (node (lf 10805829789) (lf 14228488276) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 11006574628) (lf 57729259987013) (lf 57729259987013)) (lf 974899) (lf 136350985707640))) (node (node (node (lf 614411) (lf 1116998268757737483) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 7822284280641524072506) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322158224) (lf 7453250294686092181516) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244315)) (node (node (lf 12013723795) (lf 136355146457208) (lf 12013723795) (lf 12013723795)) (node (lf 855785096552431766) (lf 8486511196778003169364) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832738461) (lf 101166076330020) (lf 14832738461) (lf 14832738461)) (lf 3490133)) (node (node (lf 18143888187405) (lf 13690634280) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 82473304375316) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1071984270166999238) (lf 1008892084880637959)) (node (node (lf 1335331) (lf 954865381221548084) (lf 1335331) (lf 1335331)) (node (lf 127557309112518) (lf 127554758180906) (lf 127557309112518) (lf 127557309112518)) (lf 7986798647) (lf 119852807651339))) (node (node (node (lf 112711552835717) (lf 119860458741850) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 9150593969139103825978) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 6493947549655459119124) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3309863)) (node (node (lf 14295408773) (lf 112160655441948) (lf 14295408773) (lf 14295408773)) (node (lf 105015911211163) (lf 15705309280) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 891809489148756016) (lf 14967070927) (lf 14967070927)) (lf 3424615)) (node (node (lf 8117414157133615939732) (lf 1117002666804314152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235375299) (lf 108861718052886) (lf 15235375299) (lf 15235375299)) (lf 16644907238) (lf 105562176487464)) (node (node (lf 29139809902597) (lf 119860458373172) (lf 29139809902597) (lf 29139809902597)) (node (lf 8634058124478159274122) (lf 107764890763326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1810621) (lf 112162400985142))))) (node (node (node (node (node (lf 548871) (lf 981884783653765174) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 1035944469373550644) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301325) (lf 108864805060676) (lf 121510062301325) (lf 121510062301325)) (lf 16040845503)) (node (node (lf 7527046286980775231620) (lf 15705145355) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 6272613642368306118676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244331)) (node (node (lf 1252017190627065862) (lf 1035913683047710748) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 855786745484361882) (lf 16442884116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 1044943977549987910) (lf 53332690018385) (lf 53332690018385)) (lf 3285391)) (node (node (lf 2214846487) (lf 14227767336) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 130851950936086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407411765419) (lf 327691))) (node (node (node (lf 1335443) (lf 112162669420602) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 105565330604086) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 127557308317776) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 136352327729216) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1044917583902081046) (lf 66526963769417) (lf 66526963769417)) (lf 3440955)) (node (node (lf 101165808402580) (lf 9150422815860589019164) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953575611) (lf 1103509461450686476) (lf 12953575611) (lf 12953575611)) (lf 9445746397716005126304) (lf 3416479)) (node (node (lf 12819095703) (lf 128655075672118) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 12349341728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911023) (lf 116559775957003))) (node (node (node (lf 1105927) (lf 954868679756480523) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 8265123229802647207990) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858317001) (lf 6125012663782550487052) (lf 114912858317001) (lf 114912858317001)) (lf 3178773)) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 128657491853402) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 828759099197227040) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293509)) (node (node (lf 120409073901723) (lf 123155772080156) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421881) (lf 87970325725196) (lf 106115691421881) (lf 106115691421881)) (lf 108203214782563847118798886) (lf 864776894657298443)) (node (node (lf 10805813393) (lf 15436447846) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 108862791794726) (lf 57729796874309) (lf 57729796874309)) (lf 2007267) (lf 102258474123275))) (node (node (node (lf 1155085) (lf 954873077803057163) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 13691732026) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 101164465717260) (lf 1745107) (lf 1745107)) (lf 3440925)) (node (node (lf 29139004465171) (lf 954848888546983964) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261814) (lf 1117021364676395092) (lf 136352328261814) (lf 136352328261814)) (node (lf 1576312652513787934) (lf 792724799788285990) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3490139)) (node (node (lf 88521223397517) (lf 136347495333928) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 93468420816916) (lf 5033730115) (lf 5033730115)) (lf 8121032807) (lf 10470121500)) (node (node (lf 11208532131) (lf 900825483422728244) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 111062486171696) (lf 129206509478091) (lf 129206509478091)) (lf 206716307046488) (lf 136348502523956)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1117012562409111604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990906280989769868) (lf 130855037943876) (lf 990906280989769868) (lf 990906280989769868)) (lf 140753462083774)) (node (node (lf 81605370723245044590002182) (lf 981901276059746388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477609) (lf 128656552230976) (lf 4362477609) (lf 4362477609)) (node (lf 1098999269653250196) (lf 720657310145576980) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3375413)) (node (node (lf 12282159251) (lf 918834390011133980) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 16443015204) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1044939574134636606) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391859)) (node (node (lf 4228112411) (lf 14630469672) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 93468823470106) (lf 117111747322053) (lf 117111747322053)) (lf 130857655943338) (lf 11543150603))) (node (node (node (lf 1089541) (lf 981886979388424203) (lf 1089541) (lf 1089541)) (node (lf 1342097980609806346) (lf 8265042165009354391606) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040730831) (lf 15972810840) (lf 16040730831) (lf 16040730831)) (lf 3514795)) (node (node (lf 1187857) (lf 14630871130) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 8265096218100487585864) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 828750302701420570) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309887)) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 1103509462792863776) (lf 105015911309471) (lf 105015911309471)) (lf 6913024067) (lf 85771235426332)) (node (node (lf 35736342749213) (lf 112163609215048) (lf 35736342749213) (lf 35736342749213)) (node (lf 13893181639) (lf 127554087092256) (lf 13893181639) (lf 13893181639)) (lf 7449747505) (lf 123156845821963))) (node (node (node (lf 1237127) (lf 1008911878707740736) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 9150566945342316298294) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 7453178237092054122508) (lf 114912724066449) (lf 114912724066449)) (lf 3211543)) (node (node (lf 1812111379) (lf 1916939) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 1917132) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 909828290536620064) (lf 14832853197) (lf 14832853197)) (lf 3162443)) (node (node (lf 8043618172539944263818) (lf 136349911810076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171377) (lf 96766418878476) (lf 106115557171377) (lf 106115557171377)) (lf 131407277777095) (lf 112160655245323)) (node (node (lf 123705863938193) (lf 864791188308672564) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147973) (lf 127554489745446) (lf 128106595147973) (lf 128106595147973)) (lf 1859763) (lf 109960223064116))) (node (node (node (lf 1206980094170578948) (lf 13422362631) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4228243499) (lf 116560715481146) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 8781559983183671934988) (lf 1794259) (lf 1794259)) (lf 3244321)) (node (node (lf 46732801122309) (lf 1116978477548240924) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 9150593986731289870426) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843423) (lf 8560289140584953397286) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 121506572230805) (lf 954865381221548072) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 127553281785876) (lf 13624713411) (lf 13624713411)) (lf 66527500754985) (lf 1116978477548142603)) (node (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 130853695766576) (lf 129206509461699) (lf 129206509461699)) (lf 136905574121656) (lf 837769595577647158)))) (node (node (node (node (lf 1597573) (lf 128655075401782) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1916980) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 122059079008326) (lf 5436465227) (lf 5436465227)) (lf 2105537)) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 8265123235300205346880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14899888326) (lf 8781415872393642328084) (lf 14899888326) (lf 14899888326)) (lf 3506485)) (node (node (lf 12282159251) (lf 1053942378832248860) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 16443228222) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 1044949469739286608) (lf 123710025212113) (lf 123710025212113)) (lf 3408249)) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 954875284611965122) (lf 111061009776666) (lf 954875284611965122) (lf 954875284611965122)) (lf 7449927759) (lf 102266124582923))) (node (node (node (lf 2483200005) (lf 1035930178205564986) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 13691699254) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 828743704692031500) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 3288604689) (lf 128657491320922) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 828753601236353050) (lf 122610379350219) (lf 122610379350219)) (lf 3440961)) (node (node (lf 85231410240267290920763402) (lf 13691486236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 1103509465208782916) (lf 12819292335) (lf 12819292335)) (lf 15504007331) (lf 85765396856843)) (node (node (lf 10625756950164884652048) (lf 123158993928288) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 7047094321) (lf 1409035))) (node (node (node (lf 106507) (lf 1035933476472012864) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 126456051843126) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 6272613637970259607564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326231)) (node (node (lf 12013707411) (lf 16644137080) (lf 12013707411) (lf 12013707411)) (node (lf 855785096552530086) (lf 8486484175180238897236) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101304989) (lf 1044923081460219936) (lf 15101304989) (lf 15101304989)) (lf 3244369)) (node (node (lf 18143888236565) (lf 1409064) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 9395961868) (lf 141300197695649) (lf 141300197695649)) (lf 131407143526567) (lf 981870489734168604)) (node (node (lf 15101075617) (lf 864793387331960884) (lf 15101075617) (lf 15101075617)) (node (lf 114362699792580) (lf 111062083518506) (lf 114362699792580) (lf 114362699792580)) (lf 2007253) (lf 116557292929076))) (node (node (node (lf 112711552868493) (lf 1117002667811340360) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 6051225691885624573972) (lf 14698569875) (lf 14698569875)) (lf 3227941)) (node (node (lf 117108525670547) (lf 837755296490618908) (lf 117108525670547) (lf 117108525670547)) (node (lf 105016045559963) (lf 1053968771272458330) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 909828291610361904) (lf 14967070927) (lf 14967070927)) (lf 3490145)) (node (node (lf 121506572181645) (lf 1008911876090232872) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 93468555034646) (lf 14161600707) (lf 14161600707)) (lf 66527500509225) (lf 100059182333963)) (node (node (lf 15235113123) (lf 1008916274136809524) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 13960151120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2105533) (lf 900819990360948790)))) (node (node (node (node (lf 1597575) (lf 864793392365174842) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 8043618185729653817398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 122059347443786) (lf 5302214727) (lf 5302214727)) (lf 3162371)) (node (node (lf 1695883) (lf 14227767307) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 8486511185782886891584) (lf 105564995960976) (lf 105564995960976)) (node (lf 122059885166742) (lf 855765298966937620) (lf 122059885166742) (lf 122059885166742)) (lf 3424567)) (node (node (lf 12416458903) (lf 7822257242551085383708) (lf 12416458903) (lf 12416458903)) (node (lf 11732412989545260630046) (lf 16443375696) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709890896033) (lf 3506553)) (node (node (lf 14966595743) (lf 1409076) (lf 14966595743) (lf 14966595743)) (node (lf 954875284410613892) (lf 130852219371546) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411994799) (lf 109962706092043))) (node (node (node (lf 13221601413) (lf 1116994971498381370) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 8265096208204882935862) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223439) (lf 5682272791614206427148) (lf 6510223439) (lf 6510223439)) (lf 3162383)) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 14228750420) (lf 169328347856916) (lf 169328347856916)) (node (lf 120410684874907) (lf 101165405241370) (lf 120410684874907) (lf 120410684874907)) (lf 3547567)) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 1103509466953613406) (lf 35738356162593) (lf 35738356162593)) (lf 1892455) (lf 819740903416971292)) (node (node (lf 106113677910173) (lf 1117009267364134996) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 127554355527716) (lf 48933703852103) (lf 48933703852103)) (lf 811091) (lf 100064618266676))) (node (node (node (lf 1155211) (lf 1116998270033264704) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 8265006138411358617658) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229187940496) (lf 7674611223571009454092) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3277083)) (node (node (lf 12013756563) (lf 85765396955164) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 9150593983432754987092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8265136760400524181660) (lf 1044936279626416164) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3539285)) (node (node (lf 1279039888305635348) (lf 116553870114856) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595480224) (lf 84672327663636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1071984270166999206) (lf 1008892084880637963)) (node (node (lf 2617548835) (lf 981886979388424244) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 12349472816) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 123154631229492))) (node (node (node (lf 112711552966797) (lf 119860458373131) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 15704997946) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 828747003763834900) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326247)) (node (node (lf 117108525670533) (lf 954848888547082268) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 136354475212896) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070879) (lf 936845485422542896) (lf 14967070879) (lf 14967070879)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 1671208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8338874188302428700867) (lf 111060741341206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638249672) (lf 105562444922920)) (node (node (lf 1315073083908046852) (lf 1671220) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912724082885) (lf 108864402407486) (lf 114912724082885) (lf 114912724082885)) (lf 140753864720572) (lf 954863182198259719))))) (node (node (node (node (node (lf 286739) (lf 1008906381418037302) (lf 286739) (lf 286739)) (node (lf 11544076420) (lf 1117009263874179124) (lf 11544076420) (lf 11544076420)) (node (lf 121509793800333) (lf 114362363281476) (lf 121509793800333) (lf 121509793800333)) (lf 17181819102)) (node (node (lf 253969) (lf 15705145483) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 9150485886046581620800) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 828750302298767380) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260715)) (node (node (lf 1252030384766599174) (lf 6863008536317934354460) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953559227) (lf 16442900502) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018337) (lf 1044949475108126800) (lf 53332690018337) (lf 53332690018337)) (lf 3457393)) (node (node (lf 4228128799) (lf 1035944469373550632) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 87971265249306) (lf 112713432342723) (lf 112713432342723)) (lf 129207851638955) (lf 1138728))) (node (node (node (lf 1597587) (lf 954865384644313146) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 1053947878135300150) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448523) (lf 130855843250256) (lf 14027448523) (lf 14027448523)) (lf 3318163)) (node (node (lf 1695903) (lf 1117009263874179083) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1117021363334217792) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 8560289131788860375062) (lf 1794139) (lf 1794139)) (lf 3506491)) (node (node (lf 12349259924) (lf 8265006121918684200988) (lf 12349259924) (lf 12349259924)) (node (lf 12953575607) (lf 1103496268653133856) (lf 12953575607) (lf 12953575607)) (lf 1153045214564843680) (lf 3383707)) (node (node (lf 14966579351) (lf 12483657786) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 108862389141536) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1076488969238724782) (lf 116559776407636))) (node (node (node (lf 188423) (lf 954868683447631936) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 119858981978166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (lf 3195157)) (node (node (lf 936845490254913676) (lf 15436144742) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544503578662) (lf 15034056800) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 7453277327278972731424) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 120409073868947) (lf 8486511165991677591580) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 90169349013516) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118569510) (lf 864776899690758172)) (node (node (lf 12953329821) (lf 1917100) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 111061815083046) (lf 57730333745221) (lf 57730333745221)) (lf 2007251) (lf 102263909990452))) (node (node (node (lf 9887580933094851559428) (lf 981894678989979720) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 128656552181818) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1044936278015803404) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 46732801122323) (lf 981870486713860124) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1044936279760633894) (lf 15101321435) (lf 15101321435)) (lf 3539291)) (node (node (lf 103914654638235) (lf 954863182198259752) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644342851) (lf 96766955749396) (lf 6644342851) (lf 6644342851)) (lf 7047274569) (lf 1035913685531148316)) (node (node (lf 11476967587) (lf 112163071459380) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 114361021104176) (lf 120410282221763) (lf 120410282221763)) (lf 141303956185273) (lf 136347495333899)))) (node (node (node (node (lf 1138821) (lf 128655074705415) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 15033172020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 111063962566726) (lf 990904631520952460) (lf 990904631520952460)) (lf 15973728446)) (node (node (lf 1187979) (lf 981901273039798283) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 8265096213702441074752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967005383) (lf 6494001592850987663380) (lf 14967005383) (lf 14967005383)) (lf 3391797)) (node (node (lf 1237139) (lf 8043600157037493141532) (lf 1237139) (lf 1237139)) (node (lf 12953559197) (lf 16443031590) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315872) (lf 1044942872669519940) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424627)) (node (node (lf 6375596059) (lf 1117012562409111592) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 96767358402586) (lf 112713432342661) (lf 112713432342661)) (lf 129207784521898) (lf 11543863348))) (node (node (node (lf 1409392645) (lf 981886982677020730) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577880973322) (lf 109963377180726) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (lf 3547567)) (node (node (lf 2214731789) (lf 1035947770123173978) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 7010483408616565243930) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3350935)) (node (node (lf 50029725442067) (lf 7822320292945868685340) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819325111) (lf 134701986283568) (lf 12819325111) (lf 12819325111)) (lf 6913024035) (lf 94568469200907)) (node (node (lf 53330676293661) (lf 13423181896) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503794375) (lf 91270471270436) (lf 15503794375) (lf 15503794375)) (lf 860241) (lf 123156846174304))) (node (node (node (lf 1368199) (lf 1008911878976176192) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 123157516910646) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 7674539165976971395084) (lf 123709085556881) (lf 123709085556881)) (lf 3227927)) (node (node (lf 1812127763) (lf 1917067) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 16644669560) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 101165807894560) (lf 14832853149) (lf 14832853149)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 11543150632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557171361) (lf 108861046964236) (lf 106115557171361) (lf 106115557171361)) (lf 131407277777063) (lf 954848891969896476)) (node (node (lf 123708011454621) (lf 954863182198259764) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035271) (lf 96768432144426) (lf 128107132035271) (lf 128107132035271)) (lf 1728691) (lf 109960491499572))) (node (node (node (lf 95117487743109) (lf 13422878792) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 8486457139288823463994) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 1044912086343942156) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 10182981046450943836164) (lf 11544002588) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814563866) (lf 126458467762266) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321375) (lf 7453277332776530870314) (lf 15101321375) (lf 15101321375)) (lf 3342687)) (node (node (lf 121506572230797) (lf 981886979388424232) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 130851816718356) (lf 14161584323) (lf 14161584323)) (lf 8121032777) (lf 1116978478823964700)) (node (node (lf 12013854883) (lf 1116998268757737524) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 13154844740) (lf 129207314800843) (lf 129207314800843)) (lf 1153058410180968632) (lf 864791193073483830)))) (node (node (node (node (lf 1138823) (lf 1116992772206690358) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 16643981364) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 127556637229126) (lf 5436465223) (lf 5436465223)) (lf 17249018081)) (node (node (lf 1695889) (lf 1008922871206674443) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 119859653066816) (lf 105564995961004) (lf 105564995961004)) (node (lf 14899888278) (lf 7453277320681902964756) (lf 14899888278) (lf 14899888278)) (lf 3522869)) (node (node (lf 12282224791) (lf 7084387479601361141788) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244527) (lf 16443277380) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212065) (lf 1071971067906162768) (lf 123710025212065) (lf 123710025212065)) (lf 3424633)) (node (node (lf 10805829787) (lf 1916968) (lf 10805829787) (lf 10805829787)) (node (lf 7822338331541218279556) (lf 114359544709146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1648378493358686254) (lf 102266125246522))) (node (node (node (lf 4630683653) (lf 128655343173643) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 128656552149046) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 5436088337) (lf 1117012562409111563) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 126457259802696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 7453277323980437848090) (lf 122610379350171) (lf 122610379350171)) (lf 3473729)) (node (node (lf 85232590831888008332066826) (lf 128656551936028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 1103503968455868496) (lf 12819292319) (lf 12819292319)) (lf 15772442819) (lf 85771235524636)) (node (node (lf 87046201075363972919820304) (lf 1671340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 108862657576996) (lf 44535120453701) (lf 44535120453701)) (lf 1657385142991847472) (lf 15704883339))) (node (node (node (lf 221195) (lf 1035933476740448320) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 15704965174) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 941365585509941392) (lf 7010483400919983849484) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162395)) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552530070) (lf 9150566961834990714964) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832804045) (lf 7305703376888051138596) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 18143888236557) (lf 100059182432296) (lf 18143888236557) (lf 18143888236557)) (node (lf 7121298999747529801888) (lf 127552744914956) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 127008828350631) (lf 981870486713761803)) (node (node (lf 123708011454609) (lf 900822184887795764) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044949476249747652) (lf 114360618450986) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8121147495) (lf 116553870114827))) (node (node (node (lf 95118293049477) (lf 116561923858516) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 9150566947541339553850) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 6125012668180596998164) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 10537312389) (lf 864776894657495068) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 9150621008329054142554) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827035) (lf 101166881636400) (lf 1827035) (lf 1827035)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 12885426216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235342531) (lf 96767089967126) (lf 15235342531) (lf 15235342531)) (lf 136904835915977) (lf 102258474024971)) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456714) (lf 1507416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007261) (lf 112162400952374)))) (node (node (node (node (lf 1204363) (lf 900822189384204346) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 130855440597066) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 9150593972437638709312) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 1044916484390453268) (lf 53332287332425) (lf 53332287332425)) (lf 3522871)) (node (node (lf 12416458901) (lf 8043618171436002656284) (lf 12416458901) (lf 12416458901)) (node (lf 106115691405495) (lf 2007128) (lf 106115691405495) (lf 106115691405495)) (lf 1153045214564942032) (lf 3539321)) (node (node (lf 10671579287) (lf 136350985551924) (lf 10671579287) (lf 10671579287)) (node (lf 954875284611965060) (lf 90170691190816) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040943823) (lf 13691617291))) (node (node (node (lf 11074183301) (lf 900825487650652224) (lf 11074183301) (lf 11074183301)) (node (lf 129205167022243) (lf 116560447045686) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223433) (lf 5903633720499123699724) (lf 6510223433) (lf 6510223433)) (lf 3211535)) (node (node (lf 14026940557) (lf 15033524320) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 128657089200212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867210) (lf 855768597501820954) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178821)) (node (node (lf 102814874558611) (lf 8265123215508996046876) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 81373255860236) (lf 175926223028272) (lf 175926223028272)) (lf 61029942616103) (lf 837755301658050588)) (node (node (lf 123705863954589) (lf 14631141466) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 96768163708966) (lf 57729796874311) (lf 57729796874311)) (lf 811059) (lf 100059182432267))) (node (node (node (lf 1269899) (lf 112163608911944) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 105565599039546) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 765688908372852748) (lf 1728595) (lf 1728595)) (lf 3293467)) (node (node (lf 14161240211) (lf 819740897712603164) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 126458065109076) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 7231916401692590342182) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 1279039888305635340) (lf 119852807651368) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 87970862596116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1044962122311188646) (lf 1008892087766876188)) (node (node (lf 2885984291) (lf 1008908577555300404) (lf 2885984291) (lf 2885984291)) (node (lf 1486230763019452426) (lf 104465416306736) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1693419988264484952) (lf 425995))) (node (node (node (lf 6346382602072256233604) (lf 119860458774618) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 7010456383720266088468) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457321)) (node (node (lf 954848892909928580) (lf 981870486713958428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221082) (lf 136354877866086) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827023) (lf 1044931877553242160) (lf 1827023) (lf 1827023)) (lf 3539303)) (node (node (lf 8117414155484147122316) (lf 136353133035560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 114359276273686) (lf 1613893) (lf 1613893)) (lf 16644907208) (lf 109960223064104)) (node (node (lf 94569074278532) (lf 981901273039798324) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301387) (lf 111063425695806) (lf 121510062301387) (lf 121510062301387)) (lf 17248936159) (lf 954863185621057590))))) (node (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1008926169741606964) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 13154058308) (lf 990906280989769924) (lf 990906280989769924)) (lf 17181819070)) (node (node (lf 385041) (lf 136353133035531) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 1008918479602712640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098995421161226388) (lf 7010483405318030360596) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309867)) (node (node (lf 1252030385236402182) (lf 7084369465202851627036) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12685107373) (lf 16442933274) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 127555697705048) (lf 53332689952801) (lf 53332689952801)) (lf 3482023)) (node (node (lf 6375612447) (lf 1117009263874179112) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 90170288537626) (lf 117111478853827) (lf 117111478853827)) (lf 130857656139978) (lf 136348502523944))) (node (node (node (lf 1597603) (lf 954865381221548043) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 7822320307239519846454) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 14898937944) (lf 14027448519) (lf 14027448519)) (lf 3449251)) (node (node (lf 1695919) (lf 1008926172627337306) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 13691846728) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 6125039693076896153626) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 12349341846) (lf 105563585773596) (lf 12349341846) (lf 12349341846)) (node (lf 12953575599) (lf 134700912541728) (lf 12953575599) (lf 12953575599)) (lf 1153045214430625952) (lf 100064618266635)) (node (node (lf 14966841503) (lf 12886310976) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 111061412429856) (lf 113812943986883) (lf 113812943986883)) (lf 7449944145) (lf 119858310889483))) (node (node (node (lf 319495) (lf 981890280943468608) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 8486484158687564480566) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 828747003226963980) (lf 123709085573321) (lf 123709085573321)) (lf 3227925)) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 128657894506592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 792721501253402656) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 6862900449933387776138) (lf 126454307012636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 91268860657676) (lf 106115691389089) (lf 106115691389089)) (lf 131407277777123) (lf 900805696441352220)) (node (node (lf 15100813469) (lf 16644407416) (lf 15100813469) (lf 15100813469)) (node (lf 57730333810761) (lf 114360350015526) (lf 57730333810761) (lf 57730333810761)) (lf 2007219) (lf 105557411659787))) (node (node (node (lf 9887580933094851559428) (lf 981894679258415176) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449485359) (lf 8043735281518988918842) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 855760900920426508) (lf 14295916739) (lf 14295916739)) (lf 3522845)) (node (node (lf 29139004465157) (lf 1008892084880736284) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576050203) (lf 8486511200076538052698) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 8560199068592405823526) (lf 15101321435) (lf 15101321435)) (lf 3162463)) (node (node (lf 121506840682651) (lf 981884780365135912) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 111060607123476) (lf 5033746499) (lf 5033746499)) (lf 7047274537) (lf 128653329661963)) (node (node (lf 12013838499) (lf 954868679756480564) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 11811881008) (lf 129206375243971) (lf 129206375243971)) (lf 140754200461544) (lf 136348770959412)))) (node (node (node (node (lf 1204357) (lf 128655075369014) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 1117015860944044084) (lf 100617059360931) (lf 100617059360931)) (node (lf 990906280989720716) (lf 114362497499206) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105593)) (node (node (lf 1187975) (lf 981901276328181844) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005335) (lf 7674611227969055965204) (lf 14967005335) (lf 14967005335)) (lf 3424565)) (node (node (lf 1302679) (lf 8264961085922410414108) (lf 1302679) (lf 1302679)) (node (lf 12684992669) (lf 16443113520) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 1044943972181147718) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 4228112407) (lf 15033172008) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 12349292570) (lf 117111478853765) (lf 117111478853765)) (lf 1071985919098699946) (lf 100067101294603))) (node (node (node (lf 2483134469) (lf 1008908580441292858) (lf 2483134469) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 1053952276181876790) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (lf 3383707)) (node (node (lf 3288473613) (lf 1035947770391609434) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1053958874459701320) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 7453205266386399789082) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375425)) (node (node (lf 50031738724379) (lf 8265042150715703230492) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 134702926594110) (lf 12819325103) (lf 12819325103)) (lf 15772475619) (lf 94568470110236)) (node (node (lf 53330676293649) (lf 1117002670294368328) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 96768029491236) (lf 15503777987) (lf 15503777987)) (lf 860209) (lf 1409031))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1053965470321606710) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 693631314334793740) (lf 123709085524113) (lf 123709085524113)) (lf 3277079)) (node (node (lf 10134659219) (lf 16644104312) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8265123246295321624660) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1044936279357980704) (lf 15101305045) (lf 15101305045)) (lf 3244363)) (node (node (lf 8043618172539877081226) (lf 13691617320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 111060070252556) (lf 106115288670369) (lf 106115288670369)) (lf 128108608413863) (lf 954848888546885643)) (node (node (lf 12953329809) (lf 1008906378532012084) (lf 12953329809) (lf 12953329809)) (node (lf 128107132035269) (lf 12349423658) (lf 128107132035269) (lf 128107132035269)) (lf 134155586912434) (lf 13690634251))) (node (node (node (lf 95118293082253) (lf 13422362635) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 9150539925943575281722) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 5682272796012252938260) (lf 1728659) (lf 1728659)) (lf 3326241)) (node (node (lf 10537312403) (lf 1116987276057837596) (lf 10537312403) (lf 10537312403)) (node (lf 1414162721943142426) (lf 15705260122) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321423) (lf 101166478983210) (lf 15101321423) (lf 15101321423)) (lf 3408225)) (node (node (lf 103914654638221) (lf 12482723880) (lf 103914654638221) (lf 103914654638221)) (node (lf 15235326147) (lf 84672461881366) (lf 15235326147) (lf 15235326147)) (lf 8121032745) (lf 11543052299)) (node (node (lf 15235080355) (lf 954873077803057204) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 13289062470) (lf 129207314768067) (lf 129207314768067)) (lf 2105589) (lf 864791193341919286)))) (node (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 7084387493895012302902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 114362765934666) (lf 6376005711) (lf 6376005711)) (lf 17249018049)) (node (node (lf 1302667) (lf 14227767303) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 9150566950839874437184) (lf 97318457409680) (lf 97318457409680)) (node (lf 14094483606) (lf 855785094202769428) (lf 14094483606) (lf 14094483606)) (lf 3359031)) (node (node (lf 10805764245) (lf 7379535384781250838556) (lf 10805764245) (lf 10805764245)) (node (lf 35738356244511) (lf 16443293766) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025113761) (lf 1071984262045827160) (lf 123710025113761) (lf 123710025113761)) (lf 3449251)) (node (node (lf 10805829783) (lf 16643981352) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 10335485978) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040943847) (lf 105564659515403))) (node (node (node (lf 10000375941) (lf 1116994971229945914) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 1117004869988712502) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 7674512144379207122956) (lf 16040845519) (lf 16040845519)) (lf 3260685)) (node (node (lf 5436219409) (lf 1117012563684425818) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 15705112648) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 792718202718519322) (lf 122610245066907) (lf 122610245066907)) (lf 3506497)) (node (node (lf 85232590957989897477251082) (lf 8043735265026314502172) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 134705073340504) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15772442787) (lf 819740903148535836)) (node (node (lf 10625756967207516209168) (lf 15705145516) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964805) (lf 114360215797796) (lf 48933166964805) (lf 48933166964805)) (lf 974931) (lf 136350985551883))) (node (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 136351656640566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 7453232280287582666764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195163)) (node (node (lf 10403111059) (lf 136355146301451) (lf 10403111059) (lf 10403111059)) (node (lf 828762948696850582) (lf 123159530176596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832803997) (lf 792723700276658212) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 15944730714125) (lf 102258474123304) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 130851279847436) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407143297191) (lf 981870490002604060)) (node (node (lf 8265006124671624773776) (lf 112162668757044) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839325892) (lf 11409227818) (lf 127556839325892) (lf 127556839325892)) (lf 8121147447) (lf 119855827861556))) (node (node (node (lf 112710479093893) (lf 116561923891284) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 6272586620770541846548) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 14295474325) (lf 900805692213329948) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276699) (lf 126458870415456) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 882802289893998640) (lf 14967070879) (lf 14967070879)) (lf 3539297)) (node (node (lf 8117288054694580748428) (lf 13422362664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161633475) (lf 107762206408726) (lf 14161633475) (lf 14161633475)) (lf 136355080093896) (lf 102263909990440)) (node (node (lf 29139809902627) (lf 1117002666804314164) (lf 29139809902627) (lf 29139809902627)) (node (lf 8634058123378647646346) (lf 15570763880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007229) (lf 112162400288779)))) (node (node (node (node (lf 1335435) (lf 112162669387834) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 9150422830154240180278) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 13959364688) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 1433735) (lf 128657088217099) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 5903651740395191353366) (lf 66526963769429) (lf 66526963769429)) (lf 3359035)) (node (node (lf 101165808402580) (lf 102265050841116) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691405487) (lf 16443572328) (lf 106115691405487) (lf 106115691405487)) (lf 1013431976714698912) (lf 3187075)) (node (node (lf 12819095707) (lf 112162401255478) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 91270202834976) (lf 1630279) (lf 1630279)) (lf 16040943791) (lf 13691617419))) (node (node (node (lf 13221666949) (lf 112163072073792) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1053958873251741750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 7674521151578461880332) (lf 53331750363153) (lf 53331750363153)) (lf 3244303)) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 169328347742228) (lf 14631403610) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253867162) (lf 1044919782925336602) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195205)) (node (node (lf 120407060603027) (lf 119857237147676) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 82472767504396) (lf 175926223028256) (lf 175926223028256)) (lf 61029808136231) (lf 837755296490422283)) (node (node (lf 15100813471) (lf 15033794656) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745223) (lf 12349390886) (lf 57730333745223) (lf 57730333745223)) (lf 679987) (lf 100064886702132))) (node (node (node (lf 1400971) (lf 954873077803057159) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 9150449853951027707962) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 8781415867995595816972) (lf 6107603027) (lf 6107603027)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 864776894657396764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 15705210964) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 7453277330577507614758) (lf 53332690034767) (lf 53332690034767)) (lf 3391835)) (node (node (lf 1279038238836817932) (lf 123151745187880) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 90169885884436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1071983720075411622) (lf 10469212167)) (node (node (lf 6644080675) (lf 12482723892) (lf 6644080675) (lf 6644080675)) (node (lf 1486237360290619402) (lf 107763951239216) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 206716307161192) (lf 1138740))) (node (node (node (lf 7526974222789667537028) (lf 123158993625184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 7822320312737077985344) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 7674539170375017906196) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162411)) (node (node (lf 1237015) (lf 1008892084880834588) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 16644915320) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826975) (lf 1071953475720118320) (lf 1826975) (lf 1826975)) (lf 3162479)) (node (node (lf 8117414157133615890572) (lf 981901273039798312) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734143692867) (lf 10067050518) (lf 46734143692867) (lf 46734143692867)) (lf 131407411962059) (lf 116553870016523)) (node (node (lf 11544076450) (lf 1008922871206674484) (lf 11544076450) (lf 11544076450)) (node (lf 112713566560397) (lf 114361960628286) (lf 112713566560397) (lf 112713566560397)) (lf 17248936127) (lf 954863185889493046))))))
set_option maxRecDepth 524288 in
private def p23429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c336461d8e421872311c7210d7d170638485c08013188c004461f8c3e002230ec61d0011186e30d8008998b03340228da48d0306043404cb580be35aa64ac05f1ac9322602f8d668bdb17442f646eb818235021f8c06107e1020e02d80828103016c0404215809a08521f9c06107e50fde03083f68433013410c4217809a085a10dc04d0435091602f8244847f017c11f424180be0902354c05f1a4d090e02f82428bcf17442f344858ba612121d8c04f076101fe02d807e80fb016c03e448b8ba6122a243c5d3090d120e2e984828913174c24445eb8ba217aa343c05d1a45052602e8148828f01740a3414d80ba053232ec6110bf519361428dba82ef05dc5fe422f96ce055c5a741778c9a05dc65a8cdf19da01540c582e704de078411786870dd61974679811b198a1a0408c8c948d0301540658153026505de0bb8bd2863314d401441778c9a05dc5e28b9303c2015c132818b05ce383c11786810e421aa464481190632332a644c2e7031609946444e0f84ca07840658deb1c1b054c5d34c8986323222704c7210d0208b20bbc64d02362fc20bac1770bf205d2339c6730d05019602b82e7045e1a1c37586391bd60004032428d84ca02cc19d828c9bd7015c0c582e71c1204ca32bc0570cda19a438187210d0a195c6f54e0b80ae382a6ebc18b008e0b0c6eb4677808a19da326cbfd0c9a2f12116c0570459193632682c316f50c6619d83188c9b19345c94e0b8d0608aa326c26f008e062c02a8bd305ce078411786830e1e19346eb8b7a9c13196c1174dd3860e0bfa32dcdd30cb5381e06084548d571bac355435d8be217e41ab435586ba17cc1aa46558e3e1952702c053015e00bc03246738e1e19cc0fd4e0381920402700c25b1bff02ec14d4dfd804a0e6a6fdc0d1005137e60cb80a89bef042c06f4db9875a125a320cdb9045d022e320808a9bcb011c6f24df5818610a40544dab9b5601a26f9c6bb0d720d026dbc0cd031236da366c7210d9937c602f827301510fd603083f49bdf02ec6f643f980c20fe26f6c04d04ea02a26f5c22f000a04ca6f4c095053506c618981b08c7718ec045470b8e461c2c2e04de78122028c14d4de5819a062402b82e7058604cc6eb8de38c4219626cec0090116367430e4de18dd61a1a6d0c05f1b411b0638786c09bbf079412c46c98d5a1b226d5cdab0115092e01c824b03ca07f231ec63d011537761738d9f8116367c0994ddb9b960d026ecc34505b5375e06681008e0b0134382422980ae08a2350c7230d413756310866a9ba71c0c3424dd181220a6a6e7c0bf0535373634386eb0c71372e38a86b28d231a4433ec7070cf918ae31586d88e0b09d43824dc988b6143233bc6770d051b7e39186de9b8f175c2ef82c504420cf26e2c6210d053626145833c8d3f362434f47158e2e1c5236ac7230da9370e15182ba9b830cf4317c62f0d3d36fe15182b89b7b0a8c175869f0e4a1c442ef4dbb885602a26dac2a31b6936e60458d9d0d0119fe38f867e820701140814db7808a04226dac2b91afe0baa6d9c7250d3d36c66c585de8c671c843194daf8cea36b639086809b53011c6d44dab8c761c7c31846c58e1e1b126d4c1e1041518fe0308425884a02a2310c70f0c990426045863f0c42193408446498e3e19220fcc1f91335352e0228d4a9b4f1c0c32d4da5831204026d1c7210cad36860f282449b3f195c6cec7210c79052e02e814a9a97033433cc08b0c7e19de310864d0205193e32787030ced191639086448c4b01846a542058c4a19e20ffc1ff002208120a7c05d01ae053a382c1e3042918a631487049b3701740a74d9985ba044415682d49ac7128c21e856d1ac51a762e9838b09aa120a316c62d0d3935fe6bf869e8bd3174c2f441ef83da07bc2e74d69861a13646b44d978ba215d42f34d9588f61b642f0862b8c561c6a6c9c11105ad3646038840e9b1f04bc0ad4d8d89ba10f42854d799af21a7a6c5c7130d1b1c8c34646278e2a189c359833c8d5f3534014462f8c5e1aba6c4c62f0d5e0cfa6c3c33f058e361635786978e4a1a5a6c1c1ad067d36062e9846309ae03dc242468f8d1e0cfc31386b29aff1c943454d7d85420824162470d8e1a170236bc7170dad1b7636e87250cbd35ee39286dc9af31c943884d778c4e1a6c1634d7585fa0bfc15882409ae735b42e74d718cc635be38b868e9adb008c01285389ad707cc13f82409ad30724038817a9a57170c6954d6784fa08fa6b2c27b0481358e2ee850b08b71c5438b86f088a3114404a845a9ac30c8c17e4d3986e234e26afc061085a0dc41fc4d5d959a158c5644d5b9ab6307c1de8c109ab7354c61183bf181d356618383009aaf184c6aac30b0bf5354e1e383bb18293546381864e9a9f15242e74d4d83ce07a42e74d4b885e0fe26a4c4370151351e268840a9a8b172424a45ed8c2e17b2373c71f0dcd297e047809d03ad26a64d4830714bd350e2e885e89a83145c21484589a7f0a6c69ec0a303ad34ee05f834f053534e6030842d07e134d6030836b1a6934de213804f07920da41d84d3587f610941f84d338b8a34c626c8d2f861e17ea696c5c51a570c34694c4d90bf5349e0f5823e9a4b171426885fa888f111c22780a89a4703740a44d218ae6128c2f14d1f8bae178268ec46708d200a268dc2a506260ba268cc2090449) (ReplayFast.packedGroup 6 0xa2730c6110c09397e29885ce9cbb0a44185807304b1396e13081dd04550e76216839c9913067c17c827d066d0a7617c8c88852b0a7404982949cb335bc3594e57863a0aac17d4e5589b201ec0bf4e53942a39462b789609c9f133c2414e4d81a2051a725c4650905392630b8e4785c2350a1cec37107610e4e1c980130739391601d83ff06d60e52721c4c908ca1212720c465091138fe088849a9c7b118c2434e3b88c6121271cc6a31ade370a71bc11105a938d611c8d589c67132c1f484bc9c63044424a46f18dde1bc436a871508f616dc2f04e2f893e11ec23c80e106fa05fc2078e2d835210e42884e2b828238a623584be9c4f0c1c2fd41cb9b960cfa0dec1cb037a02a2712c0f70909388e14285a49c4303a40af4e1f850a182270ec42b0a39386e188833e9c3308e42c44e0f8dc612ba706c23905f537e615182ee9bcb01540298ddd835a05726ebc45f096118ee02c841f0c75371602d80b90151369e26c8d69061a02a402d817a9a4f17e42034cd18996130a635c03b00fd31a601e8200983b14bc2c34c1b98d614fc6344bfd89e62fc623584bc97a7067406b81468a4b12dc343451f8a4a17c428f4bc5831e0b0c0804ba788d6131c27284bc972702c40188068969f051c0a580dd09790c6629b831886370b0c18d45398a72173a3b4c4d70bf51c2630a85fa86eb13ac28e437386ea0dcc2e7426b80ae09ac6ee400180022f4a09ac277068a1a12043c427076100065c98001178a04d40438708826f118c2414087810e2fc408c8b7b019a07840428768810f2d9c5f88087010a032c0f0813716f61da666f80871c151c265e280010e122fc40438119169d1c265e281e10002021c3b48bfd0e122d9a3b4c76917e2046c5a7c1e117fa2dec1738dd71b8a08a23b4ce0d16cd1c3e22f84aa8dff369c31b8066800300045e9468581860a6a32dc04b034602a232bc34b0bf5190630884eb0c11108e6c2833c80cb055c0334001978a04d400080651725022e2c6876880cb09a40f08065012202ec05f80c3169e2e9c60b81550302022c5bd8bf1023200145b382e50196196a045c18104ee09a40f08057008e033432d82e508460cdc1608cc51aa2349c0454423868a2fc209bc119000a2d9c17282290d0a369c340811b174d01967078bf0800b068c13b8345059e0cda000cbc504d2078409a8065017602fc5c98bfd174e2d3c32082e702aa196c00280011c3101965c98bc503c204dc211865700ca2ff232bc155174d108e0f0842317fa1c3c6f28cd08847018c13481e117fa08bc17382290d0618846eb811716f504de5e2826903c2015c023813508461bfc3208bfd169e2e9c1738de500b6195c1148b7b03661a146d6804b1b4e18f409b841109be306c0d284910152303413c842118391bfe2118bc503c22ff437f8de5019633465bd811716cd108e5e2826903c233442118bc504d2078402b804717fa2d3c173818b00b608a43418dad0c4218f46eb841116f6012c6fc442382a22f1413481e1084633465fe8ba705ce054c1148b670d0618846eb8b7b02322fc2320c18b03023342211c13504f2028c13481e100ae011c70e81d71c36145c5fe8c1d18360b9c0c584230c81386e09a827900ae305c5fe8e1b183938761a78bf09c370b9c0c584190c81386631880669c2f184c3034e15834e0cda709c4d50bf50016173826b0caa19fc708800504513846173818b0265383e1a2827705350c8619080a89c0716340f482009a93069c6a4467383ba19ca6f5c52f0b191a76231869c88831424220464d8346012c3264dd58c6619a26a4c2851a9104d609a8bf09b7b0a8c1744dab85820cda5f1c4d5090904d609a8be29b4b009c1004d239a9a0802004cd51001104d609a8bd284a7094c2fd4173817a05cc201807e8cef06a40904135826a2e4a0bbc50503663754081413582ee2f146918135030204645bd80cd03c2098433b413581660784023826100ae2d9c0a980cb0456060434186851b5a18846d3866d0c7a04d40d984df1836180c60e8421020630342488b7a8e431c84321465b8266196c1144d6b886a359e1b483b09acb19fc1154d5b866e0a143024d4186c20e8269fc189019a040a691cd23174e04745f84d239a462e9a339c6730455348e5e28bf11a462d9a693c4170832306c3018c1c9a47032c0f0826104561a0c310811b16f606240814cf381aa173a040c0bd08020202676cdcd045519de33b822a99bf1884081436f89a2075a1b6c36f06da173a665c60f1a851c9619b82850e47184427586048e431924081471f858a1c5e34b868a8e1f055c384470d8c66019a384c0cb0dfd019613580648e0f014c6d547038bae36f237fc26b1bd51bee2b08d5a8df302fc69f43a38306380a099c055026501a6029806880d7014c035422b80ae08aa09ac0550269012602483a2874301241d043dd80b20f721d2c049074904de02a8136841b011c106420b808e082a082c0450209041e02281068203011408043df80b20f7a033c05300cd1bd638b870c8de71c5c37c469b8e2e1a6a330c7230cc1187e387861e8c8f1c3c323463b8e3e18ea30dc71f0c351b2e38f86fe8d771c7c36546b98d761ae2353c6bb0d4d1a5635d86948ccf1aec33346ed8dea1bca371c6f50dc51b6637a86d88ccb1bd433246bf8e0e1bea2e0c7250b811ab635686ec8cdb)) (q (ReplayFast.packedGroup 6 0x20b6097811910592f3e22c840a974703845d1874506161cba5d1c3130e2e1cd23e4c7c910362e6c2fd4877822e046440d880310ee1d5a5cdc01d001a174c07e47c98f922e6a43bc87710912e6e08b811910362e6c5d186410eb92e8e43b86131869229e18988a6965f018402e846b0985211630987448f93045c08c881b108a1efc39a88770c261f22422c01d1036003407e846309060464070872501fe22242518844914f184c424484580be1fcc38b882d05ce2f3a416c05d171d1fce3f9838b0ff1206e39280ff00b60174416881b114e21142f885f3165d229e40d80970e4a03fc04d8099002a016c02e8311066e07146d3817501c21fe43e887178bae0a9415d8717058d223e447849f114d2116422830d038a0d62597c17b022e05f2422cd8100b6017c4448ba3061e096412d8c2f051207d45b98845165e17ec19e84d90d621a346df87d08fff1ffc24f8804908b211424f884c985f016c02e84d3038e05ea5d1c8891b022e8c6178c37908a127c61ac641109930be2eb82a500b601741898823058e06a434c81750d1a038415d878c974736043ff849f173719044024b739692127c42283130ffd2d2642683131009222602f805d197633bc1738d009047175c15283131b0d206e416881b0be60c3c411482d80b6017408d811902e9208e6a187b89037016c02e8823022e046c40d817c9047016c02e817502f6046440dc5f109b2350c444472580b6017440d87411046046408b87251076350c2f885f302f51c9640d87411046045c0708d8110521fac02d805d0bae1c940bd84cd09a620b4417845f093e3652315c62b08f51c9640d8741012e208c3e287eb054203846c0882901320c3415d83370d2a1c7468f849f0e49208e40d874110460c3c3ca482380b601740be84d91045206e5b9881b0c261fac5b9881b16f620ec2eb80ff16920c443bb856f0bbe1c4434b82c705421f125c5c05b00ba32ec631815519991b3602d805d0d992d265b9881b16f620ec02d805d1716074c08b882f16921b325c5c35906161e525bdc6171a852dce08c811b00ba2dcc5bd8b5d1707055c5c24b7b80b62d0a5b9c05b16e6054c0aa8b3c96e7016c02e8b7302b22d025b9c05d16b52db663e815918912d9e0a9815518692d26251849f103a20a471e838b1045206e40d87eb012e026419b8b4910ed2d8e23584f509892d260a8809701320cdc046864103ad21f665c8c6102ae325a43bc05b10ee2cfc189887c967f31840aa8cc890fb190441781ad174521de02e8cab197206b418987258c8220ba366cc991976055c63141f384f607ac10b41f183e207cc2e746cb8186115a149c0bf069e0a4a33fc0bf0c7706640544419817e066c054434983ca08fa178c19904ee0d2419b425f88be12b2116c04b045908be32c80a900ba0c02116c04f093108a621a860480d7019c6e68228800f06240668132800717340cc82c1023a046c24a84970866013c1168603167e196412f806300062d6c5c58b9b005a09b4178828104ee2e245c681e1015e33b40344003823a046c2e68495092e08b41608199068e180c59f825f09ea172c219804f0cb230e4001806b005a001c5b3406b83120334081864b0c66018c0cc8433009e19641a38603083208bc035441983120334081864b0c660b0400383df82ae01aa003c189019a040c32586cd1b5a014c5b18b6d04da107c1ee8679000e02bc1148b6505ca04c613b833680070664219804f0cb22dec5bf8b5917062dcc5b7802d0196055c136841f00062df403586350c62191c36580ed0b2a11dc29d8d3716ed000e20f826d0162019c318867f0d760f741ef8003000e18ec098822885e30d1c08e85cd023612540cc8b3f09ea125c027843309ba06a41888337015213ac17881d702fa360426c8877107e21f422f84ad067e1ae4372425f858206641a385cd0236125424b8433009e08b432c8c2f0832097c6e2832f033214542e387250c022d5c0eb465980be09f4054425f819a0624081864b1b5a066461b81510cb20b9419b825f05022d1c5a48c3f83c208aa61cc5891abd30de0cc84eb03ad30be1a385cd023612541168497185e066459f8b410332013c219832f1b8930be1608199167e171c392860103ae2d0428a8b5782de17ea59fc0db05ee221627a8d9a8c7313ac24a45158a2a05c40eb44198582046c2e68495045a06641a384190e4a180431c81d68dff036c6cd4639967e05bc2e381710bf5106608d85cd092a180c17b82f105ea173408d8497009e1254219811d0b960cbc1a381991b8a02a4275806103ae163c0be84d91109099e358833e845b173408d8495023a0d1c0cc82c1012602ac06080b9017e0cdc30182e505ea0bdc6cf8267045a30fc2d58c40845b2d645b9802d04c208b46f0863900ce055c5b742678dfe2d5c1338c8f18fe0984617426780a630dc63b8c93031203341338418986f09845ad8c2f831203340818e090c952d5e6188c39185e30dc02b82610312033420cc4190cf11bfe06486ff16ae317c62d8c4504ce106402a81890cf12d5e064805704c231340c4867916a210645ab4c4d989a16ac62846ff8dfe337c2d58b9a8cf3011433c46ff805a03245ca815703121bfc0994d9f96ca2e345a58be516ea2fac5e6805502ae032c0c48045083209b46cf4cdf8192055c32cc18919be19640994e638082) (q (ReplayFast.packedGroup 6 0x1eb43d2849f0bc21c4c36a81c500b601740bd8175099a03843bd87a8802b026400f82150e8a1e4404d8097002a01741a8834506960a4c3bb872f1b4e1e7a3bbc151000a2e6c5d185fb0edb13543cf40058f921f441738004857b016c02f8258844b1e54401800105c2123c3f582bd0e820c2c2eb809900b6017c00f805d042a1ddc2b787990e3219f440d81f504b20a241a2834f044a1f4400282c30eda054c0ab8c3c90370c2c14b480380020b8424787eb0f2a0af41858b9b1746200c4178619099e17ea401c77701c2200c389868d0f8a131615082ba857b0734262882f03ea206c07087c505420af434a871d10061dda40dc30b00b6017c02e8175069e096240bc05b00ba135c402c0f702f90736186805b00ba0732401c5d71a3e34842ef849f103a15ac414883308c636e23fcc4cf1c751fbe2b78784800b016c02e80050fa11f9e17586a30e2a1e623e6c06100ba139c26047c980be20143e4815502ae320a3e4c80500b6017c618815318a51e662b785de839b134c0e6817a8ef7117c23d472580c2017426487248edb31bc616815518e11d9623d82bb0eaf1a5436d472588ca130a262c30d052d123e006801f0f720c2c14cc201052f016c02f825a81170b0c5b740058fc20b0c6378c9f02b230ea000c05b00be1c9440d800101160a6414b84c5091e001417087e70eda22dc0978db503ea095c3dc448f85321c9440d80010116184c2628b7b0eda205c45b82a5025e0bac35286e3091e16dc2ec84ad11aa1374302859711b1123e392808b1036000414c8b7b0eda205c15284c50f9222da14bc29716f6123c3b6473b8c261822247c05b00ba1f3465c8117167d0a5e17082970ed90a66045800110361c9400e809701fe0264046805b00be007c19b8299054a1cec14b876d056a1cd424782c70d321a3415c81f50e5e151e14d8256891f17442ec87650c1e181c30485e7091e151c2e7473b99961db402e84c5116e04bc65c4299812e023439d8817052e350c2f88615165e075c3ab8802852f046c08c87d08117000440d8725003a025c04c808d003e017418884c501160a5c09782990c82075c5a487990ba2183c30386090bce350c2478119042a0ad42e785470fc21dec3f781ad17091dee189877b041221523f0c05b00ba329c63a815918851e6640b831310b50a6630982988e8b0c2c395c05b001a017c00f835d8402096a14cce470002234a14bc73b0eda0c4c3a288451c8d022e45b8803114e0c4c6a182e11091000640d87250116000439587e1052e04bc26287a8852f025c1888099011a017432082970532075c3fc84d516e632dc658833b0f310a5e1888099011a0a5c2fc85f106ba046c1ad480580b6017c02e8c451952056463b47f9907e0c4c3fc47ff84b21fce04c808d05351f86045805f00b617e412d87bf801a007c100472b8bf2016c02f873b0bae1cbc12d81f50e5615bc2ef87130d1a36fc39a400190361c9407f80010e76175c152872b0ade0b1c3a8c7db0bbd1316030805d16c512a603087a9174e1eb2000c08b0ea21c943f987ff0bf203fc030805b00be01743f082590f6a16342c585c90a52180c2628099003e0854030805d00be00042eb82a50f7e1a64350870b05d612a43d447e18e4a022c3ff82a50bf203fc04c808d00c2016c006805f052e096c0fa8e030f7e1a6434682b90fc11ffe2fc806100b6003402f879104b6380c40947f38fe617e42f88119022e0d623f9c7d102361f3602d805d10f91efe2eb82c68ea3022c39287510fde17e402d805f0f22096412d828903ea0cf4358868d1b7e1efa3a8c08b0bf2206c39280ff00b6017c15285d70ea21d14163869b0d660cf414482590e5d1d4604b8099066e206c392808d00c2016c3e68751174e075c3e88119167e017465c47d180b601743ff8b6c8ea321dc3a847cd8bae0a943e4c0ff0fa11d5e02e873b0fde201409781ad19591b36188860881172cbc40d872501fe1f2471d808b10061d5c15287510d9a0c445c5888f0bae1fca366cb2f1c761f34320888f0d9a016c02f82e718ba055c64847cd80b61f343ff81d3111e326c0ab8c668fff2d9c643815718a91f3602d805d197a31f4624888f02b2074c65647518e4a206c3ab88030bae0a9407f8099012e016c19b88490626208c1638b6705d61a8434c408b812e1f2471d881b0e4a026444483370116190404b808d03ae1ffa045c7cd011619045b9408b81fe022c097805b00ba31f46248159104630da045c5d7054a018402f87510e8a117c18982c70d321c2c294808a8f9b175c15280ff0f9a1d1418987f28f9b04bc366c7cd02361b32444c889171718640e9882c96db2db465648898f92206c3928b8b01fe38ec08d8889025e017408d8b8e91131cec3ae8751093e30bc1888888985f175c15287f297171f2440d8b8b0e491ffe39d87ff025e1f325c5c763025e01745ad805b00ba2d0402e815917091f3602d805d0f9a32023f9c2c70bc21f6e316871c8fa304bc1758d770d451f366588159189d1f2604b881b0e4a03fc04c80e10232045c5cd87c906220cdc309882d1746118c24187cd0fa21c5c5c587348fa3355c3c847cd8f9a201425187f28f9b1c5c3ed84a30f9a0e2c3e84ba3803a003407e482d89d614823e4cb2f0f9220b443b830b0f5120b65d18725103620b439d4ba38f92206c39280ff1746) (ReplayFast.packedGroup 6 0x38404f815109b2100c5a6802d02a619145c8817d03120c3c081864b0c66019c057829282a7013c5a680e1174a05fc05681528c8b013c58b81650bf62e0c0278c130a321ec445f44038766006c005839509b201340278bc300962de458b8e45080201ec6068c0f00b2104c1a88be104c602dc33c818303122e943e88b90810b013c02580e1013a005c5b78085169a100c5c8814902c60482201c04f01c22dbc0428b4d162e0ecc047800b0c8a01fc03e86470c92100c027804b09322354445812f104a0c1c2fd83530a32297a201c04f08061014390cc0f0782300a324c8d50e99191e02580e102411916027804b16f203240c481030c9619140428b4d01c2054407680351806048400d800b02e238ec1ca807b0f410216027804b16f203240428b9103121c845b34085805a013c0258b790192027400b814902a203b432186470c9218d4081808500cd0a4e1498be096df013c0258e43093213943d888939126128c4514b67805a055c07643a3813a005c1d1466b809e012c5bc809d002e063c0c48bfb17220e8e0b282f3028d0d0e00d800b099e2dba0a9c04f00962de40c180c9009a2f0c04f809d0086054c0d9866b0cd218846d183a3178a0b045fd8343066e0b9417986811721054e0278159169a0274047804f002e002c0a8815316ce01f25a0c4d50915195e131865690930ef45a0465784d22f321a8c84906a2195a5c5c30902912e162e6849a970713741164b7b8bbe362c15d43bf877e0f146014b7384d236a25b7c4d107292db60278bef17ea0eec5f94b6797220c1c0a34b63982a0edc6044b4988c6393a59fcdb1098911fe23f8b2f89d608b2417c14105560bf223fc88916922cbc3d888bf076602840478893094211fc60383b5167d11fe59787b1117e224c25083b3009e0df441786fb08fe178a5adc4d5026d2d2659788890f6222fc02788930942304223fc7130daa11fa5a1c51702412cbe2808b2e96830ee46024b3f88b2307a597c3b30142023c22c8b2e967b172424b487d90fa2f2a597c43d0f62307c251849d1112228a46cc68d057d235626a8e3a91930ecc41748c587d2161a44cc07b081d223e389868d0571221604585e290db21b45ae8b3d02aa2d6a436c86d17062d0a436c15902a62d023d8c88f0f0239243d8884b85be332a3d8c7b10872013c425886d07b215d4462486d90961ec404f808f009e002c00c820110da0eec5da821d05362f82429c68d0d62213e145834090970134047809f0536213c5de47b19996392416f888f0f62222444c47ed809e012c24b47b18c1e1e042f387ed013e023c027804b05361ec4145884b093a20f424b8575110a214a3d8c0a1011e013c026804b19c211643d88496910b14ec04f808f053615ec3d8884f8516213a3d8c00b08ea0284047804d002e33841e7845719ba11dc64680fd1a661ec23f6c08f013e0a6c0058019040223245d78bb7110a1fb4104828b10a51fb614587ec919308745f28885118b201c10488c4911f392404f808f0016006414d8201111e1e04453cbb9043a2f9a447c04d17912226027804b08c6125a442c0a1011e15d422c487d843a2fa243bc30f1ca9216e34682ba90ab183c2f34849813e023c14d484586460c141ad483f899a17ea419c7571b8520be050808f08b120a6026804b064a0b621aec5f706b920766c2833e90370c1c17e46cf8d9e1b041c0480b89ae120a402c4350761163e297858e90070ffc1b583f08fd7187c70544b7896e366a3f3c32311091f861848d2880d7098403547d18172058c03e47cd88da0de61bc85ce8f7309a410647b58396178a3d4c51d045a111a291c1d5089a148a3d2c0d11b3512a6218857f06f20fca08bc6110ff220b408b84a88eef06f43bb479f860a395a3cac4ad0f231b740ae478d88c6173a3c2c6191aa91d962db85b90ec91dde26985228ee30c9439d476d83321962397c30f00f6096230bc00f1bf9020e01d80828bdb018402f8dea800b00145bd85790f0a23242f68099003e0854002880b041233922f6c7ef000a15842f688d2802b1e5400a87b90c2e00146a1472580c2017426684c08a53007c10a44a988c618e2112c4490a4d0086030805b004200343f041cd89b2102a00ac0050f2200543d281cd0e5e0a942eb805b003a003402e82250f5a1e3407e80e903a6321463d81551865123e26387cc844b018402f849f0bc21c4c3cf82250e1614a42c687b4844b018402e845d08be33443d441cd8bae0c340e687ad044a117c40184cd0f51089624f805b00ba178438986d508f603840be84d90f3d0056002809900b6007c02e87250f5208543b8876d002a1e4415285d7000201740978ca119660b0c3f3408b8e261a346e140158e5e0c34402400580020b8424782250e8a1e441528099003e017410a80150eee1cbc25487d106860d343c6800501c22e8c15d87250d161ea46d9812f05d6022c5c447d1854a1f443d686190fd5200e030805d08ba117c26187a88fd7018402d8021001a17ec3cf85d30fc31034205844907311f462eb809b011a018402d85010f3e103420587e10f4a127c3e847e187161162254c2a50bae12a43b687a489531cbc3b8800d003e017423a8ba30fa2127c3d681d3095207f43c6812f01d21f8463c821d18e51f463c680e905761a5438e85e08f931bc428647778f22175c18681cd102e)))) (q (q (ReplayFast.packedGroup 6 0x2bac22f8ada913322644fb8a0f093a281244cc9f31132128c4f749f393e612844ff4d53894629fa5e7ca3b094228aa04dc05b00c2023404d8bce9a9733b417d4c9181823242694c42f086232d2680c2fd05fe017c6764cef80ba017c17f4ced85620acc0144ce180ba016c0be4cdd85fe017c66e4cdf86460d62120c2730481337630983231aea0bfc666c27f0c0d1c9e17d87270b9d33262b685e2917f22fc2564cbd83920d6a0fecd4d03f92fee09584b086f310c42f78bfb06f132ee155832d05f932e6155832d05f532de2648e4a996b183c3024cb388c6124a46cc8d90bc532c60d6850c995b038471d4cab81c2390a654c5330b9d329e2e482110abd2e9e0d68ba69943172c17d4c9f9b92178264dc2ab0f19326601f839689130384262446589921194020803d0911325e155830299030a246404c9586ee124a649c5f9081d324626c8d90991f05b412d4c8d80820e62643c0230481321624f8a4c990702e403e488f911e347a640c1a9068131fe15082b898fb17142fd4c7b860a0aac18e82fc98f303846064c77893e31d60748c0c98e700e403f4c7185120952637c49f181b1d946064c67817a01fa631cd8b0bb92cfe2ea856b167d3186196860887e70dc421683f298bf06540cc82fe911f0a844474c558122315262ecdc305760a8450e45698ae615a44c9437988620de41fc4c5b80c2120c242836b1bf531560a48095004a0fe2629c1ad18a310f42884c4f8c1e1822439c01b10e520f600d883c989b09cc1224c49838a21da621c12b1bf1310624f8c330bc530f622580a88e1317443844c3b88da00a261ccddb0bc130de0dc80a8986b0cb43064c3389b21c4c38d86d50dda38ba618c6130c0930be218827f048a009c1fc4c2d88de00a2613c1110931304e0ce80d7029130362f0847b8e261a3436a847a9803030422c4bfb88da0fe25fac88f0bc51cee191873a979b1c542f148d991b21c4a5e5c0e917951bee01482b308de173a23cc6fb08f1037e089846f01bd2f2e0d68bc5898a2ee672c8340974f0d046e585de974b004c1004ba38032027c1224b9b8522097222dc51108b6178a5c8cdf91afe36fa5bfc5b106812de6224851c96df01042074b6d871a103a5b3c1cb1a3d2d4e6b784c4969b010412e47cb80361f2a5a1c49d093e2ae259bc27f1b4209723a3c01b0e8d218600d8860965306b40ad4b2783d609ec12248c9879a157c2bc4507812602441228023028d140e28385030a122ca223dc47b117f16fc15d4507964e141c59b4899893a127c4fb4177830e05da035c0af00d51f9e0d087e6912700bc0344153808e054a3c6c5d30f1914560cd85148cff09dc33f482d8c2220b233cc4cd0cf102860d080a080cf00b4033487f89b22262010c4d100411ee62668e2a8f430c146b046578c26195a1cac1a107291d4e0d0852482e700dc0b947278b0232d2355c60f0c0d1aa613d86a88cf30504260466b80aa015c6fc42d385560b4a32bc3250c0d192613a821a8c8f008c00782008c8b078c10c408981120e92313c5cd05ad18760f087b88c0311ac27a84928ae313d471445658c22182228cc03d01f912ee2678484896f030c05f851e88ff15942b68afc88f3308c6a98c2888a727d455680e9126110fe2018ab90ade25da201c5710ada265a1efcab90ac62ad21cac0dd096d0dd60d08e4c86a7173c1b683518a6600a21a1c54b10090c6e0f58c948527037425d8d9a832314d41f38586810b08e412a4043838a0c343098358803711fc0428043009603845bf83bb076e2df45bb801b045a012c0708b4282df13640bf416789aa12220b1c45f08f1047e31385e2814312e40a44043810a11fc070804307760edc0508c05165e006e1d9801b0016047c4448394814311fc02180e10c8e0c6c1d980a1011e114c08fc8d50f62224c24e84a1117d010e23f80e10096010c09041098c22149a021c353183e021402183b3076a301c1a180c98c220dd2021c11f010a0d4c149847f0192307c20a83df013a023c0eb8163021219e404e847f023e03240428353183e10540218c0107be023c0eb816f163a06440c48c27172e18040b385fa852701345e4809f04c634ec5f34109963a0a4a021c09d011e0f7c0eb8163163a01345e4804304de0b0c0c78109052710fc05b887f17ce0a4c1a8416380a601545a98163172d0f7e0268bc900860d3c1a38be71802098c05b82c3031e042416e872687470d04288834d8dda1ada135c34d0bf505be0a88415009a2f24064809f013a010c00c816f02ca0c3c1848b53172e08fc02980b103122f5c134826b1b6e36ac600411f96da0d4c08f436f9c860e521a9c8c90637145c1164293813a023c26c836e84a3132c205411f88fe0384025811e849b13643a94085809e11fc5f780851821019e0ac806682a7015c0f0861c80cf02b40334085809e0ecc04e808f0036002c0428475093a11dc2508c03072a054c323824d09a2075c17088be849b013c58b824d0bf60d4c52f851904590936027804b16f203240268bc3013a005c33581030ca21aac1268b91028e0e8c1728bfb04de0c6a126c04f00962de406481030c9618cc00d800b072a01345e1808f00aa0a4c5a68e45080201f46068c0f049a09442098be10cae02dc6a54293805a0f7a0a9c3b3010a11d400d800b009e11dc6018395094212740258b790192) (q (ReplayFast.packedGroup 6 0x6da3c4c5f50bde263c0e385210f0f124409044039e1e17440db85d11e16258c07488eb0f0e1e242b08529080625e2294c0e10bea170c2fb85c5075a125c24985590aba043c2944f138bea17dc61b80a9017605fa787c5d108063c2c2b080e10bea170c2fb85d10b8a15bc50a88cf1572234c074894b1e1e125c24981a51e1a15642ae8529886e0a0c2948f11186e05fa788c0bd07b13c3e1d68f0d8ba206da294c04b022214a2785c5d10ba63c2c2b78ae09e17174c4c14f098bea17bc2278f0783a2149a782c52f0b113c0e29785970b1131c61898d1b067a089c63847698ba60c3c3b44f0183d6157a77fc2351ab13bf62cb85589df716442da4ee39dc638ea77cc5970cad3a6e21b8e9a9def165c65a467987d219e277ac4ff0c113bce21b842f18390bf60d082fc9d77165c2ad4d8d88d60dda652c2091d7521f66c68608831b21f45dd4189831206346524ef1816602dc5d441e383c631a2777c4631ddb044424b4eeb8ba613242fd4ee98bf20962367c3630d9e0f72773c1191c753b962318e309dc700fc2414ee18bae1e62050c23905fe0bec2e580db0142163276fc05f04fe204a76ec5f70bea05e26f5cdeb0b493b6e13f82449bab17641048eb49b83346c1898dc09327184c74c86088d1314740608520836f159c0db89968acf15bc2b18992836f159c57e4159815a05640338dd5036d14a629480a8836b06d433686889db335346344ed7861a05ea5a7c19f05f22d3a252c4a502913b562ed857c87430d9c20d83a09da7133c2934cf3801e33ca768c2a505d539de02b8055188919a66d1866899e700941cb427b804e009473b4215861e33ca0f5c1eb04f60852220caf715ba127c57e410388c61252022c3bb088100261648103008a0022668c3e919a13b3e141821a831f13242b84103858a0b240c781029d9b10bc1f84d038b9a12525abc3ef097914fe23784968a7b18542f344258a7e14f4681423b847608c44e24195832a0174060842482e305c45ab46d19bc21b42761cec30d6135866b0850c9d970c446b04ec98a5e3862763c3131d7d3b1605b83409d871a8475f4ec181d2131275fc2a305d53af66bc82ea9d770a941624eb986fa10e41e94c9f893e327a75bc04f009611ac27a849a8b830a8c2e0462b8c56177275ac2a506260b12706c3071c1920a616e88289d67386411c8ca09d63173424b4eaf8aae39f25bcc4d116f1337e3098cde9ceb01ec73a4e6b899a39aa712c4d71c4930be2c18c2e810b0c1c0424893815e224a28ac0b90a29387e3078e1e9ce313347384ead8c2a380a1c1c36108ee0e0a5dccbb91b853aae148828f0151045e26781169d5313ac28f4ea78622362270fce1f0c09203e51a84d1101e20b2752c5a30c0d3a7609784ac9c3b07d411382569b7703a46e14813818236ea407c4eb0aca06643088605050a3a74409880f03a238740544ea38b5e0d02750cd8f1ae335c46e14e9f8c0e09fc66682ff01b605220e5c1cb0bbd0f861f084bc9d3b134451a4e9b84f2106274cc329064e02a266fc30519bd091e12382fe973701bc5cd4e978b121aa42af4e9580b6018420643b9980e0ee46144e8b8b9a0b525fec001024d289e04881c31d15130e2668e7309862ff40d080a8940b289c5024e93855e366a748c029027a3402434c8610036127c4344e8f80ba017c1804e8d8be605fa745cd9b02f53a160308e8485fb069c17e4d9193823642738c13f1ce13a2613982790b113a1e0cf8d9a9d0b0dac0144bcf84fa09121bbc37707e1289e5e784a3144d1a3e34782b89b2704446c982d517630a0410b4a3188660ec21f2c3e5080d0ee61dc8c10945704ec25f477d80362ec43be4a27944e28ac24f8a309cf727042e74bb19cf62ec2740c1a709312fbe1de8bee93830ab47404081807602024d7c9af138212744dd4e8385c604a2085c10b024139ee73d8bda9d030abc0144e7f80361df273ec283042d0b9e6788d0b05ce32fa73dc21d177d39e609d81b902f12a1623782af0b9d2a060bf817d0372366a520c1111c62126423683b0839b01ec0e642d982220b62502ca05148127ce4f98a851522127454e49f393e6128424f8a809cef0ad41b64cf389a61c22069c0d319e530de0e18c369ceb13642064e73899a12f21bdc46d06f52dfe3588b7f0a1d03662e780d9092d39c623984be822b045424d4e6f84422efa348c6911a310c86276851e863f0c7c1904e6d861e01bc14882589ccf134c7334e6b8282130a035c03100d539a619686409ccf071c4164e658646190272cc6151b2d395e184833102720bf2666c32f199a0bea72ac44d088a02a2727c4d7090914c62e783518a620d42725c5bf0959278e4f2869d13c5391e6bd825e9c8b13f43024e2f8eae11f26cfcd9f0d1538ae65e80a89c1701dc0b74e09825605e2701c2df1a8537f607a807702f937ee13f86aa9bd710dc30443a7874e0dea6edc119023605e261ec4fd07561262221c4431879373670d86089b97158442a4dc98b22137465a4db784fe385a6d5c46d07520dea1fac42f07e936a623685ce9b3f35ec2564d95807605f22f5c2df0bd533761918cdc9b2311ac2e746bd8c361af41c04d87875a15626bbc3111aeb12b46b0c4dd0c11355628283409aa7044416d42d3863a0b4a3dcc4f50f712816528849d146127de15085d7058927ce6a98a8c93df) (ReplayFast.packedGroup 6 0x1a8436f8e4b05d50fe620784cb07f2102261dcd5b0c112e860bd803702f12e7e0cc81d701260cda5cec08d012e075a5c5c0d518752bce0688148900700dc633407f806e01fa23fc58d04b610c440143df88fe0f7a121c027047e090c13f819095d32e745d0821d173d2b0e11c830704b5035e63d879f063a035c0f982da82cf0e440b348ad915a2b921a9c4631c763bbc24180f901e20ebc4e083529583089c17448ad915a1c8a524c30f02f122c623683af092d22be2f985f9037d22b645688af11622ba2459c1d10a3d22c645884d1158522c630885a10b46175c45988b1149213ac32083350d1202a2523cb8b05f522be45685d515e522b62ea85d70b2e167c2ce88af148e2b9c45684eb0c22190419a80a91e3a2b04268851c9e3b17542268ac09e3706846cd4e9385563a4a78cce7d0b1130466e58c108aef14bc2bb4f158a6a36a25a0c38b16813c2611c858c9dfb0fa42c64edd817a01f231dc2850c753a3e186835a9d1b17c47464e818812357c265840e9cc712d40a4470583d61c1412d4d41882a0ed46a04e2b8a9615da6edc3691bb532266188c888aa7154c2e7431b90360c6c1814df18b02173a136c26d045537be0d18e80874b194c36483a49bdb104c1b183dc9bc70a0c21a85a486e70dcc1d845558aaa173a19dc36d1cc50a3671c8ebe836b0a3419d81850369001e6628de3000d376e1e583429ba70c3c037817e9b97301c1da8c1e9b632a6424f8a8e96770c1c59d4da5952224ac07489ec945713345154d7989b2101a6accb1507fe2c626a4c183020d3406020839a87ff00ec2e983fe99bb00fc07e43ff86d60ffa64bcb1d175b05645814ba38ba20b8c5884b3b9ab2067c17d466d86ee0fc43d485ce8cab068425a814a8c6f2e7410f8b9e8363036c0a3418d831a18dc0d88baf0c6f0634111821f177906c61108bac8267033431a86310c6e188432a866d198a06c40994b35876a3022599c011004e0e62409c1ad1b1d1fbe3f7881296570c1466e4b259a3e35e468d4b238bda2332557c3250c81163e030805f0b1d2aae02f805d065a325a4d7c155036525e602f805d119123ae02f805d1ba5232618282fe9027372c46947e78a5e3bf23d4c027004a0ad23c3c25b04ba2e8c6f84751861e204a294c3070a5208d46a5452980520514680452784720c1c042850384b613ce05d807e89d313d4302440387c6161a1aec5c70bee007c02f800d00b63a3c1ae801482b325e420181590ba2171459284968807100c23bcd49163d05660ac811b162110b62eb8db118fd056620180e10bea17bc2e885d302520484025875108ee10b42808521034a04441718529067212443c38d4916562ccc1c988c902b22c8a216c42d0ea21744506849f142913960208da5073110b63a8847701c2048409484030bea17dc0748aaf11d605fc76e84e5085a13a443b8075162a174c1cd802704022c2a274c1ff161510b60908edd033a035c2fb85f502fe14a42e8812905c6012c2e185ef0b8a13a41ad842d137e127c4d784f30926140c7898def04f2157c58a857901020f62281c5c3085e10dc2c389c489e71244281442d8bea171c2fb85c51d56092417d8d9b09e612f4216849289d307d40ce85d105c6012c2f785c5068a13a424985030452149a281c9bf093e140c78a89ae8a4f17dc5cd865904a913a606b87e689cb035c29485d105c6012c2fa85ef0a4e14843d480bd09d2139418f8e8691d72abc07081210a52174409482e30ea2012c2fa8aab01d223aa557c0e102220482464c5f50bde17442938225080215f459947a98bde17dc2e882e306b6043c0868529009617d42e385270a42030c27484e51d5637c417d8d9b1bb623b23c3c5ef0bea148429384290f511d4607081210ba61d440888a3c8ea31d442e98a008ea31d442e885d315c11d4615080e102420b0429485d102520b8c20188c90ea22cd402580ff0b8617dc2f785d30b8a128c2eb85df0e221a5c16482c7040e0c441ad810f09261e1c7558429085e10dc2af8587155e15e41ec47878ba626e23a8c8c901c2048407f84030bde17442e9878702222cec56d89ff1476175c15087510d9a0b1a37ec62d0df92cee2e88503167637b45954b3b8a0617442828b3b1bdb0f342be478781c21e1a464c5d1119215f44bcc403163d23260708121022214a42e8812905c617bc2fa85210922149c21481a50096100c3d4cf0912f22c7c2e185f70bde17442bc87a906b637b413c855e8f53170c2e887a9050223226a4c5d10af92cd62e98ad6964b0eb42bc48139d5638aa0cbc5f50c821c8c064882d050a065c40947a98bea17bc6a482850f512aae3208723019220b419383291025098e0ed820b84c6082a497caab01d224ba281c503164a14142848b3487ff0ffc1cd4f1187ae0f647888f17880231aa78ac3c9079a2cca475c5d111d6252a276cb1f07962c5205fc0bf04b906fe0df84ed0a413c3e2e385f701323a3c19b41cb8bae072a4d7c5d10ba626ba785cae116862bea670c4a119c1394e5598b43155933862518ad6832f17140cd8197092925e63c485f50bde148429384ed088d25de2b18adc91d7174c49d849f128514a62e385f70a511e262e287ec8a533a3c00044039e163c3c20184a1093e14a478585d111d203a4729452981c217143c48497009625dc07085f50bee33842b085d10a52))) (q (ReplayFast.packedGroup 6 0x208c08281b1061e19cc49784a1159e24e409784611d7e1a84358833d05162602230c6730bf2038471d830f020a24bc250893901c6039c411862d0bb628140888311062a19dc0d88105061e2b3c4488895127204bc2f9860909ba1e54151815d00c6193c1a086b10d1a1a8436f84608c9f17cc30484dd061e041449c81b1159e04bc3f58df90d461a9438a86e30c9d1fae144822704ae07d46df868b0d2a35ec38e864f895a16dc32747958546198c32f8d6f1af636cc230cdbf095a0bbc23081dd0fd519ce2fc80e11c7606c41878823054617cc24f84a3125a2aa442f80e7035a04bc4b38311062a0c5c30484dd117e0d043778ddd0f2a198c32f85b71ade1c546d985df1b7e0bbc11186728ddf0a2426e830f125a06c4554812f0546018c2d8850f0dde1a343508dbf1c3a0bba45fc1ad0d621adc33086df0dda3774257850f016222fa4b3cec3067d25962b68930924716c4288491b8bf238ea411c0e10bf238ec48d445b8ada116a316c8230c5a11d448dc307115f0c3c08285db16e5208e2fc8307061e18b407088231c76246a411c5f906160c1c187862d0e2e175c16080e10bb604142f98e3b14d206b449185df1046043c4578b9f1de9208e1608307061617cc41185f906160c1c187862d0e2e16b428786f70d723a8a491c62d020a0c1c2f9830b061e17e438b8a69035a0b0438d871d0dda1ae46c1834106223bd461d88dd89ba16c4287482389ba30ea38bc0e1122a274c0748e3b14b118b6185862d0e2e208c07489ea90470c3c18589268e2f0c2c31680e10bf21a2671d8a8e8c5b0c4c15285d706161c5c3508d1b1da218b419f88230d6634fc34d864b058a36b4134c269187d18b615285d70626176c46e82c70c5a1a6c38e86b30d1123760d482c101c203fc457c2e302451c5e18985d70d621c4c344c33d0c9f16bc2ef463f8bae0c4c152871705762dec34586950d1a1a5c6d9871d0d6227dc6e385630c9d155e4f08f55124504160828307061617e42f984eb0c1220b40cc8c3a894f25944b38da511b9109e14589668313016c12b4105822e0c1c0d8830f115e052c08882c10a0217e42f9842709d6182439180c9105a0ccc344822d0932351476f8435166a18fc2c687ef0b4a155c29d854b1732062406584a7020a2e02253c6510ca6081435684a70c3a2f62253cceb094e339a5b5c12f15aa03a4505442789d6109a28ec22717a5109e0d8830f115e04442f985f90a3a1a24290822d1c6212646a2842716f211bc304872306663ce432c800d0fde163407e85a50a962daa6adc57903191c1e00580171ab5107e20f87069eb71e347a889c09eb322b45bd4f5794622cf27a8c3691ddd369609780e91ea1367e0978d9f1b85285e50b8ec113a50dde69c8377092d2a4654889ed152e36944194f5581d229ba6afc9c9120a03a450c4d5b81fa0492270c4eb1ab5129e253841d09c12de62f9863f06e234e46af8b79046616242cd80868a93118c3c68549092d22fe209870682b7056c331865f1ade35ec45f4f5383323bd27a6c60901922cd4416483390661dea0f7c1ef1aa52f4e1448256815b02b4034457f86263b420d8c30f060e06c47a64555941a24040d689ea8aa317dc2aa82da836311ac2fc85f70be613d427485710c1206c419984bd08622f4c2bf855109353d36183830b0bf217cc27a8f4d0ae13d466b88f3296a72d4c3314e2988d613d47144f4f94d63b0448f45518aa216927a6c609033e30ea7a5c24504ad3cee2f48ee7092d3c5e71d8f0f91121c82714ce2917a612520d8c46b09ea15c430485cf033e06c275dc92701d22a3a74fc93113ea2ae463b8ab29bc725245098af915fe31dc56f4b7393be29ac53b891f18ee29f2327ced105d234fc3278b72845313f411440db81b60532390c0f101f200a20c0c1810e412cd60608f3a81af0abc06b41978f12065a1dec3bd1669028618380a0997b0c3465e4b9b861a2e6a515c0c3145522ce22788b28aaf155c6f14097812e3c3a748c52f1d75148e26885229c9718447254e7780a639da0a7c19d029d39e605e8f169cc70cbc74f4dfd86123a4264ac371192936de1938db687cb132c1f2422589a208926e5c4cd1cf132a626c8dfc98230ab465445238c32148a4d7c0b918d51abe01e86ae8e4302b44d74625834203440b58e62877712e431242818502372c1dd83b718090a063908c1081e703ec079835084370a0410d4f49835a0e8a7a3c4d51c4d3d1626585709e8714b435e43578c260d5a7a0c1e51db53cfe07c838f090d1976268865c9e7b117c3bd84ad1c1303847044f3b885618ea79cc6410c761c8a22ac68908aa147279bc1e918d13cce074815a945710ac22c44c389f2167461843ed89860fb405484f789ee28aa796c597183914ce297853304893c9e26a84829e430c8c78fc5970d5537ce1458df286af0d5c3044e379e3e3c9c79689b912a638dc7908ccb0bca0b7c4e1899b1342176410482a1179623b4799833d1e6b36141624f339342174418989a50fc226d271bc57513590c7618e82ab1c6d3cc619183570e753cbe1888ed09e5b271c795c49f13713c9e4dc8f27093e271a794c4f50e752b061888ac09e4f3c84792c28b12a53c8e27a846b1c653c8672489a69e3f12744dc4a919c062a4278ec54d1d9d392e2778c7b8b4218121abc61306b20d5c74d860698cf) (q (ReplayFast.packedGroup 6 0x1d1c3a48461121107be2318dc30d1a1ac434986650bf217dc6c188130622186c4328867145238ec0f784828c371a7455f45bb822a019c14f85af1b861a4c332853103620c3c30d88130b75186e03381150a620c3c637893a8b7717cc6378dc30d1a1ac434986ed126e06b46c18413177116be298811500ce0c2c6378a83151e1a741858a8888c33bbc772846109060da46088a308aa3117c6ba4531822a0a7c1518067020a06c418785f312862acc572812f1b861a2c6bd8db305d60c4430484dd095a117c56b869d15890a7e1838105053e29da28ec28b174d0a7e183829f115d14361b48a30853f0c1c185829f14b911862318e3b1dde1c841b48482853f0c1c187811500ce17e42fb8461053e128c48b869d12310a7e39e874108c638ec07880f909061434389868d05760a7c1508531120a3b94777836d1462077c34e8aca8a1b1cf43a085e11a3e175448283531241118608a8067035a1184286834118721ac42dc885a8a1b16bc0d685e30e361bb44914461860e128c530869d14c50dfe0b08063036703c418385f704f61abc39081f104ad0456033810503620c1c18585f90bee17cc08a81b313ba274c4ed837f13b2118c71d848308c2128c4ea869d13ad11860d6850d067e2d9c35b89c90dda1184772450d8f8a1f0418881ef1392347c38d86090dda118626e8cb086ff06b424f82610de232c436d84dd0d723732176c0cf092906ce0828a0d020a06c4187830b08c206cc17689f109460dfa176c69d13f106ce08a81b1061611844f481ad020a019c4fe82ed0de214442d681b288c317cc1858067022a11840d6850c83df03e42318eef1eb60da42e581ef0e41143618589ea88c304bc6c786630cbe199c33286d71b661bdc35b826108c2279c28684dd1dca272c79786088a1b143425189e288c30cfc1a08413862223743044261893e1dea08ac105061e23fc08a84a3093e23dc47d869d11f1045608a87131ca2178a08ac5f70bf20c2c1878067060e23cc0d888fd022a1cc439a86d50ef623ec2318e3b1dde03c407c848306d2077c509411591ea236c2ed88f105c6175c1898d1f0e261c4438e86d50d2e1ae43bd8eb5067a23ec10e84631c763364076c0f91a45019e13080ed01c2044433b8261060e0c3c0d88115020a176c0fd806711320c2c411841308c20dfa08ac14d01ba009408a4461825e2e5a209c067020a176c0fd8899061e0c2c47a88f711fe15b40d9437f93d2281c47e89f112ba06b42b981b281db09840fd810503620c3c033830b104617cc07682ed141a044424f89e711f6256c1bf83110c0e18242c8846108ba16ec2db8413092e36e438c839f14061afc2b5854088c313740d6812f095a37cc372441388ba16dc6dc85df0ad6280a1bfc1ad025e0cfc35886b30d421c5417585b90f310bb6503849f13f903b60fd810500ce06c418780ed13fe23fc1768a0681db07ec18780670616104c07689e706fe23ea209c1b1061e019c18589e911fa0dfe0d68e51036503b6070826102220c3c033830b05da23d407680671ca10bb6130811100ce208c2f9812f1ca2117c2f187130d421b7c2568dd709ba0f6c3048d4506220bb4113858d14250986033862d061e23c40fd89cd061604144e589cf035a127c0d9856f12a9045606d814b182602940d08115033e15441d841df938200a429b878c80cf019c187830b03be11d475d41df83be07ee070891a83bf0c2c547806780ce03842fc8e3b01d2260c0d8810501c2208c2fc8e3b00ce03a456b80e715a206b42f9812f12ce0c4418a8317112e182426e81dd917e213a091c5d50ad6177a071c1ad109d019e18785f901c238ec49d8105061e250c18788e900ce06c4187893e80cf03ac03383b301c615bc22f849f0bc61c4c38d86d50dbe1bb40b184ab0a16104c36740e381c2176c082830f060e0c2c2f984dd0c12038c1718c3b173e043c09140e381c20c3c26e849f0222309c1d680e301db19dc0d940e38ad6251a033c30f01c603a40d8893f01c603a407580e500ce118408285f901c238ec41182a30bb6117c07685e317ea1c4c35086d50cd6058c0ee837f03be09841878de30be6165c3038ac11e09077e2f1871d0d721c6c3768713061e17cc2ea870b03be1d7c30d867110fa3a9c0fd4261861e251a0eec30f08a503b62b6830f0ade2382071c5f901c238ec18780e3125a15b403384610bc61c7435c871b0dda1c4c350882305462fd4019830f0bf2038471d80e3125a14741888ebf05d20cf406581dd04c203b46b286428a3b17cc43e41b38bc61c6c37685f30f6a3b2c28640e380ce11840d885f901c238ec2f981ad01c62aa42b685e30f6a1c6c18886ed1ac1038e230882300ce06b407180e70bf2038471d85f3025e259c1888315062e06cc2b6886310be182426e88bf0f2a0d043778ddc836706b415185e317ea1c4c38e81f50cc21a8435c8ddd05de0d04031851c80cf17e40708e3b104604140d8830f00ce06cc567812f127106ce082830f01d2250a0c3c57311cd019e08285f901c238ec18784610362208c2f980670622061c074893d08be182426e84ad0dc21c544b285e2830f04142fc80e11c762b5a033cdb51d7e259c35186a50d421c5433286e30d62178c2f0833d044616dc45680b3095a12c40c3841d09c61ba435686330cde019c0d98e21130111862fc80e11c76) (ReplayFast.packedGroup 6 0x24f45678dbb0d161a5c6ea8e03148506ae2f985f70bf2053453b85f3035624e44a2845f083a380c4878dc311ce1a2c34b8dd4883b1d6c3ac82a301d60394701890f0bb20c4c4738dd50d321a6c34686a10e161acc63f8d1b0a5a14ac30f86831cb60cf20d5c5f3025e06ac56c8e0314763b1c35189810d3637520d5c12f08be03a46d28dbb03561a2c3498d7b0cca1b646eb84ad1c4211f420e8031015a138c37386308747036c0458067020a06c41878307061617e42fb85f30746296c5498925153a04bc0a68a8d1b7603a422f868b0d2635ec33286d91bae388423e83db00c60df42068a86874706c41858a950616019c55183a30be617dc2fc8307011605341858a8e87470c2c18780db060e0e8c52e8927025e36946dd85051c8e1a2a1d1c0db0116019c0d8830f060e0c2c1d18423135204bc49544238be60c2c18781b10116036c2fc83070846019c1d1812f124d108e7018548874711d42fc85f307461a642118e03152226a2211c45f0a920a8c41980e901d603942118929120e1d0c12f85d90dc2237c37a82090a5a002629580088a93245438b8a1708c31d5c3bd442389ba20cc07486091252241c18885d9194a237a1d1c45f0d421b5436f877b095a1c5c26e86cd1d7d036e18589eb060e022c06d81050362108c1d1414d829a179a211c5f30846380c4aa895f12ba255c0d6812f053d108e2f98e0308c105367018463026e3cec0a6827b0845118614589df08c21ac41a0833d035a0c4c4e744618d42118450389cf025e15fa230c28b035a0d04359869b08c114c62da8dc90a1d11864e88dd51421108e1e58a3087470c1c18788f30116240c06d85f311b60a2c70188f104cf0c4c2118dd483df0c4c40e8dd4829b118c23040db80ce2852045c5f3029a022c26e81ef0c09022e03380db060e05344f0808b0362282c097830b13da041450781ad0746319c13344138342052a1d1c5f30622181c0f7c597142506ce35186a50dae1994371877b1e66141412f414d8616019c06d814d1352022c0d88a97025e17cc0d983111d7e1a9455285970c0a307426e83db1c1d06ce303859715490536082806701b6022c18385f903de104c23183a314f220dc41d81ad029a287c2628bc50d260a2433281611c76018c0d98482829b036c03383070746104c41b883b02990e8e20981ef020a019c0d880db01160e8c45c88c315d604bc213814d14a1109e2628d7f0afd104e0f7810500ce06c406d808b060e29f42f98dc30d161a4c6bd8db30cca07ec0978aeb074706b46e1868d0d621a4c37685f31772104c19f41fb9d7e2ca41888aeb13de35d20f7c10500ce0c3c0d880db01160c1c2fc85f301c203a408a81ad03f6155c5b589670622181c2cb8ae2822b38ec56d40db8116041418585f90be607bc1d1811501b6109c29880e101d238ec56b85f90616041404581ef074604542f980db084e14c40708e3b01d204bc0d6896706223c7c56f4531825e14c2213c12f0a92370c34586931af636cc3328ebf1b1e0c4454c85e70a0a097c256845d151e04dc79d8ddb0d55036e08a83a3011607bc08281b1061e0c1c18585f90be6109c06d854981c203a434440db953204bc6cb88331b861a2c3498db30dda3afc18880db10fa29fa06dcd430bce3b9c2a480db172d109e0f7808b022a04bc1d18105084e14c62988d71165114c609785f31c06370c3458db30afe2932213c08b074604142fc80e101d238ec56b85f901c238ec1d1808b01d207bc08a812f0be606b4701829f147904560458105060e0c2c2f9842714ba29dc6cb81ad14c204544b744618bd23b9c24a4427860e0c2c52e8105060e29dc2f98d430116365c18385f9035a25bc42786b70dda298453d849d087a14bc535850f0f1a3b9c26e8d0287470c1c4ef830b13d60c2c1878105011617cc0f7812f0aaa0a7c70189d0853f0c4c34f857e83df06c41858a95020a17cc2fc83070362022c5048e0315ca06b4539898b148a0a2c5e58bb9195a2b420c3c313084d022e1878067129617cc701808a829b17e42fb8352822b0a2c21e83a281170c3c0828943061e019c4a585f306160c3c4938d970bce1584474830f060e247c4888313061e24c4145843d1b820cf411386b512923c143148efa80cf0414187830b00ce045414f81ef030e0534492808b11bd05360f78115053e019c230814c8a1b118c286408b811634820a6c18703de0a7c08a8067020a06c4187830706162a4c097814d0ae625ca0a6c84d152622e41d982a30bb617e42fb85f3029a14c44f98353144216be2eb8b7a8a630a8c2f98dc30a621a2c2db8d7b1b6616ba0a6ca9b0baa176c0a6853198c6370a0a6c3b313e6118c71d848301e2053429884971dce2e3a298c36904520ec2286c4831dde1434772418783de045414f82a300ce06c42f98dc30d1635ec6d9818708c214c45bd85b7115a04bc2d7cd7705d514c62b681ee88c3370c34a871d08c1061e08a8067053e370c34a871d03de04141878531030e348463788e2830f061c49c84a10bc514c608a8067053e07bc00d863f0546041418785f90bee14c43ae8187121e2dec2ea8353128914c608a8067053e370c34a871d03de11862518cc883df045414f806703620c3c2fc85f70a6216bc31f85bb03de118409b8e3b0d3a242c3b1861b91121a741c3838f01e2077c565446188c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc3d88781001621cc59788890016006400d804b10521fc2025c86110d208b400c87cb18ea1d1c0e2830d1a3e1c4c36f86d50036137475b88651e7a136442e400b9d6e2cbc092801905ba22e4444800b0fc61f4c3dd87d7093e347c389871b0daa1bb4130816301c20df4027804b0a85002e467812500320b740058b2f1172049c770809d111621e424f8c750499049e3fe87f5093e31d426c8736813b2cbc005812500320b7445c87130daa027413581270bae201a04ec8b90032012c04e84d9038a21d409080e104c109ae412881f093e31d426c873c824f1c4c36f868d00322e0c45c804f0096370c0708121092e06a40e2845d193e3a743a6412591120064025861b038a1c1a005c8890015005e10e8b0c8017049400c804b002e002c3098789024e03f41358120824f012c0928706813b027400b8eb702920064027804b1d621e82092c0190c260c343c485fa813f1324720408f8c6e2eaa026c309105d00663c080190016049409382010b6a0b7c04f808f009a0a6c6ad45b5824e013c026804b09321fb459e85cd0abe180c16d45af854216ba2d4c30f00f609722a1c1211c5a0f4a093c5a9024d10e63088606824f0b8c092c61f024e22e42da81250b76013c026804b0932186c2a184dd035203843e984970c4e1ff42eb82a1098a2dec34985610dda0f6421c850e824f0274047804b0a86049c07b81d68c3f222430f45b5824a332c451804b024e150c07b811714bd049666581250fc616d445c84750c3d16d62da849f009e012c24c854309ba03843e445b58352186a092c04b0b6a0384092461f8096187a2dac5b5199611d4027804d009608b426e862d024e1c1c0d481c71172125c3138815098a1a4c34686ed16fd18b61168c6f09d622e230fc63f024d16ee2dd861b8096049a2ddcccb10e6012c30f88610b7621a43e58c79024916ee2dd801b0fe22cbc66588730c3e06a42da88690f96347c38e86b9111e0d040fa82890c35187e0d4801b0c5a1fc430f85428c7f071c383462d809e3bba30fc0e1199621cc2eb85b5009a1f2c1508b7b178a39bc73f461b809a1df22ddc04b009a189c02784eb1c7d16d63bc85a910ae15bc5c1883d009e3adc423822d09d622e44448841093e178c389871b0daa1bb40b18eb90a1516a659787b08b4f14bc2cb855e8ae700fc6ca4557847238d417f85c70b9617ec2ff8e188aa30c141918cef1e61152674c8356877b0ef4611454380960492271c31106ad0ef61de8c14895b0c4c65287db0245129e2d385b319fd11f6004825488e3002412e437f98620cda083c37f020d108e0298059189507760ee8d9a88430c1c17d441d899e122a202c721090d0e0e01a838287cb184475243a388e60e8a1d2cdb908da30b21d1c471005104060c1810080cb00b4032437f88420e9206ac0d50a310dd63088f4c862f101463543039e1210c470c42f5807208020fdc537046e16220f7c307047209620eeca47060506c604880a508b106ae29a85370e41061e1bb8ecd022214d43e6858905ea19b20adc5d31c2505367ab8d44825b11ac24a41159a2a16a467d41058c0e3a6c30440e782ea05fc2668e8681b70e141f240c381861162057c61306463a3a045c39506ea195424240678256259a018c2af1bed0026004830f00ce252c0828067036200241d180db01160c1c0188a790bf202bc56d80e701c20452073caeb025e230c21380e714a102be575812f0be611d40748dbb0d161a4c6bd8db30cca07ea018c067036200241d180db060e06b4018812d015e214c4c6412d860e04b40978009006211d4082830f16e504b606d8031074606b403381b100120c1c2f98f330cc6197c3328d6f1af61adc19f83110aa202be6dd8a74806300c405783070012019c41d846301b6022c2fc8e3b090604b41508a1f0c361432096c5f91c7603842318483060e0024033883b106e0e8c0d680db0116039c15d8a1f0d262f14332828906fd02be2fc808b00120e8c0d680670362036c15180af15ea22dc4c680e71496176410483130845039e231850d1c76186c24140af81b60e8c09781ad0bf217cc4b383110c121374656815a80630e8c0d680670362002406d83070be62b544508a6f130e04bc4b38311062e0c5405740098746036c04581b1061e0c1c2fc85f70be605340d5818703de06b401885e70ac20774536896b104e380c50c82a10bb2082421183110c0e10742c8812d109e08242ec82a10d621acc346869b0de6131463f854301ce07dc00444239e6a0cfa20ec3111dea181c0a58ecf171107762f98307061e06c404580db074617dc2fc814d0356061c0f780311c0606b40978967062a0c5c188829f094e1fec057c60909ba056c07381dc806303a422f81ad083a1a4c34686650db21ac40b08f3308fa0d0405780311a8601a431a86211a7e108c08e811b16b1108e5ae811916e110760748e0318b907be1d1830f0be60c1c0458e03122223a44a381ef123d061e1d181b1061e17cc183808b030e24744a088e51c0624340f7c3131baa1a6c3598d88830f06ac2f985f70bf20c1c045814d074606c40c38a6715a625fc0d685f31c0607bc51c418783560e8c0d681b10be60c1c06d80e91c0610745dc8dbb0d1a1ac40c3833e883b286c4b6828b179506ae0d88105061e17cc2fb85f9060e022c0a683a301b606ac5738a711312) (ReplayFast.packedGroup 6 0x4a21bfc42908560dfa3c0c6411c461c8a3becc7712211de60d186088eef175c2ea8a528edb36fc63f8a1c8ec702a432d84ff09291d762e984cf0f091d6e4248c030786303a3accbef17e51d5e05e8c728ea3134c296474d9d260b6a3a4c0bb00fd1d1e2ce83f08e6307cc398474180e6102a39ec64303aa0c2c1ad4039807200f40bf473789ea2fc239ac46f0226125a31dc56f0ac618ec4c84731842e09d412a47218126029c22b471983e63c620ebc095014a075a38bcd6d01a50cd619a84f10c111c2e6b68a848c77127c4c245bb871a0fe2199c3330151122e004825a87cb3b8c2dd438989aa0f94242848307123c3a1f2c4d508ce08ac787839109150bd612a82f504b106fe72583e5037d14363b884370cad010e16e804283a3074431d41bf8c2206fc223850c86eb18441ba404d865a0132383c4370ce51bee2d185a101510d5e19283568deb1bc42ed86f5087d1bde1d68eee8deb15842b386f3875a1f9a378c56f13291bbe1838eb28dd3117c7178dc287df0fbc2c346e7861e05ee03d84d902f50a9e26c82a68b3316642cd80a88db709646a682f486370aac0d281a106360b6a356cc1305b5109e3c884b086af0b741ab429f9bd6181a01ac29f006a174c55389ad09aa355a14fca83084e00d430786e7053d143678380a8884f2ae4213829f006a2adc4d686e704720c1c0a3861119720f7c55a8ab30db617540fa8ba705120212213c6ad12610a7e54186ad084e00d45308931156606b42868a2d053e04ac097818f1561143643880350a1a1354553450d8ba60d4e1a9850c86eb0dd430246e78ba62a9c7a389ac8db72ae44fa842d14591b5e0498d3c8d9b165c30646c38272190a35fc4fd015111a626b8e43090a11a454046af89fa31ea356cd8100691a8e0fa845285c3223c2eb81f505c230e234fcc7f098a1a6e0fa868981c2114a341c27b072d0f9619983e48cff0dd465a454987d23cb2229c877190216a2170c2890b51032e18780ca812f380412a4035806a025c17084531e422ada229c01b05c32ab42a482e10a9200d404b8aa70cfe114c55c467f8c261f842be843f1671114e55989f508a631ba2a4c0351cca025a005c00b0a911546005855086eb002c1ba4405801610121d2c00b074906ae00581aa83bf002c0ef467980161aba082c00b020903ce00580f287db002c1f6435780160d5a1a9c00b06a519de0058b8a86a3002c1a8433b80160cea31dc00b0c7519ce00587508a53002c2944671801639ea337c00b0df519b60058f128cb3002c4c9464f8016352a321c00b1d5518fe0058e98832b002c0ca4637801637f2316c00b186d18ae0058e848c4f002c6c8431f80160c7a30fc00b1ca9186e00589c08887002c22145bd801633b22ddc00b18b516d6005876c8833002c20c459380161962117c00b045d155e005867e8a87002c6e241bd801606f2295c00b1b4d138e0058df48153002c05444478016111a014c00b005108ae0058d1c812f2ab454184e30a56025c3078035156624c44fa8453035a08ac3318f3302c226b40958063060e2adc0f78cbb05122f2c516422b9ade1314115454189a214b2295c52b012d14b600585428a57183c2e88035135a389c2688aa689c7025c2e880350c1e1f845534097812e3a7c213caa709d61c8c00584d109c5025e04b84d9154d025e04b8035154e1ee41848ab905c22acc558845f084d139e1268e18812f002c01a864106620cbc30884eb18c21c8c22a87e1012e39543bb84310b3a07344e244558e4613ac30880c908561152271c87106e9109e4d6807b156e30cc11c8d1f197228b219ec33d044e0a2439742eb89ea1dc201acaa7006a3c8c55b42e989b201c451342e196862aca154c2451db609f430342a7861e01ec73a817d07b62fea0d9c52f1d2d00d655689ad054e00d430785d1154e0c2c698865d14c2002c558887113ea114c4988ab3054604bc0d982eb05c2138a153c035154e29844d68ab10ba2183c698860f1506114c4fa8931025e109c115ce03145900d621f800b006a2a9c5308871157226b418589f5054608ac516832505ba0d5a115c9f50bae2dec0708c4908a500d65568035156d032e03d825a806b2a9c5588a6115722a0c01a8ab50b2e155c4d6843f1e5a0f6c22f80cb09ba12ac5e686e08197165c306831113ea0a8c17485e2806b2ac45308ab908be21bc43585630baa08ac2ab862b0bba038438989ad0daa1b7c06581630b2600d436784ab09621374095812f0c0a24c42f885f300f605f2115cab90baa2984558886f10d616444d685b501962d0c27340cb8baa117c31585dd0e261c6435086d50d7e058c01a82a70b7a14b429583811e861b0c0658de105d60bbc18a822a854f1c2c2a082a9054e0d8435e45b594c22ac418889f50546177c174c7130e3a1a8435c82eb05d20cf4097822705121cbc498455796861c8c559454389d60dd439144e78c822aca263c3070aad123e301858888e708e46508f0887470e8c17c8cd087470fa4301858a863338cc33c85c909960fa477e8b4f098109ae00583a316ae00a2093c4c7024d09862e7824d80160c62093c00b09ce123c1ba8126845b13d409641478b2e3b22093c4e71cc10496197859f0c0d02762cb8604809f13d4627404b89960fa471984c11a5a11cc0a34043864a010a00dc57b10a9006617c814a8017)) (q (ReplayFast.packedGroup 6 0x16ba380c0e101d21fe455d456f8ade262a2cac209142112860d6884f130500de01b832a86670cd43fe86050c0e13bc199442589d622ca208c1470fad0f1e26e83110d99061e2cb809d183a061c30343a398d60f4a1a2c5d11b510c6629a87ca85e314d41e34187885e061a135c08d0e790926398826a816b0e8c18c40858dea128402186f5094226d404280b5068a0a4412485970b420bc2124c9b5010a0c8c1a280b505220ca40028248868b1bd4250830d136a0af404280b506522e6c124c7fd159502d637a84a1136a021441e8613016a2e6c1948605049220dc178c32306520c3431f805b0f0d09262f68ef30c8502d630986f5094226d40428323107a0bc41a28327065205442ed85790436001466d8ce5199e190c56584111a1209c4302842f09c610cc2c58d05084a092405a859518ca1c04017870c907b021437a84a1136a0c3415e8b9b0c7e20de27e8c30902b184c3ad470382fe03447434085959626d437a84a10c2620bc14880851c2e165c0028ef50ff9128625089b5061622041ab44a192f626d42508acb0616184c4fd8815106e3bac5318881126628cc55f8ee1025e1c4c38186a1062237e477a875b044e190c12a44398c8610e240ac6130646149c56544a1902a25ea23dc4a108f5205639189b51cca176c3208acb0652165c2ce80050af23b3c403c6430319149e05086088873073c1ad431f8b2e1c8a181c597087102160428ac31736016c03a86c3063e0c0c2e5824d027a38d204fc2390a4e20543e2800f0026027c41d85cb100e38d241dcf0906060fc241bcac5126631dc55d46c38472105446486ef08621b0a419c56f12a520be0e28e8e850b0a141ad48298f521f32398c05d00c21302107c309197101fe1078730806f00dc03f482589921ee427a8737193612a461a482388c6101240fc80f17691fee10882da8e9b053c3a642d9864a195c16e81111b320b647458eaf092d03ee26b800f01f62a0218ec2dd06391d9635787fa88f703a43b2847b0bb9207627880a881b311bc06c481b8bf2097240ac52700762b0a409c9b1094226aa107c1f3041e025a03fc50300fe024c12246ad8d5a206a120c241068a0bea1eac3bd07aa00d20c5c23703151c864e38f2b137d0f6622183d88a8f017c02d808d0132151a342c7210d090ee66d78268873b0e74402858a810f00d41dc8087077e00d2343c68718261252305c42b0852182a407cbc3043a2f82406c3e30151201e59d81488a73353429c47ff9e061b342cb8c888ffb167c2ce80a88ff70c6c32c47f583e20aa23f8c613064e3a923f3c49f0baa1f9a3f6c3e90996334426085c90bfa23123f5cafb129606b455147e7851630e23ebc6110b2e3c1404e843904661f5a3f1c61f1a8d008626880210a591f6e70f85a4869316342c3859f06911d1e3a3858c8faf13c419b427d84fa1f4e2c4858b0a6a0fc233bc14b033e068430442ed805219dc17647cb87d61f262ce85868f8b149c01b8ac28f8313ac5204243849a090c01443ef8ce2017c12683ef00511eee6a2858c8d9f10f4367477989ea38a411685f10ef230ea3dcc4c91c510c0618087b515e51aa629785890d52156a3dac2fb033e0c023d8c5350487090c1e347a19ca6338478545038a0609523cac58d047e161a3adc59d1c890f1e1f3858c878b0e1c1d483d6878735ac23c43bf8eb60f0c1e283c718090ee61dc83bf16c51dee5af821d16c11d6e1e18c090782308a3acc0250731039e74680e706b50f0e6038c1f078630a2351c041072d09fe5e183b7178108fe13f823e8ce316242c58061049918f64538bc888e70e4c14043bd8eb60ef220bcbf317ee0f0c5f643518eb22fda08ac1151a2e33f42d58d1284cb09e42d241939cbe0d4433840b788e6203c3ca8473149e1a8c4898a25142631dc51f84d5016e128c34e8a2e816f31dc51f81ad101a204437885e30f6a1c6c38e86ed0d7214446588341082e02dc0c982650c7a18cc656877a8f2b11cc51a46a38d4611cc40746a388e6268c2398a35149e360451f849f144a1bc450985e308fe303438e85bf01c21ae43518bf48ef7178c389866111b2224c0b046bf990a28f2239c473138912b602f805b0ffd11ce50982a1095a11cc2eb86f116f61afc4a480e915bd1afe2eb86f114260a845bd80e111a911ce25684730bae1bc42ef87130d1a1afc50944738ef6175c37885df0e261a34239477b895a175c37885df0e261a3450986bf0bae1bc42ef87130d1a284c26280e1095a002471e8935158e175c54586f10bbe1c4c509842d03ea1a3426280e1095a176c5d3828904ba26bc74146bf926a3b0455e44ad8bae1bc455085df0e261c7434686b915961a7c50942a78ef6058c07082a6891307d421642b1860e0ac411a830116762bca23fc30f00f63102239c7f90912284a195c25b189a09720e6c87f0c56073218dc4ff0d7d02c6195831a80cb02c403244238baa12b2022c0b5008900660cf8018882b0c1c23943358c220cd21f6c0550845062e23f85888267062c09940a38146398a0dac46b07d902ce05981b4808b1054022452991d614a2327ccef0c9d0db61b6803f807e0e6a117c331065e08ba17ec33105fa18223c8ce1709fa18fa253c323053d04562538114854f0df4153434782b62b2a112c4eb0c820d1c28f41d38c32074c112478992be127c4ad478583a6) (q (ReplayFast.packedGroup 6 0x32cc6ed8cb488c311842624107861e041a12bc64504ad0e9e23383a68a2314bc336437f814a0dfa135c61904d50d7e265835e87b30c3c14b42f7833e0bda1a5c08d07b109061a5824081cf0c340734509822e00821bfc0a706fd09ae048826a89cf03a422f812f1b3e3b2c14643538be20d4a23dce3b0be2179a064c00901910e3623d8ad687171b5436f81be859f165c7818147059d0e161868613197a0d6c0cd86fa87070cb415587270a4a32ea17dc7a91e290b46307883e859f08cc41d42bb8ffa139a153c613108909be2758cb4843f32d43ed8342841b087c5a341f985561ab20eac5fb0b8e0bea0e0c1d503821fc472580a8835f06bc762851083b700242e9878d01a60d5c15a83230491071e1048bbe837f117c15341299e462822065c4d9061e01ec2d480ca8213363442f410780ea0962064c4d10e1102264e3883303f20e142be80890d8215e406482e303fe269c1a086b10d661c542ef85b90212041c4df8863164606fa084c68d0211032636082951986269c1a086b10d661a3438a85df0b720324084c0e10576266a064c0c9137e041e24f89b9168226d2064c1ff10c6071c0188449019102261c2857d0af207e43608833138e07fc14a812917b60b8c5d78bdb035214ec044812105a20b3c0d481ff16ca2ef45ee81db04de083433a8623020e2f9428489bf10c60422083c3b3079e0f345ef838317c102261d98bdb023214ec083838b16ea2fac5f0854d1a922ef4328865303b60814364808904190e2e2a58bea820f0ecc5ed81190a762dd40c18107075a2f82094c1a905820b8c09480e10b5e266a1c2c833052a1b045f441f98d8220cc14a81f90af233f20fcc6c1052a33d436089c7106621944d3829505c607e42be8cfc83f3178c08f83110e261b5459189b512a627140fc852f133607dc1c289b916820e241c58f27023217321c2cb2d181a039435e816319ee26f41c683850c4d1af63d987af07661af41b083ad19f1219636081ff052a335a431c4d109a600c2419c833138d20be132882e813302643098657094e00123c8c79118610be617c8bce90c3079c15a436f86d60dbc69c485f9a72124a33cc7bf0cf120ee3078cb51c2a181a3ebc5d10c1e1f822d4c17d044e310a19ec2a30bc622145fa833d0e3905ee6e1868b1b660a8c18780cb0b52089c14482ef177204ac0d4817a8d130c4c033452b861e097412a80750a5517b62d48f410e5d16661948ef4898f13340a084c6867b07d435c8688817f17c4187806f017e374a033c06701c2370c345868d1b661ac419e8dbc80cf136403d830f10ee05f40d480668493184c29341cd888609240e644738bda16621a1c6150a3e21541a1879f19950f0e2398034877f0f0c1df479f823612621a1c3431a8611b408d84948d5312e476642d38d52267211ecef9060a1e7c11e82ab0fae0b7416947fb8e0220ea360cf25134d17362e687fa876b2d145a5821d168d0e061da86350d820d841c0485d91da26fc0d689a690b7010401d832a8d87184c19186c30a4d215e71a85cb1e11214e0498091066d21366c088d518d50bde17b86fe87fb0ff42fd48498332066c6274847826209dc6e848418466096a407c80f076e2f7a41ec0a71bd1095e0f5864904ad1d660078758890f1f341f8422b8456121a412c2770d55203e4078cd4901b086c76786aa8fb710ac3ed47ed855e35ca3edc7db19691f5e0f98bb105f50e8e21a83a28f9735340f847b581d2284a3cac5d10c1e34c206fc2af01bd1cf61838cba8d5326ec07488ee87d701cc06243a787d60e1c1d3439797c60e5c24340f5861a071407a466d8a6a05320f8c1f10a0518de155832d1c1913e627c80a88a5708dc0bc440388da00a21f3c5c71a610f8e1c683d2827f04fc354418980be0622077c30909b203ba1f0c68d0d4218da1acc4d900ee2dba124c4d900ee2db20ddc3e70051064626c8309037631f439e40ef81ea03bc0c841bb82821fb20bcc4cd1ce2092200ac3e7070a14d46d5400b802a06ec0e4830d0c2634ac201800a81df04f40778178802b337c00a835886bf13e41f0435989b20c343098cdf0bf60d641af8d2b1a5a09dc194852b0f6a008c077879507c619b2295c6131a5635a4201852a8f0f13643a2830d0c26355c2e387071a5634cc03d88771dae03443da878706b51ed674388c50c0638ca383c613061a0c8c72b8ccd0e761c1c30347878c12181c0d0827909c6366c25c840a8cf31c0433c46c38d8607ba0c8c1910b1208f401440f581ea382a39ec3e91cd51c362c4858704762032380c02717491aa60fd83ee8c6f370c7048ebe86670ccc31b465583fe0212201c7fd0805162e78181eb1d2108be1838239158601e403982f100b616f432787b5045e1ff41f1858a884b01e41cc4333847a193a0efc5970d51072e29785971e060eb478040b587d23c2420a85c90169061e012814880632b2c4fd81cb12660ccc5628085151231dc55d8825157e118c2e989fb126606b444089b5013e298c75080e11c7a38ec7768ee50be219541b48229030e00c41d8838f03bd072e04281cb0ac202dc2ed8d5d0ada14bc2cb8d870069072e0428a8912660ccc5628a33016e31dc55d81ad03960c4c531809f13690cce4fd870115961bd4308893311020ccc08b8abb08f6109401a470193f6021449980b71466176c380831f1aba) (ReplayFast.packedGroup 6 0xeb41d5806102020a4413280990f2104062318f3f0d3a3604279805f026e0074004870501e60eb41d48e3d00c203c42f885d3016e04046a186790c3212b4063803682030b8c57e897d038e28da079c0f30d3a017c5a486cb0d0a10ac2148c3081e7017c1e9406180be32dc34e8061011f009c080406180be38f400484631e7e01840c681ab1b02076a030c05f1692007400480f302060174030808f10ae2ff2081c05f196e1a74231810302021012081c05f16921a741d48e3d03560e9c09b80f108c63cfc00e85d307a605cc36581ef0f520982079c05f1c7a03c42318f3f1b021a7400e8009023236e425681ab01e61f14281823710460ad41e283450af103ce02f8e3d01e2118c2e9867880bf118c79f8d810d3a0074004838701e6059c02f84cf09921204080810d1b72040c26e8193024206a44d781d70dae106424b81ef04ba0f2c42a81f5159a1ddc56289fb0eda1a4c34a86ed0e3a143c2d685de8327059c00484ac821b043460980290c56215c00041018a6e040202fce3b01e2174c00480f30bf6059c1c384631e7e360434e801d00be06ac78b823703f6035c2ff85290ef1017e00e805d00be018442b8671000217f40814167822603cc1c384631e7e360434e8009099212040b3818d803e0a620b3c167039e111a0b3c0090216140c11b8029021a0482089c5d31aad042e10081e9020308dc06b40f39b021a7407980310202392457f41019b021a7408080f308c63cfc00485d303e1040607983870202151c78b410181e60e1c2318f3f1b021a7400485d309020a5c281810b021a36e42f4832b048a024c18b40f388c63cfc2e98d22818f00a42de8efe803b03cc063801d02023bbc1d784630ba635343df86470676208a080cee51dde10cc2e98372803b3bbc08880f3018e007423185d31b720ea429c40f3803a04046c080f300622bfa079c11108c61a745ad8be3072203ca085c0091c7a0e3c14b802881e7002414b80c708c6125c24a83691462118c2e9878d032603cc0344037821600da080c0090202174c30785fa821700440f841018be2380a063c10108c6031c4054101818e0abc15682ab003a002423185d316b638f433c8036818f0abc15680c70202016c7a880288203031c15682af020200a400e82ab00121c041954101855a031c0048298818f0ab4155801d00260034004885b1045023e40b8b9c803b007415682af018e023c030802906e23bba047c01d0b960ab4157808f018e002423185d30b0e163402f8029020212041b485fb0bfa124a080c01d0b96163402f80c7055a0abc0148dab0ba60d4c701837b075e2d242c38101006a114471583be820303ec2c6805f071103ee03081ba818f03e4047ce431dde0074155808f018e172c23181671a72161c71e80411bb600c423d8acc81af1d1c2c440c7801a00243b4807501f6119405f88410369023e00e82af055a0024047829700523d4400e82ad0012023c14b822a811f00741568200803b023c3c685370012118c2e981111c7a3604288801d071e080414b8260811f1e3407885350a6e002423185d30cf20a5c787408b8ffa183200ec11308de125403480df004a003c00e80230a7e100c1e4808b0ba617d430b808f0776102c06387d10241031e2fa80df004a0eec20585f70bde0684089801d00e602a411680a30ced023e04585ef022601a406f808f045a18dc33b408f8116170c089802308de36e403480df092a0abc047829d091d023e2e1871905b5022e089846f1b7201a406f849503421c2c0478e3b011617c42fc832d0a4e0e0c303408f822611bc034853f0796031c24a86170c8e044c2378db901be0074007802308060684157810b0bd60224004807f1aa6155c04740c780d2037c2378113092a36e406b82eb082501a6012801d00463c3c3ac8023001e0804089853f079617ac00e8023001e0e9403481b7177501a6011801d004a3c3c06880e108de044c15780c7001e0df416081f507320b7c16e811d0a7e0bb42198759074a0f2c30b81f31aa6069c0348089036e002404782771bfe30a4276848b150a1fb42c28cd11c6a1f8c3128789131e31bc4c1408f84ba0bd4039859280d307d40c6808f04ee02a405580bb041a00bc0db80690c6a2e04310810083e707d40078023042e07cc049827508fa11c40444399855e044c012800f00460074787853f1b260eb41cc4625931a261c4b886e912c5188e02083d2888f205432c87910b3e0c6a201c3ab0a7e100c24b420d96aa08345a242258c8208941948327088d00ee1cc803b04b9186608c8625092911f623e807c8bd3008c0078d6d0cdd033e067814d01a5054e0a98cf284ff09fc5e441058aae04122dccdc314ed0d8e4bb8ae085e30a2c49342e78ef62d92166cb87171a08745c4427d84f22092134c6ab04fa20ea126c21d176508166df8a7682af0c3c6474153804600741c4875880cb04f417887e1049a193c2ff8588805b0a8438f84c4800f001c0888ca2800f016c636805f19e2017465f8d0705823314066864b1b46001c64e802d059a342c7088155023a334a016c05d197e33143258dad00be33c41348ce8800f0b0402e8cbf198a1944102864b0c6603340308d1100b631b402f8cf11a0e055c0168065000e344c17382cd19d2054c30e836706c614ec6878d371a1916a637a85de8a4b38ec2f885e888cf)))) (q (q (ReplayFast.packedGroup 6 0x183c70180a500ae013c076810301bb01540298e2101ba198c4008d6f1d81040e56b88430efe03ce6f281ad0cca1adc42740dd80aa01640298112814b015c012860f009e1744011805500b21d543a78dd70dc21b946b786a70cd61cfc71384db10961ce463f81f5045e1d9a02bc0250c1e013c2e8802300a2015402c805300ae133c713837509ba037437284af0eaa1f64415866b01e61a94070866502ba06a405240dd80ae009430785d1099e389c027802301da015433386a702ce0374335857f1d5a1ef206ec05500a61cfc0ae815f0352037202bc0250c1e013c011805100aa016402b86630cbe35bc6bd8db30206375c3ea866b104e1504080889e8207013c01187550fb2223433580e910561314734880080af013c011805500a6040c02b87550fb238844464103804603b402a80530e861f1c710884280af008c3b0802510aa3ab4307804f004603b4028805500b2014c0ae81a900ae12bc25884dd08ba32d470f8c4f0a3e1484215876309a2124c31c810910a6113c2a58c1310ae087a02bc0251d5a226c37286a7004a174402a805300ae38843de8d1b0f860c1c32e87ce81bb0384052404f81ba009401180ed024e1ccc3e38a0d1bca06b433286b71c36013a06ec0dd004a03b402a805302060434307812d10320c1c77588431c4203a45a9412d820604b4012860f021a03742e880ed00aa01646f281ad0cc619946b786b7098a31fc7608341067e03840fa82890622313c7218827060e389c12e84b509661454657412d824e0434081805500a604b434986651c422b5c655815e825b049c2628ec119562b5a086c0250c1e03740868e030fd10436012860f0ba20c1c71384cb021a1fda081c0dd004a1744011873f0c1e0c1c08187391c4e043665d84b518c1040e15080250c1e008c02784f509d2179c188812d0b2218042b0872901fe0e7c2a588c70bb2082416386fd0a890376012802301da0b9430787791c0600963db88d7004a037432f8db3020620e405a888681bb0094076885900461dac6f2812711810096011876b01da216402a8053116a00946f288c102be038406e87f911490376011876b00aa014c086802580aa016432f8d7b1bae00943db40a5899e3b4c20e84bb1cf234d4290875307d9009600088a48047234407681370f66174402c805300ae05340bc8153014a009462c83ed189e32d470f8e8705ee008c06e8df10489009669480a502a605e40a6818703160c3c73b818d029e1cbc6f38024829f053c73b40259b3600940688dcf10ee0fc20c6c27904b1062e0528cb4830f02940a98179185e32d2052c179029a061c05281a1033606941f686e706ed061e0bc8153029a174402a805300ae1e540c383f51d9a00943e682fb1e3631146238c2f05961aaa0c3c5d100b2014c02b8c5907da366c37f83950046173c0c3860f055216047018268830f014c02c805718b2029c21b84330a66061c46341538fae0534029805902a6015c62c823504720fb417c82310c1e1aac14f801b0bce365c2a584510785054e0bc818b0472054a0c5c179029a39dc0c6818b02a70fd40a9418d85ee34a42e8848683172b0c37784a90ff5061e60d821718ad05e618785d105a1053618785d10c1e20fc0a6860f00aa016441888a90fba19ac35287690dc6375c44d414d829a01bc03a807b061e014444181739c6a08e415982ff06620aea0b3c8190cd61f1a0a6c60f0299053e0a78d390ba22e1424d8487014a0a4a0a9cc9507ed05360b6830f0ba217ea09bc0510ea1044e6eb86dd1c41043671087e4820719ac3f240f39c7219aa076ce4911a103662a68e7c819f14ac119806f09f613e204fc30f099a14ac01c81788137176c04440998996355a008c5b9141900066c085d308c6002404c80010136027c3dc80f30022007417d803701b2033c07640f39a9a14dc0c540ed85f60ad408685110b9d036600885d3003a026404d82fb006e118c1cb409f800200442e9801d0132026c17d80370b2e163c60e852f03f600a4069838906de0362000c01d013602642e982fb0002165c2c781fb1045000600e80370132026c2e982fb00021e34008800908c62d6c71e87cb019e0ad2000c52f0a6e208c000814c802300440068389006e006c04c801d0136004400782b50ba601b423185cf006a15dc08b8451159a00c402082e3082d01b604c80090c26056c775808f0e56111c148809f00da03ca04fc5d3003a026404d82fb01320024395861302b63bac047803701da00a204dc099022e00dc23185d3013e13541178d4d01360e2204fcd810ba6118c04c809f1a9a040c264818f07ca1cda081c099047200dc0048463020217c42428483060232642e5836b1e11040611c875b0a4e1f4c19886030d0e042442b401b8132007472482cf006e006a04cc0990c1e00241a34099803a2bfc05b810101e20262080c01d15fe02dc26b811281e700240098b4d104503c600486130e760c8c27a84ff09fa33bc05186430636073c15340ed804a054c4114099806e007400484630ba6184c0ad87f50132122c07685d31c7a010434140998012184c0ad809905221d244268e3c8133002423185d30db60952030c64f030e0bfa02fcddf04b900de34e800908c6174c6c0805f026e38f465b80f100c2026415e80f310460ac433c803681e700241d4870104ba05cc1e9409981e6) (q (ReplayFast.packedGroup 6 0x5342ed83df061600d402586130186116422882bd06b602f40ad8357062209740fa87770f4205242ef8d8b01d9001e0098e65029a176c1ef80070eee177c389868d00262684476899b18ba3b0407087f91371004e4cd814d000e00d42b489a1137e10b40fa80310b5e03844768c7711aa26e2003caaf000e004c192850d05ba032a009c3250a1a053476a86130caa01a4009802706e2359c0128408804f009c01a4069806a3b540a6850d0762009e16e8350800f195432b8aaf145614340a68ed5006a001c01380de800f195c5578a2b0a1a053476a803500d2001c00980df876211e2034c551047a0aac12040078cae09e45578a2b000e0c940a68ed50096184c33b823f053e1ec4121839d01be01a41ea4007955e1bd476a80350f5a128c003414d829e165c0a689c4829f1c8c0a7414d829e0534391415d86160c9419a826b0e5602a20abc00d053105360a7814d1c961fc4191873b12f209ac40e414d9646165c185814f1c961fc430981c1029a0d6c301863f0a4600c46d0814f1c9607041858613029a0d6c31f852302ae00c20a6c643052205320abc2590eae3aa20a7c7f11daa053c0ab831106460ca40ae830b0b16057c2d08b23159602a43218e5d00e62cda0afc6130c0a0c2c3f885db16462b2c52a8a13068e175c15087a10bc21c4434b82c5040e156c2998e5d063505760ab83231daa077c4e241578c26181c2cb89c50c1210dc3f88b2302a70c2c3098ef508720c6a0a7ced50dea0b745fb414d89e219620a4c9d11412240450689df09460a940978ebd0bb903b66df888f1439027e0768642813b184c3a287fd012318fc303404b89ea3ca43098149013a0534048804b02920274261814d0caa07240488725061a190c037805f013d053626187250cb1027630981491e521824194804b136a184c79481490c120ca4025803103ea049c3b8809d0bb60c2c77589fb158a052c24f86bf06c610b20a5c9fb111e28ca0a4cf29138a2b2c30984cb1aae1cc42e2835f097e1824618863f052239742f68506826f0814506412d87721872091c4eb02270d0c391410386120cca07dc5970c1a0c0c26e8d6315ad035e16c80d7003a026a06bc0d70dea178c0818113075a1cd461384ff0246127c45e8ac501f62be2091c6f50bc6044c44e8abb15be03ee2d38f2d0426084407d844307c5044e2ed87a08207035c086800905b2190427587230c22392c0888c271c620eb42378d2508aa218c26984ad0a32074409040d782061c8c2758641024e0cd40888509184e38c46a2843508da1e043e080d71166164a081c5a90baa1bd408185e2821b0b6404d41038bb61102079c1ff0061003e27f8149190e003a011c0231b3903b63df83d881bb39242bc40cb98020d5205dc84906410296568893f18ee03a47ac407d9cd202da02cc9bd00b201f44558541157d01f603e8a09152a2afc0528ae500022b44637849f18ee038449f887703520b84522863715dd02960008a7315ca2b4424f8c77127e2afc37a833c80fb282403e80a5006a29cc18588ab06ae2b94185861301ba02ec0fa8a450bae16bc2ef80e10e261a84185808502b6032c5688c77127d03762b086f10ac61bcc57640bb885a22ac1ab8a44814b00d40e98abe80fb03c419188eb0616184c39d86070e0e10dc1f3807d0fe20e1433981a1048e021203ec73b0646184c303843711d620bc028c32300a2092202cc05915e10186065862f08a501665048059006a01844c5860f1b2e332c16f85d105162b445768a450412099c2ec8aef137a29cc03e87e1157d01f6293893f062203a401640619c922a5202cc0011379015e2df8c4080ab18c435d83dc80a708e4117815709b5003e0a58149001e0182028c323061a184c36182390c121bbc03782ff03421ff2027c0e1019500966418edd00fa349c05d835a8047008c0278713004a16a42ea88c70dea178c4658051063e1eac24f84a30f461bdc3cd40518046013c38980250b52175446388cb003a0c7c011804f0e261bd402885e2804b008c029804f0e26175c2ef8563118e009446581470f65014e3b98023009e1c4c09188c7004a232c0a38ee10f1d00960278713004600943f485d70f321dd2012c04f0e261a644658023004a20242eb8eb50bbe081c2b08e910ac6231a027c04f004a008c19c809a809f000444d80570dbe015402c8dd700a622a446580b50d42013a029c05900aa1b7c6eb86a10cc2232c029887b0f9e19ac7108821098e1d2a02bc7a30f3a1e2c02c80550dbe375c3d386a10cc2232c029866b1c421e4c0c8872c80a322ec24f889a804b008c0128057004621442eb85d5118e01443de8ef91425014601185d5118e175c4288051014a1fa41918e170b2e2042052c05110a20c7442888350046175477c88c680a3014416c885080a319ac35286e30046175c2db805100aa0164258880080a321440118051014a175c2ea88c709ea184c04e8810814b008c01280578f321e0a028c2eb10a1013e3ee866b1061009638986a110a21ecc309830b00a2232c3ee866b10620c8c36182390a4e23240b681d48047008c076804f0f2d008e027878b009e1dbc011804f004a03cc3d54025804a008c0278ead024e037408b87a28047013c011872c809f009400d8057009e008c076805500b2014c05287d90f8e1ccc50687d508be06b421340a5804a) (ReplayFast.packedGroup 6 0xe2c54440338d421a3418780330d3e0e2c5044033829607d46388a6280431a345478a3d14021a7c55d401f800e003c00285db00761afc3d08db10bae072c31d85df0e261c7434686b9003e127c53580211575007e506869f1589003e00f80050bb6003c008c6370111003e007800501ae1c7435c871300222a3c4dc8a6b00431a345008dbf0d36370a008c00f0022266c0038a0d093e007c06b8713071604a2008c00f01ae1c4c350868d000e00840fa8033137e29dc027801080670014003801f001e00840fa80d70e3a1ae4389849f18de0384006830f00f60e2c43b845300660a5c420862d152a11741af40338dea11fa010c0d70e261a3409b80d70e261a346df86f5134a0ae4187807b00ad003e06b87130d1a00840fa800e80432aec003801f14c6035c38d86ed0e261b7c36a86a10d1a26d456289fb11020c3c24f8c6f1b7e0384019804304aa00841138233157e36f46fc8163062204ac01384dd0c1218342f8859d0c5a2922013c50b004e1c3a021c0051512035c38e86b90e261b7c36a86f50512047c1a083110352010c55f8de7061e01342f886070b2e1ff403f806f0e9a05d2026c30f1e7a374c26e808a80870c3c2668dcb1ba605fc52487fd00ea04fa010c30f04aa033c12e401f9596001400389c5003e2aac107823b0556395c1878cbb027a08d40e6804d01ae1c4c2ed87a115be0e2c577401f8dea2b2c5098af914f62b7c550849f0679001e7338006801b001404d4007804200340038998801b01a473480070062010c00f800d0405010e003803b00861844034812509d61d6c3208331015222cc4094043806207d402140698c22001c4db875b09d619040188005024e043427081a3021235141a4400780421904188806900da18dc018800501ae1c7435c87130d1a001c4ac8d8913c9001e0fa800680db01a406b87130d1a01b4010803103ea284c6df8a6480db001403e4069800a176c01d841100d206dc036850913f501b621681f50a1200c2034c1270c2200ec4e88a3d148a24442738a1d0a120402025c9eb13a22c944ef4043911e267a01dc005016d009e21d86ce804b153432b400b8cd21a02002c6130b32009c4e28027004a0014186804b0c2600ec26c85fb1a5a34ac1ae800b088e024c0e48d6900e203d40b780d102320ba4191873b03aa03bc0578103092e160c2cb84e3002a35ac6bc403b8caa009e021803b06460c9c0138025000a0c34025837f00d2023c0ab81c50c8602a4042808d18d201bc07340698f0e072404e4043800a009c048832300d20214021802500d9024630981c50c16027c747406d864e0dfc6d08e6d0c7d01a6002804b0c260f9c3a28707038a1b9c3d28876804f00140e28027000a184c0218e8f0c86182421b860680770014309803b00863a3c321859d0c0d009e013803b838a0012013c32306220094002830d0c26010c013806900f600ec03686f10d5e1ddc2ef871314260f84531406d812a34bc3fe85c300d900ee002806900ea01ec0218027009600ec046809080db181421787c88077001426b80250086009c04a830d00d201ec03683230bb61bc404287011a021e4404a86fb086a15e41e8803a8123023c051406d849e0212034c00506460094025806d09b202440ba80850e0207d401e810b0de201a2051c31900510246002804b064601b426c8e87011b191c042406d861a1c0c76b4043861a1caa013c0050c8618fc03780c4804b010c002c2d90009004e01881f50d1a003e4fd80079b7e298a002c00501e6001c00980270396001434e85db01ba06dc01240058026003c00381cb00da001422381cf0522112c1f5406d806207d400380130396176c0db806993f610b45194027800e074c01881ff0eba1efc3238519044a1e12009c2d90026001c4e28613004e0a7c19483110eee1bc42ed85df142629544668711054210b434b82c7058a07d407f8207187a15e44038994804f029c1938e1704ca36dc37889c50616284c52a848904a9004e0098329000e271430986af0fe22c8c56586430152110c0e783ea8027184c77a86130c0e2714185872b0df6184c30385a10c121fc40468152801f012c3098305064603c400987f10e76181c2cb800f1655004e07883050bb6184c73280130062056c0db8579004b1c84614401381e207fa003c04b0c260534003830b00260c8c29386130146129a009c007004e004c03685db0181004e00380270cae3b5401280130e8a30c427f88370c860452009c069004e001c0488837002502463098445089a1d1404840c18e461e82034c0070e8a009c0e78790804f053476a802700d200c40438701100a1a8c1ea40878856381a034c027029a176c1ef800706163b5401a861300d20d3c598865d14561d141a88f530452190a034c007004e0c2c15e80690dd610ac060865880d3053476a83bf006900ee01a83bd163e09ec646803a804f184c003830b00d2053404385a5086a009c76a84790069021e04380070b3a030c01880cb0f7e190a065c027000e0c2c01a861306b60c9430180250946147c56240c38b3a001c04380270c260c2c03487450c860fac05440878c261662013c613000e0c2c034842b004e004c27883290c1101a613c8284804f10ac003814d0b4a004c0ae8005000e004c0ae875d029a3b5430f8393032e0bec0434025806207d40a54013800e))) (q (ReplayFast.packedGroup 6 0x153459085ab163500ee0128b0e8073009458780330b662c6a019c0330072012c2b083d7075a00a201cc03b009600cc1e4803900a617d42fb85d3009a2c641b583ff07f6010c01f80570ae606540bf40538ac2170c14185591e19013602a804b004a2c3c01d8b0b044600cc1e480530fde15842fa85ef009a02f478884570152054428081bd1612148405981a71625013602a803307922c5c01d8b0b004a2c3c1d9804b0ba22c0402b81511c0a18d4362804d0741015e01285f704ba174c30b85d119ba00c41698b0280ab00cc1e48b1706ce106c01d8b0b004a2c3c2008b0100aa224a01cc04b0ac2170c2e8803880a7171421484928097174458f857908ee171464b8db902322c4201dc03b0095013e0128221161d012e02585d1036e012c01983ad0ac20f5a026c53b036d012e019804b079a2c7a025c03307662c442e88b17162a2c7c1b08579163a14ec0248b0502322eb2024c64703fe00942fb85d302b2012458186c718d214646a8805f1a7e05a458340438ba60dac1fd839a8077010401285f70ba607fc38082010736100402f40398aba06da012c04302220094021803b0b8e376416b4025808600ec0148025008600ec16e8029008617442e28b31007210fa021c03b06ba00a4021828f052217bc3b2403b80762e8a021c5d10ba6001c4e3403b805217140198039875a3bb2019c5d10afa10fc58f40298ba2009e2bc85d1036e2c7a011c0e100c1004e0008006801b26e4006800715c2004c7568a3c802700344c1800715c228040098a8f0516008c01a8e5915ba00441338adf062229ac10a80a10ac9008e006800715c20b04009853d076615ec2088ade8027001c7248ae0801b001c570860f0ba228047248a8f001a00d46a18d9705be260c56e8a3d0516099c56f89b914d60c1c11c8e2700220c4462784150a4e0bfc25987e100a61c0435440118bb236246c28d7c801b001c5708e490c1e0ecc2f38d4305be15ec56f82cf1371001e008800d129200445098013000e004463b8af880270014008803b01ae1c7435c800715ae1284547401180260034003800500222b5c547898312762b742b585d50a39004600280070052176c006801300220b8c0118911128e249c4748423038e247c476821b043207b4706402398ee03a4526898f167e2bda008c029001a001c008802314ee31dc48f402381ae1c7435c871b0dda1c4c36f86d50d1a1c440028007005200340098dbf1b8636ec0fa80eb01ca251c4a189270ebe23a401885d5093e07dc0d78d89109e3c8c0c28315127e117c0b180270b82137c1b28022802300142ed80108053001c5068005001a004c4b08a010aaa27ac3f38a10803f0bfc6098d02802700340098035003e00ec37880d70e361bb45098949000a001c670838d18ee314c547401f803e035c38d86ed000e004c01a8ce1001a00140198029141a15546284033800a001c670800d15ae2a3c629893a8053001c00f80d70e261b7c350868d0dea00342cb852f002600d46708c0d01d223b431b85891e5a247c11383db054636fc6de81f5062200c4366854909ba1c3c052401f801a001c014801f147a1df4526401f8052007c002800d000e004c01a8ce10bae1784389868d007221740194039951e3b044934033801a001c0148013006a33842eb85e10e3a1ae4389868d003e0cfc18880fb1d8223b2014c005001a001c009803519c228342aa89d1140227ac2eb8b67078e327a00fc005001a001c2cb852f002600d467081470b123cb411383db009615b42f187130d1a1a8436f876d18ba07d415b80310a92029400f8dbd05de0c4409786cd09ba1c3c49d401f9e9e357a009c0290396003400f803103fe035c389800d003e00a431b801280532b2c00fc01f138a2c8c00f8033007600e408883ad0012309c6dc853f11622cf42af84ff194e00a45938213088601e4311825a8073007c01d85a3119a04441d68c271b723ac430184ff063617346a980d9069500ce006801f0076035c38986df065a0aac555873d084208c411a80390066003400f803b01ae1c4c36f8039065a0aac2108231155630d430380b10be2110c2058073063500e619682ab084208d4118873d02562aac1d983db007230d426e84b9095e016201cc307086200e422186fb00e6315406d81450b7600a201cc2fd02860de2019c03318c217c401c8143033a07e475784988073110c3a086fa80670cb4155842104621cf455580b10ea6110c37d8073081609442fa855303f1007e0e583b30a9201642cb8c1d07b6035c38986df075a04446138db909ba1174255400f80ee136409c813d02820174184804106b200e42068c91032a1ff411d832f0e1a172c0ee400d801e007c006803b000a176c0a385790ace0b8c5fb40218612016c037807502e604f409c82ba803f0034187800f004213340268043003e00ca021c03b0eee1ffc2b84033801e00ec010804d099a1cc401980050bc21c4c3468043009e015c2cf814b03ea096c03781b480af39c430685890ce2172408384f70261013e73884cd0b0608cc11b860d07de0cdc0cf81991741010e01d84cd0e6200142608e730276172461d85870b1a1ff4113804b01da010c62e404d89ea0082021c1f501c202fa019c00f00423c8c01d40218dea0034007801f000a178c389871d0d7200840218033148a0e2c5194043952a) (q (ReplayFast.packedGroup 6 0x12e2f380088053007c0148494806700242f28c690096079c01980d4809b0b7c004403f85be203201bc855001100ae00485e51e6e00fc430803f007a03f4015804d0067014c69981fe8047332c004401d8012000c183860f0472049404b400b8016002200bc0010019001627380228007392400440018012005c46a801d002e11ec2bd801711aa38f46798e3b0a4a00cc2318e4f0006125c087811b094a0004041886d11d9000e00b847b08c6013c00b8e3d000a11ec6ed8e3b0a4a17c400084670c0e124409080031341005e07c84631c4a00dc724800b1996000442a80170232047414a857b092e153c028885d15d101460008952806f1a7400ec03713690016425801d00090136246806e801f00a40074035887a00d201cc49d0069004e1f4801280671324009402988d6004a011cf230025007e27a8012803728341468a76800b00144e34009800a0022003c52f04663a242cd8286800b176c002800708ea006c01c8088802b102c2128406801f12f40094009959a234c2a08009001e132c0328e288013002400a805715fd0056019801f15fd00260098033142a29f4004894b0fd600a46d280e111aa2b82004ca7d002600cc57d8a151546234c26c8aff138e0024011868900ce01ec0fa8a57062236fc34586931af61b640288ae1009a06fc09587a10dce32a40be8111002a186c08e82d480a301ec00480f708d100ce4e3803311a6014457f4033806601745664033942a29f41858613002600cc4a58acd02b6139c57040338c26017a007c033099a15c40078afe8067271c266803280cb271c57f80b51599017e0228acc80b73d140094057938e234c0a380210c6e1b0c57e825714ae0b8c0e3899680830084561400f803e04ac5518041142a234c56689c71e460024000801315c201340078a7c809b01ec01181f51b7e2e4434586930d1a089c6bd86d90d62096412f81bf05123552007c22f0472003c02b401f808214044e3804d003e3c8c566401f929628540008ae101d2002400980290472028400f8e0c809b252c50a8aa30082271c0008ae101d214043f58311067e2b343588f230d1a004c2628029065a295a020cafb138e00240268acc807300740064019801200c2005c72300be215475680411e3a0064724829500b600e466581270c2a14042758e670c821e7c24c8def1876044c343882d02320b9404084d1129e0b9c57483b5059a002c0c0405f80b6010442a8ccb079e13ac3cf8ea880b7010442a8ddb04dd0106020805b10aa0f3430a8d971996049c2758ea90c8208a42848781021222cc08d85b50f75016e020801900de11244da40418c82215402087230a9615ea020c123199604d42758041006a3ab401c88550032185465a85211e3a1344032894e8083048c28b851b196a19fc74a8086807307fc00cc61500d2010400c805b00da00e200cc72309d601c4020842b00d2332c72486150aca387c29081350bf2017c2568c690032113c32d8120803301c430a8521008221546658565026a01a426885f900be31a477484d3024e00642bd886d1dee24d2038c04100d2145c28d87bf0cfd010603487bf008213ac65a84350a3e07442b2404180de01a402087010192045c1cd406f85020f4c01a406980d201bc27584b680df01a413e8e49053501a60c48069103614b2034c0690bf2095426984d1031201b405d807100de13bc65a83a3022501c60c4806900da02e4754406f8152164c6fd406d89a6134428d80bd1006144c2b28cb50c9a0482034c1890a59019613f863d103e203c1db824c802f005c0fe4061802e20a202ec0170131016600b871680af005c0324055802e0ff2029c01706d9013e00b8d4e809b005c32e404b802e3b62024c01704f5011600b8d308087005c0b8403f802e034a01dc0170fc100e600b82528067005c6ab4031802e17ea015c0170b9d00a64a587eb142a3a8453e40278996004a00dc01b000e00044d0401b800a009c6c080068027004c00d89bd0f2a2afa009c01300520222009c01315e100a60028af08047008c0bd401b937a006c0148af08037006c0648abe8053001c01585db01120074014401b80562a54572893f035a016421e803115e2006c7a4828b1315006e21e849d10aa158400d81ad01c60a2c35a86b70c521bb4298401b92fe006c4a84031887a128c22d402b800a39245784029948a15bc50482a1014a10b42d781f501c223540184027804e158416080b70b16159a013c027085a07d401885af01c223540034027800e00044cd4025878200d200bc025161e00ac01285f7007607fc17a81d904b2174400b80290a76009c0198b1b161a16cc2d5820b163e2c8433d857d0a961b241d98038802f00ac014853b004e00cc01285f70ba2005c0ff825916362c34588804f163e15f401f8043075a2c5a021c37d073e0f4a01fc3b3162a13b41ff8b17163a2c641b383a100921b1458286d302360114584402b804a2c3c019803f0496010c0f28201008200ac014802716362c345808b15009e012a021c03f049600cc0f282010082010a025c5ab17262c7c59083810a962c5a021c5f5081e25ea01fc025161e00ee2e88027002e00a429d8033004a17dc5858b1b161a16cc2d58263163e2c8433d857d12a6152c36483b304ba00e658b83a11a82356200bc03b002e2c2a013c5d1004e00ec01c8033163e) (ReplayFast.packedGroup 6 0x10026004400b800900a2294c0058af7000e00141458bcb128e2b2405089c28003000400189c501422b2a001c00b002e01440118005001202a42cb8091137e022426e80390622003c1a68d88800300040068003000e24cc074800b08a2006c01a8ac48007008c00188ed00a202a44a4400380020024011800d000e000c01c8051001600145268ec10d1a1ac46c483110112165c57c4003800200240068023000a000c5918015035a001c00e801f010203a4230802700310076028800b1499005604080010012001c00680e90516213c6458cc7178a1ac4032868d00a2317452a8033045d002603c8001001601d4008806d006e01a401a807b007201440338007002a01dc074800900550056040804500bd00460408011002a00740228078803b0004040801d000a08242ec80070542004403d801500ee03a4760802d0d160c4434b82c901fe01fc293805d09ce00a200ec01100a2019a008c08100a200740038005002a008448880af0022099c18889490a4e247a010c051000e001400a80a11466028456580a1006e1584010828b04ce298a010c041004207d40f78c7f05121a4200ec051000202040a8800d000e03a40028015001600742ec82091d8200b4346831106261ac4012852701c629da012c0e315f10076000800d01d2293414581ad01c62ee43588a1d0d1a0afc52a81f5003900560008015001a001c05388ed00be01444d08bcb003f002c4df401580a22684002853b0136019401b805f00020204104800b0516099c6718e37136600ec53b4007800a007c00380131421001e01b801500e20a2c003800b141a00d47a48901004a00fc2284025802a307a00fc01f00162832011c57b006d007e01b800700a214ec029807105161f7c28080150136338c0518065020a33044fd80a10129005600080710102002c0288037141a15841458015142238dc4e882671426277c00e81f51a3219f435a89fb0142025442740158002023c01c8a00802701a401b400592c2000400981f5006e001c4a9897b132a0034050801d11d200144b7400988c206c4004401380fa002c4c7896112a625ec0098037054231fc34986ed002a007c0d680a111d1007e003868f1d96143a00ac001014200342d88bcb11d1004e0288968801f00d4285400980a2020400f802700b6022c049800f05e60152003c0830045000e00080230026012c01b80690a760e4c037854f000e2f040048bdf1a76000c051855704e62fe45e8812d0586046c5bb4009800e00dc034804b00260e4c0238c050b56302a003c023006e01a40258013072601bc2a7804700ae002400a8be7179230ac0328d3b0006028c2ab8273000e2f5c1f981e1183237b4368826c802b00240258c1e8013008c01b80690026015c025802517ca002469d40138016008c01880430002012c01b81a9010a026404b804d007a00340348013007200ba009ca0d14ee250c6dd80e91b4a1a4c0138665002a0584030801300c60fe42728b331e95010e000804b006e01a400580850132025c01e8307009200344a48af9006a1ed4015403d806e0214025800d11da01a44df805f006a38dc0158cfb01d200f2018c023006e020c01d8023006200dc0418045000201a402880430eb22ccc0dc82b5009e12340494043804600dc04181b9038600ec4e28473036500c601180370106136402181650061010e011811d09b2012c0218c9302f9010e01180370106010a02bc97b051601e2025c03700d21bac025854b0119012e011803700d21bac3cf404983de08e462f8542808f01a42a5808700dd00fe022899a807b0a2c4a64015880e012400a402f806a307a015c00b003700ac011801b0102012c026857b137e02a457c402b802e006c01c8c1e8037006c03e800b00362da4011895312f6263c05088e9023a06b45d4401b8002006c01f8b6900462f1c023802b006e020c0348009014601940018d3b00e602945d480ab16a204645be818300662edc00e802f00b209946128271007a33740378e8107e6107c60b403d808a2b2a019c307007a1c043238519018e05ac018402b978e0b94011805717ca08745db803d18d21c0432387bf03fe00cc28c80c703b20794602815102d22f540358b508037008c5b4803f023a2ea408c8b7d183e01345e3800b006e02745f28ef1043a2edc323802b0a32308404581510a0a05dc18880cd003502760408ba90046002404e8065013e01cc052809317fe02ac5a8802b05862edc0178a33008a02b47268b9502aa04ca01fcb69007e008c058806904ea078c02881eb009617cc03280a504b502c60268648801309f4004400380061fca057c00305e102a60048003059d029e00186c0814b000c6ff40a3800620f2050c7950011027e0018846813b000c6f3409b901a002204cc00303ad025e00186d6812b000c2aa4093800630ea048cef70011023e6cb8008811b32d4004408b989e0022044c6ab0011021600186f88107179400440818c1e002203fc003154101f6001897480f7000c547407980062a2203bc003124d01d60018a9880e7000c14d4071800627aa036c003153d01a62ba800880cf000c511406580060a5202fc003134d01760018a5c807f078c5db8be50446308c00480230aea00fa02bcc23178e08845f240538b2a2742028c84b0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23429 : (runProg 6 (evenMask 217) (s23429,get4 s23429 0) p23429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h68 h76 h84 h90 h107 h108 h114 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23429 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5376 u50 50) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1963,(R (R (R Z6852 u4 4) u68 68) u108 108),Z1963,Z1963⟩,(R u127 Z3247 127)⟩,⟨⟨Z296,(R (R (R Z4532 u38 38) u50 50) u114 114),Z296,Z296⟩,⟨(R u71 Z1172 71),Z5591,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z7064 u108 108),Z2180,Z2180⟩,Z3519⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4946 u50 50) u90 90) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1498 u125 125),(R (R Z5954 u4 4) u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,(R (R Z7737 u28 28) u108 108),Z2454,Z2454⟩,Z3820⟩,⟨⟨(R u7 Z707 7),(R Z5150 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z6762 u4 4) u68 68),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2758,(R (R (R Z4166 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4379 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,Z5436,Z977,Z977⟩,⟨(R u7 Z1996 7),(R (R Z6875 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322⟩,⟨⟨(R u71 Z329 71),Z4581,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z7178 u28 28),Z2256,Z2256⟩,Z3591⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z4974,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨Z1582,(R (R Z6026 u4 4) u68 68),Z1582,Z1582⟩,(R Z2503 u108 108),Z3868⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R (R Z6782 u4 4) u68 68),Z1788,Z1788⟩,(R u127 Z2868 127),(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,Z5471,Z1072,Z1072⟩,⟨(R Z2052 u38 38),Z6916,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3386⟩,⟨⟨(R u71 Z369 71),Z4667,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R Z5727 u38 38),Z1341,Z1341⟩,⟨(R Z2345 u125 125),(R Z7419 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3635⟩,⟨⟨Z635,Z5031,Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6715 u4 4) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2634,Z4068⟩,⟨⟨Z794,(R Z5296 u22 22),Z794,Z794⟩,⟨Z1829,(R (R Z6810 u4 4) u68 68),Z1829,Z1829⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4474,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5526 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z6992 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3452⟩,⟨⟨Z440,(R Z4909 u84 84),Z440,Z440⟩,⟨(R u76 Z1439 76),(R (R Z5777 u50 50) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2423 u43 43),Z7583,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3737⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z6735 u4 4) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2666,(R (R Z4099 u50 50) u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5338 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R (R Z6832 u4 4) u68 68),Z1899,Z1899⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4300 u53 53) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4347 u50 50) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z5391 u50 50) u90 90) u114 114),Z926,Z926⟩,⟨(R Z1973 u118 118),(R (R Z6861 u4 4) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z316 7),(R Z4548 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R (R Z5602 u38 38) u50 50) u114 114),Z1182,Z1182⟩,⟨Z2187,Z7076,Z2187,Z2187⟩,Z3548⟩,⟨⟨(R Z519 u43 43),Z4954,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1536 126),(R (R Z5970 u4 4) u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,(R Z7768 u28 28),Z2472,Z2472⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R Z5165 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z6766 u4 4) u68 68),Z1743,Z1743⟩,(R (R Z2767 u118 118) u125 125),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4384,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z5446,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2012 71),(R (R (R Z6879 u4 4) u68 68) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3335⟩,⟨⟨(R u71 Z333 71),(R (R Z4627 u50 50) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),Z5664,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2313,Z7295,Z2313,Z2313⟩,Z3608⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),Z4986,(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R u127 Z1589 127),Z6338,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2507,(R Z4051 u84 84)⟩,⟨⟨Z758,(R Z5245 u22 22),Z758,Z758⟩,⟨(R u107 Z1793 107),(R (R Z6788 u4 4) u68 68),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 Z2885 56),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4440,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5484 u53 53),Z1105,Z1105⟩,⟨Z2067,Z6923,Z2067,Z2067⟩,Z3422⟩,⟨⟨(R u1 Z389 1),(R (R Z4676 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5738 u38 38) u50 50) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R Z7444 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨Z647,(R (R (R Z5043 u50 50) u53 53) u114 114),Z647,Z647⟩,⟨Z1640,(R (R Z6719 u4 4) u68 68),Z1640,Z1640⟩,Z2642,Z4076⟩,⟨⟨Z798,(R Z5313 u90 90),Z798,Z798⟩,⟨Z1845,(R (R (R Z6814 u4 4) u68 68) u108 108),Z1845,Z1845⟩,(R u121 Z2961 121),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4486,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1141 7),Z5544,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470⟩,⟨⟨Z459,(R (R (R Z4915 u50 50) u84 84) u114 114),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5819 u53 53),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),(R Z7628 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3752⟩,⟨⟨Z683,(R (R (R Z5096 u50 50) u84 84) u114 114),Z683,Z683⟩,⟨(R u65 Z1689 65),(R (R Z6743 u4 4) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2674,(R Z4108 u53 53)⟩,⟨⟨(R u65 Z847 65),(R Z5344 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R (R Z6837 u4 4) u68 68),Z1905,Z1905⟩,(R (R Z3120 u108 108) u123 123),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4355 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R (R Z5403 u50 50) u90 90) u114 114),Z958,Z958⟩,⟨Z1977,(R (R (R Z6865 u4 4) u68 68) u108 108),Z1977,Z1977⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z320 71),Z4561,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5615,Z1222,Z1222⟩,⟨(R u107 Z2233 107),(R Z7114 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3568⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4960 u50 50) u114 114),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1553,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7838 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R Z5173 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R Z6772 u4 4) u68 68),Z1756,Z1756⟩,Z2825,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4399 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,Z5452,Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3372⟩,⟨⟨(R u7 Z338 7),(R Z4634 u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5681 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7303 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z615,(R (R Z4996 u50 50) u114 114),Z615,Z615⟩,⟨(R u127 Z1595 127),(R Z6562 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2547 121),(R Z4058 u90 90)⟩,⟨⟨(R Z779 u12 12),(R (R Z5258 u22 22) u38 38),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1814,(R (R (R Z6796 u4 4) u28 28) u68 68),Z1814,Z1814⟩,(R u56 (R u54 Z2894 54) 56),(R (R (R Z4230 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z4447 u50 50) u114 114),Z194,Z194⟩,⟨Z1116,Z5492,Z1116,Z1116⟩,⟨(R Z2077 u120 120),Z6931,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),(R (R Z4687 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5762 u50 50) u114 114),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z7455,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3668⟩,⟨⟨Z652,(R (R Z5065 u22 22) u84 84),Z652,Z652⟩,⟨Z1650,(R (R Z6726 u4 4) u68 68),Z1650,Z1650⟩,Z2651,Z4084⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5321 u50 50) u90 90) u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1865 u108 108),(R (R Z6821 u4 4) u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4272 u38 38) u90 90)⟩⟩,⟨⟨⟨Z288,(R (R Z4492 u50 50) u114 114),Z288,Z288⟩,⟨(R u7 Z1148 7),Z5559,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z7038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3488⟩,⟨⟨(R u76 Z470 76),(R Z4937 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1474,(R (R Z5826 u50 50) u114 114),Z1474,Z1474⟩,⟨(R u127 Z2437 127),(R Z7683 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3760⟩,⟨⟨Z693,(R Z5113 u84 84),Z693,Z693⟩,⟨(R u65 Z1698 65),(R (R Z6749 u4 4) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 Z2685 56),(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5355 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R (R (R Z6842 u4 4) u28 28) u68 68),Z1919,Z1919⟩,(R u126 Z3202 126),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4371,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z5421,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z6870 u4 4) u68 68) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z4566 u50 50) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z5632 u50 50) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z7133 u28 28) u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3574⟩,⟨⟨(R u76 Z575 76),(R Z4968 u38 38),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1577 u63 63),(R (R Z6006 u4 4) u68 68),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2490,Z3862⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1762 u114 114),(R (R Z6777 u4 4) u68 68),(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2863,(R Z4204 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z5465,Z1058,Z1058⟩,⟨Z2030,Z6900,Z2030,Z2030⟩,Z3378⟩,⟨⟨(R u71 Z362 71),(R (R Z4650 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5696 u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7353 u28 28),Z2336,Z2336⟩,Z3619⟩,⟨⟨Z628,Z5014,Z628,Z628⟩,⟨Z1606,(R Z6694 u108 108),Z1606,Z1606⟩,(R Z2556 u114 114),Z4063⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,(R (R (R Z6802 u4 4) u68 68) u108 108),Z1821,Z1821⟩,(R u57 Z2941 57),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4463,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),Z5511,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2081 u120 120),Z6976,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),(R Z4716 u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u123 123),Z5769,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2394 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3713⟩,⟨⟨Z663,(R (R (R Z5077 u38 38) u84 84) u90 90),Z663,Z663⟩,⟨Z1655,(R (R Z6731 u4 4) u68 68),Z1655,Z1655⟩,(R Z2660 u123 123),Z4093⟩,⟨⟨Z811,(R Z5330 u90 90),Z811,Z811⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6827 u4 4) u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u57 Z3033 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z292,(R Z4522 u38 38),Z292,Z292⟩,⟨(R u71 Z1165 71),Z5570,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7057,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3505⟩,⟨⟨(R u76 Z481 76),(R (R Z4941 u38 38) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1487,(R (R (R Z5839 u50 50) u53 53) u114 114),Z1487,Z1487⟩,⟨(R u127 Z2441 127),(R Z7714 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3787⟩,⟨⟨Z701,(R Z5136 u84 84),Z701,Z701⟩,⟨(R u65 Z1704 65),(R (R Z6757 u4 4) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4138 u84 84)⟩,⟨⟨Z878,(R (R Z5365 u38 38) u90 90),Z878,Z878⟩,⟨Z1923,(R (R Z6848 u4 4) u68 68),Z1923,Z1923⟩,(R u126 Z3209 126),(R Z4328 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4340,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5377 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1965,(R (R Z6856 u4 4) u68 68),Z1965,Z1965⟩,(R u127 Z3257 127)⟩,⟨⟨Z298,(R (R Z4539 u38 38) u53 53),Z298,Z298⟩,⟨(R u71 Z1174 71),(R (R Z5592 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u108 108),Z7070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3521⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4947 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1499 u125 125),(R (R Z5958 u4 4) u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,(R Z7752 u28 28),Z2459,Z2459⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u50 50),(R (R Z6763 u4 4) u68 68),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2761,(R (R (R Z4167 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4380 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R (R Z5437 u50 50) u114 114),Z983,Z983⟩,⟨(R u7 Z1997 7),(R (R Z6876 u4 4) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5641 u50 50) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z7288 u108 108),Z2259,Z2259⟩,Z3593⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4977,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u127 Z1583 127),Z6094,(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2504,Z3875⟩,⟨⟨(R u71 Z748 71),(R (R Z5218 u22 22) u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),(R (R (R Z6783 u4 4) u28 28) u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u127 Z2869 127),(R Z4215 u22 22)⟩⟩,⟨⟨⟨Z88,Z4431,Z88,Z88⟩,⟨Z1074,Z5481,Z1074,Z1074⟩,⟨Z2057,Z6919,Z2057,Z2057⟩,Z3412⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R (R Z5728 u38 38) u53 53),Z1358,Z1358⟩,⟨(R Z2346 u125 125),(R Z7434 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3639⟩,⟨⟨Z641,(R (R Z5036 u50 50) u114 114),Z641,Z641⟩,⟨Z1633,(R (R Z6716 u4 4) u68 68),Z1633,Z1633⟩,Z2635,Z4071⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1830,(R (R Z6811 u4 4) u68 68),Z1830,Z1830⟩,(R u121 Z2951 121),(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z247,Z4475,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6997 u28 28) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3454⟩,⟨⟨Z446,(R Z4911 u84 84),Z446,Z446⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5784 u53 53),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7584 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3739⟩,⟨⟨Z680,(R (R Z5086 u84 84) u90 90),Z680,Z680⟩,⟨(R u1 Z1666 1),(R (R Z6736 u4 4) u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2671 56),(R (R Z4100 u50 50) u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5340 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,(R (R Z6833 u4 4) u68 68),Z1900,Z1900⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4348 u50 50) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z5395 u90 90),Z940,Z940⟩,⟨(R Z1974 u118 118),(R (R Z6862 u4 4) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z317 7),Z4558,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1200 56),(R (R Z5604 u38 38) u53 53),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2188 u108 108),(R Z7078 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3563⟩,⟨⟨(R u76 Z522 76),(R Z4955 u38 38),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1541 126),(R (R Z5974 u4 4) u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7792 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R (R Z6767 u4 4) u68 68),Z1749,Z1749⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨Z35,Z4391,Z35,Z35⟩,⟨(R (R Z1046 u22 22) u53 53),Z5447,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2013 71),(R (R (R Z6880 u4 4) u68 68) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3337⟩,⟨⟨Z334,(R (R Z4628 u50 50) u114 114),Z334,Z334⟩,⟨(R u121 Z1274 121),Z5665,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7297 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨Z1591,Z6342,Z1591,Z1591⟩,(R u57 Z2521 57),(R Z4052 u84 84)⟩,⟨⟨Z761,(R (R Z5247 u22 22) u38 38),Z761,Z761⟩,⟨(R u107 Z1796 107),(R (R Z6791 u4 4) u68 68),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u56 Z2888 56),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4442,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5486,Z1108,Z1108⟩,⟨Z2069,Z6926,Z2069,Z2069⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),Z1368,Z1368⟩,⟨(R u126 Z2382 126),(R Z7447 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3661⟩,⟨⟨Z649,(R (R Z5045 u50 50) u114 114),Z649,Z649⟩,⟨Z1643,(R (R Z6720 u4 4) u68 68),Z1643,Z1643⟩,Z2645,(R Z4079 u38 38)⟩,⟨⟨Z799,(R Z5314 u90 90),Z799,Z799⟩,⟨Z1847,(R (R Z6816 u4 4) u68 68),Z1847,Z1847⟩,(R u121 Z2962 121),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4489 u50 50) u114 114),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u7 Z1143 7),(R (R Z5545 u50 50) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3471⟩,⟨⟨Z460,(R Z4919 u84 84),Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),Z5821,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7630,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3756⟩,⟨⟨Z685,(R Z5105 u84 84),Z685,Z685⟩,⟨(R u65 Z1692 65),(R (R Z6746 u4 4) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2675,Z4115⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,(R (R Z6838 u4 4) u68 68),Z1909,Z1909⟩,(R (R Z3121 u108 108) u123 123),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),Z961,Z961⟩,⟨(R u7 Z1981 7),(R (R Z6866 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5625,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7117,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3569⟩,⟨⟨(R u107 Z535 107),(R Z4962 u53 53),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R (R Z5994 u4 4) u68 68),Z1554,Z1554⟩,⟨Z2482,(R Z7844 u108 108),Z2482,Z2482⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5178 u50 50) u84 84) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u114 114),(R (R Z6773 u4 4) u68 68),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u56 Z2831 56),(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4404,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z6891 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R Z4636 u53 53),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5687 u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,(R Z7322 u28 28),Z2323,Z2323⟩,Z3616⟩,⟨⟨Z620,(R (R (R Z5006 u38 38) u50 50) u114 114),Z620,Z620⟩,⟨(R u127 Z1597 127),Z6622,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2548 121),(R Z4059 u90 90)⟩,⟨⟨(R Z780 u12 12),(R (R Z5261 u22 22) u38 38),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1818,(R (R Z6798 u4 4) u68 68),Z1818,Z1818⟩,(R u56 Z2897 56),(R (R (R Z4231 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4450,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R (R Z5494 u50 50) u114 114),Z1119,Z1119⟩,⟨Z2078,Z6934,Z2078,Z2078⟩,Z3430⟩,⟨⟨(R u65 Z421 65),(R (R Z4688 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u123 123),Z5763,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2390 126),(R Z7484 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3691⟩,⟨⟨Z653,(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),Z653,Z653⟩,⟨Z1651,(R (R (R Z6727 u4 4) u68 68) u108 108),Z1651,Z1651⟩,Z2652,Z4090⟩,⟨⟨(R u76 Z803 76),(R Z5327 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6823 u4 4) u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z289,Z4506,Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5560 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z7054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3491⟩,⟨⟨Z473,(R Z4938 u90 90),Z473,Z473⟩,⟨Z1476,(R Z5828 u53 53),Z1476,Z1476⟩,⟨(R u107 Z2438 107),(R Z7691 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3762⟩,⟨⟨Z696,(R Z5120 u84 84),Z696,Z696⟩,⟨(R u65 Z1700 65),(R (R Z6752 u4 4) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2686,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5356 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R (R (R Z6843 u4 4) u28 28) u68 68),Z1920,Z1920⟩,(R u126 Z3203 126),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),Z5423,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z6871 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R (R Z4567 u50 50) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5633,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7141 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3575⟩,⟨⟨(R u76 Z578 76),Z4969,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1579 u63 63),(R (R Z6010 u4 4) u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2495,Z3863⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1763 u114 114),(R (R Z6778 u4 4) u68 68),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2864,(R Z4207 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,Z5466,Z1064,Z1064⟩,⟨(R u56 Z2038 56),Z6901,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3382⟩,⟨⟨(R u71 Z363 71),(R (R Z4651 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5711 u38 38) u50 50) u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R (R Z7358 u28 28) u108 108),Z2339,Z2339⟩,Z3620⟩,⟨⟨Z629,(R (R Z5015 u50 50) u114 114),Z629,Z629⟩,⟨Z1614,Z6702,Z1614,Z1614⟩,Z2613,Z4064⟩,⟨⟨Z787,(R Z5275 u22 22),Z787,Z787⟩,⟨Z1823,(R (R Z6804 u4 4) u68 68),Z1823,Z1823⟩,(R u57 Z2945 57),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),Z5514,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2082 u120 120),Z6977,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3446⟩,⟨⟨(R u65 Z430 65),(R (R Z4905 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u123 123),Z5772,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2396,(R Z7529 u28 28),Z2396,Z2396⟩,Z3715⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5078 u84 84) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1656,(R (R Z6732 u4 4) u68 68),Z1656,Z1656⟩,(R Z2661 u123 123),Z4095⟩,⟨⟨(R u1 Z814 1),(R Z5332 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R (R Z6829 u4 4) u28 28) u68 68),Z1871,Z1871⟩,Z3071,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z4523 u38 38),Z293,Z293⟩,⟨(R u71 Z1167 71),(R (R (R Z5573 u50 50) u53 53) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7058 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z484,(R Z4942 u90 90),Z484,Z484⟩,⟨(R Z1495 u125 125),(R (R Z5841 u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2443 127),(R Z7723 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3789⟩,⟨⟨Z702,(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),Z702,Z702⟩,⟨Z1706,(R (R Z6758 u4 4) u68 68),Z1706,Z1706⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4140 u84 84)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1951,(R (R Z6849 u4 4) u68 68),Z1951,Z1951⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4329⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4344,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5380 u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1968,(R (R Z6858 u4 4) u68 68),Z1968,Z1968⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z304 7),(R (R Z4540 u38 38) u53 53),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5596,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u108 108),(R Z7072 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3522⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4952,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u126 Z1530 126),(R (R Z5962 u4 4) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2461,(R Z7761 u28 28),Z2461,Z2461⟩,Z3829⟩,⟨⟨(R u7 Z713 7),(R Z5152 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,(R (R Z6764 u4 4) u68 68),Z1739,Z1739⟩,Z2764,(R (R (R Z4168 u50 50) u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R Z5439 u53 53),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2007 71),(R (R Z6877 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326⟩,⟨⟨(R u71 Z331 71),Z4583,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5648 u53 53),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z7290,Z2295,Z2295⟩,Z3595⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),Z4984,(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨(R u127 Z1586 127),Z6330,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2505 u108 108),Z3881⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5229 u22 22) u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R (R Z6786 u4 4) u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2874 u120 120),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4432,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,(R (R Z5482 u50 50) u114 114),Z1075,Z1075⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,Z3413⟩,⟨⟨(R Z386 u68 68),(R (R Z4674 u50 50) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1363 u28 28),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z7438,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨Z644,Z5037,Z644,Z644⟩,⟨Z1637,(R (R Z6717 u4 4) u68 68),Z1637,Z1637⟩,Z2638,Z4072⟩,⟨⟨(R u76 Z796 76),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1832,(R (R Z6812 u4 4) u68 68),Z1832,Z1832⟩,(R u121 Z2952 121),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4482,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1137 7),(R (R Z5538 u38 38) u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z6999 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨Z450,(R Z4913 u84 84),Z450,Z450⟩,⟨Z1447,(R (R Z5817 u50 50) u114 114),Z1447,Z1447⟩,⟨(R u107 Z2428 107),(R Z7595 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3741⟩,⟨⟨Z681,(R Z5092 u84 84),Z681,Z681⟩,⟨(R u1 Z1669 1),(R (R Z6737 u4 4) u68 68),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u56 Z2672 56),Z4104⟩,⟨⟨(R u65 Z843 65),(R (R Z5341 u38 38) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R (R Z6834 u4 4) u68 68),Z1902,Z1902⟩,Z3115,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4353 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R (R Z5397 u50 50) u90 90) u114 114),Z943,Z943⟩,⟨(R Z1975 u118 118),(R (R Z6863 u4 4) u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z318 71),Z4559,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u22 22),Z5610,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u107 Z2226 107),Z7096,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3564⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4958,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 Z1542 126),(R (R Z5978 u4 4) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7813 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R u7 Z720 7),(R Z5170 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R (R Z6768 u4 4) u68 68),Z1751,Z1751⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4392,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5448 u50 50) u114 114),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3339⟩,⟨⟨(R u7 Z336 7),Z4630,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5666 u50 50) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7298,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z606,Z4992,Z606,Z606⟩,⟨(R u127 Z1592 127),(R Z6518 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2522 57),(R Z4055 u22 22)⟩,⟨⟨Z774,(R (R (R Z5252 u22 22) u50 50) u114 114),Z774,Z774⟩,⟨(R u107 Z1799 107),(R (R Z6793 u4 4) u68 68),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u56 (R u54 Z2890 54) 56),(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4444,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5488 u50 50) u114 114),Z1110,Z1110⟩,⟨Z2071,Z6927,Z2071,Z2071⟩,Z3425⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1372,Z1372⟩,⟨(R u126 Z2384 126),(R (R Z7449 u28 28) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3663⟩,⟨⟨Z650,(R (R (R Z5057 u22 22) u84 84) u90 90),Z650,Z650⟩,⟨Z1644,(R (R Z6724 u4 4) u68 68),Z1644,Z1644⟩,Z2646,Z4082⟩,⟨⟨Z800,(R Z5317 u90 90),Z800,Z800⟩,⟨Z1850,(R (R Z6818 u4 4) u68 68),Z1850,Z1850⟩,(R u121 Z2963 121),(R Z4268 u90 90)⟩⟩,⟨⟨⟨Z285,(R (R Z4490 u50 50) u114 114),Z285,Z285⟩,⟨(R u7 Z1145 7),Z5546,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7032 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3472⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4931 u22 22) u50 50) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5823 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z7637,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3757⟩,⟨⟨Z687,(R Z5107 u84 84),Z687,Z687⟩,⟨(R u65 Z1694 65),(R (R Z6747 u4 4) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u56 Z2683 56),Z4116⟩,⟨⟨(R u65 Z851 65),(R Z5350 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,(R (R (R Z6840 u4 4) u28 28) u68 68),Z1911,Z1911⟩,(R Z3123 u108 108),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z6867 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),Z4563,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5626 u50 50) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7122,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3570⟩,⟨⟨(R u107 Z538 107),Z4966,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1555,(R (R Z5998 u4 4) u68 68),Z1555,Z1555⟩,⟨Z2484,(R Z7845 u108 108),Z2484,Z2484⟩,Z3860⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1760,(R (R Z6774 u4 4) u68 68),Z1760,Z1760⟩,(R (R Z2851 u53 53) u63 63),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4407 u53 53),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z5460 u38 38) u53 53),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨(R u7 Z343 7),Z4643,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u90 90),(R (R Z5693 u50 50) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,Z7347,Z2325,Z2325⟩,Z3617⟩,⟨⟨Z621,(R (R Z5008 u38 38) u53 53),Z621,Z621⟩,⟨(R u127 Z1598 127),Z6678,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2550 121),(R Z4060 u90 90)⟩,⟨⟨Z782,(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),Z782,Z782⟩,⟨Z1819,(R (R Z6799 u4 4) u68 68),Z1819,Z1819⟩,(R (R u56 Z2903 56) u64 64),(R (R Z4240 u22 22) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4452,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5495 u50 50) u53 53) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2079 u120 120),Z6937,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3441⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u123 123),Z5766,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2391 126),Z7515,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨Z654,(R (R Z5073 u84 84) u90 90),Z654,Z654⟩,⟨Z1653,(R (R Z6729 u4 4) u68 68),Z1653,Z1653⟩,Z2655,Z4091⟩,⟨⟨Z804,(R Z5328 u90 90),Z804,Z804⟩,⟨(R Z1867 u68 68),(R (R Z6824 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u57 Z3020 57),(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z4514 u38 38),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5564,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z7055,Z2136,Z2136⟩,Z3500⟩,⟨⟨(R u76 Z477 76),(R Z4939 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,Z5830,Z1484,Z1484⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z7693 u28 28) u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3763⟩,⟨⟨Z699,(R (R (R Z5121 u50 50) u84 84) u114 114),Z699,Z699⟩,⟨(R u65 Z1701 65),(R (R Z6753 u4 4) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2700,(R Z4135 u84 84)⟩,⟨⟨Z864,(R (R (R Z5357 u50 50) u90 90) u114 114),Z864,Z864⟩,⟨Z1921,(R (R (R (R Z6844 u4 4) u28 28) u68 68) u108 108),Z1921,Z1921⟩,(R u126 Z3205 126),(R Z4326 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5425 u50 50) u114 114),Z971,Z971⟩,⟨(R u7 Z1992 7),(R (R Z6873 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨(R u71 Z327 71),(R (R Z4568 u50 50) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5636,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2253,(R Z7168 u108 108),Z2253,Z2253⟩,Z3579⟩,⟨⟨(R u76 Z584 76),Z4971,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1580,(R (R (R Z6014 u4 4) u68 68) u108 108),Z1580,Z1580⟩,(R Z2501 u108 108),Z3864⟩,⟨⟨(R u71 Z742 71),(R (R Z5206 u22 22) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u114 114),(R (R Z6779 u4 4) u68 68),(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u127 Z2865 127),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4422,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R (R Z5467 u50 50) u114 114),Z1067,Z1067⟩,⟨(R u56 Z2047 56),Z6902,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3384⟩,⟨⟨(R u71 Z364 71),(R (R Z4652 u50 50) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5713 u38 38) u53 53),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2342 u125 125),(R Z7366 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3632⟩,⟨⟨Z631,Z5029,Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6713 u4 4) u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2620,Z4066⟩,⟨⟨Z788,(R (R (R Z5286 u22 22) u50 50) u114 114),Z788,Z788⟩,⟨Z1824,(R (R Z6807 u4 4) u68 68),Z1824,Z1824⟩,(R u57 Z2946 57),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4470 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5515 u50 50) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,(R Z6978 u108 108),Z2083,Z2083⟩,Z3447⟩,⟨⟨(R u65 Z431 65),(R Z4906 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1426 76),(R (R Z5774 u50 50) u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,Z7580,Z2401,Z2401⟩,Z3733⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5080 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,(R (R Z6733 u4 4) u68 68),Z1657,Z1657⟩,(R Z2663 u123 123),Z4096⟩,⟨⟨(R u1 Z817 1),(R Z5333 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z6830 u4 4) u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R (R Z3092 u58 58) u64 64),(R (R (R Z4291 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨Z294,(R Z4524 u38 38),Z294,Z294⟩,⟨(R u71 Z1169 71),(R (R Z5575 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7059,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3512⟩,⟨⟨(R Z491 u90 90),(R Z4944 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5855 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7728 u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3792⟩,⟨⟨Z703,(R (R Z5146 u38 38) u84 84),Z703,Z703⟩,⟨Z1712,(R (R Z6759 u4 4) u68 68),Z1712,Z1712⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4142 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5374 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1952,(R (R Z6850 u4 4) u68 68),Z1952,Z1952⟩,(R u127 Z3245 127),Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4346 u50 50) u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5390 u90 90),Z917,Z917⟩,⟨(R Z1971 u118 118),(R (R (R Z6859 u4 4) u68 68) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u7 Z305 7),(R Z4547 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R Z5601 u38 38),Z1177,Z1177⟩,⟨(R Z2186 u108 108),Z7073,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3524⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4953,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5966 u4 4) u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,(R (R Z7764 u28 28) u108 108),Z2463,Z2463⟩,Z3830⟩,⟨⟨(R u7 Z714 7),(R Z5155 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R (R Z6765 u4 4) u68 68),Z1740,Z1740⟩,(R (R Z2766 u118 118) u125 125),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4383,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5444,Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R (R (R Z6878 u4 4) u68 68) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333⟩,⟨⟨(R u71 Z332 71),Z4624,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,Z7294,Z2310,Z2310⟩,Z3596⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R Z4985 u50 50) u114 114),(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨(R u127 Z1588 127),(R Z6334 u108 108),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2506 u108 108),Z3915⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,(R (R Z6787 u4 4) u68 68),Z1792,Z1792⟩,(R u56 Z2884 56),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4438,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5483,Z1103,Z1103⟩,⟨Z2061,(R Z6922 u28 28),Z2061,Z2061⟩,Z3415⟩,⟨⟨Z387,(R (R Z4675 u50 50) u114 114),Z387,Z387⟩,⟨(R Z1364 u28 28),(R (R Z5734 u38 38) u53 53),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R Z7440 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨Z646,(R (R Z5042 u50 50) u114 114),Z646,Z646⟩,⟨Z1638,(R (R Z6718 u4 4) u68 68),Z1638,Z1638⟩,Z2640,Z4074⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1835,(R (R Z6813 u4 4) u68 68),Z1835,Z1835⟩,(R u121 Z2953 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4484,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1139 7),Z5543,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z7005 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3458⟩,⟨⟨Z457,(R Z4914 u84 84),Z457,Z457⟩,⟨Z1461,Z5818,Z1461,Z1461⟩,⟨(R u127 Z2430 127),Z7621,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3750⟩,⟨⟨Z682,(R Z5094 u84 84),Z682,Z682⟩,⟨(R u1 Z1672 1),(R (R Z6742 u4 4) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2673 56),(R Z4107 u53 53)⟩,⟨⟨(R u65 Z845 65),(R Z5342 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,(R (R (R Z6835 u4 4) u68 68) u108 108),Z1903,Z1903⟩,(R (R Z3118 u108 108) u123 123),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4354 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z5401 u90 90),Z954,Z954⟩,⟨(R Z1976 u118 118),(R (R Z6864 u4 4) u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z319 71),Z4560,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5611 u50 50) u114 114),Z1210,Z1210⟩,⟨(R u107 Z2228 107),Z7113,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3566⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4959,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u126 Z1546 126),(R (R Z5986 u4 4) u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7828 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5172 u50 50) u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,(R (R (R Z6769 u4 4) u28 28) u68 68),Z1753,Z1753⟩,(R Z2771 u125 125),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4396,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),(R Z5450 u53 53),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341⟩,⟨⟨(R u7 Z337 7),Z4632,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5668 u53 53),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7301,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z609,Z4995,Z609,Z609⟩,⟨(R u127 Z1594 127),(R Z6534 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2544 121),(R Z4056 u22 22)⟩,⟨⟨Z778,(R Z5256 u22 22),Z778,Z778⟩,⟨(R u107 Z1805 107),(R (R Z6795 u4 4) u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 (R u54 Z2891 54) 56),(R (R (R Z4229 u22 22) u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4446 u50 50) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5490 u53 53),Z1114,Z1114⟩,⟨Z2074,(R Z6928 u108 108),Z2074,Z2074⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R (R Z4686 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5761,Z1373,Z1373⟩,⟨(R u126 Z2386 126),(R Z7451 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3665⟩,⟨⟨Z651,(R (R (R Z5062 u22 22) u38 38) u84 84),Z651,Z651⟩,⟨Z1649,(R (R Z6725 u4 4) u68 68),Z1649,Z1649⟩,Z2649,Z4083⟩,⟨⟨(R u76 Z801 76),(R Z5320 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1856,(R (R (R Z6819 u4 4) u28 28) u68 68),Z1856,Z1856⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z4491 u50 50) u114 114),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5549,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7037,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3475⟩,⟨⟨(R u76 Z467 76),(R Z4935 u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5824 u50 50) u53 53) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2435 127),(R (R Z7648 u28 28) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3759⟩,⟨⟨Z692,(R (R (R Z5109 u50 50) u84 84) u114 114),Z692,Z692⟩,⟨(R u65 Z1695 65),(R (R Z6748 u4 4) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u56 Z2684 56),(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5353 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,(R (R (R Z6841 u4 4) u28 28) u68 68),Z1914,Z1914⟩,(R u126 Z3200 126),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5418,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z6869 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4565 u50 50) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5630,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7128 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3572⟩,⟨⟨(R u76 Z573 76),Z4967,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1556,(R (R Z6002 u4 4) u68 68),Z1556,Z1556⟩,⟨Z2489,(R Z7851 u108 108),Z2489,Z2489⟩,Z3861⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5181 u50 50) u84 84) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1761 u114 114),(R (R (R Z6775 u4 4) u68 68) u108 108),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u127 Z2862 127),(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4414,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R Z5462 u38 38),Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z6896,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3376⟩,⟨⟨(R u7 Z344 7),Z4644,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R (R (R Z5694 u50 50) u53 53) u114 114),Z1296,Z1296⟩,⟨Z2334,(R Z7349 u108 108),Z2334,Z2334⟩,Z3618⟩,⟨⟨Z623,Z5013,Z623,Z623⟩,⟨Z1600,(R Z6690 u108 108),Z1600,Z1600⟩,(R u121 Z2551 121),Z4062⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1820,(R (R Z6801 u4 4) u68 68),Z1820,Z1820⟩,(R u57 Z2940 57),(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5497 u50 50) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2080 u120 120),Z6965,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z4715 u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1391 u123 123),(R (R Z5768 u50 50) u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2393 126),(R Z7518 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z657,(R (R Z5074 u84 84) u90 90),Z657,Z657⟩,⟨Z1654,(R (R Z6730 u4 4) u68 68),Z1654,Z1654⟩,Z2658,Z4092⟩,⟨⟨Z808,(R (R Z5329 u38 38) u90 90),Z808,Z808⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z6825 u4 4) u68 68) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u57 Z3022 57),(R Z4282 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z4516 u38 38),Z291,Z291⟩,⟨(R u71 Z1163 71),(R (R Z5566 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z7056,Z2151,Z2151⟩,Z3503⟩,⟨⟨(R u76 Z479 76),(R Z4940 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1485,(R (R Z5838 u50 50) u114 114),Z1485,Z1485⟩,⟨(R u107 Z2440 107),(R Z7708 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3764⟩,⟨⟨Z700,(R (R (R Z5132 u50 50) u84 84) u114 114),Z700,Z700⟩,⟨(R u65 Z1703 65),(R (R Z6756 u4 4) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2713 u114 114) u120 120),(R Z4136 u84 84)⟩,⟨⟨Z866,(R Z5361 u90 90),Z866,Z866⟩,⟨Z1922,(R (R (R Z6846 u4 4) u28 28) u68 68),Z1922,Z1922⟩,(R u126 Z3206 126),(R Z4327 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4378 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,Z5429,Z974,Z974⟩,⟨(R u7 Z1993 7),(R (R (R Z6874 u4 4) u68 68) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨(R u71 Z328 71),(R Z4575 u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5638 u50 50) u114 114),Z1235,Z1235⟩,⟨Z2254,Z7173,Z2254,Z2254⟩,Z3589⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4973 u50 50) u114 114),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1581,(R (R Z6022 u4 4) u68 68),Z1581,Z1581⟩,(R Z2502 u108 108),Z3866⟩,⟨⟨(R u71 Z745 71),(R (R Z5211 u22 22) u38 38),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z6780 u4 4) u68 68),Z1765,Z1765⟩,(R u127 Z2866 127),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4428 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z5469 u53 53),Z1070,Z1070⟩,⟨Z2048,Z6912,Z2048,Z2048⟩,Z3385⟩,⟨⟨(R u71 Z368 71),Z4666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5726 u38 38) u50 50) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z7393 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3633⟩,⟨⟨Z632,(R (R Z5030 u50 50) u114 114),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6714 u4 4) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2632,Z4067⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5292 u22 22) u50 50) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1826,(R (R (R Z6808 u4 4) u28 28) u68 68),Z1826,Z1826⟩,(R u57 Z2947 57),(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4473,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5519,Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6981,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3451⟩,⟨⟨Z436,(R Z4908 u84 84),Z436,Z436⟩,⟨(R u76 Z1430 76),(R (R (R Z5775 u50 50) u53 53) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2403,Z7582,Z2403,Z2403⟩,Z3735⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5081 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,(R (R Z6734 u4 4) u68 68),Z1658,Z1658⟩,(R Z2665 u123 123),(R (R Z4097 u50 50) u114 114)⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1895 u38 38) u53 53),(R (R Z6831 u4 4) u68 68),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4292 u50 50) u90 90) u114 114)⟩⟩,⟨⟨⟨Z295,(R Z4526 u38 38),Z295,Z295⟩,⟨(R u71 Z1171 71),Z5588,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7063,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3517⟩,⟨⟨Z493,(R Z4945 u90 90),Z493,Z493⟩,⟨(R Z1497 u125 125),(R (R (R Z5858 u50 50) u53 53) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7729 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3818⟩,⟨⟨Z704,(R Z5149 u84 84),Z704,Z704⟩,⟨Z1714,(R (R (R Z6760 u4 4) u68 68) u108 108),Z1714,Z1714⟩,Z2757,(R Z4151 u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5375 u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1957,(R (R Z6851 u4 4) u68 68),Z1957,Z1957⟩,(R u127 Z3246 127),Z4332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23429 ok23429)
