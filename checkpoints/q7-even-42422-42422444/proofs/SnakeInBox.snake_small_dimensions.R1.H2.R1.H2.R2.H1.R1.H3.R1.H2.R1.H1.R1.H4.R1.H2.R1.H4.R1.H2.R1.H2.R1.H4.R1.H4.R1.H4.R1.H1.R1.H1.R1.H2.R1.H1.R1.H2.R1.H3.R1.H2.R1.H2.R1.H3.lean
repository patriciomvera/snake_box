import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 90673421238057828838834188) (lf 900825483422728232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465223) (lf 8412670172889455689804) (lf 5436465223) (lf 5436465223)) (lf 13503516619794991923246)) (node (node (lf 647179) (lf 1026920777309929483) (lf 647179) (lf 647179)) (node (lf 12349374612) (lf 7896071249239915102252) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068487) (lf 1130491477332590612) (lf 135804653068487) (lf 135804653068487)) (lf 16712122552)) (node (node (lf 48930482233367) (lf 1117012562409111563) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 7822338321638029361206) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810637) (lf 1130525565549002822) (lf 1810637) (lf 1810637)) (lf 3424553)) (node (node (lf 11476967587) (lf 918844280247222296) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1053967664244621370) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 828759099465662500) (lf 131407143526567) (lf 131407143526567)) (lf 3293521))) (node (node (node (lf 1335443) (lf 2684551179) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 1117002666804314152) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 8634112166567665778764) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958547)) (node (node (lf 2214731789) (lf 128652189450298) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 8486421102795223040044) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 1130494776270176282) (lf 66526426882073) (lf 66526426882073)) (lf 210014640652382)) (node (node (lf 2214813709) (lf 112155286634520) (lf 2214813709) (lf 2214813709)) (node (lf 15235326147) (lf 9150548930943806783542) (lf 15235326147) (lf 15235326147)) (node (lf 14832836769) (lf 7305577262904345001996) (lf 14832836769) (lf 14832836769)) (lf 3326257)) (node (node (lf 15369347237) (lf 981901273039798296) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 8633995066380284166208) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 7969849215037097885734) (lf 66527500754985) (lf 66527500754985)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 136348770959384) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 1026940568519524392) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 9150639019429028773972) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 10403094675) (lf 918844280247222279) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 9150566939844758159404) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 1130512368859136032) (lf 16711885001) (lf 16711885001)) (lf 3211535)) (node (node (lf 4228112411) (lf 1026915279751708696) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 1026926274868150330) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331)) (lf 3375425)) (node (node (lf 126456052433063) (lf 1117018059967332376) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 972874283515314224) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457383))) (node (node (node (lf 352267) (lf 819749693805658123) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 8412535047308448284716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 8634112179761805312100) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 1237015) (lf 1026937269984591883) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7379562420672666271798) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675210) (lf 1130514568553513002) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389)) (node (node (lf 2214846489) (lf 112155286781976) (lf 2214846489) (lf 2214846489)) (node (lf 7822338331541218279556) (lf 963886874261880890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129757741859012) (lf 7010456384819777716246) (lf 129757741859012) (lf 129757741859012)) (lf 3342663)) (node (node (lf 129204227498147) (lf 918834384642424872) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132458639373) (lf 8486457146985404858440) (lf 51132458639373) (lf 51132458639373)) (lf 7315693613) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 981890277923356712) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8043744298613848326220) (lf 6375989323) (lf 6375989323)) (lf 16040911055)) (node (node (lf 1187979) (lf 105557411708939) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 8633941012189639344172) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571270) (lf 1130522263658627092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056411)) (node (node (lf 1261056276323049494) (lf 1117018059967332363) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 869299194036617376) (lf 8633995060882726027318) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6376087631) (lf 138002266128458) (lf 6376087631) (lf 6376087631)) (lf 3244331)) (node (node (lf 12013854883) (lf 1026930672914726936) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 7527172407557188288576) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143297191) (lf 972867686445547556) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 1089541) (lf 9328607256) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1035940071326973992) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010118275088) (lf 8412679184486756958292) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974899)) (node (node (lf 5436088337) (lf 918839886428602432) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 8043735273822407524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426767385) (lf 1130507970409906202) (lf 66526426767385) (lf 66526426767385)) (lf 3227907)) (node (node (lf 6241394701) (lf 125351036780568) (lf 6241394701) (lf 6241394701)) (node (lf 14161633475) (lf 9150566945342316298294) (lf 14161633475) (lf 14161633475)) (node (lf 14899937440) (lf 8191020978444014092300) (lf 14899937440) (lf 14899937440)) (lf 3473719)) (node (node (lf 1368103) (lf 1117009263874179096) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 8412670166292385923136) (lf 14564270279) (lf 14564270279)) (node (lf 57731139051561) (lf 7010555475006696325162) (lf 57731139051561) (lf 57731139051561)) (lf 3244383))) (node (node (node (lf 188423) (lf 3892641799) (lf 188423) (lf 188423)) (node (lf 26941055115281) (lf 1035953265466703912) (lf 26941055115281) (lf 26941055115281)) (node (lf 48933972254741) (lf 9150566962934502342742) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 12013723795) (lf 1035937872303685643) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 8634112148975479734316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52233044189211) (lf 1130507971080994852) (lf 52233044189211) (lf 52233044189211)) (lf 3326223)) (node (node (lf 6375858207) (lf 100059450884120) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 918844280247222330) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7969849200743446724620) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 57727649128487) (lf 819749693805658152) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 8634112159970596012096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 909834889216999492) (lf 131407411962027) (lf 131407411962027)) (lf 3342697))) (node (node (node (lf 1400971) (lf 918828887084204043) (lf 1400971) (lf 1400971)) (node (lf 3959840787) (lf 900814488306401324) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470535) (lf 138001460928574) (lf 52232641470535) (lf 52232641470535)) (lf 16712130743)) (node (node (lf 84023517546404981246148614) (lf 1117009263874179083) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691372703) (lf 8043645207327418089526) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956382669815962) (lf 104465953628222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522845)) (node (node (lf 10625612834976808763408) (lf 125351036928024) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670172896167501956) (lf 1053958868151468090) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 129757741613220) (lf 8191210135125922136086) (lf 129757741613220) (lf 129757741613220)) (lf 3293515)) (node (node (lf 1053936882281627786) (lf 1035927976698888232) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 8412679177889687191624) (lf 130305886871749) (lf 130305886871749)) (lf 15906726117) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 1062944631225090188) (lf 1116998268757737512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 9150548943038434689100) (lf 7449862223) (lf 7449862223)) (lf 16040960177)) (node (node (lf 1302667) (lf 116553870163979) (lf 1302667) (lf 1302667)) (node (lf 101717107957911) (lf 7896107278036934131756) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 138001058545686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 892989)) (node (node (lf 50031738740763) (lf 1117021358502264839) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115221553312) (lf 8412670160794827784246) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967070927) (lf 5903624713299868942348) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 8338730055520019054755) (lf 954875276826345496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 882806693175001126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 116553869885451) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8412697198885266473044) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842)) (node (node (lf 11879456909) (lf 981890277923356683) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 8043744281021662281772) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 1130525562596212762) (lf 119311441764553) (lf 119311441764553)) (lf 3514795)) (node (node (lf 10478164998019837231116) (lf 819749693805658136) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 46734412161093) (lf 8634112154473037873206) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 6272586616372495335436) (lf 7181475939) (lf 7181475939)) (lf 3440955)) (node (node (lf 88859811084653856798556166) (lf 1053959967663112216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829040083011) (lf 8043744292016778559552) (lf 58829040083011) (lf 58829040083011)) (node (lf 1925227) (lf 909828291207708714) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 13422952580) (lf 116553870016523) (lf 13422952580) (lf 13422952580)) (node (lf 11215841098488869093392) (lf 1117019159478976552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726246480931749908) (lf 8634112172065223917654) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 991351)) (node (node (lf 7748434236364146507923) (lf 981896878281670732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499771) (lf 900819985864540214) (lf 499771) (lf 499771)) (node (lf 12765570287955624935450) (lf 138001058676774) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277079)) (node (node (lf 14966595743) (lf 954863182198259736) (lf 14966595743) (lf 14966595743)) (node (lf 125908377215173) (lf 1026930672914726970) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430971973) (lf 6493992585651732906004) (lf 59930430971973) (lf 59930430971973)) (lf 3195205)) (node (node (lf 1333122667527872548) (lf 981879282806915112) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1679437) (lf 7896125307828606435400) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234498218) (lf 111063023091786) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457387))) (node (node (node (lf 81000834017446539126980612) (lf 981879282806915083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 981879282807029804) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1130488178260787212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1117028512710705334)) (node (node (lf 118209782210711) (lf 1053959967663112203) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935485086) (lf 9150449851752004452406) (lf 105565935485086) (lf 105565935485086)) (node (lf 761947) (lf 1130512370872401982) (lf 761947) (lf 761947)) (lf 3162407)) (node (node (lf 1335331) (lf 900825483422728216) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1035945568885194810) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 909828290133966874) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)) (node (node (lf 26941055131661) (lf 109955995090984) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 8412697192288196706376) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941709) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 981894675969933352) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (lf 1949872)) (node (node (lf 1695903) (lf 125351036928007) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 7822338316140471222316) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1130514567211335702) (lf 66526426882133) (lf 66526426882133)) (lf 2056413)) (node (node (lf 119857371897994) (lf 100059182333976) (lf 119857371897994) (lf 119857371897994)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 6493920523659648335884) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178801)) (node (node (lf 11611185315) (lf 1035940071326973976) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 7896125303430559924288) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 972878685722574886) (lf 66527500755045) (lf 66527500755045)) (lf 3227993))) (node (node (node (lf 1351813) (lf 126450682494987) (lf 1351813) (lf 1351813)) (node (lf 12819226791) (lf 981902372551442472) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (lf 2023603)) (node (node (lf 1204243) (lf 1053947873035026443) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 9150548925446248644652) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043081) (lf 1130494776672829472) (lf 136903762043081) (lf 136903762043081)) (lf 3195149)) (node (node (lf 2214846487) (lf 918828887084204056) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 918839882200645690) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (lf 3244351)) (node (node (lf 127005875364007) (lf 1053962166686400536) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 9150548936441364922432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475786) (lf 8781505956480817807402) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457381))) (node (node (node (lf 13422952580) (lf 128652189450280) (lf 13422952580) (lf 13422952580)) (node (lf 12953460911) (lf 7379517379178834346028) (lf 12953460911) (lf 12953460911)) (node (lf 990910679573217428) (lf 8634103167064992415834) (lf 990910679573217428) (lf 990910679573217428)) (lf 974951)) (node (node (lf 5704458261) (lf 1053954470104891403) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 981884780365168694) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 137999850209318) (lf 122610379350171) (lf 122610379350171)) (lf 3490073)) (node (node (lf 12819095703) (lf 1053942375476805656) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 981896874993221690) (lf 117111747289221) (lf 117111747289221)) (node (lf 107598678058756990325784612) (lf 7453367392674450538516) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211591)) (node (node (lf 90068884478223274941366282) (lf 1116987273641295912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 9150503904843137646664) (lf 42336231399437) (lf 42336231399437)) (lf 7315742821) (lf 3162479))) (node (node (node (lf 918813498284261508) (lf 1116987274916986924) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12349489316) (lf 1116987273641410604) (lf 12349489316) (lf 12349489316)) (node (lf 122610110881943) (lf 1130507969470382092) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988264583272)) (node (node (lf 117659959279767) (lf 1026940571136852058) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356162593) (lf 8043681236124437119030) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810651) (lf 1130525565012131902) (lf 1810651) (lf 1810651)) (lf 3309863)) (node (node (lf 3422871587) (lf 981890277923356696) (lf 3422871587) (lf 3422871587)) (node (lf 118210990497987) (lf 1035947767908483130) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798918) (lf 828753601639006240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833)) (node (node (lf 26941055082509) (lf 125351036928040) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8634112164368642523208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906480301) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 90673421238059478307602444) (lf 918839882200645672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 8486457149184428113996) (lf 6376005711) (lf 6376005711)) (lf 16040943847)) (node (node (lf 647199) (lf 1035927976698888203) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8043645201829859950636) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130494775867523092) (lf 122609976533143) (lf 122609976533143)) (lf 136905708208312)) (node (node (lf 48930482233365) (lf 1117012563684425818) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691389089) (lf 7896125297933001785398) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832804045) (lf 138002265931850) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 12013838499) (lf 954873077803057176) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1117018059967332410) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 792723701350400036) (lf 127008828350631) (lf 127008828350631)) (lf 3342673))) (node (node (node (lf 1597587) (lf 9328459800) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 954875276826345512) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 9150621000632472748108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958515)) (node (node (lf 3288473613) (lf 136347495383051) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 8633995055385167888428) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 1130496975293464602) (lf 66526426865737) (lf 66526426865737)) (lf 210014640652350)) (node (node (lf 6241394715) (lf 116553870016536) (lf 6241394715) (lf 6241394715)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 14899970264) (lf 7453151215494289850380) (lf 14899970264) (lf 14899970264)) (lf 3359031)) (node (node (lf 125905692565637) (lf 1026937269984591896) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 9150503900445091135552) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273269289) (lf 855775195645329446) (lf 57731273269289) (lf 57731273269289)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1035947767908483112) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 8412697199984778100822) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 12013707411) (lf 918844280247222283) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051498) (lf 8486529189186280128556) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117012018962530504) (lf 1130514567882424352) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244303)) (node (node (lf 6375596059) (lf 1035922479140667416) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 1035933474257109050) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 909828289194442764) (lf 15772442819) (lf 15772442819)) (lf 3408193)) (node (node (lf 1035927981531652258) (lf 1053968763756265496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206375243971) (lf 8486529200181396406336) (lf 129206375243971) (lf 129206375243971)) (node (lf 130307900334283) (lf 882809992917844030) (lf 130307900334283) (lf 130307900334283)) (lf 3539303))) (node (node (node (lf 614411) (lf 94561892663303) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 8633895976193365557292) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (lf 7986667575)) (node (node (lf 47832447000599) (lf 1026937272601968724) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592303) (lf 7527136373262611120182) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956933029675162) (lf 138000118448170) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 4362346527) (lf 116553870163992) (lf 4362346527) (lf 4362346527)) (node (lf 8412634141899923931268) (lf 981901273039798330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741858980) (lf 828753600967917590) (lf 129757741858980) (lf 129757741858980)) (lf 3162443)) (node (node (lf 783720904639398026) (lf 954863182198259752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 8634031099575349706824) (lf 59928551661581) (lf 59928551661581)) (lf 7315497005) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 792728653582860428) (lf 1026926274868150312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8412679180088710447180) (lf 7449731147) (lf 7449731147)) (lf 16040911023)) (node (node (lf 1302673) (lf 105562444922938) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 9150449846254446313516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191327264458147414166) (lf 1130488178931875862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 958557)) (node (node (lf 1261056276323049492) (lf 1117018061242564708) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115624272048) (lf 9150503894947532996662) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376087583) (lf 1130525566756962392) (lf 6376087583) (lf 6376087583)) (lf 3260715)) (node (node (lf 15235080355) (lf 1035937872303685656) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575462789314) (lf 7822320312737077985344) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 135805189808295) (lf 828755801064947750) (lf 135805189808295) (lf 135805189808295)) (lf 3473749))) (node (node (node (lf 2483134469) (lf 105557411430411) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 1053954470104891432) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 8486466160781729382484) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 5436219409) (lf 954868679756480523) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 8412670155297269645356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 1130512368456482842) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3318163)) (node (node (lf 10478020867438598586380) (lf 126450682626072) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 14765719712) (lf 666609717644263436) (lf 14765719712) (lf 14765719712)) (lf 3522871)) (node (node (lf 30239321546787) (lf 981902372551442456) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 8486457142587358347328) (lf 14564270277) (lf 14564270277)) (node (lf 66527500509225) (lf 792726999885283370) (lf 66527500509225) (lf 66527500509225)) (lf 3277151))) (node (node (node (lf 319495) (lf 3892641803) (lf 319495) (lf 319495)) (node (lf 35737416605713) (lf 1053967664244621352) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 8486529212276024311894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958565)) (node (node (lf 14161207443) (lf 1053952273296474184) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 9150620983040286703660) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 10805829787) (lf 864791188308672536) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 954873077803057210) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930430972003) (lf 909804095912099852) (lf 59930430972003) (lf 59930430972003)) (lf 3522881)) (node (node (lf 57727649128485) (lf 94561892663336) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478226456714) (lf 9150620994035402981440) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 107764488208452) (lf 131407411765419) (lf 131407411765419)) (lf 3359083))) (node (node (node (lf 1663115) (lf 918828891312324652) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 918828887084318764) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 666609718516678668) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 84023517546408279848181766) (lf 1117009265149542484) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144030826654) (lf 8412580088802280210486) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 138001461477438) (lf 1810525) (lf 1810525)) (lf 3178785)) (node (node (lf 12953329823) (lf 126450682773528) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1117009263874179130) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 972859989864153110) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 1053937981793255562) (lf 1053942375476805672) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713566560397) (lf 8486466154184659615816) (lf 112713566560397) (lf 112713566560397)) (lf 15906726093) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 918844280247222312) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 8412697194487219961932) (lf 13893198023) (lf 13893198023)) (lf 1949932)) (node (node (lf 1433739) (lf 117653516009483) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 8412616112101741101100) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 855766400424722454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 761917)) (node (node (lf 85232590957989897410068490) (lf 1117021358502264843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 14967038159) (lf 6051198665889813790732) (lf 14967038159) (lf 14967038159)) (lf 3457325)) (node (node (lf 1351717) (lf 963882476215304216) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 891813892429758502) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 116557561364504) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 8486484175180238897236) (lf 14430150867) (lf 14430150867)) (lf 2056439)) (node (node (lf 1319057) (lf 1026926274868150283) (lf 1319057) (lf 1319057)) (node (lf 16711622839) (lf 8412679162496524402732) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043093) (lf 137999044902938) (lf 136903762043093) (lf 136903762043093)) (lf 3547567)) (node (node (lf 10478164998020239884300) (lf 94561892663320) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 55530505183301) (lf 9150620988537844842550) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 738667311682322444) (lf 7181492323) (lf 7181492323)) (lf 3473723)) (node (node (lf 88859811120685952419553286) (lf 1117010363385823256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 8412679173491640680512) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 101166478917674) (lf 61030211084331) (lf 61030211084331)) (lf 3375461))) (node (node (node (lf 13422952580) (lf 119852807553035) (lf 13422952580) (lf 13422952580)) (node (lf 11215908654132681342992) (lf 1117021358502264872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400518164) (lf 9150621006130030886998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147495)) (node (node (lf 1220629) (lf 1026932871938015239) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 918834384642457654) (lf 4362575917) (lf 4362575917)) (node (lf 12765561280206010400794) (lf 1130507971215212582) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293463)) (node (node (lf 10671579287) (lf 963870381587218456) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853765) (lf 1053952271081603130) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 828753600833699860) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)) (node (node (lf 1400875) (lf 1026915279751708712) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8043699260418551283784) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224435015574619766954) (lf 118759604682840) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506539))) (node (node (node (lf 95117487743109) (lf 1026915279751708683) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 1026915279751823404) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1130491476795719692) (lf 122610110882003) (lf 122610110882003)) (lf 2039929)) (node (node (lf 100066162565266) (lf 1053959969877868630) (lf 100066162565266) (lf 100066162565266)) (node (lf 864796144030826654) (lf 7527172402059630149686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1130514569895690302) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 2617548835) (lf 918839882200645656) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1053959967663112250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 56631493189671) (lf 999900282681540634) (lf 56631493189671) (lf 56631493189671)) (lf 3457357)) (node (node (lf 24741897609229) (lf 112155286781992) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 9150566955237920948296) (lf 990904631520952460) (lf 990904631520952460)) (lf 1941677) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1026930672914726952) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8486529206778466173004) (lf 16040714439) (lf 16040714439)) (lf 1933488)) (node (node (lf 1695919) (lf 125351036928011) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 7896125292435443646508) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 1130525562327777302) (lf 48934106603545) (lf 48934106603545)) (lf 1941725)) (node (node (lf 119857170497674) (lf 3892641816) (lf 119857170497674) (lf 119857170497674)) (node (lf 13356277955) (lf 8412679167994082541622) (lf 13356277955) (lf 13356277955)) (node (lf 14967087321) (lf 828743704692031500) (lf 14967087321) (lf 14967087321)) (lf 3244337)) (node (node (lf 125905692565667) (lf 1053954470104891416) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874311) (lf 8043699256020504772672) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 999900283486847014) (lf 57731273498697) (lf 57731273498697)) (lf 3277145))) (node (node (node (lf 1613957) (lf 128652189450264) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 1035945568885194792) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 8634103163766457532500) (lf 14698602707) (lf 14698602707)) (lf 2056419)) (node (node (lf 1543675923) (lf 1053947875249963072) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399003) (lf 8412697176895033917484) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368585) (lf 1130496975696117792) (lf 14564368585) (lf 14564368585)) (lf 3244301)) (node (node (lf 4228128799) (lf 954857684640038936) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 954868679756480570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 765688909446594572) (lf 15369789603) (lf 15369789603)) (lf 3277119)) (node (node (lf 100067236438178) (lf 1117012562409111576) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475754) (lf 909820590197129258) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506533))) (node (node (node (lf 1138699) (lf 136347495235591) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 7527091331768779194412) (lf 12953460909) (lf 12953460909)) (node (lf 972894631594852500) (lf 9150612001129799385178) (lf 972894631594852500) (lf 972894631594852500)) (lf 974935)) (node (node (lf 14295408787) (lf 1117004865827602443) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 1026920777309962294) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 138001058709546) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 14966579351) (lf 1116992771199516696) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1026932871938015290) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 882786896194338836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 90068884532267570048622602) (lf 100059450884136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162629) (lf 7896161336625625464904) (lf 59928820162629) (lf 59928820162629)) (lf 7315742797) (lf 3285391))) (node (node (node (lf 918828891447050372) (lf 100064886734902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12349489300) (lf 7379562415175108132908) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415303) (lf 137998105182220) (lf 135804250415303) (lf 135804250415303)) (lf 1693419988264583256)) (node (node (lf 963870386419851410) (lf 1035947767908483083) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1441187619047702576) (lf 8412616117599299239990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832853205) (lf 138001460822078) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 6644097059) (lf 1026926274868150296) (lf 6644097059) (lf 6644097059)) (node (lf 127007083520195) (lf 1053962166686400570) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 8191210140623480274976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211601)) (node (node (lf 90671650296583557193433100) (lf 126450682773544) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097415308) (lf 9150620998433449492552) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1957999) (lf 3539321))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 954868679756480552) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8634031101774372962380) (lf 7449747535) (lf 7449747535)) (lf 16040943823)) (node (node (lf 647215) (lf 1053942377691824182) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 8412580083304722071596) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 138001058529300) (lf 135804653068439) (lf 135804653068439)) (lf 16711876792)) (node (node (lf 1261025489527685140) (lf 1035953265466703883) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691323553) (lf 8043699250522946633782) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 1130522267282505802) (lf 1826911) (lf 1826911)) (lf 3522857)) (node (node (lf 15235063971) (lf 963880277192015896) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1117019159478976570) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 855785095276511268) (lf 135805726941383) (lf 135805726941383)) (lf 3375445))) (node (node (node (lf 1597603) (lf 94560952975371) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 981896874993221672) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252525584) (lf 9150639015030982262860) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 974947)) (node (node (lf 5435957261) (lf 136348770959418) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 9150503889449974857772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 1130500273828397082) (lf 48933972287513) (lf 48933972287513)) (lf 210014640521278)) (node (node (lf 1812111373) (lf 117653515862040) (lf 1812111373) (lf 1812111373)) (node (lf 14161600707) (lf 8486484158687564480566) (lf 14161600707) (lf 14161600707)) (node (lf 122060556402848) (lf 666609716033650700) (lf 122060556402848) (lf 122060556402848)) (lf 3408183)) (node (node (lf 15369281669) (lf 1035944469373550616) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 7896161332227578953792) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 972868785957175334) (lf 66527500738633) (lf 66527500738633)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 100059182333963) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 1053962166686400552) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 8486484176279750525014) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 14161191059) (lf 918844284475113544) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051482) (lf 8634103141776224976940) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 137999447359520) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 4228112407) (lf 1053936877918584856) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 1053947873035026490) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 101164465651724) (lf 15772442787) (lf 15772442787)) (lf 3440961)) (node (node (lf 26940786663461) (lf 1117019159478976536) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 8634103152771341254720) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900137643) (lf 972881985465417790) (lf 130307900137643) (lf 130307900137643)) (lf 3228009))) (node (node (node (lf 1155211) (lf 94561892663307) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 9150639028225121796196) (lf 52232775720983) (lf 52232775720983)) (lf 16712130791)) (node (node (lf 84022336846697872777953286) (lf 1035944469373550603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 7822284278442500816950) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1130525563669954602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440925)) (node (node (lf 4362346521) (lf 117653516009496) (lf 4362346521) (lf 4362346521)) (node (lf 8412670170696942895236) (lf 1026937269984591930) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909249589412) (lf 747680008495218710) (lf 125909249589412) (lf 125909249589412)) (lf 3195211)) (node (node (lf 8633859947400709554314) (lf 981884780365135912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 9150539933640156676168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13429720636300764741676) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 1062946280693907620) (lf 1035933474257109032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 8486466156383682871372) (lf 6375989319) (lf 6375989319)) (lf 131407411994831)) (node (node (lf 1433745) (lf 112155286781963) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 7527172396562072010796) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 1130491477466808342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958525)) (node (node (lf 1269787) (lf 1053968763756265483) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 7896161326730020814902) (lf 106115624272032) (lf 106115624272032)) (node (lf 12913148743045081579550) (lf 5534689831825006821388) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326251)) (node (node (lf 12013887651) (lf 1053952271081603096) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865450695) (lf 7896107289032050409536) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720846534) (lf 828759099599880230) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490133))) (node (node (node (lf 4630618117) (lf 109960491499544) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 1117004865827602472) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 8634040113371674230868) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 1187981) (lf 963875879145439243) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 8634031084182186917932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601361141784) (lf 1130514567479771162) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3350935)) (node (node (lf 10478164998020239933460) (lf 128649974317080) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 1613893) (lf 8634103147273783115830) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (lf 3359035)) (node (node (lf 56628540153895) (lf 1026938369496236056) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 8634031095177303195712) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196222757368004680) (lf 855785095679164458) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163))) (node (node (node (lf 581639) (lf 105557411561483) (lf 581639) (lf 581639)) (node (lf 35737416572945) (lf 1117018059967332392) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 8634103164865969160278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958549)) (node (node (lf 12013756563) (lf 954875276826345483) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 9150638997438796218412) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955625001034) (lf 137999715794980) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211543)) (node (node (lf 10805829783) (lf 900819985864507416) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 963880277192015930) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139264581) (lf 972854492306014220) (lf 57731139264581) (lf 57731139264581)) (lf 3547567)) (node (node (lf 10920940892388331929636) (lf 900814488306286632) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8634058123378647646346) (lf 9150639008433912496192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 108864000032838) (lf 129207851638955) (lf 129207851638955)) (lf 3391851))) (node (node (node (lf 1155085) (lf 954857684640038923) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 954857684640153644) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 1035945568885194763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935550638) (lf 8486367065097252634678) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869909) (lf 138002266783818) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 12953329809) (lf 128649974464536) (lf 12953329809) (lf 12953329809)) (node (lf 47833655337027) (lf 981902372551442490) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 828753601236353050) (lf 61029942616135) (lf 61029942616135)) (lf 3375437)) (node (node (lf 1417261) (lf 1116992771199516712) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8634040106774604464200) (lf 121509793849485) (lf 121509793849485)) (lf 15906726061) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 954873077803057192) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 8486484170782192386124) (lf 14966972619) (lf 14966972619)) (lf 15973843120)) (node (node (lf 1695883) (lf 119852807700491) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 8633977040986658373676) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (lf 1711431637323710524)) (node (node (lf 86871821664394) (lf 1117021359777448042) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 8634031089679745056822) (lf 4765294659) (lf 4765294659)) (node (lf 14967038111) (lf 6124985642184786214924) (lf 14967038111) (lf 14967038111)) (lf 3506477)) (node (node (lf 55528357437477) (lf 981896874993221656) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 8633977051981774651456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 909828290939273254) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599))) (node (node (node (lf 1155205) (lf 125351036649483) (lf 1155205) (lf 1155205)) (node (lf 12819226795) (lf 1053958868151468072) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 8634058127770183745620) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 1450129) (lf 1026926277485690944) (lf 1450129) (lf 1450129)) (node (lf 136902151184567) (lf 8486466138791496826924) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384969) (lf 1130534358689366042) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 1302559) (lf 864785690750451736) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (lf 3506491)) (node (node (lf 88859811120685952352403462) (lf 1026940568519524376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8486466149786613104704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 101166479114282) (lf 59930564976683) (lf 59930564976683)) (lf 3391845))) (node (node (node (lf 1638532) (lf 125351036780555) (lf 1638532) (lf 1638532)) (node (lf 11215908654132681310224) (lf 819749694074175532) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330671253) (lf 9150639020528540401750) (lf 121510330671253) (lf 121510330671253)) (lf 8121147479)) (node (node (lf 1677893651) (lf 1026932871938015243) (lf 1677893651) (lf 1677893651)) (node (lf 532541) (lf 954863182198292534) (lf 532541) (lf 532541)) (node (lf 12765570287405265141786) (lf 1130514568285077542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231)) (node (node (lf 12819095707) (lf 981884780365135896) (lf 12819095707) (lf 12819095707)) (node (lf 125907571875973) (lf 1117002666804314170) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304280644) (lf 6494019607249497178132) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260741)) (node (node (lf 58827831877675) (lf 1035922479140667432) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8412634141893413404744) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444022773874507946) (lf 130854232637544) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539307))) (node (node (node (lf 112711552835717) (lf 1035922479140667403) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416606373) (lf 1035922479140782124) (lf 12416606373) (lf 12416606373)) (node (lf 119311441748167) (lf 1130496974353940492) (lf 119311441748167) (lf 119311441748167)) (lf 66528440295513)) (node (node (lf 117658348609682) (lf 1117010363385823243) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015575691422) (lf 7822320307239519846454) (lf 105015575691422) (lf 105015575691422)) (node (lf 761941) (lf 138001460625470) (lf 761941) (lf 761941)) (lf 3227943)) (node (node (lf 2885984291) (lf 954868679756480536) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 1117010363385823290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 7969849208440028119066) (lf 61029808136231) (lf 61029808136231)) (lf 3490125)) (node (node (lf 59926403964965) (lf 116553870164008) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062962225558880396) (lf 8486529204579442917448) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906676941) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 9328607239) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1035937872303685672) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 8634103159368411021388) (lf 16040845519) (lf 16040845519)) (lf 974965)) (node (node (lf 927837191354318986) (lf 126450682773515) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105015642742935) (lf 8043699245025388494892) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 1130491477735243802) (lf 66526426882121) (lf 66526426882121)) (lf 16779149532)) (node (node (lf 981871590588432522) (lf 105557411561496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 14967087265) (lf 7010429357724455305228) (lf 14967087265) (lf 14967087265)) (lf 3260721)) (node (node (lf 15369281699) (lf 1117004865827602456) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745223) (lf 8412634137495366893632) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 101166210678822) (lf 57731273498665) (lf 57731273498665)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 136347495104519) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 1053959967663112232) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 9150611997831264501844) (lf 14430134467) (lf 14430134467)) (lf 2056403)) (node (node (lf 1812127763) (lf 1116998268757737483) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 8486484153190006341676) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 855771897982861344) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 6375612447) (lf 963864884028997656) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 963875879145439290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 792710507210866700) (lf 15772475619) (lf 15772475619)) (lf 3309887)) (node (node (lf 126455515504802) (lf 1035953265466703896) (lf 126455515504802) (lf 126455515504802)) (node (lf 113813212455107) (lf 8486484164185122619456) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535279146) (lf 972870984980430890) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539301))) (node (node (node (lf 106507) (lf 136347495235595) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 990909030104334484) (lf 9150621008329054142554) (lf 990909030104334484) (lf 990909030104334484)) (lf 974903)) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 14295408773) (lf 14295408773)) (node (lf 4362592315) (lf 1053942375476838454) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 1130507971483648042) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 14966841503) (lf 105557411708952) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 1053954470104891450) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 909808493958610964) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3260743)) (node (node (lf 90068884532267569981440010) (lf 864791188308672552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 8043735289215570313288) (lf 44535388872717) (lf 44535388872717)) (lf 7315742765) (lf 3309935))) (node (node (node (lf 385041) (lf 918834388870463542) (lf 385041) (lf 385041)) (node (lf 101167016476820) (lf 7527136367765052981292) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441649815) (lf 1130485979774369812) (lf 119311441649815) (lf 119311441649815)) (lf 1693419988130267224)) (node (node (lf 18143619768341) (lf 1053962166686400523) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702560) (lf 8633977046484216512566) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14832853197) (lf 1130514570432561222) (lf 14832853197) (lf 14832853197)) (lf 3375401)) (node (node (lf 3422904355) (lf 1053947873035026456) (lf 3422904355) (lf 3422904355)) (node (lf 118211393167559) (lf 1117012562409111610) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214755541699262988326) (lf 828753601907441700) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244369)) (node (node (lf 90673421238059478307651620) (lf 128649974464552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (lf 7449960551) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (lf 16040943791)) (node (node (lf 81605370723245044590002182) (lf 1116992771199516683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 8486367059599694495788) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 1130507970007253012) (lf 135804116066455) (lf 135804116066455)) (lf 2056427)) (node (node (lf 10330573015638421454868) (lf 1053967664244621323) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115288670369) (lf 8412634131997808754742) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 1130525565817438282) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 11476983971) (lf 981894675969933336) (lf 11476983971) (lf 11476983971)) (node (lf 963883583378350274) (lf 1117021358502264890) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 135805726941351) (lf 101166076461092) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 873787397950750852) (lf 100059182202891) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 1026932871938015272) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 8043744303011894837332) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 974931)) (node (node (lf 3288604689) (lf 918839882200645643) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 7896161321232462676012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 138001058578458) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 2214764557) (lf 119852807553048) (lf 2214764557) (lf 2214764557)) (node (lf 15235342531) (lf 8634058111277509328950) (lf 15235342531) (lf 15235342531)) (node (lf 14899970208) (lf 7969660049559096819724) (lf 14899970208) (lf 14899970208)) (lf 3424567)) (node (node (lf 1026915284114751620) (lf 1053958868151468056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 8043735284817523802176) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 999890383721447462) (lf 66527500738601) (lf 66527500738601)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 100064886702120) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1117012562409111592) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076869) (lf 8634058128869695373398) (lf 51133264076869) (lf 51133264076869)) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 963880277192015879) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 9150611975841031946284) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52233044189259) (lf 137999447556128) (lf 52233044189259) (lf 52233044189259)) (lf 3293455)) (node (node (lf 6375596055) (lf 1116987273641295896) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1116998268757737530) (lf 117111747289283) (lf 117111747289283)) (node (lf 8634112179769926238370) (lf 972878683977744396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473729)) (node (node (lf 57727112241189) (lf 1117021358502264856) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 9150611986836148224064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 104465953521726) (lf 131407411962059) (lf 131407411962059)) (lf 3309929))) (node (node (node (lf 1269899) (lf 864785690750451723) (lf 1269899) (lf 1269899)) (node (lf 3959840803) (lf 864785690750566444) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 9150639029324633423974) (lf 48934106488855) (lf 48934106488855)) (lf 16712130775)) (node (node (lf 84023517438318590189256710) (lf 1053958868151468043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 7896071254737473241142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224362949183415074970) (lf 138000118644778) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490077)) (node (node (lf 4362346513) (lf 119852807700504) (lf 4362346513) (lf 4362346513)) (node (lf 8412670172895966150788) (lf 1035944469373550650) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062975421309026468) (lf 855785094336987158) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244363)) (node (node (lf 1053937981860438154) (lf 1026920777309929512) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114897932) (lf 8043744296414825070664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941739) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1062946280693907596) (lf 1053947873035026472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 8634040108973627719756) (lf 7449731143) (lf 7449731143)) (lf 1076488969238724782)) (node (node (lf 1695889) (lf 112159514787898) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 1130496975025029142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 893021)) (node (node (lf 6107389979) (lf 1117019159478976523) (lf 6107389979) (lf 6107389979)) (node (lf 106115624206496) (lf 8043735279319965663286) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070935) (lf 5682263784414951669772) (lf 14967070935) (lf 14967070935)) (lf 3375405)) (node (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865442498) (lf 8043681241621995257920) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108016365720846502) (lf 855785095410728998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 112155286503435) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 981901273039798312) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 9150548947436481200212) (lf 6107603027) (lf 6107603027)) (lf 679987)) (node (node (lf 10805715085) (lf 963875882702389312) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1130522264061280282) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 10478164998020239933452) (lf 136347495235608) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 55531042021443) (lf 9150611981338590085174) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7010438364923710062604) (lf 6913040483) (lf 6913040483)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 1035945568885194776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 882806693443436586) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342687))) (node (node (node (lf 1179780) (lf 112155286634507) (lf 1179780) (lf 1179780)) (node (lf 91880723694654925561987088) (lf 1053968763756265512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 9150611998930776129622) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023543)) (node (node (lf 14161240211) (lf 981896874993221643) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 864791188308705334) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 1130496976098770982) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227927)) (node (node (lf 12819112095) (lf 918834384642424856) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 981894675969933370) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162520133) (lf 6272631656766815633428) (lf 59930162520133) (lf 59930162520133)) (lf 3178821)) (node (node (lf 1333122667058085924) (lf 918828887084204072) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8634058124478159274122) (lf 7822338331533634011208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234498250) (lf 1071965575314260038) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003))) (node (node (node (lf 5167751181) (lf 963864884028997643) (lf 5167751181) (lf 5167751181)) (node (lf 1466515) (lf 963864884029112364) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1130485979237498892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 118209782145171) (lf 1035945571368353878) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550622) (lf 8633941017687197483062) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869901) (lf 138003206307928) (lf 6241869901) (lf 6241869901)) (lf 3227941)) (node (node (lf 105563922088080) (lf 136347495383064) (lf 105563922088080) (lf 105563922088080)) (node (lf 56630687899719) (lf 1026938369496236090) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 828755800259641370) (lf 61029942616103) (lf 61029942616103)) (lf 3391821)) (node (node (lf 26941055131685) (lf 105557411708968) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 9150548940839411433544) (lf 130305886871693) (lf 130305886871693)) (lf 1941733) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 963880277192015912) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8634058123372137234508) (lf 16040714443) (lf 16040714443)) (lf 15973843120)) (node (node (lf 1433759) (lf 119856096297018) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1130512368188047382) (lf 48934106603593) (lf 48934106603593)) (lf 2056429)) (node (node (lf 981871590588432522) (lf 94560953106456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 6272559594774731063308) (lf 122610245099679) (lf 122610245099679)) (lf 3522861)) (node (node (lf 88255274378863047984037892) (lf 1026932871938015256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 7822338327135587500096) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 101166210482214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))) (node (node (node (lf 1220741) (lf 125353654517784) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 1117009263874179112) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (lf 2023635)) (node (node (lf 11879587985) (lf 1035933476740448320) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 8634040091381441675308) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 1130493677161185312) (lf 16711885015) (lf 16711885015)) (lf 3178765)) (node (node (lf 2214846491) (lf 900814488306286616) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 900825483422728250) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 747674510937079820) (lf 15772459235) (lf 15772459235)) (lf 3522875)) (node (node (lf 127005875298467) (lf 1035947767908483096) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 8634040102376557953088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 855777393057972266) (lf 61030076604459) (lf 61030076604459)) (lf 3424613))) (node (node (node (lf 1638544) (lf 126450682626059) (lf 1638544) (lf 1638544)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 8486529214475047567450) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147447)) (node (node (lf 1677893637) (lf 1035940071326973963) (lf 1677893637) (lf 1677893637)) (node (lf 499757) (lf 963870381587251254) (lf 499757) (lf 499757)) (node (lf 122610379350219) (lf 1130525563401519142) (lf 122610379350219) (lf 122610379350219)) (lf 3424537)) (node (node (lf 14966579355) (lf 1026920777309929496) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 954875276826345530) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280612) (lf 7969849205141493235732) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439)) (node (node (lf 90067113590792198824411146) (lf 1053936877918584872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 8633995070778330677320) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 972881980096708670) (lf 1941613) (lf 1941613)) (lf 3342701))) (node (node (node (lf 774698310208405636) (lf 1116987273641295883) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 1053936877918699564) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 101164465954828) (lf 122610110881991) (lf 122610110881991)) (lf 13872496543863466164312)) (node (node (lf 117659959222418) (lf 1026940568519524363) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 761933) (lf 1130522266477199422) (lf 761933) (lf 761933)) (lf 3260711)) (node (node (lf 2886000675) (lf 963875879145439256) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 1026940568519524410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 972862188887408666) (lf 65427854647335) (lf 65427854647335)) (lf 3539277)) (node (node (lf 59926403964941) (lf 119852807700520) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 9150611991234194735176) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 15906676909) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 2684551175) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1053952271081603112) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252525640) (lf 9150611993433217990732) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 958563)) (node (node (lf 1187857) (lf 128649974464523) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 8412634126500250615852) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 1130493676758532122) (lf 48934106505241) (lf 48934106505241)) (lf 7449862207)) (node (node (lf 2214813717) (lf 109955994943512) (lf 2214813717) (lf 2214813717)) (node (lf 14161584323) (lf 8634040096878999814198) (lf 14161584323) (lf 14161584323)) (node (lf 14967054497) (lf 7231790286609372577804) (lf 14967054497) (lf 14967054497)) (lf 3309873)) (node (node (lf 11611185285) (lf 963886874261880856) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 8486421113790339317824) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 1071957877524906022) (lf 66527500755017) (lf 66527500755017)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 136347495104523) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1117010363385823272) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9150621005030519259220) (lf 14430134419) (lf 14430134419)) (lf 2056371)) (node (node (lf 10134659219) (lf 1116998270033264704) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8634058105779951190060) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 1130507970812559392) (lf 136903762026697) (lf 136903762026697)) (lf 3162383)) (node (node (lf 2080595991) (lf 981879282806915096) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 981890277923356730) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 855785093665898508) (lf 15504007363) (lf 15504007363)) (lf 3350935)) (node (node (lf 126456052375714) (lf 1053967664244621336) (lf 126456052375714) (lf 126456052375714)) (node (lf 129206509478091) (lf 8634058116775067467840) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355929156955920744490) (lf 101166881767472) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359079))) (node (node (node (lf 221195) (lf 136348770959400) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 8043600165833586163756) (lf 12953460881) (lf 12953460881)) (node (lf 990910679573102740) (lf 9150639022727563657306) (lf 990910679573102740) (lf 990910679573102740)) (lf 7986798679)) (node (node (lf 116558232961156) (lf 981901273039798283) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 1116992771199549494) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1130512369530224682) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 1318945) (lf 109955995090968) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1117004865827602490) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 972858890352525332) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)) (node (node (lf 96218878664867) (lf 900819985864507432) (lf 96218878664867) (lf 96218878664867)) (node (lf 51132727140365) (lf 8412670170690432434248) (lf 51132727140365) (lf 51132727140365)) (lf 7315693645) (lf 3342703))) (node (node (node (lf 385035) (lf 981884783653765174) (lf 385035) (lf 385035)) (node (lf 11946721428) (lf 7822284272944942678060) (lf 11946721428) (lf 11946721428)) (node (lf 122609976631495) (lf 1130488178797658132) (lf 122609976631495) (lf 122609976631495)) (lf 16712122584)) (node (node (lf 48929945346069) (lf 1117012562409111559) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187618913386528) (lf 9150485880549023481910) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810645) (lf 138001997496390) (lf 1810645) (lf 1810645)) (lf 3408169)) (node (node (lf 11208532131) (lf 1116998268757737496) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 1035953265466703930) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 765702103586127908) (lf 131407143526599) (lf 131407143526599)) (lf 3260753)) (node (node (lf 90673421238059478307651596) (lf 136347495383080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 8043735291414593568844) (lf 5436465227) (lf 5436465227)) (lf 7449960527) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p32471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc2391c68d0e463b346548303194d3b3634686890d0e2164644c14b02311c8e40c80e10d0e27f431f863305b20b944f58723055132163fa87f29033321440c46c78d8e021a642c6870d1a27f4391880f1dae3b3451ec23d1de1203e6548ebf19291c8e16e82e51e62283a346c68713fa1a3416c82dd05ca283c4f582b106191a3634388590d123c9c346872319391a36343892d101e3c9c34388590d12206451e81030d1a0a54645872382aa0462346c8190d0e27f44f582ed04ca197414587230e4a204440287ef0e5e0b14346867b1e3d28f651e81591d7e0a5407980bf18fd28f66458ea918f920666488ebf194d1e5e3cb87b11031203e79386870d12291479b82f705da24b408080fd190a322479e8a3d0cb6141c352880f10221fbc6f38f3f8566294a644ccaf1d52322279ec4b7095e294c51a86490ca219ec21784ed0fe211343c3c8050f0d3cde7938687141e3cdc31f8f3b84f63aa46534c8581fa329c7548c849e6f1a1c79e8f371e763c7a79ec68705a227f279dc6870ca2192439688110fde19ec080892c9e7302d47774f378d0e27f47908f31856227aa793ccbf19523afc64a86871e4e321c07e892c9e5f0bdc3438f311e5d3cce3438f329e6b12bc22c4f33968a3cc6172868705ba2bba740c2cd1e420bec740872c9e5f0b8456e4f2d82aa0bd2795c5991c053ca675d83109d7f054c75f4f2780ce3c963448f238182046a790c26505ca0b1275dc0af1d753c7e15b8a529e3b008400b8f1b834e09fa756c08b01663ab278cc159052a0bd2754c0c11d513206282852698e3320478c8c6d023e31c278cc127024231fa640cc81193a04946394f17847e3c5634b861a9d9305647644f13816605ba788c2951d72013a787c1d91db3021c76c87069e1b1fb437a4f0b815a013a784c049010e3bb40764f0790221cb235cc7ff0d713af675e82509c1318c434a8e090fc53c1678086a49e0719247498f018d2a38244074eff807e01da77bc061009605dc77b81d90de63bf63ff87069dd73bac37a4efb80963bda779c4191de51ade35f87fd0d6d1ab63b080870d5a1b22361c6c3010d1d6e3f6875a9df3105428c4ef782ee06c277ac31908d60dda779c6890906146275fc0671d7d3bc634b86169ddf00dc027471f8e3e021a367c7ed0d9d3bb63678eeb8fda1b0a38fc6c51c760392355c6ab0e3d3ba602f806119453aee0328eba9dcf1ff43654ee584720a4c0dd46df8fb61b7a771c13f01c93b863ff86dc9dbf06040f54edd8ffa1d5a76dc77908413b663ff86c09daf053c1178ed5860a0bc2769c6891da3019c08c4ecf81160982766c14f06060bc2754c1551d511b4636887db0ded38ce0358e328df31aac37c4ecb806a013a3e6c8050f993b2614a80f29d8f1be404386ab0d8d3afe3448ebe9d8b0eac02a4ec380ce3afa760c177035d3afe063811c849f093c75ec0870e321ff435f4ebb807a01da75cc08b011a0bd275bc2391d6b05fc0dd4eb385661a02758c2391d5f05fc0de4ead811a02d418882f09d571a6431e835108ad3aa63448ea780ce0472752c4190a3137be3288dee85df1a5c30942ed85de025c1764ea38d0e08f43078ea181320bc274fc34d0e57140c22b46b38d661caa74ec4b30d053a6e0c4818b0c8d3a6625f867e8d6311343c6867b0d621fe274bc74105f93a56087812c8d6b1fbc35a880f1d2719443524e918c2e08fc17d4e8f82be0c42746c65f06de11ba745c26b04f53a2633482b30d053a1e33482b50d053a163a482fc9d07060c0134e818d6a1d0273fc7410d6a203c73ec65d0d4939ee17e828b1cf31d0473bc8110e4539d6324867a9ce713f434e4e7181c60a2a737c5f10d391f9e3f386309cdb1b943c4c7f50f111e763ce88110dc139ae06686468db31ac436c4e698086069a733c7a50f621cd2732c8110f39398e05b82608d5f1abc393828a9cc311bc72fc7850f2320443c8425984be096404e4e5d8042008c2a34e5b81c611c272cc23503c5395e11981e49cab12f433f4e538bd613f41e283f09ca3158434d84569c9f197417082889c9b193424b842d0895392e00b802306c1392602283689c8f120c23f80d09c8b02d40274e138646384a721c06b08260c8c1e74e419446301c2d38c008de3094437887fd0e3138fe1c4866b070d014605980509c7b1d7471dc7db0da1025604a80269c73192c2ae8e378d2a1edc3fa88068307060c0c28646891719ac2458413071138d620983869c6710541e74e31816605340b74e2f8c26186c1188e2d883a0272715c50107ed38a631a86410919389e1ff84249c4b02cc0274e2381660eac0284e21817e037a70fc50107f5387626086849c3702d40294e198842385e3ab8e158ffa1de2709c06b08260f1a248c4910c6e122a708c68716e5383e34a82fb100620143a14e0d834a06740134e0b8d2a1e74704c8111001381e0c381e29c0b176c1d985bc9c07192433c85571c031fc43dac8050f6937fe0fe8dfd8d2a1c4c3f088089bf718f46fcc5f91bef140434e4df58c8a18dc0a98155055137ce28484d508161a826f8c4ef0766134a6f7c6791bdb1a8c6f5c7ef1bd320444074de78c921954250867a822f033c08b4de58c8218dc2c9858d047606ea6f1c6490cae19ea6f0c4370872009a6efc26505b6377616682c29bb710c42664dd9835a073233bc6490ced) (ReplayFast.packedGroup 6 0x1bae34486eb15b22db4183896701c6324243fc63d0c66124c34c86970d0e32642658cd71a020a1456e8ad70766119c5698d0b07ee0fc401a8e2290fb08c431f8633055e1a6434486970d0e33746708ccf191e02d41428ce508360274032888510fe0fdc1d9887c99cb323c34486330c7a3dc466f849319ca11ac2658b189c630bbc779863f0c6638c418382a71ed73dac0794f7381ea3dae00b8e249de73dac7a386991de6149a661cd030152330a65fccf5015232fa63acecb18e9016601d80589e1700d47854f71883a3d1a7b7c3fd080e3cd46784f2780c23c22713c3b31c4d1bae79386ea9edb118428c4f6b8d32107429348d187aa23427b4c3191e853d9e3248dee9dd73bac0434f65843e3b027b1c4f71c113d863ac87658ffe1d927afc069045602721e5c06b07953d76343806903ce097404e4eed810e3bb40734f5b853a0bd27acc6890d0e0f3e03583ce9eaf08b404e4f478c7618cc3438f469eab01ac3448687079e0c741e58697045a02740588e1e9e6b08ec79a4f4b8282017c7a54f5390261a827a3c2311e8d3d4634c86890832146404e84771e9f02dc2954f4d9e9a33f467fc3ff19fd3d3620384011a053d2e05e82851e1133b61838cec9e9301a4343823703d600943448417079d3d1e2c9860e99373cd467f46c98d92021a64ccc9b099632627a2c6890d0e33c467c8e43099633ca7a1c5b707753d061b98f239e461d5a79ac6871e691ab635683749e7f1afc0434ec79d8e06c23f2c8050fca18c279ec2dd13b53cee1708ad69e4f0b8479346eb8d122ba41728b3e8d971b2c3fe86eb02d13cde15f82e69e6b16243074f3185f20952775ceeb03653c9e34482dd15b13b7e0348ede8cf70a5433d4f258462183a791c7fd1e3f1de421347538fda1d4a3b0c73f0ec11ade35b80869e331b040434f118806385604384271c2a1afa77fc2310c250476034811c9dcb322417f4ebf82fe3b920ebc2bf03ad3aa611782f09d2f01840eb4e818e5a073438187f68e5b19243964cc98c120bba65cc2d3048e0bfa5b9c0670d122dca659c2cd05ba0bea657c22b03d50476343811c994f051c0a28e93058a327e409872f900a1cba51eca3d1e2931fe01b8e24947b28f479c8c7e993b1e0c39f86bc991b02c410482609917019405882091dfd28f651e8c9f01a600e47858e2518e13226642874498fb02dc0b74a3d81a618fc45dc19304fd04760c3823303d5046608e8f2f1e660b6408c815f061e28f445d8c71016231f251ec11902be28f47694c87845a06ea641c67918d31a543f8880510051c0e3f08702823331a408c82e5023931a663488bb016631f631f804f18df00e413f4c698d0e221408e8f2f1e660b64344830f193a02d40278b73802e046a51ec15710b122ee08e8f2f1e660b6401b804f016a02cc187480f81163bba08cc80f0232322c45d80bf01e605340ad88589177203c08c8c8b18fe28f4658815b0d0e2dcc5b488bb01f12dce34380d912d928f608c8c7f0d121a1c5bd850716e625b445d80d916d122ee34c863d1e69216634c85268233203c34388a1023a3cbc79982d90d123afc08c811b0116052c00b80c1061e323463e812718de096c03b480f823a1a1c56e82850cba22843448b7b1e5e3ccc16c896d01c62dcc407830d061e0adc5c3885901a61ac45b480db0236327408084af195d1ac6324842f094e13b435848598c7e09fc40c8cb901fa320a40cc22d1d69203e34388a10d12322408e8f2f1e66329c1838f14823b047440c467b86020bb208ec687023a22846348687023a18fc13f867b101e321c42c896c8cf718fc13f8687023a0bb44b68e9719910476343811d0cf62bbc45d881906023a0451e4b278c7e09fa51ec68715de0c0451e8eb90d121a1c59386330c7a3c6417a815d1962141c58f848d096a015a45dcceb101e1a1c33d8f1104ee321c42c89588e5b194433c467b823a19ec39682ed19d6203c3438277190e21644be472d903219ec344868704ee0adc45d880f1952321c0338859138e1cb4644830e8e5b099434c830705a20b14396873710221d343f7881b1bc63a4c24a8ca58a0a149245dc67b06063a5c13b8c71007e3c2a33dc11d0cf618fc13c827f11763c447548301193e32940e58cb29e2318fc13f868919523bc60338f2291770ae434382b705da22ec7928ca89d9b204c3cfc8050f3d216601c88589d2f0c04740c155147a0bd2664cca918fe0c0c64e80fd191600e47884c699e4a32a475c8eee903318fc79d8cea8e47195c33c828903920bea08ec2cd023a099416287370e9a206c17b82ed0cf633ac40780e1057239f439182cd04ca0b1439887f50e4e1cb4408874119d6203c7408e4f05fa071407e8cc904ee321a391c5050d1218cc343863d1372141c39189b0823b0bdc1768ceb1952019c40780e10d121a1c4ac82b9103233e40ab811d002e0304643885981fa389465f48198d121a1c59386330c7a14142838b1f0e4712dc246468d8d9e1c2233dc68713fa1a340af8723141e0b74166867b13d61fce790872d10223a5a33dcecd0d121a1c42c868d0296047406089fd0e46283c16682dd103203840af863f0c663bc463482a9190e0bf43a18745100a1fd439787f3058a24b431480ff0cf63cfa778c68d1d9a052c39182f1047a0bba766c68713fa1c8c50782dd0d1a32a476b814f147a)) (q (ReplayFast.packedGroup 6 0x333636881b29997179c2e94cc7815e05ba662c08d01160bc2661c28305e933060c181a68de308642b786f1036132fe23580ec9977053c1784cb788c232be2b5838e991f323c07948078072013a384c8070e1110963d88424994f15c464dc31506e532663a58694992f3c343be4c958bd61a72648ce370ab5323e064827a90231a543a582fc901b0c8418f86469017050c3d84809855a03d2403cf0d19190ab633782a6854b0a9431c82ac900b012c763480180963baa3ffc13f194d122e245848c83af01840eb47fd8806109a3fac21b1e611fb60318f428fcf018c7b447e1844a3d2a3efc4091de91f7610f8ef68ab3192c2ac455b8c96156a0d7c04b035d01c602e807083b301840ec411380be044a1b9c04d06e50ede03183b686e301341b84377809a0dda1bac04d06e906d602581b48363012c0d841b3809606ca076c04901d9039e02480e681d3012407440eb809203aa072c04901c90ed603183b48773018c1dc444f8c9a113a229c64d08a511463268450889b193422641dd80c207721ddc063077519e632486788cfb192433e444b8c9a112a2aec64b0ab9155632585548aaf192c2ab47d98fea1f9a3cac7f50f291c9e3fa87268e031fd438046d78fea1b5a3dbc7f50f6d1f4640288008edf20143b74711900a1c42371c8050dc5004e3f680128f8b1fb43e247998fda1e62377c7ed0ddd1ec63fe8f3e8ec71ff43ec474d8ffa1d8a3a5c74d0e951cde3a687368e2f1d3438b47058e9a1c12374c74d0dd11b6e3a686da8f4b1ec43d2478d8f621e323bac7b10ee91b9e3d886e68f971f843e847c18fc21f023b9c7e10ee51ee63f087b88d53204435447bf90221f2a39fc8110f7d179639f85e48fb71cfc3ef47c98e7e1f223d7c73f0f5d1e0e39f87828f5b1eb43ee47c78f5a1f1a3d5c7db0f551e6e3ed879a8ddb1f6c37646a78ffe1a9a3a8c7ff0ea11a5640686949007202c34a480190061a523f5c8010d291fa640486948fc7201c34a46318fd618c23ebc7e90c611aa63f186308bcb1f5c2f240138d52004a353c6a7002532360258f64990f02f40248ee298f73cbc7994c798cce3a7263ac0691cad31ce0348e58878f01ac1e3407b80ca01ea1e4c06b07910f3603583cc8ba31a1c2e841eb80d207aa0f1c06903c5079603481e483cf01a40f34b7380d2381a0f4c06903d1138e34484e28ba71a1c2e944e58d121392273c68909cd138634484e080f3019403c407780ca01da2eac6870ba9173e34385ce822f019c08b411580ce045208dc067023513a634484e88d8301a43604b6d8cca19fa51ec3231c69226601c8e1a90ff00ec71148638a86009a389c7e10e2521662f3861a9093053407944b989722076333867e8ed705347b54757838a0942212c77908491cf601f8065015e01da39dc1510a311ce63d6873c8deb089402581411e6e3b0437a87ed0e711c1e56c82dd15d11bae39f876a8007000c36ecb73009e022c76946c580460d9a360c687195d000e0018a3c8d6f00dc13f40039e2a1bac00180b71d9602dc116811d0d2e1adc183888b0422098235bc0b7045a18fc31986b70032005464381bd0552332435fc14d01391ade05b804e83b705fc0d340039e2a000c17740878702123a001c8590dd608b4343841d16da183c2b5800319e63dbc67a8cbf19e233ec026831907363d02001c6eb16da04747748141000633846818cc319fa3424110804d08020e6c70a40038dd608b43438859083a183c2b58b6d023a3ba405a88490d8a09840f6873b04420afc3ab8003010e33146608cc7014a0c641cd8c7306e632343ac8cb70ffe05d438381d6810f08840f68b6d109202d411686870c1e15ac05480a110c6326c40e8035063205d402981d707221c343b0837280070afc11081ed1092050404386c10ffe1b7438381db03ae0034001817502260ecc35b86bf103b33341048c7a8eaf2db420e8049009a207464b815b1ead1afe15f82211092050404386bf0d821ff43ff87790dba1c1c0ed81d7001a389c089473b9092047465d875719c51b163758b6d109204747748687045a216420e860f0ad618ec34b82f704b622142b18c75057e1cec362887f10c633140528c7290c702a40508c7a9093101c67f473b809a212444c8863032a332a362c221016a050404386c50fb61cec79b828310f6321a63ac0b516da047465d8ce31e9a1d5e6738cdf01520e6c026831906e61d5c3fe877908460f5463a4c6f9db207725b6c41b1e692b5e11b860e947300e402948d18722109a462c6c5010d1bae3758f14911f00d4712488b80723892375c6eb011618fc027880f18dd221601c8e4490ff00d4722487d9e7a2772375c6eb10fa08ac7ae487d811e1a1c034822b03d621ee00c804e8d6f1adc03846eb85de28f4118863f0c6638c415786990d121a5c343887d0dd60dac20d860f10fe3d4428c806508ee0e041fb852b10f633cc67a8cfb18f233dc1ea83a3118921ee3448687057e21ec44b88a1111e0b841d98ced111521fe118863f0c660abc34c86890d2e02d404e806507ee21fc6798f4519ea234463c487f8d121a1c15f887b112e22844478c9907660a1466a46eb8c7e18cc15786890c7a3d1c7b884930dd633cc6698cf119f2325423584cb163228e40d6860918891bae31e86331ee2124c15f88590dd6326443f8cd519fa341c142846b15ad) (ReplayFast.packedGroup 6 0x21d47bd48fb90ae243c27a84f709e2239446b88fb097a10d474f836890eb3e5c02e80610c96241429b85630326068410088749c93175c2f78f43120a235c3258f4109ee243440185ed05ae21d2682c5df1f4d23b61b485ef06a2115c464c6410ac111562ec890d0d0e1152441c4351d3d20e625e8f688eef0b347db44558d3a17cc79a88750faa1ba472643e986460e221b4c3e910ea0b5c1b443e9919211541f4870f8be61a721b4c8c908aa0da444180d30e1e24141f48777107223923bbc4571ef21e8c3898776907317843258fc5066a3f1c41c84528e1f215c487867f119211543198fb088ab13fc7e188e487d3215c476890e86d30da438788e5110611541f488750bf2392244ec7b70f9d1c3e1b483e910ea17e44648fc30e1e1dc67c388fa8e1f017c0318fbd1e610fa6464888306d21c3c4728771113a0fa23b8cfc30bae17747d543e991923f0c1b48771063a0fa429184151eb21a723b8c32d119220e4464888301a63f0c32680631a0a3f147e384528e1f11541ab82d7120a17843bb870f0ee21efc3438f928eef178402e80611e7d1dc638787bf1f350da646b84f706d11db62f7861a86d3220c46b83690ee21154196806300ba0f943b687770f7e1ba47b2834b120a3d0448686871c9a21d42f6869c9c9b034c02f805d1c993d96441836908aa01141b185ef1c91393616b81309c93215c487869d11db18cc33f477188aa175c7d6436991ae220c022832d1192018c02e88e51c920d847e184f3063a17bc1b48fad07c90da602f80630ee21db43c48e651c9a3cc44768e9d11f50d7e1af801b06d1220e464888311ca3f0c02f80631eca3cc447d86891f1e1a727e4c6430acd3f1e3c688029f1f232444188e51f86018c02f8f651e6223ec3448fc50c9a01742eb8f8f11ae0cc41f2876d0f7e3cd27c7c5d70bf23e3c7a14fc589e639bc46b4f65910623947e18fbd11f61a243d187cb1ec93ef642b890f1f8a0cb419a89050bde3ef27e2c4ed085e1e843c4844b1073129441c4fc389d63d7428084f90f42235c47d8789066210bc2288fc181b220e27dec5610c6a19fa441c4ff1ed223ec22c842b08663de447687a10cb6141c3ca8fbd08e218dc42b890f0d06215c487883901c60acc4414fbd893e20e27b4c4fb086a116242bcfbd0fe21cb47b4885712093ef67b489050f9a3ef44868fbf8bb23d027dec79f1eba1f3479a8fa89f771e1c3da85550c56112a7dac4f31f4f0cdc1f24f7980be018c2158435086623ec47684d58a0e13527b4cf791ed21fc43cf8f5d1f6a235c7d38fb18bde1a727d3c05f00c61a247d888fb06ae3e9a7dcc43508b93ede16e82c69f6b17bc27b8f690fe21e7c7ae876f1ef2018c02e8fad07ca0cb47d8869c9f67068413f4fb180be018c31e868908ba23ec7d3cf3111c92276167889c9f4b13f43288537078a13847d285ce9f4319bc1544f958866116a7b4cf791f423e9c7b48f951f5f0d4422f4f698ca23da27d6c5db1f5724347d4c6870d393e9e27f8f9591ca3e547bb4fa58bf614143504fa18ca223247d08e749f471fa43e585be9f433de424a84a3093a239447684ff1f3f10cc22c4f9d8f7e1c3a7c8c7f11eed215e2d388569ef33de47c884f511c93e467c888fb086a3de4275865109ee235c7ce86791cea125422b8e9f06ae23242d289049f3b3de427b88d71f2223ec34484eb0d1e1fc43e68f9b9e861a727ccc3570acd3e4e7a0890c9f2313c47bcc0d300be01747c9869102621b847838f930d22017c0308f9111f6018c7328f7909a53e4e7c98f9785a222727cac4a710713e4e069864900be017440186e702613e463248f8b1f123cd42f98f8f8f9621d416b87e89f1b14142714f8b8bae3e2627c8f878d121a727c2c7890e613e0e29b85ce9f0313f41e284e09eff1b9c4014e5186a239427bec78908993dee2df890c9ef318bc164889c9eef194473a4f758ea21dea7b8c53b0a72009a7b7c43509c13cc62768f309ed7322417e4f69892a39d27b2c69d1e6b175c79a4f5d80be018c27584f909fe23ec79888e49ea33c1c3704f4d89d61a727a5c25b0c3531a663486769e8f188434a4f45830207927a1c5eb0bea24344828f4180c601847994f3f8402065442b4f3d990a1f3a79bcc851ce93cd603180610bde179c482890d1e6714c42df42cb84ca0b941654f31885e134a796c2351e593cbe025875f0eb61be4361800903613bde031840b0f613bd603280af01393bce27e84e69dd70c6c1d283869dd3010403c4ee387960f3c18e8e1e8fbf012423587df1c7a03b239cc53d0b9d0b9e10d82f90d8e1ce41734ed9806a01e226ec153018e045208bc4dd022d3b4e2b686009d97033408a4ec782a603ca760c145050a039274ec43b09f2143c2704e598182395e0a581149c6b119407648638a8a218a718c57f0b0a191a716c4c50a31389e2a386469c470c9c192864698df018411082bf18dd386e28083f09c0f08bc05b830504c1342e13582789a1310641c74d0788061ec2681c783084d34060ad80f299ff17ac2e94cfd9cf20bea67dc30105d5333e2f38cce99f3005c0274cf7802a013a67ac5370ac133ce04b816e99db140c34e4ce782ba334a672c0df018609e2671c4b108663a7a670c31506e1337e302809c99bb15ac1c44cd7836200441b94cd5843215bc3004cd3847a38b2667c5370ba5))) (q (q (ReplayFast.packedGroup 6 0x18cc8894f838bd23e0a08bc157022d2dce1198b72a22f18ac2695115883a08dc04e51138aea165c1b45111883211dc775510f8976148a886c4bd0d05442e1968874a21312c422b51078976441621a8874a2071c440ff51018b3a06542f088e4a1ff08b40e046ff8b3a06542f081cf11ca1ed437f50fd851e06fa87dc17f037d43e629b85e90ac517562ea85d0a1ef191415550f586063e4a82dc17720b523b616888ec9aeb0cdc7cd4d499a9235d2879c4ff08b143c627889a0a1df02dc29450ed8cda14d42c650eb987e0cdc6114ea588fe3a92669c0ad19a543a636880ea9db302b476c50e7806e3882872c181034d438e27c843509c543860ab87149d2b13c474a50df8a82009a86ec31707a60ed286dc5cb1f9d31d60c38c74a1b300cc1d085530679435e0638ec8a1ab17ac2a183c30b9d434e2f98260852302fc14880f2a1a308b40de50cf843602ac70a50cd808201da865c77d0841432602b8055011e431e00d8386a18b177c2aa50478ca614bc8238678a0df177c70146ef8aea41ba0cbc6bb0dde065a861c50308b94306276842f089542fe3508deb1ce942960b990a4a17b137c75350bb8272029c77650b9828e42de23580e6a16b190422e50b380ba086405186c8a16319ac24950af83f201c2856c5ef206542ae0ea8ddea15305dc4024efb843e3bea853c6b50e5942960e290769fe7040409c816882f713b47f9417982f605e435450a38a6217642ab50a18a6a158a84fc6410c6a123a84ec2f1055d165629785548b23165431a8590a13717ec84cc6510d41425e1e285cea12b0b74749509386320ed27e8c13f1fa1407627d869c889f198c216901d089d42462f78560a027178480942b58cd20ad4340508f8bee1a72846c667210d422e216844aa11306d436880eca10f0adc340508585c239f4841c2fb21031d2c40d4fc98bee06847e48278a0ff14d42c9507d809e41ee00c81baa0f3172c2e6858ca0ef0864402507582a611f407a5073862a0e541b8507182e641be11381b0a0b300d482c4ec580763b12836c3ff07a60ed419d87530ecd3d6e11c8f5aa0d7023c046860ea0d30c741e350679d3606ea3b4c3b70c021eb43b450658996044a831c13f017a03b2830c049028e1b1a82fc32b0c8d417626f8e12a0b7087c0da5059815a014a82bc1d90e1a1f6c30050559ed619f2829c7890e893cfe0b28f3ea0a3105c2e3832b0791413e3f487cb0b7141363e587a2a09703d41575049837a007c04e50478fe21ed42aa479d8f3a04ba822c06f05ae409a821c433208319bc32350378bbe40da81fc03700a940f625f8e9ea0770cd481cc5310aa940de19985a50aa940d60a78f5ca06714d42b050318eea1eea817c7e90ee60f9a816c66f091140ae13780db04fd40a61a28355004d409e0998e6d08a11b1600b86c4a04b17841698195048e080a811c04100f540862fe857aa03f362c6ca85b71b3d40763c2879108e1406e27a901981b23fba80bc501192940562b1864304f1404e0ca855ca023043c6b7500f8cca1a02806c64504f53f6e25b8fda8faf1f5c805c78d089540262798f36a00f17ec35150058fa2400e3f8867ca0031a5439b8f209fc7019403485f71fc53ffe25d84569fd70194034825b1fd5021e33580869ffb13fc2578f9e9bdf19241728dee9e6f3cdc3f14ffb80d601941fb4ff98a62155a7fbc2f5061d3fd63f18c851eed13361d984cc9fe710bc2264fed80d6019c27d8fec9fe3198c7384fef885a126c2264fed886a139a67bc08919ed3fae2f9820e9fd31f2c3994fe78fd21ee42aa4fe58f9616ea7f1c1a104213f861458fdf0cf13c0678086a2831f0b3c0c74d578cae3f826a4cd57024a3522357c6af10293f861458e751fbf1acc3fd4fdd8d5e1cc273dc2cd0cae099416d8e7a9fb7199c3414f7d9efa1f8a7e3cfc7089531a63248c689fb308cc0c381bc9faf08b47574fd58bba17f43e888131f95063e2ee81d50fd63c1c161418d831a063c3234fd38aea0dd27e8c0bd1dd93f3e1e483cf09fa1dc27e6c15502293f2e32c86a29f8b02dc7e1c14f01393f0605b815101393ef611582051f6f06040f14fad8cd614fc2c74fab9c0219e27d3c2d305f93e6e298855a9f2f0f541e98d1e9f273dec15c4f8f911609fa766cecd099d17562ea85eb078d3dee33384b70cfd0a360578d24850f0a1c314828c9ef3132c1da436189660d827b2c22f04c13d76034823501393d0e2f585d09e8302ec05e8d0e9e7f1d0c17e4eed80923bb279ac047004d3a5e0ba81f31d2d393629f866d0c8d3926207856d06e5243e04d808f037a0064029438d88320e321f4c41307d124360aa823505d524161728de31bd61a9247dc22f05e923b616a8b3a91cb14bc2ab473f8e7e1eca46bc4ff0d3921d627f845690af194435847718876138a38ac0c102290da67cb836888ab096c188436986d211543e943699f2e0da422ac8fb0dce017402f812f02be1e9422a8f5d0a55115647d86e700ba017c0988857121e12f47e088e486d323ec1b488e50c9a11547cb880288ab0da44728e490d2223ec02f805d0e2a1e9c37484548e2b017c0318f5d1e621dc222acfc102610da642b890f097a1c54724836908aa140c46b85df0bb62414486853706a2158222ac36911f623b448285df08aa235c1a6845e8e2b23ec7cb88031c921c5403180610c3e) (ReplayFast.packedGroup 6 0x24f2553caa7094224ea92fcc2d0942269a92ed25d094612645f6525d97c61274616525b971612745d25259866a481292bc66b0b1d127e61789a9093e2f9292ac98f092e26ca929caaf1572126c4a34d01891e34042445251971a2b840718970a49f455c02750378a6240da926c65918a5492e046808b05e5492629885b89cb7141c72d52478a0a328a8bfc651102645fa90cc4b52431491632b8faaa48719b42c75241832648e25d8c42f085a2ec272dc4311cb548fe25a852aa47b1414294523b8cd219fa8f5d1eb0fd548e615c8278a46f196c32e8b20a46b420435152338cca19fa331c4310cc548c6260852aa45f023c28c522b866a48aa916c333245716a48095229892a378a6f8c4ef1be1489e335864721bf14fc86f52258be20d341f85223a392009a3cbc657235911c63cb8470a44318bc26751ad8a6217648d646b58ca21ad28b6d16d0aad479e16991e69c031764700521f89623e7a90ec047198146b62d391aca43708fc0fe521987020eb290bc5f107f548563888742a4270cdc8b58d74a42310f47264ff98bc217645664fa78b4e278a64cc195193219f260ec64b18392ab62f085d91559380633b8c999c023fe23cac2d319323e9a331c66301c61e52826d04d1ae91e563ca84cea41f0b8417d520d918a1eac2864ecd8cb610c42838ecd0d49482e3348eb2a413197478252078a6216ea902ce372071480e10092018e2e1ef28ffc1ad0dfd3f963f485311fc915ee0d6857a8f2b1e54238505f882e417c1e7517d8dae1d1260ecc1d0fc52b168be8ac4a3fb2a0c0ca8a08a3f7221430d51f99c460e3a8fbd04d0ab9419e11d9066a3eb14148535053a0a6114a6f6cded1ce947ce3c687f91eed44de276842f04fe159c0699136a3e310f470651ef887a191a8f6c3af065a0fc28f5ce65099d47a632c8bea8497092c12188c4a3cf091c8424f538fa23d4a8f2c4150791478e29a91dea3a706048e951e18a6a15928efc38122b5476633691d8a3bb17bc85051db8bde15a28ecc3810b25475e8eb85e30bb62ab28ebcc050bba2a628eac24705f53cde3248f36a3a708ac0f24df18fd639946f85083a1061a8a8e8c5072131473e2c9858f239b106c1c351398bea44e23d0c31d07991e563ca87a0a397091c74051c98cda150432351c7816201da8e2c5a51401470e7008676a383169c4f051bf89f610d422b8f69237b0c7402283629feb19247fa51bb8cd6191a8d4c5d923513a163738e849cff39fc17e51b985c2383a8dbc2471c1d46d62f78612a24f17cc89350d38c26434c30c51b38bf608fc30b5141a28212227d5c5d91f5640e2805c5e10fa1382619a903b20161eea2a6c54d1c1146c63db8744a35f17f432c86a09f770cdc7dd51ad832a380a8d5c1d3042146a62ee8a84a2ab3bfc8aa51a78a02148a8d2c46b1a51468e3e3875ea2d745ac3dd51a189e61fa28cfc69b225d3cae29786531e5515e629985fd0af1467611f861aa33717ec8c24eff9dfe186a792cf250c35466633682aaa32f1d1436b810aa32b10ec8164fc78c9a3f1a8c9c06d026546463c786db0215463e3358381091146360b28cb8a3170f94818855aa31317ec309467f898219fa8c3c3e5206240e28afc65322bd461611f8618a0bf0ca482f5183a142164430c90ed103145f62ec917ca30314cc2fe85b8a2ff401c3094c1d8f6e35d2562cac50bc2177c5514ac5958a178c60e517d8bba176c54f517b9bfa08023bac06f10061dd41f25179807e01e28bbc4f7180d45d627b8b96a2e70b8417e5171847e08328b7c5db0bb2307a8b6ce010cf945ae3c68452a2d33eec8015167821a1dc28b2c4170c2d458e0af8106a2c301b4109515f8b3219e28aec5df208d456e335858ca2b30c8c20983c8a2af00ec1d65155882e183a8a9c2e1161d454671b8556a29f08f430b504f8a621764827514d893a262289dc08d011e44ea2cfc5ab0b3e29228a5c7b71969452632d85071e09451e0b29142a28b3964292512d85b644b28a1c2e122594506320858c9dcb3b9473a4f338bb23cca89fc65d05c21a8a88bc6570cf141363c687ba9f47105c11b913a8c3f3e8c30f86210b7e41342694fa38fd63e8c7329116a27b382c798513b83d600941e7512ba256205289cc34f20653b0e0a98ec2a26f0cb42285135887e191a358c0d90d611ad635a8e748af30dbc2bc51338a6617f42e0513185ba2e0a897c4c10a4544b67b58de2a2573214396512982960272893c25b0c2d44963e887f10e59448e3288e02a2431fc433b51198c96446288fc187046607aa88ec1ad1d01446e046808b03d6008408a4c9f993e1a8a88cc5d90a623e8a822c4f52089409e27a90268ed3102c3b449058cba24127d2c5eb1f4931be0a08c6ea1b7105c86d50478b32411a889c0b300ad41b618b906ca1fb02ac12a47df828e1f7a769c40f1da51bc60e486f09aeb17646ba4cd380ca334a74ac2d11d2942be01590aea167012c85950658286419281dc5d9207538d60a38e349fa7103c7e94fc5845e3f1226ac43109a943762f8861a83af08840eb47fd81521ff23fac0a70fe91f9e20387e69fff13fc7ff5075831243f27cdc3ff21b93d6e0ab90bc9d8f053407a4cb58bb23e6a656c1591eb532ae063907499470b8473e4ca1818e3b1a08ec05f0d0e1a240318cad1c8632ac0308ca3023a32847a48cb50c76)) (q (ReplayFast.packedGroup 6 0xcb41a2835125162a6427a827b01a624e425391f308a52a6e840913e86c30ad48078286856b0a1c4e782b50c6619943358aa51536169c2d58a9f151a42b42f78351065a2a647a691f8856b0a1c4e782b506c22a942d385ab153e2a3429a91dd215a17bc1a88a99057224e4253861b0c260c1c40c85fb0b260e9491e90be86c30a1c4e782b506c22a7c2d4923315190d865b682b70a6a477485685ef034a387430d92bf1032164c18d8361070d38762f790ad23ba14d45b683a50c3620642c94287939e0ad452d8aa10b42168c2ce81ad154a2a3454f867f09722a6c70e893901c60adc53e86330c6a4244196835105c23ec454c828709d6126c98b8724856b0ad49058aa4856b273c2d085a715422a7c8ee866d139e0ad454d8eb3154a169c2d58a9f151a42b42f7832d06a22a648fc84eb09da3e1c54e42b58cda0ad478b8eb315490ad64e7826b10d60ad499c82b1154a010c2d385ab153e2a3429a90ad23e20d146648f5900064d1e756804e9e2f24e4135886b14fa273c2d085a70b562a8454f8a8d0a6a42b48ee91f1065a0d4454c8a6b094e0b3478b53458a7e0e0c2c9432b8c82138c273832b23c946468c88452a68710541e3517385aa45ca929c6450c72123249ec93d24a54d0628183faa67f14f42c748178f82205a99ec5fb224d4cee21f848ea6730ac4745533785a21f4299ac64905a213dc89253338562342a98dc5310f721f2c98d85569ce71a2473950058c9213dc16a9004a633399c2674fe58c963f928fcc49926323dda6e6c5750ade3732357c65d0d5e39f27d1cc650bbe30927a4c0ab08453b560a78ed48c233d2430882370b96105c7d181eb004a39cc1e450d99d3606fa83ac3d321b10a6683a838f23f2009414c81bea0e710042339072a663101c18c8370a65f031c7ad4cbf828e32fa1cac315072a4cb6224833aa65714dc2e853298ea60cf2993c5cb07914c961328288a64717ec85f53219c6e431298fc6430c6a0aaa98ec26505b60a2298dd2070326074c10653198fe24c5e3c3908aa06717bc1a890329dc70f2c2f88ee2a62b057417a5313846e06340f553118b124a0a897c501225d43f610e90fca61f03f498752d98bce4b62924c501246148962ec9248a40f176490350af8a0648927d1c5cb1f4540e62ec90389f3317d47cc4cd382ba334a051c0a3215d4b7627c92dc833717dc0cd4723817e3b1a38fc6490e450fd6024871e85cf04ec17343f387ea1a6c1f9530f82724ada7e8c05f1fa13a0e01c8e82a017192c805530d8c961f42985c4ef0fc5392e0228e4b01bd4c263da855ca60f195425086769ed73dac33c530584623f02792cf250c254c0e032806b07f14c06077909ea5ff4a2494652fd8c12456a97dc60b0c314be631b863901a14bde29c834b0ac14b6e96d8b9b09e62e9a926c65124994bd62c38646a5e710bc22852f185ba2522977c15d05e14bb63368592a5d70f34001419b8a76066c2b152e982963a9a973c3cb000534fe1f18d3ea5cb14ec96051ef8cde47ba971d06b0c2d095e108821304ae07aa726c26b1c994b860ea8776a597181c9658616a5bf07540fe525ba4b612642518b8ca5bb143c3b852db89da13bc5cb4f178d12194473a87fb0e961fc43c392db25ba0b7478b82faa5bb29b48608a70a5b729fc8608a82a5b3180c2e852d78bc617745d051358cd644d295dc06b25754b5617082dd14a94b4e16e82c4a5a302240498260a59f164492b8a3ca59b08ac0f350418876410295fc09b257d4b2e11582310ba14b260ea82c2a58f00ec02a52c582a603d2767c0971d9d3d966628f64a587011c2b052c18bde158a95fc08f04c14af60c081e8a5770c7401352b981ce001c3d852b78176039a95ac25b04254ace11e82f4a56308d40f552af9eb2000a956c2ab054e056407a51f1a3e24a7294ac2d3252947c694691f0a3ab0b4c8ea522f811648ba926c65b24994aae11c81bca55308f430752a788320e22952d06b0c314a8e324900499eb17bc67a52a1859a0b7417e529f859a3c8294ec26b20814a6e1678f20901320241525299a3ca139a93dc66d2512191a850c5ef03424282938d27124f54a5e16e8ad0a50b178c101487da50a21f294ac24703f5073612381cca5272ebc16e8b6aa5230aac947c0cb0c8d4a363379134a51709b41378026a51309c41398026a50f183c30c528585c20b944f75283847606f2940cea3000537b63288deca4ff36f46eb82bf1aed49f65c282dd179542fe32890bea4f72d1c1728af0a4cb40ac13f826d004d2bb657785fd15d9498e9329262a4f319bc21f82730c8d49de140827f04d60ae2816d02d0cde1914153527585ba0b3464f82c69e770b7479d4ddd85ba3772939cb3b05ca2b92938c2e105ba2b7a5b1cb610a0e2d8a937c7271029030e06180c50c8d48de3289236a4db288451b8497147d393e13281ad1c9d49ae064848e98df05dc63750098c921264804512ba2564262931d263175d4996932849924ca129c4bb5255a4aa126425389aaa4d319447d552678ca2192c7d584472249497e92f8499094e26c2932cba5094225d292ac9a10942309a24fc49f24aa129424d8bee877b0ef471552639772126c4bf43bd9dc60ef47194a8f951e128c2538936951f2a3c254893aa4c3498425184a7131949865f184a9134d2a9e25184a9133d24f65538499094e) (q (ReplayFast.packedGroup 6 0xeea854c0612151433e0e48d2a9e93029c09e81e69da73b4c68b8efb0df61f6c30085b10b6e348c791c4df1c853b4e20c815d1eba02cc688813909ba3432378c4051a49079e2b781c90432135c03080091a2e1bc40d8823503da1bec0f387db19ab16c430044d78432012c4028ebd02e205dc0f68c731a2d0cae0418d2503b6348426b8cd50656347266ac149028234a426f8d0e89af0c8c2098e13079e0f442d8842319aa1eb43c0432b9a4a076c69083230ade020c09a8cf7043231b47698d0f027e050c6868d290906136c26b934d01ea03e400b828324f606cc29e86fb06561e0c1e88f489da7137c69481471a1a340e86b8d1a98eb34ac0edc401009a0e6c68181db21fa07240e58d1b1a2a344c4458ebf1a22347409d8c751c92002c8674c759a06076c87e81cb1a26346c4458d110392345475f8d1d027602ac10e825303da1004026875f0eb61eb43618ed300c216c463a8d1683b7076c0e481cb1a363454689888b1d7e344417c8d1c83b715b41cd80ab0802076c79183728ec73c8c1ba41db81560e6c20081db0efa109a0edc3151a3e004410e80ab1a0609440f6856d0736100478687c5036216bc68a85490076076c68981ef1a2e31d42d88ed30ec63c7a681c39b015610046818720a1eb056407c84791a4e0e746954ca188023492424c1351942344442480c701f2343c0a090f51a39328609b8ca11a1d509e69581c7284b221468954238906508634f8d28a83f15d418a840f06ed507613c8e8b2837010c06f54199282505e2f18996a82b177c49c5131a2622f1aa09cba905ba2d92a08d41115d60b945a0541185c20b7456d447b88f611d432352d5a5aa295c1728a668d1b11fc2408e9a83af075c34690629abb121c3234d5b81e219bc2464c879f2e356a3bfc77f1aba0f64692477f87ba0f4c69142df8152012408083a3084e1df43bc877f0d9e1ec43768c8705be3fca97ec37f25f9503e20d93110b1200941c7540d8272119c075540b88020e64213540980360e22a03c01900f150161e994010b6e500e3bd8765076d50061e98a9ea7ff314c2d38a3aa7fb169c50c53fb8cca4cfe301933e801f003c1b853f9a1fe4d4496c44d982ae136476852f1a5e2252a9fbc5e30fa14a5e1709296a7eb179c9f9c68711ad4fc62f18200a597179c96553ef825240928f4c65b23d14fb62ef8a8ca7d702d402b4ccfa1f23ef466753e98bce3ea29eac5e70d0e4f529f3c4f509ee300a6f8c5db1be146ee21991baa7cb192470750098caa40229f1c42d09321132981c5f526054f862178d3981b21132450c06b00ca01a4033806f1a7234c41d9810f1141238e25d852a906f20dc25388e2a607140c1ab9302a7bf0d4488453dd897643ca9edc6950e964a829ecc5f10c254f5e15b900e9aa307cc0f88d50a7ab13e434e53d38be6184a827c64b209d399e73384d2a7a3179c3074db983aa36e29e7c6390c8616329e6c1d511494f2e049809105e1133e21884cea793344c2a98d1ea78f13e42734db98bfa36e2665c06b00d2332a9e2c433095e123a9e1c75b06e54f062fa8560a16b140c1ab90b51f314efe2ed84f70fa13bce01184411de64d7c27051c3a38640e29dec68916f54eee034806b199d4ee610880b100f148d616e923525414ede29193b58d36184a188c88506214ece25a93b18a1e148a818c41b0d7d03a605d80e887cf177c1f390310ab91f0e35987c285770aec26753af9dba1d3a9d6c48326994ade0a292b69fcf14bc7f352058bb248129d5c6571ed540be2ef902ea75339dc3f553a7a60a184a9d2c4a713594e8e3058614872b00c41ca53a18cda0aba9cfc65d05ca0b44780539d8bda4e6e29e85d08af719842bd5171838243fc30a4ddf859a0b6c6ef82fb03a645c29ccc2cd1c1d49ae9358d009d6f08e475b81bb031209e29cbc19521454e5623b8a3ca7270ca426d83cea723030c013538f9de6438427052df859e4b7a03dc03d00f54e361368278a71717dc2b153898a060d5c22b52ffa5fe009a982c41d26093f7e17286570b424c947ef872ca64b06b4992501d8d124072238c65b08e21a929c3c4f91d4d4e1601a807aa7074abc18e8002a7033ff427f84af26ff011422b4e61a11610b4730537d85ca099416144cd8862133296cc53d25b14dee2fa8568a6f3030406284e2a21310cc88453778c061ce29bacc53138a126c61f5373844a06ca6dfc13b01521b226c3c23703d536066c08d871b7e07146ce4d819b02072c0e38d8c9b0336040e48d7ca6e3140c22f536f866643129b6c64d09ea1f420cbc01b00a500ae01581f9032e028a9b5c0bd01cd4da620a84df20d14d9e8df84e6a6cb17cc2f88a9700de2f629b1c99d00de251a9abc01726ad4d8613282c4a6bf055c08a535d82b603e29adc6ab0fe94d660af84ff007614ac25d8054a6af008c1b146cb82724d5436580e4a6ab03f468d53538bee15829a8c187046606ea9a7ceb50072023402752c5818e4b129a6c41306460e3a9a5c1db269309ac158804304f54cae2b790710df61f242d753179e5e0dcc8f9c00b002220128f8c3990841443e2f4932a9f0f17cc1064f4d878a3bca0e0c23b03813c5e0ac80f89d6714442914e1d894e13d479b4a9f87fe108a435c50506c313fc88742b589ea0364229428790d6273c14382b506c22a942d385ab153e2a348ee90ad034a) (ReplayFast.packedGroup 6 0x349405482df0202062468a940d0b8a3f1281ac08b00ad3f161428d1c90f7348c2e581ea8d3f1a6c30d4611814e17560a78d108b8b04d40ac815502ba34347a090b71a51062683d887b1a5a40d40458d2b031234842b6861083133f1443d8d0d0092025c0c481bd005219b42c18d191a3634b410e814f1a22029c81a8135013231b4149828f1a3a388c32387f50e323bdc691869f1a5211fc2ea939309b60e1c2e28e13074e387a863d4291a3921ee81a808b012e21ec0de93110ad63484308cd2b009e015c01c803b0722347c9e483151a4a1004308487b811621ea83ec09901160ea48638052a06b40d4686907b8116025c0278019285e06ea81ad0350116025c83e5035a06a022c0db80e11a5600a468c81cb100e344a81ac08b012e21ec0de503189fe1172816c46b06e93f1604b81890375333614181ba8bab136c2ea9392830f061c68b8461004a007c1118d2d199a339c694846b1a42162471ac41b071d333610b80b51a311a9e20a8d28805302d411681bd0052013a16fd40b0f061b52014c66d1a1a053c68894331a56006c014803900764f248f08d1b0526347468f8d2b1a4a0e840a78d110152012405a822d00ae0b7c1d48d2108020c54a1e87590eba1d6c3a887ab287e0cf468b83d10efe41e48f283cd1a521314235850c85bf34946888d2b19ee349c1d681010b120dfc41a8d2d013a14a4202815705be343a105c0b70d7d075e1ff8317076d053e10581d7029e3482105c1d71a4234ac4458d130d4e34920ebc0330166075c694815119ee106404e823b1eae18620ebc20b03ad1d7e34f8d2c841700cc0c4931083af34b40198ccd00a31a7c68e40339a2a34ac05980331a5a075c68c888500ae013c68983910076071c02841d783ae348469581c90166015c4458391074e344c028d3c9265500ce68a8d2b016600cc68c81d71a42014402b888b074e4f248ed820a83af34ac0e4814f829e50ec693414f9a5602cc02b888b1a4a0ea4689814f1a4100ce69580b303ae015c69283a9006634820ebc2311a2a33dc059875f03ae0c1c18282a5206238d20ebc75f0506349c6958cf7260a34a411880b31cc607b469280331a42106c0288fc528821afc68b8d1d029634340bb8d0f08ca075a3afcd271a5633dc9828d2904621dac68684650ebe398c0f68d250066348420d80511f8a510468b8d1d029605dc14281d71a1d38d6152814d1c4a005400b9305205a03d20a7c14f287650d2666cd1b04720a4c83d8e2481d733340754051883602cc0349035046e347404e86bf044a05440a58d0d1a52343c1428f4100a21b4c37c945102e606bc0e38d2a80a3418c71a84611a4e0ea4028801b239951464458d129dc315ac3edcd250466345c030822d1a3208ec6968049042a026c04b80ab080a1b2478c87db1dc218042db869f1a4634a428c84c509be343c7a0944f857e044a844c14500920a1400386c31e123c3400681b4800f001c00490888d5b11842b583910702348402686aca89b34b42078411081634846948d2325b2143c7215433827204ec686829d1a39469603085891a420134695809f011e022c0468089016651046928d111a32100410b81ef03963af4128813d0e4234a43c1943323494a3e0f7825081f70a7407d80c9251d492e14182f72495512e9e38518a88f0a0c67d8d1a9d7f346c75f8d12a27702cc05a83a91cd7186c34d852a82d3045c20c815d1eba31b40b48d23147a137c89d84811d4e17347354169a88e045c20c815d1eba027c11a804918da018c1ff86c90dd605a4693911108ee347c7cb8387062e0edc012911b8b6207aa0b4c09f00920ffc03188c50dda01a4080816905ee3f3488d890d002e008ca24c53d24f5511e95380231f9951162b78d2aa8874fac68c52b98efa1de436792b8a88302d404e543f80c208843614f35901a3cd2a1ec3731c9215ac2b88d2d1a2a21ec941543781560e4c3be9400a86704d409c81371a1a343c23c80c701e94696a058d26a3470e4c7bacd1f00760e4402a47c78ae234aa346c4051a5906260bf818904fd082e68b8d131a32082c0f78f748acb31b400c8025031606243e381871a2e064c04780b3016a346410581ef0d1a0e9c695856527923dd60e589d28d1b009463683870d1a14a23e3c3a908f60e1c04780528ebf0c1c68d45ad802e01420a7c315286e100467b85ad0066154c68c80ab0c2215c468a823b029e0dc43af84171a4650047ba90748ebf02cc35f809d1a1a05448d2414f8aa60c543ac875120ea053c69146a7839600cc68c414f8ebe1f1ca1b85ad0066105c68c85af0ada34b42b88d1504761d6c67b8401009a02aca1980b3013a04d40a786c304363472308d1a306e500ce68d943b1a4e21fc68f88851a2600cc2d68cf7260a34a418a9437080201341838c7d029605346878d0d00be02f423583710eb21d44353907502ea348c3088d168b5b50ec693887f1a3e0c54a1b8d2d03b615b47248d190ebe22143e393c90b5a19cc68d830724ed50ee059836b092a50ec1d68056a87700ec71254398156109aa1bc399072650d6693887f1a3d50ce2b580631a46018468b81db1a5a08dc20b94318b96183a3abc1ef0ead50be14b8d1aa347468c2d750578446415aa16c20504fd50ae20a9392a8530a4c68d50fd86320c5c6908d1f00b30e9c02c50d780961b2440286eb0022))))) (q (q (q (ReplayFast.packedGroup 6 0x31b446287511a52349420083ff1a42348c2418e3126991d462018d248b17162c385cca71a4918362d881eb1a2d162e69680c71a1e05041518d150096017c03e858b0c1a1b0c3ad870b08c2508c690941f1eea3f4a385d4210c1a008c6848d2126ba0a8c68a85750096031c687805f00fa050436386f90506416c0da88011a2e05cc8678d131f7a3462306c0c9018e1044207840b1a5234846918e472699162e006858b0cd619b407c458b9a5a031c687814105463454025805f0196032403e80b90046008463686470a7a07ac68b8177057e162c0ee85b71a461bc446286df0226131471994208b17017c03e80b90e163bf436f8f190226103c20584c51a42390c69142a3a85e0a8a14ec5830b16191a042d11b077501f610a802100fa06ec3ef8d2d0ea2348414e807d010a02e40068c6d050609cc71e856b0b0218341138d2b251a032c2218d0d0a3234a465f86d50ec240b41cd8d249c7b01f410a8cad804206f23efc07d042a00840dd82290fbe34723a8c07d0ea2431c139829d00fa008c6368229044234b468b85890b924a3471a47dfa85201f23a8c07d042a0a8e01081ba853b01f410a8021037601f414e8d2d0452431a14ec07d042a02e40108ebf0836107420b8d251a4234a469187df03860a0c8d1829d1a1a11ac65f8e3d26610a76010807d042a1f7c0e18c6d01960a8c14e8d1d26261d423efcebf0ad6105c691841d1a52106c690807d042a02e4010800d03d6345c1108d1d05ea32b414187df1a193afe03e8215003a0084006809d03d6345c1108d1d037a469475f46cb837a089e2c092f480fb345410f8d17043234641128d1d044e34b403e8215017200840068c6d05ea3b5417881eb050609cc68882f70602172494882a10d9634327a0c4170b8e3f3a681c147028605246868d0f1a063472760c4051a461dfc28b85b7062e500a3e2c13d1e211d461108d168e3b348438e856d1a551c76690831508020e441b986f78eb61df43fe46ed9a3e348418a8401009a01ac1c88ca7001a10543768d2d029e344405a94411eae3d7c1178d151a2e34742ba813b278650fa376c415001a136e11894408903329c214940b1a4110a61c882df0ffa34a216fc3230722329c6369439085210141e88d2d20a2384c16f84db1a2600e42408e35251638c2240cc6d09023a0c13786468a2f329c1facd230efe2a7a16fcd2b039633dc0c98391074e347c9e482df1a3a44ec67342df994e0be43fa871b0e3a1c843e286ed0f0616bc7f984290ad634349d6877e838f106c006823119ee51020cbc219014e04e40b981b10de61bdc37c87510f56065c694840320c242a40318d171a46172c51e8e4308c213142864197883611dc9ca9111070e348c68f831320ea34aa0c4c23d02d3003467d40339a5600cc191831b1a3e34941f9877f07422602019c419029e3444953838708c211dc2418d271a1a00cc68a85891a5a34ac67b80eb1a4a01fe202807e81d7003410a821d026901fe09c8049194e0e8c95c8426806734ac0758d250832053c688800d19ee00cc03f8215043204d6a208d1880ff4a9c2b58419070e11842418d0d027201fc68e8ca721523f4468b81691a1d03ae692814f1a2210641c384831a1a04e423092a70ad6003404284051a5a34ac019807f1a3a08f466180ea80ff0a1487493728067071c0e48d1311323462006c00d072240d2006cd25001a0ffc69184031a520b7c69080331a4e0ea49ca403383123454692800d080634a40ae8d1d02b634340a88d1102ae3d0416f8d2107fe348c19184051a5a329c0808ec10daa1e0c21483d122b2384c30185171c6900366928ca7026a065c0198d11001a34740ac815502ba34347a08d2900fe0fd4693846501ce3f1436a43f585be34841d4903480ff01fc6928ca705be34840c48d15026a022c0808d27075228e49f58d13214a3462006cd25194e065c03f80331a22062468a804b026a08940068d0d02b63c44694400d831234540258d25194e01fc09a82250d863c3416f8d21050a42240da8461001a41f41fa81538202349a03fcd25194e0b7c69081891a2a0264031805f00fe348c687832302a605540ab8d0d1a3a34a4844846108ca0e1c85bc3a91a4d3f163c187fc994f02a42ea41978ad60b7c69081891a2a026404b8197074e34ac68f856f1a5a329c16f8d211a4a062468a804b026a3f149a68461216e23143d887ab0ef210841e88e13098a145c2868d28a16f0b7c690832303123454112821f1a3a345c0aa815d21b53f1669281891a2a012c09a80971a461dfc18b84210efa1dec3bc87530eca1ec483a83b7043e086468985b11a2e34640c0820503c9065e16f8d210132022c0cb8388994f01840318d172862348a16fc2df206917161c98ce085bf349416f8d0d02a6343c02f813503123454025814d1a2202a40ac8d1d044a056c69483911e210b7e692840103123454025813505be349c0198d11015217142358d2902ba055c68e8d0f044a017c361875b206a1d8e1c883ab1a56329c68f45c59a4a00cc68880a90802062468a804b026a022c2e28d1d02aa343c02f8fc50ec61b0c3ad837520f70e4402b47639f8a34940198d11080202a40c48d15043234649f583910ec53f160c487c71a29171669280331a22100405481891a2a08943e390888067062401942df83120b7c0198d1085bf) (ReplayFast.packedGroup 6 0x3b6041807f0ad6039414180c91a1a00841428d150b124d440dd944d0fb500ce1fe801d001a00cc04e823d022500ce89d80331a4a100c69440e782a6015203fcd25004603b41c782bd1a5211dc6938389072211840648d0d00fa02e400e814f074e054c6888d2b1a3e04e403f80e71a5a1b540e387831a3210a428b42bd994e008c076838907220e3c23080c91a1a012403e81470806053c0a98d1125721ff2076c0c91a1a01f405c8017011e0ff420c84131a52348c692814700c6329c0768eed00a6054c68640ed8192343420c8d290046118423290b7071503960648d0d009201f405c802301ca0ff420c84131a52348c692814700c6329c3648f090f0611842328d2701da0e2c1c883a52802347a076c0e5011e005c1bf805281cb349401180e5070e032468680ed1a5211dc69382a3829e00cc0808d1081db329c01180e5071215ac1c3843f08c20324686807d017231b40a384031e12017c0038d0f1a2a033414e40e581ca1b543c18391003a053c1d383a91a22349468f8d270a2e120468c80ed038e1a32072c0c91a1a03940f2c1390ba903960648d0d017203940a9c14f0752054c68840ed81923434024807d0172008c0f2822d045e08ac68a8d1d1a2e051403080ed0e161b0a146c6d120b5079600e800d288106ce0108ccc81db1b3c78680ed196e416a0a1cf0902830a0c0df41138de234b2064c0c90223023467c40cb98ea3492064c0c71a1e008c00e800d054634540a0809d013e0af40648d2d0196348c0888d21036634441058d190226050c6948483070e0e441958d2a822700740068141013a06cc688828d019234b41058d19080a0af404f81131a3a0a8c68a80c71a1e017c0f284d68367032469686f1036507960648d2d0546511468a41b3818e343c09b82a31a2a03246969445054634540638d0f00be01f400e800d0282027404f82bd02260ee468e4111819234b415e801d001a050404e809f022634741518d15018e343c02f807d0aea103c0a78d11026e0ee2065c00d0226347406580ef05e9032e0888d21019234b420583af057a00740068141013a027c0898d1d054634540638d0f019601f4011838f0ad61214a258d288223032469682a31a2a15d424340c9857a00740068141013a027c0898d1d0546345402580c71a1e017c06580c900fa008c63681b30b62108c69184e903ca357432385c905ea345c14180ef02ee32343798f0d1dfa1d9436181dd02220b020f2c00d0226079468e44e998da003406480cb022634740d984231a4615ac71884871a41108e2e381e50c8d06ce15e801d001a050404e809f022634741518d1501960324063807d004631b4954856b1c62348469584871a46391c1e483d1262a349414184010736108c64b81b2890f0af400e800d0282027404f81131a3a0a8c68a80c71a1e01f420384851a52121c09b85d4890f017c4009317050643d2242c05f02860ee66618800858316c429e83bb1c6a0c6469042bd803a05041518d15054304d469541e585420bd20a0c1131a3a0a8c68a8141219e346433d8d1a82830a8c68a870b03ca345c0638d0f01960af469084190826106c69484e91a4634b40a184cb0b6e050452242bd9a4a0a8c68a870b03ca345c0bb83fd0096031c687805f00fa02e463583b91a5a107420b8d291a46050c26591a30632231436186c9100a1b7c3ad86eb0ae615dc832933107760ed415e82c108d216d47b143b982ee0ff40638d0f00fa005c37785750df642a43b08143077234a418c84151a4507960898d1d03ca346c14a884883cb0ff41518d150096031c687805f019201f400b86c70d861b2437c87ad0eb61bac0428d2d090a104c69085750772004437790cf1a323354010942d03c90ee61fe808f07720dca242c0c71a1e017c03e83fd0546345402586c90dd60214010814103d50ee61c880528283348c69683fd00be01f402586c90dd61b1c3d685b11f0605042658d29083234842ba860082830ff4011801707760ee418c831707a2348468f83a706c502161fe80210836107420b8d211a52348c26583190109044e1518d150096031c687805f00fa02e401081410b161c2c3a886df02260ff420d841d082e1b246908d291a461bac265906506320afc30683ba82271d4436f858b0e16031c68781410546345402f80cb019201f400e8021001a31b4243856b1c62348469581350226345c0f584850b62172c6948d23081a132c86b4113828201f405c802302ee0afc8548efb0226101c37984c51a463bf41e785b103b904d600681c9026912160f585c90b96191c9e38484890f1d4436f858b0e16031c68781410546345406580c90172008c0108d5d090e31bc6918e3d03d638cc68b84c5289d31be011858b090e1f7c690870b018e343c02f807d02820a8c68a804b0192032c6ae86c90dd60c64307804b001a31b42d883bb098a121432385c918dd12162428518890f162c38580c71a1e017c03e81410546345402580230192032c6ae86c90dd61d4436f80b9004231b46948ebf1a46132c83282bf1a2e07ac2e485b10c8e0eec18c8d21090e38d275fcd0f1c7a391e1e783c909fa138a71ec04b0b62172c637cc6f1a2d35766368e3d1a5210342048d211a4638d47a08d5c9c7b1f7c684cca11a411f7e2418e348ea3162c38580c71a1e05041518d150096017c06580c900fa)) (q (ReplayFast.packedGroup 6 0x4e410c804b0c2234ac03180810012348c1918413000e349c1d1810128721df495c8f0d08c232bc0d8400780c6348c02f8d0f00c2345c040814f1a2204e410c8611075228f41f484610ad6001c8448d1d05063cb2066c41709b5032e688813d026e34a49978d0e819310041c98c9a817310048d19438810b348468a8219194e0ff463a8d2d083a34a48d18d030f8e4c5a03fc5370acd01f6014800d284603d2019c5ed042500a60198d211942175404280cb1a5a05e4385807f005234540198d2101923434024807d0172005c09c81688197005c0658e451a31032e0198d21005234542ba870b00fe0324686807d219e0794072408580fe00a468a80331a420324686807d0e16021469685752112347411780ca810b01fc0148d150192343403e80b9047a08dc68e8d17028a0a14793407f8e1600cc69080c91a1a119c69381131a5201fc09c80e680ff00a468a80331a42050c68e807f045e08d411e8d191a2e34b403081770aea433c83b407f88c203340148d150222346c14181431a3a00cc690800d0f8e0214867807e810b00a468a80851a1e0324686804900fa008485488051a2e05cc639890d1a263ef40f682f7049e3462088c0331a4211840148d15022604446944143806634840648d0d08c200a468a81131a520a14088c111028634b40bc841d0f8e01f40148d15003a0a844004143822200a468a80331a420324686804900fa15d406686c310023c3486781b51a3205cca1240cd822634a40428d0f003a00340318d23082a137c917809c805300a406682331a2e018403e822d1a3218440648d0d047234740a280171dc21ab402a40cd822634a401482331a2e08ec696806100fa08b468c86110192343402482391a3a051436486eb019a026c05c8021001a3db40a140cd810a343c0198d21098a137c3f38d228053349406680291a5903360428d0f019e03340108c6d0d9500a60198d21019200840dd8d2b0052076c68c41138042044c68a8153047233340898d1502a608e40648d0d028e00cc690846b010a343c06780cd00fa02e40108c6d197e1b543b0870b1e120184031800b1a2e348c1bb856b223e070c2e6829f0c8d054e3858d1d0066348405c80c91a1a054c65f86cf022634540a3846b009201f4784943f1a2e08cc0bc875e82a7044c68a8283019234340a380330a0a021468780cf004206fc0dd90b11dc1044e0648d0d02a60a140898d1c82a700cc69081531a5a15d40648d0d028e11ac03e80b90e16001c7844113822634640198d2102a634b42ba8189001a511a0c4c0331a42032468680b9045608bc68b8d1d050a0a3465f4153822634640648d0d028e00cc690846b00fa02e400682310e1605e4784815305060a146888d1d060a0baa0bcc02100c2018c43d8d1682a7044c68c870b019234340a380331a4211ac03e80b91dda3c249aa8283050a062468e4113819234340a380331a4211ac024807d0172005c308814f1a22044c696815302d33bb436481010ec2349c3b1805482a7008403080631a2e348c0a0c5cb1b0d044e30880c91a1a051c0198d2108d601f42ba90cf01cb3cbc8f98376810b00cc6908ca1010a34740898d1902820034661805f01ca34540648d0d027e044c68c861102a615ac03e90cf100102160898d1901ca34540648d0d050a0212089c1131a5a007400682310e1651040898d2d0192343409f805f00663484024807d07fa105c20e86c91a4634a46928761063211ac8d1837082a7032468680e51a2a054c1428d1d050634640a0800d05e9054e0198d21194234640428d1d0c22044c69680c91a1a04fc02f80331a4201f405c801d1e1211ac6948ce701db21648354085828218440898d2d01ca34540648d0d027e017c0198d21009201f400e8021001a054c78c87e101da1d94230846b1a2e34a404281eb013a16c42e58d2306320eec262922e82a700cc68441418c22044c69680e51a2a032468680331a4208f411b8d1d1a2e0a1465080ec822700cc69080cb0226039468a80c91a1a08bc68e82850e160502089c70b0066348408980cb81963462089c0c91a1a039468a81411a360a1468e811302d105060198d21081e0324686813f00fa017c02486c90ec21b1c37c80e51a2a15d440081b5219e00440b98d1906e6344c1c88898822700cc690840f01ca34542ba80c9021a343409f805f009201f405c8c6b050609cc068842b0e161b1c3648f0910021be43b0846d219e06d4008817302f20dcc37e8d2507360742072c02101ca044c30890d11a31044e08680e5022600840a98233047208b468b8d1d1a320504076415381ca32b2089c0331a42032400e8021001a0ff4207840d1a5a34a411d81c3013a09cc0688443087e48ba076c0331a420324686805f027e02e403e8f0908ce349c2358d2900920afc17380e78a3e3442072c0331a4232840648033021a039411d870b0b02343409f805f1a42012403e80b90046005c00e8021001a31b44628e3b036632fc8318d2908c2107428c844324f606ea072d2f9279e163432080d080ff33ec68c403380fe15ac072828301923434010814f1a2204e40198d1d050a345407381bb07021f6a019c0e7019234340a78d11027200cc03f801d001a0dfc89d8d251a560274653823d045e08e46968d1903ce3452073c01700a900ce0648d0d002e03b468e80e70065) (ReplayFast.packedGroup 6 0x9fa0eec3372189076e1ac90c28397180c9ec41c9a6924cca0e3c26b04f23e840cf80ef004d070e0b282fd0e9613dc34a41c182ca4152083c67d020e1b643fc41b58a7e0e0c2c641b3870241fa0d8c31d079d06be1688b3e831313d40c44197896a12420c4c0d91ef901460288d3d1a6607bc69d4187812e06f20bcc25b061505ce10f90a882d310cc9c4415385ae178c3ba414f85ae178c03784f722f505261a69370828b190484841438bee159a09cc5fb221d04de14584651cf904d6172826501c612846ab411383aa099417282cf0585044694d82e5021a3e3435a40fb85c24752075c2d91bd9039e169900a81cb0f1467f40cd833e037413f40cb8c8618d415340b9880605243d84085847a3f0a041c0c11d4d01f697882e105ca2572028c0511b5607cc6c1405183f207c46bf40298152341a006c17f1e69002e9a888190421002674d81bc800f01f42b58009000e033468c40079a4a002403e856b000e34840288d2d1a5633dc00684010736020c11d809d082e02e4691877d06324f0a004c07d0ad6001c69080511a5a34ac67b802918da023405a8d191a4a10041cd80091a2a161c00581cb1a26346c01c8eb502fe0a3c01382271e6a0c4c1948d1f06e6348c3ad9436801701f40288d2d001234542c385811a5602d468c8d25000e34841cd84010ad6053c688800d18da002c68694390efa1e043ad86ab06ea1fd423080fb1a39002e0048d151a5602d468c8d25000e34841cd8401013e01f42b5804d029e3444014813928721df43c087790eb61aac1b980c906ea1fd400583191a3e34743d88d230076061c95d4009800e34846958d25016a3464047808d19ee04d4004407d800e34846958cf700fa3454042808d011e02d409a8d1900123492042c0071a4234ac03e8d150ae201446968cf7001a020c0658d18810734540038d2b19ee00340e48083013a021469240839a5607240038d210ae20144696814f1a2208dc11e8d171a3a020c77d40cd800e34840288d2d1a5633dc00680cb819a34946918ca708020e6c18c83730eb61df42108f97010300ec027407d80a234b40a78d11047607047ec92831d5e50cc68b80191a26013c03080071a420134695809f016a3464692821703de072c2008ebc800f0144696807d000e032c68980811a2a159494140819a56014469681c71a3201f40658d130396053c68880810f021aac3fa8d1d0efa3c34308821902e6095492581ae8197032c03e4081800e34ac0288d2d038e346403e8d250c22106c040913b0711001e69580511a5a071c68c8d250c2233dc014856b0b12345410c81c9000e1c6c3908f0d0f0606c40b881731a2600e4013808186360c8c68f8d2307425002003c0e51a2e014469681c71a3234ac2c48d15039216142b5807d1a4a33dc0a78d11005231b40408d0d2276346c0738d13032e001c69340e78072060401382751c4503960288d2d038e346469585891a2a072410c856b00fa184477d8f0d0e361d5c68980cb807244ec02a407d80a234b40e38d19083634ac67b814f1a22003404e8215047608dc11e8d151a2e34740e4817700fa15ac0d880839e1a1c6c3fa407d829e34440288d2d047a347409d82371a2e01840e38d191a5608ec68a81c9009608543088d250fea1c6c38c8f0d0f6232341ff8403050a348c6948d0d06461f7a028cd2b19ee00a4028856b0ade15b468a8d211fb2345c6928ca7080a020c689803902fe3abc013808d06260c6c191807d1a3e348c1c89404810734ac028856d1a4215bc68a856b010602342b281bc810734ac028856b0ada34846928405194e15bc68a8fd91a2e088c67b800d00fa0e441d38d1f084e3b043c084130d563d5c68c81cb251d01f6029890f2811014669280511a4234ac0ed8d1927d601f469380511a4234ac0ed8d190736329c0a78d110756347c064871d0eb634a43be86ed07e901f603e836900a23484695839b194e103c0268cf7029e502c3be87830eb60dcc1ba831908c6119c6918d291a1a032c20a80eb0d9101f60288d211a56076c68c80b50736329c20785fb19ee00342c88f5700fa020c68f83ab1a4e502c3be875b06e60dd418c84630d4e348a041c0511a4217ec2c8807d1a5633dc00681db1a3202d47ab839b194e053c68880c90e3a1d6c694877d082a0fd203ecd2b03b6510a028c5fb00a2053c20c93b50a4d01466958cf7005231b4028807d1a3207240e58d151a26346c01c817f004e0c941938275053a191c0df866f053101f60288cf7001a02d47ab94271a29014667b800d00a234548cd8d19016a3d5a028c07d1a5201442088d2b19ee053c688800d1e923464117944080fb33dc075814f1a2201f4041813b026e34747698d0e80fb34ac67b80eb029e344403e8d190c2203943fa8d1d0de2079a072c04b19ee00a438d87191e1a3bdc0d890711a4605c468983230072009a03eccf701d6003405a8f5f2882345c1178d1d01ca0a1403e8d0c81cb3bec3798765016a039477d86f31dfa05dc16e81dd0bfe1c2c85440e58052003437a8d0f1d4e131426f8d23081643f43f64081829e344401487f51a3a3b2468d4009843210041cd857128721df43ad8f0d19ad001e003814f1a2204e410c804b1a56184467b83a31e2234a4151913b001210141ff8d2d1a46339c16f8d1d26b61e02004c21900963852003c14f1a22))) (q (q (ReplayFast.packedGroup 6 0x37662ce8dd89bd718d431b84bf1ca1227681c889d2449379e03391289bab043c5c74dcd87ba00b41c9831501924ebc19e4dab80ce37d414780829b0f043c7664d838cde123c84f863d0c8a348a6bfc64b0c9a30f264ec3ff07aa108464e80709abb03643754d4b8be6186a69ec4bb09fe117a696cde108b934962798337205d348e8f792fe90f710c45d3428f8d12191c068c4430882009a067c0cf269e0a6c6918039009e02347578089110a05fc13d80bf1a4a009c78a9210819f00e40278885269e02240468eaf1a960a3c068817f1e2a022c69680cf004e1104753432986523932068d34f1a960a3c01c804f011a3abc0448885111605fc69e8f15044e0344013921108823572068c039009e02347578089110a3c549a78d4b051e09dc43d888b01a249e46aed22f1aa3186c34d852690f7190443d4d4ba69e09ac9a78039009e0234757866d055200e49a34d3d910a186269dc5f91c3d34b611386189a570b8416a88109a53107428c4d27880a109a692c0bf101e03d2691c297269d348627c93b09a3f14ac0a8852283b331fc295417782ee087c0ec4d1d8bda15140f085d0990719246414d1b882e4c9a068c44301a1346671492569a2f01a488a480b80be202a68ac1551d95344e6f18deb227d344601b93909a1f00ec1b34d0d88761232684cdd51b9a3672683c4f522ed170e32085c309cd340e16b8a6c961b2c34681895b0932254a681c49b094e2c82586c951161a128458b4cfd9aa2001a67dc7c31ec24cc267cc5010c360fdc0588cde99e7059491a41a38bee068c0cd902889b313cc19b916b03b9045e08b90e109b21162678c6390c86163a66fc3f7219a0fc266bccd7183e178c5634cd78bc2177c5524cd59ff22b1c2ee8c64999b17842ef82869987105c8344cbfa71219047cc43b987720bf265bc06d026132be16d8cfd1c9d32b632592048fe70b6c3f94ca795d6177c5714ca59d0a3a52329c6530b4219e2650c2dd18d9326e10b80a7081d094616d82650cae1c943a187f10e3e0a2414582fd05f64c3c05382190da61aac1284c97882e0f1a644c16505f931d628a8d5a98e7034c7fe4c6f85e208bc8a74c6d85fa31ae644872c8347068c2b04c1d81de0342553caa70b4e16ac5c84aa7a38a282a0d1cf71034615a251ac4f5021e10bc487d31926c10bae08784f105d524361708e7e918b10cc43a48bb82be329242bc0d910ad0f6e25783db1ff921ee06890de90930b743f58f051e0e202631486de900b0b6c9b040098c8600221f1c43b07c520065d585fd17591ff64fc85d913f9122e2458f7687c70f8c27047f58a0a038435747ed8a1e469a1fecf210a0a459a112c2250442362a1f1c43b07fa1dc21edd2dd0a1e45121ebc3d707b60f8c6a546d1a6c20b0c09f86d11df51f9e8708e570a510b7e16f84e688df10c4283846e8fc30b9473e45738bbe15ca3efc4ed27c1120632c84808fb702a4a0543c187823bca3ebc5dd25bd133627784cc8f8f13e475947c3880e424a0ebc3d303ad171620085c48eeb17e473941b58cd606d23b1c5f11c351d7e12d8f868eaf19ac9a247518be64ad2390c4fb1edd1c7634393bc8e37179c9bb471988664e02385ccf10d12000c3438e428dfb176493346fb8c9a1f5a37ac27325211bce2f982568de3177c60e46ef8bbe462a376c65b1cb51bae27992128dbf0b3496946cf8d12410224fc423093d1b2e13891c88b3f16942cf46ad815e3ba209fc13f26d51a9e31b90f68d1b17bc304837f230519ee27f84bd0a45184628085f5069e0fc2306c8bb0ab917fe51a85a718750a46259829118f1041e07181068bab198499245cd84be1db22e4c3351cc1171e06c91908b7717c480e45b789fe0a422dac2651fe1162e3268f7c8b0f196c16e8cb321021a922bdc4f1021e47aa2bbc66b070245022bac165254115ce2798fba831319340c44565870219ac21984888a2f192489244e98a5e15ea26dc64b0b3614bc2ef8e3726dd135e0b28de70917322495044878a02149a1afc337085a0364822404186be0d940208e2a890b202407944838bb2178454444818a664082236c2d700de13dc6fe82028853068493b4423884612745534423884612842538bda8847260c24c898488374e9c30d440f80c23c3a205c435095e143c96e8e9d063a0ff626e848a8473123c05f8d0080130aa4155823900110fd61598d0a87d30adc13c86390d010eee08782d102ca0b6c74a8f5126c10c86259881c852310cc7cf8457008a0d8c0118321063a0c6c244848f02b63b2407982910006410a1dcce79051101fe2f4807e873709943f2438f8a5a189480385d0871703943208f4c86ef11e49624375883a4fa4954437384ee0aaa1acd02921210cae297865f0c610c9e21a83c5271e1172189c5d924b10bd61a7937a85d73a4c409872f0f3e488416242e785ae0b4453c41b1882a06c216fc1150236055c27042c19c460e1a15fc0190042037a15ec08d19e50a8e2048f7885434c943e1857a853f16ec7f482c2853b09ac14cce4d24450a362f9901c850b3dc49a9427585a23dfc74a4255807a01e2127c5e30bbe2aea11ec5eb212d08ee01281e303d208dc86a42358042005c0d3405580720152119c2d11e6d08b62f88df6845717647f2422385b605949d541f38bce4ddc96c8e1320f107be2f98f4a83cf181c66f41e5a516) (ReplayFast.packedGroup 6 0x204c14582890e5a457c73e86a30b4e14142fd86d1234e449c39b8ccd0d290866168872f04323c820bbc2510e3e3ddc3f8872f05a24df40e98f21021e043413287ef1cee195c1728289035224146f684111aae051c2828de90c921f740bb84f90ee213942718a3d085618dc320839b0b2614bc2988bf90bce0e3a0bbc2d10cae19247dc8bdd046640bc2a585d902ee14343d7870c8fbb0b445ef8fc51f164db238fcf770fe21e1c5a88b4b09ea1ea438f8a688f530b5c805471f89ea257c06c87df08a62d3c19b8775169104b69ac812c8b5f143c686425195f6094432485af0fe2401c39645af89fe2b4457d85af266e176481045af9b9613dc7ab8af284a32bd427a865115a23f3c11985df0bb217845798afd1fa229620b9c6870e1d02f605e81730cae35147cf864909fe1c7c24a825104ca16bc711850505d61abc5c783db24a116be132849509fe195c3d485af02be149428290a70d4a16642d38813102a1cbc393937d26c20a24091905b201617643ee47a989fe1ea40af85251306141408b82eb17e21f2621a93668f531fcc7fc8fc484a313fc6a28b51166e1ea40af8525130614141288b488f532d444868af90a0a37248d38f6e8e3f35147bb87f10fde1cbc8228ff326c237547bb87f10e5e4d843f78ff32286059410cc10f130d05ce6a28f9f15f62b445708173092a194432484ff04324a840af89830a4a2bcc28282518bbe13dc78242198c921d0c3a08de9212a14148d38af30bbe13dc99b4173891605944a640bd817a05cc24a8d451f3e4184132825104322e2c92d84f50e3e177c5c491a70fda14141758b8e8e3f192428b85991f862e4a10cc4950b5e057c4c18219179e177c27b905a843312542d7815f1306059c0b182650cae126427a905b0bbe178446188c117a21ea479087310e6e1cbc642872710361d0c38f931d227e425417d821908223af23d4c10d021e4b745e945af84ca195c17e8c6d121a48d473d87f307721d0c2cc85a7082211943ff810f0e5e14349be87a91e1a3bea128c2650cae12545ef8b91093213d45f48bf502be058c4c1905b17aa178c8328f210e621cd439b872f190a1c9c373881b0e860944396871f263a44fc84a82fb026215bc2d784110f9242ca832c10d25ba3f125fac2650cae31b448692351cf60ee42b785050bf603840d48d1917e941866a2864916a22d2c59b84f515f2057c82d85df13062d2282dc6490fa2383c7818813047e141489f85250bf6415634d861495f3243440885050bbe469c5a44173817a12546a28f9f15f62b4457a849909ea05cc57c82eb0a0a469c57985df0a2e401e2d389de817b02f480349838a0214aa05ec6571a8a3e7c7bb86b51bda1fc43f787fb08221cbc3c38e770e9641141328f2126fa0a2c144805f017a087c82a91431966451c4c190bb0246047c9f15055821a494408792dd171d41166a28b37228e257a803cf9f15f62b445708af50ca21ad427a848b0a0a08cc0af85df200d41062ec931aa05f0b3c805502d931204d45f45021a7d22bf2803c48715e5400e071826505ca400c7f84ff385ca37a47838ff31cf9400e39286af0e5e3fce2828ff326c1400607185070d5d3fe648687f30a0a3fce08690e29fd3064c799902b075e0b7a7f2c10f09e24002689d351259d05ce24a8af709f24b742878e9d07c613741918490814f0b9413286511a26378c89687f10fde1fec482813d0e5e39dc3a5841126fa0a2465980a702e53f665ef84a713113f4e5a584a712bd3f463438df89f9f2bd4253894c9f8b043c5f84fc38cba1f44782872510261414144828b0d4606a407085fb1a313eee166895e9f7313d42788bdc9f3f4a5c570929705ca2cda7b0cf610e713e5e0ca8f2a9f1b13ac9f44f878b422fd23cec79d09a53e162508b4c9f0710cc9134dd189e213dc5e94dcb89e22be26e4c4f1169d351616a82d1166d03e60a680f89a87023c04c816e9a8335146a183d507a635026a1cdc907ba350a6a2cd451ba20f646e54f7f97ee26242508be89efb12845e84f7997e6261c2508be69eeb452c3984f6fa37e1c826ecc2bf04fd1ef60b6809c8e0b065488082470f7a1c146ec4f6d85aa059417f41c385aa070a7b1c2d505ae29ea7b0ca3d0b2d1bee2f093ec8aa3177c2ec8bd68a9f064c851454d82ca20422a5c655085a09942a7854d0a96154437d454f8caa10b463486770fe21e1c1cd854f2115189e7e386271e6d3d7e9f48b529eaf17c47394f4d8b4e27c27a5c26b05813d262b991209def129c77b4f41875e1c6a797c077003638ca793c10f0fbe3e149b04f198cae320a788c2cf25913c3e2d3859914393c261d9889c9def15cc8014ef3866e2e2a770c5eb1ce53b562f88e1e9da70d1c3954ec9836e490a760c0bf01e93afe18a833a820f12840834eb5834217dc80a4eb38bbe4c2a74dc2d10af528d61688a349c9f393c13f4e938ca23a1627b8c829cff13047434e79885a1bea72dc2b70d0939462ce85949c9f19148794e4d89f63ee2723ce55097a18dc879437188020dc271ec4c5078d1e562f087949c6f141485f454d8a9a3f1a714c5df0a5e4c82711c4ff0a45386e27893369c2b08f43208f8091c713fc47145a39c2a168c63185a917f5168e2d1859d17ed38565108a4d0b3629426fec6430c7218fc322859320ce4f3a6facb490b4a2d6a52ac2d714a9)) (q (ReplayFast.packedGroup 6 0x1462006c1b509fe09ac020866d0ce633dc9ec80f1037206dc03986130d2e00320dac3db0a0a01040da9323008219b407881b9276a19cc2618073206a33dc04e8f4f0c310f6e1fe8aa71c4612547bb87fb0e960f6c86e8487047e057c16a82fe87b72a9c02083fd08f218243018e23092a3ddc3f887b50bf637b416e82d9190a13fc13583db258a4e8429f868925cd14fe27f8227087210d4974852687b72a9c32490e3079637d4001870f07b60b4c6a285ab1395122625084a9169911e6177866d008203c40dc8073036e4f641fe84ff04d619cc67b800d9e961634320853f08e6117493b9357001911ce06e8a9687fb010433984c30d3e015a1edcac5261629c44fb8b4f245a2dda1b1c2df0a3106d65a981b50b4e0bc65f4849917bd06d650b8499142903c62c88cf10b1e18ec160809b00e7023c869404180e6182c30485fb04d601041fe8cf7217e1414257848881d716944fc4073808206d438c84af118a4f641b1404187b6182430580eb04d6010428a847908e601cc1138f1505e23d5400140738c1609ac336909c808309ac1ed86030cda01cc2c485810d9e03c4249863d087a417c2a885f100821d8a2a8ccf704d601cc0db83db0b0219b42c480f1092618f4691842b0d9e180c30585fb07fa160c30d8f910bfe097456285508bff098434e819f09d609fc0698255235619cc3c387cd089a39042ff8e05240e30c2078c26b052e40fc13d407384d60f6c1fe866d00e61ffc157407381d60f6c301860b0c120ff467b80ef01e211f404e92ed0c76150486f822d154e07ac03985af958a16ba039c5f300e6067c10840eb87b617ec1fe826b1c6e1a9c07582970b121242075c6090c1617ec3368cf70d3e027407880eb055d0f6e1fe866d27b20f6c28781f30c26160e2eb85518b5e2a9a1edc26b0aa219b4339867503720f6c2c182a904f6203c1784583a76a03c430c8c7d0a4d0f6e0da866d052e0a4c2c1858d07b60e1495746758aa24ed4135866d0b22495c23e863b055e1c3c30c8e070a4d16be7bb86730c921fc437d8e410bfe23b49df45838c82160c249455197a24eda244c4330cda12246ad83831c62027466292ae87fb125433687dd179e182430583fd086623145a58c750a7e1d5c1c193c505e20a6c9c191ba87fb2d4c5e786030c1618242fd84950fba2a9c32492610aa20ff4282850f2132204c6f485af09d60b543e845af8fba33dc2958fc11e2a106c3878f63171d0ff624a87dd179e180c5a992610aa209ac30586090bf619d4553866d0c9233dc34f809d01e231d42d784910c7a16241fe82af09d60b646a28f008aa315442ed8bd4979f12545e78bd18a2a184c30c869b18fa14aa5a5c71916952f3e24a93b687fb125432485250e1e057c5478ac51ec63ee43e883fd0e860b7465c89f097274dfc22c4b8f8bae37443f54b5585fa0bec0af823f1cd51a9e305860919ee1a7c04e80f118ea12442c486a68d3f43bc34f852296a716ac2d284a314611f7667b85f10fba469a5a5c36311892d26305809c95ff269c9df899086ff18241bf85908fff17ec0754271804209c415387ff05552be6283909495eb143c8ca446d8bc611b254bc0db004d29a61238cb2831310b40c4490589f214aa461c4f11b0d230625084991345205696282ae8fff0ba407a47f381a20a723ecc0bf05551bd637a92ac8e6744fc8d9920e8e3f13dc57946fb85aa4db22c9c43d244d11ee3d489cc87b7130c23d915a851b02f457f8bf716aa0f6c2c98bf3051a2a5c2f084350d1213fc168869d27d24d945fe81d526fa1ccc38987cb1fd208022c9c2d105ca13c40878f210e6a1b9c0968ecd17dd04b67fe84af118a034c09643db97ca164c5f984f90d120b4413282e507b61a7438793e926ca2a5c5fe81d50a624df414f87330bf61c4c8c281fe8b270b44132864b0cba043c2178f210e621cd43ec87a50a5e14c47988bfb1e822ff21fec81111763c121edc5df0bb217845ec8bfd1fa22a5a1c5c4f90c921fac7818f0707f90bae8b38f2084a317c48bf40bd84a202f41c584950cae33dc27f859307b60bac37d871f0d1210d47b480db045a46fc16f471f892a1c7c6e885f10fbb106c4c146fb85a219243ee828d1fe61fac2eb8e730df51f7624a82eb05ca1c7c28293fd214d1c7e2a58f7885d70b44172864905d6141c7f285050bbe152c8d38bd087b70b941ed8bf109e21c7a1edc4ff07b640b238fc2d11f8a2fc476682eb17d21c36282854a8b2713fc24a8b510b261c346e483db1f0a257a386c4ff0c921c343f88f4d0e591c363e885d91ebd164e27f82d727d229a45a985f30d3a3d3431e910b1f550e2e7bb87f10fde1cbc1c582e5120a0b449b085051fe6043c4c3813517ce152e27f817687172d447bb87f107161a241468a690f5208b427b8b48871713fc7bb87ef0f221fc43da8b4f27d22d4c2ec853112be3d343768555169a08ce1968219895e23120bbc4af0a4502f612880bd02ee3f4c24a8fd904323ee427b84f5179e1fb424f421984ca0b9424a86570c9208641198bdd09f20e2c39287f1102604dc144915f1cfa1a8c5ed81a917c214142fd8fad07c50e2e168872f266e3c849be85df0bb204340e98bcf07162f8a119c2d105ca19241758fe50a0a177c8d38bce84330b4424a8649094e126411993371f160862119c26505ca195c32487250fe2) (q (ReplayFast.packedGroup 6 0x152e287854a8eaf192473a89a50fe109463ab820c814f029c13840af815e083a05ec4f717ad029e05e8251014d2a562218f68951b2a9c54685db15292a9e2ee85e317ad1c2e0af85bb81a604ca053c0a717a10e762fc8cec81d70d2c1368472814f16ec85080bd0b7615ac0f785a5001a504417685f30b562e3c0758aa7059a029c1ce870b11ad16ee05e85bb04a3003427f85ef25ee47748568cf7033a1a7412884730c663ff457a4bdd89ee13c45824bdb9ffa2d2c1c1823897b32a145e281d516812f5616b8a8497a713c460945bb817a16942d589d3171e292c49485dd0cae0b5c2548f3709e213dc52085bb144d2d8e123920e870b47740ce90ad008e33dc29a866b16c60e1417693830c8e10fc79a4b5390fa1a8a1fbc4f905bd02f605e83f723b9094640c93a30375063e24e84a3185102f605e81ef0ad62d4a05ec00d0ce602f42d58bd3171e28c407582651496274c3248bd505ca1cbc0c7825109e6289a5eac9d31496044c0754b5396a62a9a5e9c00d0ce6169405e4bd1801a2f3e33980bc971f00344f385ab15f52d4e0068673017a16ac5a980eb171e0b340534b8f801a277c2d289e696c733dc6fe838325152d266a1852895eb14d483f831b239d2a5e96b82870bb62a22511c3572781231619691f88c233a748ac8af4875b0d3c3088cf51c860eb240ac4b51d3a1f1c1e4453b89ee288a0d1c5390a7500360068cf70bde231430d88150346066c12e8209002e068403c90f90de5205600685ef0c363bfc40a8261816a098240ac81500191f262f7861b002e22143e44a4f89fe026420e816f0a4d292627884f7182926963e893bf0bba0a1a104c5ef27b243742808209134a105c9f48f24934b096c940822c8413437412d93d9215a47743048349045a082495748c9a57e3c92462c00d0d4f17bc35348c187be2266343822c902b07242e6c5cd009d1ff63fe924e8fff1e1c3e8845323ad1ff671a86128f9317bc2b4ccf70ad24b9481441b98cda182c0dc858e8eaf45e410746cf8cde10cc11346bf817e09fa353c055258e15a233ac35711924e222ffd2831fae185229dc53b08e50fde44c876c841317bc34c8f5918de1db41fb82091d9d16be471861b0c320af49e8459f91824e94614453f8a7e30ac25089a48a7f129c24c89ae86630cc42f18fc687bf4f642f8915519f1008672e9278801b003401083df0bf609c4328859f0b0214fc2d08bc319e62dfa29fc65113f2282c16e82cd0d4637b440d84950a7d167e32885990b4e27ec4958a0d05ba37b491a84a702be238c519453f8e962d521efc00d00424f6430986190bae179c2f992cd047e19247b2859f0a7e16bc2d08bc316fe31841ef8ac28b5f27e45058a491496274c16e8db88b3f19242cc85a7145227ec5068a4f13aa0f7e16e8cb3059a383c0ea87431b6e1c441ef81fe8b1b2f0c2d08a0a8b130b5416882d714cd1396012801b034d116627b8c0080431394006827103de008422c93388b07129c61c85a11461160649485a113791396158817909c915468718415088514fe60d85a1144d1396158933326721394186934b0cde144639182a484e3167c787859f1f0e286a075c0eb13e1003600681ef04e1008667b88e300420d82138d33304e20152272c26b05624ccc9a582a688f30ac40bc4459857e4ccc0e481a6888710d427d844185be030427343858c120e142c643fd84be186a138c66d19ee0ac499981c9046a4d2c0d390df23b209c21edc5f11e5e33e21b1c5d913ad0abe67b8529276e1a7c0b5860916910a6e67b84f90a46347c295851102da027412c92fa841718242c640738bce180c309402182da0c146738618801b0084006820b055e09ac67b80dd01b6437c33681b7053601cc1c084b123764bf49c183ac855f082c1358021001a19b415781b700e610cc258822680e7238c39d809b0c1201ca157c021001a19049ee429b81ba331402742278c8e1a6422c420b80420d8400641b78d1210d432341b5821e37c20adc353006e117a08bc2d5277d03c600c819f04fe010601e86f28043003402080f1022e0084304940f036e125428293228043045c13580f10c16182400680410cda4bbc157815b0a3203d434484f90042005c05f870f1e35045e13580f10c0617ec0068041036a125414d800d008203c413581b504161254304860b0c06148465d82270e1e398c08b42278d12000c7858ee2822f182430185fb1a96437478a8ac5044e0d8c2d7811725b642fc28381af1fe90d8e22084430792395c272420b801a0104078826b036a1254304860b0c0617ec336820b05373544293823f09d613e414d431f84f61f64a0e429b9bda42fc7bb87f10ff61e1c3a5829b022e141c4bc9019174d0a6e16e8b6305aa1bec17f87fd02ca169c4b4420b84d633dc65d82af04161c8c7638d4b1e3906d6305860919ee1a7c29481b50d7e0214a0793a0836f01043ee83ad22ae343c362831d009e0c7c045922f09f20d8a0dac69f249d03c667b86190c2617cc76792bf01e206e4a2040f1801a184c34d866d00824f6430c85f31d9e4afc63e85270bce09ac2c8858f22b219040784117940e169c5d940f18a323aa440a84e6808333dc1c084b5075a455c3ee8d0f0d8a013c0128757087a02d46c18f150536489a006c04107b606d400685050bf6182427f90bf092a1f7408b87c91a3e) (ReplayFast.packedGroup 6 0x32ee2f988d698c305948b94c3b89ee266a2a8c4430792026438a8550984319ac1c0843309623402602d4110bc24b525fdcbd71ffd2fe6339849524c62c3429182e123e92fd624e897685ff0bfc5fa82fa86c70d8c53e4bf582ca01f25f9c12305912fc62788c2697cf13c449f4bdf89e2320a21ec4f509e22c3a1c1c023070610f20edc26d08e6076c94545b585ca16d243dc87b17492f6627884f7182d2f5e1a9834308e637849ee4bd58016145a402c805024644b25e9c45708be10dc23949cb85a20b5c4e5431191160c425e8c2d105ae29ca5c7c2d715552dfe16882d516812d2627f890493f712d44fd4adb8a0a463a553c50f1d3a2d241e44a9789761f1e88288830f8e2a541a183c88af710c4283857a8acb12c42b24a879cea3b943f8823f0dc6464c1094a7589ee2f4a4fdc43b0a1e463a33ac5f50ce927ae27a84f7134b13c45ff47c989ee13c4512475789ea13dc60246f189ee289a35ac4f7160d16be1688fe48b072c6c2508956816f195432b8b1a814f13dc4cb400b814e002c05b85f303de352c3098f2504ba293a246c4b11f290dee1a891da814f029c05b800b03de0dec4428d4b016d0dee006867319ee48e41368dfd06f611cc93b41bb82ca34aa005c00b016e09746a5400b816e002c24681bb06ff12543ee41bb83de0dfc0dd448d891a002c664822c801702dc0f7800b06ff003433985808017003405b85f3014e12340058651013207bc67b858d06fe12543098e2f0bf614a40af923502b50dfe05b80a7091a003400581ef037716343288e750ff61d2c6a5823f1966056a005c09b0be618241bf86190376501c005448d816e00343398b8f0919160615c8eb4891b123405b85830ca217cc37886130bf619cc6f686a3092a498c40d874b0b01160e0f780b68b030b545aa448d816e17cc24690a11e49123605b85f31e4a02dc053800d0ce619ac1c08dfd03de0ae413d8279057e067c6f280df047202fc24a84930a0a1bc435a43a5891a0e94249445989ea1162157c64304da09bc1ac415b82b627e42cc89fa82b7169c2d08b7e816f029c05b815b0bde184c3e4906b009d056e05380b702b60abc4718d43057a398c2d7415b814e0abc27f84bb11c6056c0b6804e855f02dc1ef8651055e1d5c2c185808eaf16642d38a33094e24aa157c673134a0abc3ab49a5934a16842cc89ea934b26942d382d71585283616a8bd48b1b16342cc85a7141928ae16b82d114e9275e16a82d7150d1d5e7fa8a970b421d5c51585e313ad2a5e5538757184127be68a81550e2a09ea4f5c2d113f1276e13d835306864a2a482c66b070212c42198239243d1a7e4ed894a887b10f4680468d8c8a49aa2e6cacf059e295a179c4f522e90a6e27a8950841713d457240b7814e082c14d80b709d6029c00685cd0bde1a34856861b1dfe3b3c17993831f61173605b8673055e0a6c3ee849527b217ec3788dec8537029c10580b70ce60a6c15785ef070b47ec8ee42af89ea13dc720429b99ee17c415740b78b9a162414d85cd13de003467b83850ca242b419680a70d1a44e481985ef15b617ec305809d0c3602dc4f584950d3e241428c49eb801a192473a8ff51bda1fc454b89eb1e752b6e8da829a93df17bc767861a93d71e1c3e8908b23ad173614d80a7215a0d542e647bd8f7a29fa4edc97d126a044c4ae4819903229842ec8a62903317742f08b2c8f7b2cec0898bac86c72ce40898ba085370a6c006867305720d8a313c48323522f121c5c043004d0d8e0538363041712ec4718c7f04150d8e1b1829b0b12186c30c85d70bf6192432886f11e010d8e11f829b001a189c17692cd0b1219243788ceb1b5a1ef41b18bd91032383a1b1c6510ce619242d383631fca3cdc9f28a090716498a1b1c5e106c51ef64f581d517bd1bc600686f110f9189e006829b05da162432486270f7a0b847078ceb103308b456247bd93de169c5a0470b84f21c2c13d46f18b4e504214dc29b05ae0b44378470b846a506a378c9cb0b4e29ca14dccf70536175c56282af9ce643749ec8eff04be182415743db84da3762157c3db01390a6e14d80a70c9233dc3e887f1055e186c30c869b0c12182c91485bd8a56347c3de42af8c921f443f88657001a33dc37885bd10320dfc12c816b061a057491482ae8de319243e88813060e3cdc24a82af0a56141484d93b48b7b003467b8279050218fc31c864304da37f41bd8d1087b717c467c816b1dc60f6c243429b814e0a6c2de80a713d62f7c2ee82d717ce01bc32488030dce12ec3854627801a276c2d38ada8b7b17c486e93d919da140c1a690af04be18247ac83fb003601da14dc5bd158a029c4f58bdf17ce0b5c5eb800d0c920a6c3788bd1029d0a6e16b90090c9200345f881530c4e0ecc24a84a7053625525f8c32d0aa6486458d4be7801a470458345bda7b227ac5ef85fb05ae2f7c2ee85f1001a19243f587bf0b7a33e2385c8e30e16082e7b488e306c213fc68f93dd1ffa1cec75286370c82082a556caad1556177461d4be589ea13dc580453b89ea14ea0d9c66b03652f8e27b8b9c97c312ec441436386c6274a5efc00d14c2169c4e445bd875e16f25ebc00d1f4e2c424f5c00d165a169c4f545bda09e16f45e8c1d515b52e3e75a81ef05712b2627b8a288d4f13dc60d40a78d4e029a553c5e30bb62b224d2c2d713a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176427a845281d7041c24a867301d613fc32b8107092a002c0ed86790fde1fec6f4874b194622ec8b9448b892a19cc2ec8fab19060cb427891051ef212744d541db85b6195c005897b03b60b6c0838bf512e2044629885d90cae002c339811088a7343464142db85b6114c08384a70cae002c33c87f10902041c3398649171623b49df8b97069e0ae47e442db80160b6c240c65708b90b6e2298107094e12543398b8b24c60b6c5d440eb83423f8c727828501d648e2229c6570016114c22ec6790ff61d2c63041118222380c131924088a7041c25486570016192433c87f1085206845f983c1171235149df4429820e12a45e7800b0cae041c25086790fe21ed43248429277e114c10c8ce3065a40e45ce4453820e128432b800b176604441328b3c8853002c33c87f10f6a0b4459e8219065a40e45a043c183420d441424363932612744c042ff8bb2176c4cb42db8cae002c33c87f10c9214c459d9273073637bc853842b15b62002111c5db0a2d082e32b86790fde39dc166826505b60a2c08093aa83b708cc7d541118cf21fc432485311f561f941968480820f041c088895915de2b740b2848a8223041c00586570cee1fec3a5811112fa24b40ed894523aa0b6c4b641db820e04444be800b0cae19dc3f8872f12da4a7c08789b903831a2427c870e8223002c32b86770ff61d2c08381c10222076c16d820b231a29da0edc00b0885044608381c10016195c33b87f10f0e1cbc5448b4503b62eb427a80d90fbe11345df842b09f204420edc223020e2d140e08a890016195c33b87f10e5e19cc15c836303b5088e08381c11512283c00586570cee1fc43c387b5178a189c80981950aae0cb4315822304322eb427a8d388447041c5a281db826a2eda0e0c00b0cae19dc3f881070ce60ae40ed80411c0a380411182d500162da40e0857318f608b45ae420b8016088c4fe41db8016195c33b87f10f0e041c33982b903b62eb427a80d90fbe114c5df832d0d123f245e28573045a2e820edc5f305fd041e0058649020e076c4a589190cfa1fc43fd87110e96082c49882d30bba091c65c84292546255c14d93bf0252253c101819317e5082e005810703b6252c33982b905aa082c0208956841717cc33e87f10f6a176481c92a3065a13ac22e829a83b7002c105867d0ff61d2c08383c10ce60ae40ed86d9231a002c1e085cd04151b662f7800b0cfa1fc44e485dd05fe278a0edc00b0cfa1fec3a5881903b646342e6c2d525aa07020edc67d0fe20b540ed420b8016041c1e085cd13ba295c2ee8673057210a457592a30bde0bfc10544298bba32621e0c67305721b640d084291f923f8c6a341db93c64a8c33e87f10c92211c4f3853122da4efc278819313c2279413c83c103b51b660058107159e0b5433e87f90db2380471a92a30bb22c440b280d9021538062f9867305720bfa4f1c6fb13c52b3e083800b0ce60ae42f9804115d6176417f8e35159e4a8a6f1d28b04f1351e13c804525160d2c6724cef80aa40fc93b448188563ffa1b1c4af043205a4811836300de351a130c1ad0901041e33982b9020e01042f7861b1dfe0982020cfe3034210a47e4827901d60102402c34b2515168e2f7867305724052020d27707b60104672444385aa070217fc4ff11ae11747628cee820f041c33982b900160bb4a088dc6820f195c00585d91c82041c6f191c31c021fc43fd832d0f9a1d2c2c48f190886168c2f88763075e48942fd8617047e0bfa2d1c53b032a1bec8028a988887002c33982b90cae470c19688050886168a402c4bb1ba5168e720800b020e16246f187f10e5e176478c88050f6a2f3c81b85a312c137c60ca8a6a820f39042ec8657001619dc3f887b50f9a428c81c832d0b12041c71b8763075e3ccc9b68df088873c2c76a41078cae19dc3f887b520720cb485185d90b1208643e6872f0c924a8c9df84f123fa393422180d301ba0ebc91285fb020e17c476a91c70c2d041e4b98107167139062f986570ce60ae400586770fe21ed4851819324ee09e431f826d0de600f446b8ce49c6f38dc0ca8a7f1e9229f271bca051e92280a22ec8d70c7a11747ff903e9c6b2f943ba843c9c0f07542fe92069c0b002c4df8223170137d65cb83b3174d1a3631c868c9be32cec0ea8a7e9bcb057c2434dd98c721a341bc928a9bab2504855896897b719ac21984af17b5372e88289549a4f2acc8558b6e97e73e6498181a32169041e1328a7d173207545f981068b470b548a34285a0560a140a186430199076e32281da84e309c42d140ab8156349a6e4c4b71a4111be32d846e9b5b02a46d64d7f8a823b220aac1551da1170e34d85c2878313f41e046c18c9235fa330c69704261b0410841378cb604da150c661054136e61ff94048523199c1484223859a088a0a9c4f702a536de135941c8657192c195432789fa0c9a014c13d005114fe29f93749b5b10048f842859fc60a126c1c04519c9340e1688d029ab70b5c1688a769a030b546804d5785a60b344994b8b9716129c2518970971725d42548b8a9a1b0b546864d5185aa34442508d1585ae24d2688c2d715012b3e1688ace9a1b0b444ae4d0185a22cf25fac4a917e933e616b8a7e99e70b5416b8a7c96c32d8424c84a712c92d864b184a116c133b616a82d1167133ae16a82d116893326254849d1361) (ReplayFast.packedGroup 6 0x14f42c94aa78a7a2a222c9d1350b26009a3bfc77f190e356252bc9cd14ae178c5094a8f8d0e14f48dd4a8d8bde159a544c6030e36344c96c4a7b8602000a47cc92f11f227b252bca13139a288427b82d70a2d283e0ca846c93fb13dc3d449e38bce235a4eeceb11fae0c2a4e4c9b30a0e26ea49acc8b1e5115c694589348adb15b42b785711b9d15b66c9856d1b3d26c602a805726660234045825f01663fda4d6c3070c3526962f3861286cb01141b24993a4ba3154620849717f925f64d8850713712566168857a92a70fec1e549518046006c06f494d99ca0a024a5c2d11265251610291d29287313c2838c5a927740fc02a8280926b11cc13d48f981c628fa45dc4f501b20cd48b5903a90f7075455743138c960c4a423c27904f6010c710481985a23c9a3fcc10f02311f967e481a10f7b360c140472b8a56347c63e43cf879e38cc6a184868af313dc5cc8b890af22e7a38fc693277e269237ec4f715311b6628091a70ec6347c77c43bd8a02260c1de8d1f198d19f633e8ba888bf13fc0ec845e8c23184444182da8d3f12a424e89ac8cfb12645d946758bb2461a31ec4f709e22a722e6c4f709e22d622c1c4f709e22e6a273c4f716b5131e2788ba6891713d45d244898f6a1f3481c91ed2449120627a84f11861117627a8c2888a73fb427888f8877b0ef48d34447886a031418e84e6885313dc571440b8f6a1e1c2aa862b08a10eb624c8f48842301a4032821085e3338c16dc40b04310a6e2ed8b9c84470ccc77941e58bb62d6a0edc64304de09b42b3834906b6009a0c7c18f05e105a65d8887a822306640f241079a7a2f5c0cc8e4e818b10d494c90e28083041c02080c512b2128425484a7163e2bf458a8ce309fe08645a48b0927be0cb4598915d165903160208107092a002c32b80c512fa19e43f787fb1bd21d2c8b98ca301d7057c91e40c58082041c00584a7018a12045d640c5818a041c2548657001611740208b9519c62d2427f821917422f249ef832d22ba2f12062c1070942010432b800b08ba2eda020c10700160104062894b01d604444ab829b05aa145c4a884a3129a19cc58684950bb6076c4a74111818a010408380eb12a2252c00582d50df903ae02080c51296041c24a800b01d604440b4894f0bb60b54749411181d601040628107092a254c24e8111129903ae02080c51296041c24a800b12ae0b5432885d91f56320c19684f11b9503160208107092a002c33984a9094e03ac5868ae51f9e03142ec85db16222c040edc7ed0759031616a8517087a143c21d918f018a2c4a075c107095212840208495001603ac0ed82db02d213fc9ef871f15e60b5411142db8952128424a811115ed076e5738ae1022f13fc9ef40eb820e12a42508041092a002c07581db04320cb408b926915f5045e10c832d0c92338c32886791f561fc408b8b0683b712a4250849515ee076c27b84f11606220c58c41db85aa160c2ec851681d72b9c5708aeb0432338c5a4832d06862b8c5768aa71e122ba2062c72d0fde37a43f887cd0bfa46048d78f67075e131c74e9152808303ac06280410cae041c00581db0cf21fc43f787fb0e5e37a43a582db0852111c855807d23aa246a223ca8f227e17ec2fe91e3128510a6083804101d6076c32b800b0cf21fc439787b50852122416985dd1e32111c2294489801625046ab86fc8853010406280eb03b6195c00586790fe21cbc49d90ab12c50b6e0ed8657001619e43f8872f018a01040838673127a42ac5b041db81d60104005872d0fe21cbc34f40eb8016120407541458a0a469a075c107094e03140208657001619e43f8872f0f7903160208657020e1254005864901d605140ed82d50cf21fc4062843302d20b6c78c84eb08524f7c205845685b717742ed8938818b195c00586790fe20b5424a8649018a4efc33a8362818b195c00586790fe20b5424a86491d560d4488282db0bba3c6427584571f5e031421b84292606383465f42db8cae002c33c87f105aa19249df822d1271076e0a280eb0082195c083800b126a34542ee849503b605a4742897283b712545fa897106a244145ef8978828b03ac0208657020e125400581450cf21fc43da872f03b610cc16d872b065a114e81c8dd485b70b5432b800b158a114c78c41db81d6010432b81070016354416d848b03b50b6e083804101d635440058657092a0b6c2ee8f1908a63a7c31e822c88a719e43f88649014e3eac196910508534efc278899485b7195c33c87f10c9225049df85d912723c644418be683b745344d6414581d6010449a897b0f2e2472075c0410cae041c24a800b095203ac27f8145043205a49ef8a8d1ec6102c6e88c82828b041c0a2800b0416122408380eb092a04420a2c0eb020e12a425080410cae125400584ff028a4f7c53d86790fe21cbc0898b36828b2e34088c351028a21d2075c1070952010432b84950016192433c87f10f6a03ac10c832d20722f3c506821919c60d0c5628aa714ea1f42075c1070cae002c21486790fe2082c250804101d6044424440eb8e5e349a020c67301d60ae402040eb81d60b6c32b8107092a002c0ed86790fde1fec6f4874b08a60b542e685d70e65173616a8657001619e43f886490df6320c87887ed15fd114e00581070b3e176416a8c8309d62fe20edc00b05b603ac32b897512f6)) (q (ReplayFast.packedGroup 6 0x26c434784eb0a761bc4884832d1a9e411c56441d98da2082c27581d90b56169c2d08bcf08b2241435341d98da2082c27585890e5a07643f887ef0ff6429c397874b0a0a1ad42148be505e6475431e82eb19f110a60ec90a70a0a1cb43f782ed0b120ae46c281950c7a438c26e8d6713c63fcc214893118da040422149e389ee29aa35aca7509ce11647f986b48417082c32880410b12192428b87eb0b56169c6f48bcf28221a8c2fd8ca313c61632105c041041616ac2d38b5a84173014328858904161cb43fd874b008228cc55581ab8e5a1fbc73b87f10e5e3d9c85384110ca216c47ef826526fa0a240e981ab25b22b6c82b4b5b8b422f3c561ccbf15862b6e2f18c1a9557329c8ea8a6094672d6c2f18a728da31b4434784eb0a761bc410c832d208e2b244d2c90517b51b4643e86510b1219242d188f91e0217ec4d2456f892a17ec230826505120a2c0d4856f01c21b4468c84a7146523e6666853e8b4719443968c830fe214fc80585df139d15ee2bd85a2901f29547ef8a2a8af726c415791db04fe0d5440744c3a1f2002a0ecc58925aa2f242f18b9481ef0fdc26180f703b20b9c3608cd71a0e200c3c688f90c8a0b9c3608cd71a0e200c3c686950e6e1acc91b857b15b636841728f211e0a043428284e291f32dac5ba901b12dd138e27c84e281ef0764136864501ee2fec4d840f789860fdc0ec826f24e20bb466b82e701ee0ae46b38ce91b0a23e45fa8bfd032a15ec5328c99128d130e1fb8aab03b237c417682b924e20abc2614aab83b2190c1ae8a8c93c719247fa881127ca1254310c15f047e2aaa29fc9d30bc6289a1fbc1d91c4a278c29f8d3904de19443228da91ab218846fe915907ee24f48d6925e87ef169c6e583f70e3d372e2d38d031e92372a6accd390a76272c6418621001534e63108ac48a7f190c6ac8da90a7e4f9c29d8be51e563f7c0ca8cf88a7f194429f8d031a72295229fcf371906166429f4da997a211642cf8ff49ab32b142eb8f89259637142e885fb1ab2177c66685e114b637bc5354d598b3e321c85f85071ab22aca4f1c1d913c626c4322826d17f5278e0ec826f13c636a493b49e38082076431f89e29c4b07642d18df1855e26c20ecc1d9002e09fc4079238888313ac220480f901e38947778f39011a3fda69cc9cb1456411c7958fdf066e37c256dc9a9185e16d458b46fd89ea1bf2310c53d25b24b2c6e2457b9b9e48dc310864b0fd639dc56d8b210af62ca256dc26505ca3f9469c828a8c432b6c5978c5b12861884172810f121d164630192d90e364d44709859083b309fc0ec8da9806e037a0ecd239136209fc27f84bb03b120361238da8837b2034710418b83163dc404981bc9cbb01943794e5784d6410c2a284729c9f31fc471903e9c8317b44318069166d38ae7158ef51305083e7858885041d38de4dd83b3133938d6516806f13b138a629e8f6083fb0b4c0fe921523a9389e5d18bcd07662f02710c1831c4d044608880269c0b45bc7d14e018d62255a6eac65704ca3f8252ac2d114a937460d68b789b9f13dc2788c1897f33fb48828bf91ed1372e16b82d114d537160f18fb707b537060ca8af29b432c8480d895a8fcb0ae43f241bf837e43ec9c64d83866e38a22b8c0cd04f206642b84d598bc2178c6054359833a0d620e2cda51b12071479c8dc09aaf13c427a8a2e86b33dc41ac4c17a3ae178c2ee90c1182d354667a800a9a9f40ac6104d4785aa0b445a34d399892038c4dd432b8d660caa13ac4f104e9349e2fa864325160d6c2b34c91847e458238ac4f71845110622083c923ca026438a84e293b7192c648445b896210cc4ed845a9a47114461f4c6983c22cda38fc64918d219dc3ab84f50e3e1fc210fc221043e368268accfd1a9d344e16e85829a2319cc34f8f7e96132c2416a84991a2133fe3128af299f313d45364aa989ea13c45544ce592d22d943588b76934b26940204327865a0c9a5fecb8316be177c5fe4c99a0062ae2644c74b1911082e347820b1931332e2ef8694998f329c9be8b410bbe2ce265fc603194714f48ef420b8bbe17846668c7b127229ac1058a5a993339d43f88f372016177c6668c7b088624e264ad1bf1529321e1278c1297eb307c4e08bc717ea070a63ec4bb09fe2bf263dc5df0bc229f2630c64b1fcd30562f8834d2681065e1bc819697fb25bc5a381c316bd2fe61a1847297eb2f1c1708b2e972b3a4c5e443e389f20f8a5a5cb9516952bfe9bc91e508812bf668f816f0a55270e06e8afe900b40e42ca89c286bb0d7440244c389862bf25f3c16512c12f7e7f98b3897932f2417282e116712f2656982dd15c52ec660a8f2b18252e5616782d3168d2e264bf82cd12dd2d2e53c82cd151521ee620887b16d508ee2a1823b15d92d16297855895573c0478285fb0a0a41542924a999556177c2f08a98966f4ee41064aab9556178c6004b2d89ea2c6258fc4f509e230da263c4f5098d0f8e28783e2963349cc16e82e115a92c569e6887896130b5467c4b038bd6387a580c5e1282d2bfe6f08bfa95fb127c6e24afb8d0e3252579c64b22a1144627a90f0861314441844aef9996348a576c3c319fd2b762578219101a2d2a4a9c6990d121a5c34380032706254a56dcc5b170616bc5974acf9f660684321938a8a2701bc94242598a2a144c12c45938d0e) (ReplayFast.packedGroup 6 0x14ec27884f50e962ffc0ec8b5681d706dc09184a3001a03ac5cb8b57194205944c840eb8ca2178434785d704d6003447c890504fe034c39687ef1bd21fc43c38651038224c424a84a712c232840759094926305ec5438165132924160068a6b1942059449c48f998f6232e0e08b9b0d6225ca2e6c165194108060ca8200869f01bc81241b7824613dc0db41d994d2070437e41b78bbe06ae006851682b714b433681b68247128c0918ced02460b5425181230082056c476856f0b11056e3488041066e411c16880731685048e0ec85a7119623e40d5834f0cae19e43f887fb0e5e1d2c17082fd23aa048c790815b038217321a7c4a30e5a1fec5e48c89129d06ae47c88cb03b2169c251872d0a2e1fc43fd872f0e960d3c17082fd0b4e1cb43fd874b0fe21cbc2eb80510356377c5f3434f8bae082c5e48ad305f608fc10681c103a60d3c58248f9919607642d384a315c61cb447c87ef05e62f7c2c148f98946232c57181d90b4e0104028872d0a2e1fc463d872f1672331c6f78fdf03a617ec9ce8b9e919713dc0ec85df0b4e145a407c1d31bb907662518041101e07642cc887d80e628a20ecc80f03b2278432b84a3140619e43fd874b0fe21cbc28b917302463c844f941d9901e278432b84a3140619e402885d703b21fec3a587f10e5e377c4f9480f8bbe203c2cc84a3008213dc028887d11932324310c6571e6e125432487d10e8634ac1708621241d232603989e890fb0104424c0730b19203e27b87ff8bbe145a3f3c4f712711f9627f89a48817034c20544e98b3a13a2308c4af0c21111e27d8446818b13ec062468d84d61a32142c1a105091f162a18aec8f3b10dc76947719bd63a6235bc04f007218fc35b471f8c8a36aa383c2d119491bce16688488de3023c527418989360622368c4f10f391a9e3268d248b5702a43e245a3862e36e22cbc0c10fcd15ee89385fb208115ce2f986148adf1a1c29fc5ed11ad128e0f784a28993194467244c399fe320a251d33308810bae27f82ea892714f496c85e70b224b2c80e8dc4891f0cdc2ae444393a616644ea42eba7d22b120d5c69105d606aa0ecc1d90a7d03b60768618888333dc33980f688572a642538429a8322c04a0a43e589f24eca1efc6891fda10d493d437d814a32721b1c8f3093a232a0f4c03d03d10d3e08787768137026c75040098c8218ec0044345952a3da4882831d0aa10abe1b184a91ef9084e05a821284771074291414389ee0f92078c66f0c8e123c14a800280a319cc078826b00a23f8c321814306ba0abc4d887e483d7176c0e140f184fe03c417a903e81e3014413f85f721f203c40cd86f303d32cdc12a808d03d5056e52d8f2114d501fe4f28a4513a2044c4fb4051a3ba476c1ef807f2666056c33984c306aa0d3c8118345092a43e42f792c125ca07a4028823b01be4c041be8f2480a324f44648050868b0f7c261807f2666056c1a790f9258219041a2832d0b121924328823b01a619dc3f88787085611043ff43dfa3b601fc99990f902b60f7c339842888571c7c60b91d721822a742ed8abe8853392c93b415ba3ba01fc135842904fe037406d9333151a08640ad442986a24b1a11dd3330ce649da0c5cd130b99056e13586351ee2062c04893cb209501fe67b867301ee01fc17a89b080ff19cc67b80f7008201fc1a7832d0a6e16245f984c30e5a1fc43f787fb0e5e1e1c6f4874b02b608ec214842b09462b845688a6914b110ae39687fb0e9610a43f78de90fe21e1c0208537218210ac7b385fb047a2ba452f8a6915b110ae8608041165a112c2158fa50e0d10a65728a5d14d22b5211dc67319ee03dc5f98589008214dc03f832d069e130c39687f10e5e1e1c3f78de902b608ec69385f50852110c2518f9f1ece17ec7a1823d03a64df489b8b4e88871624020853708521cb43fd874b0fde37a43f887870e5e43042218f670bf63d0c11e81d326fa29c48ea8b3e888743040208b2d05ca0b842258b3f08563e92214c72d0ff61d2c3f8872f00822c647b385fb1e86074c9be8b3b16c629b20adc651008221f45a985fb1e8608f40e9842926fa056c163442993ea27c44fb84a32181056e08789e481ef03dc2bd815a8417177c2f08a5a83b3177c2f089ce82b707644d8820b0852002c2d385a117a2056c561800b1362192465f8b2b27d23f9427c8c5688530764328820b13621cb43f78e77035610a452a8443101e0b946f782650cd60e048538dd5051217ec28280e10352124c320859688871cb43f884431a060b5c5358573094e24ca221c6910e5a1fc43da89b10866353c5158e5108770cb47ff442983561cb43f8872f0f6a19441758c83085210ec5ee854b17c910ee3288c8309d61cb43f8872f0f6a0b94790937d1fbe429c08684c903a614143b884f50c7a46b4809832d22124f9c96c8c34885317344f1843b0a1e12d42a59101231e4f9a175cac50bbe17845358a5b26fa3f7c0e992d9154106ae39687ef0ca22f4435a8c83158a28cc0d58a610bc62c1a0d5c2e50355082e4d886491396082c2d1800b11f21fac21485990886056c1758cbf13d10bae32486950e6e1acc7fa865105ca3c0c1758f0082b7002c65f815a888726c43248d4f02b627a47f28ff3148510a632486950e6e1acc3f58ff50ca227e44f38fe505ca4e7c5208f031fe60bae282856e8417))) (q (q (ReplayFast.packedGroup 6 0x17c439687f1035e356c24481b78bf64f620d7c72d0fe21cbc32881af09e2402c28b85d914ed06be5388b7b235a01fa0b6c8990079048e1688a70807b152401e40eb8c06449a01ec03d01d6002c2cc85a710f903ae091803301d60104343803d0e1e13ac0b68ced0a2d05b634880410bda064c39687ef0ff637a43a58bc91ece17ec0b680730e66185c5cf8a03047e44720b6c6911d222b8a091c0eb007a01040918cf31f1a145a091c0eb007a33cc63d820b05c24eac0b2842881d707bc01980eb136200f40c98f2b024606bc261816d097603dc196834517b249145ee41af8066064c3288e0305ae14c4551416d97ca1d5c29d87970df9048e01981930d0e179c03993d511ae19445d889990d62300a075c1ef0bae3e242f0803d04160bac54e865715321ac449c403d8bbe00f407585990b4e048c020807305aa1632091c041109213dc46440eb807a010434385e701d61c3c46b84eb0bbe00cc0c984c30ca219e43f887b50aba0cdc47640eb807a01042f3868711ae00f402085df0066064c795807327ce275c3ff403d8066064c01e85a7001619240f7807310b203ac22140f78976117a075c23f08d900f601e86571362177c019819320de19e429887f10f6a1574196833701d603dc26181ef1ab503de3ab910717b103ae79586870bce4fa403988d709d6130c1688b66810b3fac893817908aa18140b68084807b00cc01e81ef00e6064c328906f0cf214c43f889fd14c500f60c98651007a177c8378f2b0a622cc201ec6510d0e179c46b85df1e5619e458987f1066e4c22019c4a300a203ac0198b9d01ee003439687fb0e9600f44cb81652542139a01ec4a300a203ac0198b9d01ee003439687fb0e961fc4371826b05aa145c2eb8123158a09fc069803d132d048e019805101d603dc00684a3173a289c16a85170e5a1fec3a585b1024630044cb81b702ca32e40d7412380660144075865127aa265c3588c1281ef128c02880eb00662e7451382d511aa234c0208b070b62048c39680f70d6a1fba091c5a100e6306a07bc2d50a2e0b8416a872d18da3d9c85387fb02c6059c208874b241e475412285e50d9100ce01984a300a203ac5bf403389ee00cc25181e1008100ce02880eb00664fd422c403383c219cc01980eb00a203dc22c8a7508a607041fb40f780a203ac01980f70246128c02880eb01ee00cc5f1822303d20102111c6490fa21fc45d9800d260e25ea0f4c8490a2d078600680f70a2d048e7fa86870c42179c0f440f781ee178c2ed85d70d2200cc07584a300a2048c0d7c26b001a03ac02881af04fe034c0f089bf189a135c5c041e181d6014434385d70382235c0f041af81d601445598a3309ae10a2091cbc50d0e235c091418b875e074c2e940f7806603dc25180eb00821a1c0289411016e175c0d78e7503d212542eb8691031507a658d849911ae2c420d7c5d70d221fbc3fd8de90e961a8c8d982fa8317184c5aa85fb153503de25180410d0e175c46b84a300a203ac01985d70cfa50448c48dec806700cc07b81af00a203ac25180410316184453a41af81d6014422c80f7094600cc0c5c00b035d03de2518033008209ac005818b01d6014434885d70d1e176c562872d04fe1fc43fd89bf01a61b8c3a5803d82ca3db464881328067062c07584a300a21a1c01e803304d6088c82182f303d203da179c68704d6410c2a1845305e5088e075805108b200cc00684a3035d03de0068a0d0a2d00ce34380330a7e1102019c0510ce603ac22c80f7094601440758b7f28224f9411f8ed9006503de67b80f683d303348158e40836f1a1c219929d0a8609ac3378add05e6022463e403d8d0e175c46b85e30ce6062c07584a300a200f400693d5036e49dc06981e18d1e1a4439684c90fe21fec16e8ca10dc61d2c0b282fb136a08fc0878cb7006506de54c8abb10ae250201ec67301d6128c02882b928220bb44a692770f7a00f469f8dc2831703ac251805117c6062c0058bc50bb606be5bf85168317128c075818b0d0e01445058433116a3ff438c80db10c64a7457587e517863f7c5a0418b81d6128c0288b7f0946014407581238ca22ea44bd8e1d0d62178c5dd81c1150903ae25180eb19da03ac16a80eb024609ac13f81b701ba062c348800d094616246868d01260e1fc43e681e91a8a078467585310be6076459b802503a615442df83b3035d0786251858901ba17b459b806903c2270a0f4c0eb0946062c6808123001a343498387f10f6a16240db90370ade33aa0c5c0eb05aa062a0ecc1e904ad062e0c5812301d61a4400684a3036e08641968343208e07649348cea83b309ac54788b705e506de0758123001a128c6868ef711d9062e091866f1a1601440c584af0b6d062e09180eb0d261a4400684a304462e2c8b488ec82b719541d64129866e1142075c15b03b203ac091826b036e003425186510e5a145c3fb87c10252033481584f10af207040c5899502ca31b22bcc8a90b062e8434484350c220d1414c84bb0af1056e9fa80ea8253003439687fb0e961fc438887b50a2e056c2e68ca1025205943f39025124117364f98961231a29aa179c6871cae3ff20adc58314fa280c0ca91010aae056c5cf41d98bb2048c0db800d094607645d0899b0b9a2d720ecc0eb09fe175c7d440eb836e048c075800d09461cb428b87fb05e6) (ReplayFast.packedGroup 6 0x4ccc0c9933901a60ac4174871518462e141688acb00f601bc63b806f0bc61a5423686e9047e3a3c09942e991320ac4174830918ce2e140bc8acb03aa336c11642e985d20c246338b850be207bc56581d5069a185c1808cdb1cde13f462e8ed120210d3683592a9082e140466f4309a23e09ac99c82b1266606044a2834d256219bc184466983da19a44608c228cd329440ca89b1138a238c61f806f09ee0b5c06c880f18ba4f5427c866918cd203e1e890eb187e178421792f3092e1e2c633871304061ffe11f885886bf26c4565815f138a230461187ff138a057c52881950bc20b5c4d883d100de203c61f90eb06be036462990271a4210bc62e480f89ee0f449fa80f718ce0cb4298855b0dde1eec1d986e718ba04bc08684468fff12ec25a8c3f06be314a334c52b11c612546ae8c3e860b0b740fe40f5856619a44d8908d201e0c1407a47f982d64acc18547e78a52222c2948523222631fc34d828104fe18e433f89ad24ed001e0038d148fcb002c7b3475f80364164029808f1d72254a1e1c5fb0bc90a2632e828924de39f21d6c1a100a107361d68beb13620f0c3af82ed0fce17ec3f285fd039a2fb23f2c3ad13621d7c17683c30fca025a3f3ca17075a2fac4d8875f05b20bb41e18be90b3a1f947b3809717dd1d7e5a68a17075a2fac1e18be90b3a1f944d88b8d05ba371a1e1c7e513622e3450b83ad17d61d7c1e181bf15ee06b417082ed1b1d1d7e4d88b8d142e0eb45f58a9105a6091c3af8af7195e2d323afc7e713622e3450b83ad17d647543a2920b190a1d7a3f3c9b1101d1f964d88b8d075a47a450b80ed05662fbc4c2800d0cf21fec3a587e500a206848c68a908fcb0eb48f489b1171a03b41598bef001a19e43f78de917d61f943f38fca8fcb0eb45f591e901da0acc5f7800d0cf21fc43da8a1717d2440454885fb0bfa1f945f647f3856603b23afc65317dd175617285d4853f0b9414f43ad8ffe1fe45f483ad0bf6180c5f6880d17de194400587f31ece19e40c987f10f9a481c0e9875f101f1f9c5c647ff95221fe45f48a17032a1ffc5f7880da41603b23ffc7f917d20eb430187f28ff31fe433689b1142e2e348508a91048e482c5f7800d00a2064c74081a915ea42b23fcd0a115ee0eb432e860317da17ec5488b4d02260b9464f47f397da14c42ec858f8016448a1d6c0ed0fe6482c5f781cd001a163a021c2b30a7a1a1c3368e8b1a3a0eb41fa804327211fce5f68a1724162fbc005872d0ca21fc43da858f17d246b48518a910326183a2c7c66d13622e3450b8535214201442c78a91032606a48e541cd942e2fbc5f485a70e5a1fc43da87f70e0607343f28a908fcf0b745a647e5a24e2e3439687fb0e962d3437eccb3047e1bf20e6c5a7272e06548808bed17d6179c4d8866d1c522e340d481cc8fb317bc309841720a242447c490688f8b17bc7c447bd85ca25ba3cbc9b105711ce650882dd13fd1cce42c92868e470b4c8db44c3801a130a38cc1f30cda1642303cc5d165206b452341e38302078c7de92bd0c0e1bf62f386148deb07543eb8f9d240d0e3e316880f071d1ad632691a087c3192c2f187b50e221f4480983e104051a0e0878ca88cfb06544f6462185da000a206c94703aa25ba11cc3810cd608e2007cee71dba11ac206800f217103b602a80ec8c2340fc72340eda07e03b48648dfd04fd07f612381fc8c1f17cc2ff40eda7d603b402b460589ea248a2ffcf0b0426015a2f5c6690d05128e31b84a28bcb00347b345cda5a201a442f88bf114a21e42df82dd101916fe58a8914854f013c0678ead054d0cc69368a21145a28dc51f89d9085a0cc22dbc24708d90f0e0d08d0a877f44c46c38b82812f09ac33480f51d16036c04b8d0a801318d40044305897e3a1a057c305015e0942175c50109760d841758d1f077e1462139c273078516361a88ffe8b0713dc5d1457b8cd244322bcc4f509e213dc61e8c5b17c2307a2a8c5ef23f60bd216fc4fd078a0b7a29fce5f02f50d6e2fd823d8a6e08f21a4c34906b64a22273c32d13b5114e0bf85fe817f19b405f430d83de4d2a154c2a50e460c320f3c5e703ce184a13ec45311c5061e33692d916e64cfa07ac26b01ea3a2c0c381991a1503d613584e704fa08d404bd2ad1d623abc154809701e914ee2968f4289cf0afc0c3c18725561f64956418785520a9c0c38ec0800f001c67e81f91aa9132692686a4877f17ac04783bf19bd128e32086450de9125e826812888bf192c2798d8288a3166c228445388360d82228c42d092e38220c6c18d166d0fc628183f0888713c4493444185ae252a05fd199017e4ab21fcc68728910fde34487f2878710fc60e43ad8d0e17b4194873885571a1c194871a838f19bc135827903323a2c4a88847038e3ac4155434da562447c1534347865a227217dc0970132183a179c5030f8a0d1c1e1820707f109c6553827082db0f0c013407f8bc2370201ec07f007a2264020407f80fe05b400541e1869a0782175c501069a0d8425d8fff1a7a14aca158ebb07e5096e2fd848883d317e412d857a83c337ec7ff407f83de01fa0d7c74d1db501fe01e816d1eae26c42f8872d0fe21cbc3da86510c9637dc0d782d103c2386c99b936d00fe07a4111caa904170d3407b41e9a35a404c61a832d01ed07862ec85e10ff22afa0d7c03d0a02)) (q (ReplayFast.packedGroup 6 0x1d4c1d4833f0892366209ec3dd014a432a090c3dd005a02cc6bc836b062a373419e856d0e9e4c1476e8d9b0b8a11ac2308ec71ac5040e20284031b3e4c146cd40b3800202cc6b180fd024102e6000804e8167367405981030172365a081c0011b32040c090ceef1aa502e6962846119563b141bb8d931b22366c1cb86f70b8902ce045809e81633c2c69a40ad8002015a045ceef0003000409e403b824e35e2000c001016635e404581210075027e6a98083823e35b201dcecb1ad90016668869c8003000401d8d97013e022c05680b31a6a35e40028d9107ba049c0908d531ada09b40418d95098a0ffc0d78f9a800b00146c980b50002023c668831b074e4a9c1c3847f1c621862002c0ad1a6a02cc6bc80051b3200046cb81411b2202e46cb80b31af200146cc80011b5a1dec3b280ad1a6a02cc6bc81271aa6022c0588121098a020c6b64141816635e40568d350076365c1ee802d1b5a1df43ad875320e63afc1ca8d63088a439c6a94005800200146c980ad1a6a3b146c88d9708020f7401d809f028248bc23084211c2e17120a0cd9707ba00ec26281551ada137c6ca8cfb08c205020aac0b3024235e20a0c0b31af2365c200803b013e48bc26284210ef61d9405840b982420f441ea8d6d26d23652058c08b024e1f0c1564005800a07c2014ca9f1b2900160008cd1011e11dc11f83a9071a0b042c286188003366c0008d93015a34d4002805d009a365c01d85ab0162365c201803b016a363410b8d8b00521df43bd875b0eca1ae405c8d9506320f5499882a3076a11ac6b684c51d86358a05ccd970172028c6be8181028102e61e883dd1a360c746c840b19b3e07c402e804d1b2e100c01d809f043a02ac3bc87b10172202c0a38d8f1ada358c0638fcc800304f46cd8d970806000435e8783005100066cd8001016236541918089016a02cc6c68d79043a085c6cf8d8b1a36172c1e88e430146049c27e8d7d1aa64de40c0838a8163365c20180b10ef61d9435c815503e302d46c641559b2e334410d821d042e363c6cf8d8b015a34d41ea80a31afa06040aa8d91008e02cc0f882511af105567cd84c5099605546b641f1811e022418d83a7004e0e2471f857f018502c601d8d97013e10841ea8d35016250e46c64001800204f60568d34805300ec6cb809f084d00066cb8d9b080600ec04f808f00ba00046b18049028e1ec436487790f5e10841e883dd07aa36446ca8e13098a143423084651dd63662000c001000b02cc6bc400180ba365c6cd8403007602340af813d08c20b0c3a680290002001405a8d8d05be36541ea837d076e07b40fc81f10b6235f47a28d8a85bf0ba451e42c38076365c04f877908420f741ea8d911b2a0e9c51e413d9b3604f402e8d97080600ec04f82c30f6248343bc84c508420f441ea82de8587057c01d82c305d30ea429442c3918e11f4294403b9b2e00ec6cc83a31b390ab66a9826d1b2900ee1c88d97011e022466882ad1b3a0e846c880b5015a02cc01d831b1dd644446c68d351af20e24230847d08ea366c09e8d6300920ba410e8d9f0afe49ec16142e99b2e100c02e809f084a48341e883d5098a0b7e7098d948587086c75c8d8e855b0e446cb8d9307264b1c6c8426d824235b406090bc84a3049c6a94209a3624402101c00d214d07d631f863305660a9c1fa41979c1a01420c8d2890559045e31d819080f72e1408b82030e8237a43a1871103ea1c54611819714a201ec5e582dd059a065412385e300de318c99b81ff0c3a074c0ea86a30272319a101ca5100f62f2c534811683ef10d416f41f583ea045e08b8aca83eb065c0c98a5100f62f2c16e82cd14d206543a1874118c61cbc6f48bf3187e4db40fa85dd0eee0b0c633810f0c5231741ad86a2832f294403d8bcb05ba0b3408b8acb14d2091c3a187410e221cbc6f487d718ce179c1c785131846065c2f08c630a6e07dc0fd81d3221e03942fd8c5d2106043c40441f7822e2b2c03d8bcb14a2091c53487430e8237a439782dd0e221f5c63385e7071e065c2f08c630d1e0b342898c230f0e01b40fb8ed50eee0b0c1968357024a18bc691419780f62f2c16687110a26308c3da86fb040630fc0368ed5065a0d5c2ad8c62832306849604117822e01ec93e4117a7a62e142f9807b032e3a8c08b81ed179607046fc8cc518ba308c0c8810f047e09440e98777138a1cbc79f4197832e30fc27a8208832f01ec9e985f30de213fc0e082e9032d0826104826d18c50ba60e08c5d1bf22e1436e868284db192c03d8bcb05aa17cc30d823f1c1e177c2ec8c231132319a104c76d047e17cc7c48c5d03da01ec5e58209170a06446114197a7d24b9c34e419199661d046f487430f3e1cbc16e82cd021e1ddc36f86230c5e18a40be93bf210637cc82b411780f60b545e541018bda3e2203dc1ef13620644629826d18c6045c61f807b166619745658b8504ca0b944e280d9032e317440c810f05d24a6c0808fdc832f12d496e850f1f121fb426e81970bd22052174c10f1d2a3d4494d426d95960d7c334419193622b2c16b807b166611843388b8504ca0b944e28ff10e4a1cbc3c3811325360b0c80d8c67021a043c0e98c3f0d0e317425d8435203a2fe42e190d904da060c0c840af84ca044c17287310e4e3fc203dc2e900f60ac42f9817908aa02bc042830880f7) (q (ReplayFast.packedGroup 6 0x416496383fa81030b5c0404031837e00c205cce770f6502d62f3860327f64fe430a405780ae2992059c0db01ba0d641bd40b18a62276a056c35119e902ae924841b225d02a6274873f0b29029607c8f17061d01e62f78f8900f1028e2fe8261102e44fa04fce37138d0276961856280f301e43b687e7110a3b148ed4079a36a027403c85ef1a520e1417d409d99ee14542f78e2f016a186a045c1d50609020e29c856680f3226403c408189ee178c3f140798eda333c29b85ef0ac2184c3e28cc280b315b468440578cfa2cba026c2d10fd1012625d888305d5009625d810701ba270c01281991bc500ee80693dc806f0cb46a8403580163eaa018c1ad000100be0df8000805701542ff402985ba1792008c5330bfa004200ec2d3048e0b8484140178a0200ca008c5dd03aa099414f400f801e476c96083a706aa0eac321909f00221afc7b84011801e17bc00e8568801f003c2af91fa801f033c0d98039009e221467a92a4800b271c06c8c408003000402c800f1b32365c0028d950116354c0088d9100620c5c1cf83d308920cec3a787550e9a1e6c0eb85b11b3a002c256400f815a000600b8001001e35e40a6808b191d00060078d790002005c0a6816f01164ce200bcd93001e35e46b18029002e358c0028d951b2600d4998802b0d9a1d943e184c5005e366c2658d6d001e35e40a583910b5a3a9a017cd93000a36546b18017006a4cc40078d790a3e00da015c0051b2a364c6b18017006a4cc41c88319080e022c6a980bb009a018c008800101d242e409f92b70506366c6b68d8f147235f4017802b076e1d9c00981751e5a362a015c00100ce339c002802a806b022c6a980bb000a365418c8407002200043ac875d0eca38ec1db80e9217204fc95b82831b3635b46c7806719ce00ae796901e805311ac2338d9b0a3e366200bcd9707a200146ca800f1af20f541e98d350d5a3642007c02b001e365c05480051b2a10240458d530722005c6c980291b2200c418b83d308421df41d48753265a3662014c017074e364a00bc391020634d40078d97015200146ca80010632005c6c883ab1b32118c1b8875b0051005e0028d950632003c6cb80a908120f4c210877d002e1d6c1b840298efa00a200bc00f0116005a007c0051b2a003c1ff8d96801f003c081803b1a69003e0458d531b36015c6cf80010102363c051800f006a01e4112400f801e36640028d950116354c024804d1ac6364c6cb81031a6a020c6c8844907a6027a01acd9b00ae367c20e80811b1e04ec0028d9500c6022c6a980010d8e1aac0818d3500ca00d408f80771ada07b40ab809d0462363417c825280af015c0818d3480af00ec02b8d910102363c11480831b2601346cb80051b2a018c00080a91b7e1e0c014c0291dd1020e1d3905880af003c6cc80051b2a022c6a9844900ae01246b181271a6a00ec041809f800a365418b808b1aa600c419d874f0e9a0ed4262811f1d8635b202bc08b1aa6027c01d8056813f003c6cc80811b1e027c051c0a91b2d027e0028d9500c604ec11483170116354c22480310d861d4c19d808387a20f6476c8d348103003c6cc8d970002366c0818d3500ca339c6cf803b015202046c980051b2a0c646ce8e490eb61df43ed4081800201946738d9f02ba00146ca8419010202747ae8215045e362c6c680ab0f02168c3d68d910c020c6c1d38cdc810300140008cd302ba3d7480f400f9b36003c015c08b1aa6049c051400f8116354c1d58d9100620e440028d95001e364c18c8407002213046cb80a907a610843be875b0ea63674064833d0ad615243b1802a80f3345c0ab8082801f0ea40458477222210641c3832520620202002c08b1aa6003c6bc800500af049c69a403b87224162002c0051db1005e059809e801f02c403c8d91002e11840078d931b2e02941ee85c508020e4c70c400f8002015c00740178116354c00b800f0076358c28f8d9b0116354c05d80791b2200446cb80b91b260ea451e40b98726100485c846b0daa1d846704079801e022c6a981211a6a049c43f8d788077031c763400f8076003c69a800587de0fb4002403b801e34d401a800f1a6a000403c400f8116354c01d800f00b2104c0368d990116354c6cb81251ada04f46b180b91b3641745818f22817302942018465017101660008058801f36646c98d970732364c0458d531b2e02940928d6d027a358c008800f1b36137c7ad851d00464d0c57d8e32801f10040078f1e827b052c99780c7270e148a090c00107d63ba2081c08b04a102e602e808b1aa6004400080bb028e3bb410a8de7007502ce230846b258a358a040c00100b20204056c00100af0ea402b40a3a0b234d2040c08b1aa636440188d971b3211241cf80811af214a420c811f1ada055c05140818102358c0458d531b2236642248011015a05446cd8465133d02b66c88d990116354c2248011000220cc6ce86851352079c0054081810205347b940a38a32131426f906d1b2902066bc808b1aa64b1404140379b320e646cb402987a20fac014402d976a16745d9402b932e26742cc89988023365c7858010802f04946b64011800200440408d908023000483d8d3507ba00b405c8015002e00e401b8d7d1aa636742a980ad016636346c080a300561aec008932881670f7401680b31af2040c090813d1b26) (ReplayFast.packedGroup 6 0x3b2033c2d30bc21c449f7930c80cb019c0328d771a9a02d40928d5e816b374c23080b51ad601a46de8297052a087c033927f00ca353414182771b4a36240e287091d2d02d60328d4d00d236f40338d771ba60a0c83186cd1dfa02d46af81030526375c93f82211d2e09dc6c4410380ce35dc83186d30df201a46de8da5191a09dc0e240b580ce35dc03281251a99028e90580b480fb01f4686814b02ea396c0a5407d829607cc03e8e7f129248cc4b580ab035a01e44b481ef0dfe24ca03ec14b03e648cc4b584c1038e257474480ab129201f417680a312da179c08141f3808601e44b4820912c20ccc2ef80ab038e052c27b8e39195a136c0ca896d12d624cc33281c103e5082628080bb845a1a5c05d41c7838e02ac0a585a90b3a010c919896a82b713fc5eb8bd2829701e44b4821d04121fc43da815b12da052c49993970155052e4b7821d04121fc43f78de90f3e052c4b281c112ce141c8e884cd0bf64f644b0415b80e6179c3438969043a08243f887b512d608a4499814b12ca25bc34e8df909fe25840ad896284534404055421d92de002c03c89690b3201cc4b542098e5a25ba0a5c14b038f01e44b441558bbe1ed42798337081618320a5c96f02961cb43f887b5105200f4135815512c200cc2ef89fd032624cc85188e50332067c4b6859312d505564b7803d04d6052c39687f10f6a20a40aa84411a1a26c415893330392338c0e381930332428c2c9896c82ab25bc0a5872d0fe205544b1936d0bb222644b6415592de052c3288155190613c4178896682ab175c2ec93f312d9052e00585990b4a25ac65f80428283003433c412784124752063c4f11355010e0a5814102aa26344168127131e0874063898b016a180c02140c79f7602ac2ce852f02aa2634343821d0e1e13ac0638af30bbe37e44c0421d8156031c0aa898d126e01cc16985e1131614bc2ce8f8d15e5031e2a480c6824f1524114821d018f02ac09380c68453169c055421d8e5a1fbc6f487f10e5e19440aa898d0bce1a1c4af82dd071e41bc1168980843706841fa415582aa17ec9e981550bf6086c8da813c843726c449b80ab032a25c44af808b8bba022a0aac127136202ac03c80c7126e04f44b882470dea257a0a0c9b112e102ae0558141028f05548074141828e181410d8079125224bc01e800d0a2e177c0a040ab828e1814491821b00f224a449580ab125e166428b845f028317644908899125902ae49580ab028201e4494859b028e248c19a86050436136c6308cad124217844968fd1122d02ae495814700f212e44928229123a01e40558928828f01e4494822f0282051c2d2872d0ff61d2c3f78de90fe226c448e803d0436208440f891b005242546508cb30a0a10440af816302ce08742438ebd13fa24820a3c92f028e08bc63c880c828f051c117c22f046224bc15b891d097601e449484b916da2494055892a846308c410d8079125200f400685170bbe082c490422f80f224a4128892f007a0034117425189761a12117c231097601e4494803d04d608ba118c4bb09ee110c4418920845f1cb43f88651043601e449488231906402c2ef891712421e742b84229856e1a0431c81ef0e150896006803c84370b4448d42178a6e288a055c8230ad6118417b80ab09ee181449084bd1c46086c4c140ab85aa192c05589210bbe136c3f581411bd2130491d87e7248e2462055c8230be2085c1b780ab0281085e17b88230cbe15ac2308217043644bc8d3867b028212544918451066a24b473085071dc2249a10dc2bd1a8617c4280851f02a214647e08afd1c560f1497142178a0248c429584870282125425e85050b92248a04bc2b3012d041e25d810683b717d40ed401d8cba0072094c4f3025108562fc82f283f313b497941f18d0e2bba0f3c64b1b05075e0118afe837f17c41de41b384d637620d7c2cd1ff1062e0d283588303129445d4175898226c2008c2cf00210556159923302a905be34386890ebe4baa0a0c91f02de285427f8141097a26c4500816505aa148c282890d1d12277a0b7c9b11402050406c816f039a372450c817513be0eec4f84175828205d4744416f936228040b2816e82eb26c45008165028212dc0e6816fa0361e3c3a592a113e1055e15981559ef603b20a3c2b3064203b20a0ca210282284c4d88a01028e287c2ed82d509ee2f520a3c1411442051c0a6c1930065051e0a3828d029a17b40a3813d144219444d88a010282284c006813f20de1fc43f7872f1bd227c416e838e829b28844d88a01028e04f40a08a130bbe3cac50e853d0d0e2734169828d04d6130c33684f309de191c50a84351431051e5108141142619241d685370bd2273401b8a21075a295c0a0c9b1144228040a3814d0e5a1fc403c813d08f613c427a8a19142a0bc44f8814103990536510800d007a052e03c813c828f28840a3800d007a0eb409e41478a022884324872d0fe20eb409e81c127d227c450c8a1f0bb2386a0a0c4d7123d04fe006872c827b2d444d88a1b17220b7409d8bf7051a1944006867900521fec2fd874b1966475411f8573152504ee7bd880c824f01543074121821e399c3bb41038ad606b48b88da281d31674880873f04c100de01b814f0316054a067c72d0fe21e7c15d85168093338c02440c9a3aa0b4c8818742818f26240ca89368177))))) (q (q (q (ReplayFast.packedGroup 6 0x17c03188fd09e23cc426a84d111ce1c3447841df80be018c0308fbf226623dc1b48f310cca395447041dd82ee018c03087a500f20774899814706d107760e0811d022e22e447e890705aa13c432588030bbe08b446c404789fe011a0e3c06300ba177c19b86b5037b1dcc0a141b38c96332a0d8c777113d068e08e81171bf2229a0bbc117117a05dc4808079121201840e0885d10ee228c0ca85e1060905de08b88bd05aa017c02e84f102ee1e9c374812f02ca20fa0bbc4f100be018c79884d109a623a4282843109fe05dc47a419780be01843bb418f916206363bb889482eb1ddc446416d898214ac20d87e6822f045c09ec1751cb5047636e811c822f045c0c6813d12263efc3ea8737031e05b443b418f9f7e1f5438b85d9030621720c6c11710ba175c09e89131f7e1f5438b81830be621da0c1c05d00c20b5c100413d8bce04f443b889911b6178c27b82d70d0e017c031869d1f1213fc48088e91e621934705413d8ade17b4474813d0e6a05b6451805f00ba018416882c705920b6413288871f120ac468593391de20c2c64582051a6104f602f80630f4a3cc47c48900822f01e448440efa41601ea04ac36d0ed102462f0851680cf019c65c40898be2185a029c079043212bc27f808705e2469c9f481b100a5021e7fe8021043246f4029c0030c4232ea023c39d0042423c148402184320d4c0108089009d00860108003033208641a1847308b607bc02382b8804308641a9834319ee499467b821906a60d0c6718473004217b4634402199c6000c00f802100a609547c980031a9e41ac8934053803e008400184b1103a1d4415c40478cce3a62010c4b101ba06cc13c4003886619bc010826b00a6024467184b104320d0c04a863b0d12089c1e68003010e19bc7588373008e19bc0774087808e19bc04380ef852a0a9a04ac053004209ac08b8091043219bc2198183096206f404380ef1e6a0224403409180aa014e0298091266612c4671826b004210cc04a845717260d0c685818d208605b409e85411cb9063633786970d12076459b87a103be000c9778295074905b60108ce3022e09ac3378433208617cc0b6409580a6024467180210cde10cc34d8699012902462588ce3022e09ac010866f0866487c048848d0d9e1a6c34c8353001e08447c1816c80a717cc13580cd00a504f6219813d0531025604a81d8822f09ac7d9826b022e410c2fb81a10422068a0b6c5471c42025600c818c80d701ac0b640938ba2325c2e94053a0b2084c029409186861232010cffd0d0e10cc94e85430a8a09ac54780cd0bda036c23980950112024404982111fd64f2c8248277090a3e82007c4b5027a3ff4077843f010e04f413986dd001e008480b86c4827b04f4077866f031e0e9c99d418f896a04f6011807901b60d9203fc52f0b3a01fa067c66b0705031e9a890ff0419023e0ee862b02510236046808f04be1cca060c2e5054102f619b91f70251029e5b782dd1765011662783bf18b5010e03c80bd014e031c022800b0182145c34f80430416033a060c0a716fe029c34f8043018e030409e816b17a20d846949126827b1a7c4718042819f0bfc2ed84a1181502f606384951992010c053813d06a221d421c843700a2033c25080bc819f20ec70640bd91e63832053c0c7008a002c05e8cc90086029c06784a10a2e177c1058c0e819f002c28b85df0416266a053c0bd1992010c06080a7018e01140058691031e1284218897d214e033c4b6418f831e0b545db418f91e600f424a933302b6066416b8ab6817b031c06080bd092a0cb407b86d900860ccc15740c7808a002c92f80790b3e176428b925f00f2167c29885d9007a19cc2c781932666498c1668b60818303040c780c700161cb43f887b500f2167c0a6c14d214503060c780c7092a3fb47b49105065a111c06081970086194401a869f00a20d2c7064197892a1f1a0c7c49524be33243e38042827b313425089be818f1254063800b027a13f4339849f031e15442cf418f8ca2011424a800b007a1764298872d17aa380c3fb8193031e43740f4872a831f4ccc584413d892a10d4882888327120cb402192690d3d031e92f8cc91106010a05ec6510069010e02184a10399029e62384a11371011624a8045014e02f409e84990caa031c01a832d0db227aa063c4f1186902f60538045017a128427889b909e2002c32a86790fe21ed424e84a12146064c019820b130d02f602284f709e2302405e84a9018d02f610581cc814f011424a80bd027a13dc2788c09014e310a09ec4f517e102f60228495094212742789255017a029c105813c817b13c427b8994814f1e7498193890872065a022c4950ce6029c0c78993220a011405e849d189a0d5c27b8c0e817b04f41ab80bc808b00f424a8673014e063c4c99105065a3da4022843506c61a24347800b0ca204fc3f887b50aaa1574296819300661e740e3927b094220120c7c0a7092a063c3288035065a4414211418f814e07cc03c818e83e7125488284f7055e0d5c68840a7892a0824250865503e64414441832d06a230ec01a80a683e707cc1bf807908b107ce1bf81f2841312543e3807908ba1f740f9c68f00661d5c0c985310b1d071e347803d006a0f7c8238c50838b13fc7fe88e306c24f7425d823b086a1cea081c1a104f102d61598e990966) (ReplayFast.packedGroup 6 0x13c416887bd121e1414043c4b5234d021613582b10cde0c3418f40639eae26ec03e810f09e20b444d989c9099e1e9c39b8f2112b6018615883112665017e16b807e80bb167422f405b9382251c02d80ab133a13dc16b85e7203a1c6403f807a80b727040558947032a267432589c70a620b5c9b184f70b6e25fc4d884bb01ee238c196815f196a1bbc3dd809f0dce16ec7b44047808e016c3f8813f00ba017c0308085008e194493a85fb00b61d0c37e808e80bb011c01e80791135016e061872f0dc60214023867300b6017c02e811d075a0274075884b0b4e04840cc819f1bc2018c069814b05aa04aa031c1930e5e02743da808f008e016c0318215007a430c1fc832d168a0da2031c72f013a1e7c3da808505ee017c031888d010e177c449855d09aa0cb472688948243021417b80470ce640ac93b808f010a011c02f805d01a600cc0fb82d5024204c2095c1650255047608e8711010a011c02e806100a2064c0758865252a212a075c72f025d030e39780eb018504be0cb808481d703ac097805f0e5e0214030817500c6017c3cf8f310e5e0214030818d09fa05cc047412f8f3e023c02f8063023a14dc097819302823cc40a7886910e208f407282371f6d053e0c9872f0e22021402e806105a607ec123814e82831c44042805d00c221b416981fb048e214208ec11d0e5e1c44042805d028240940a7c08500be01843bb884a8283017c0c1409d810a017c030809c81d7011c042864901d6053c27981770282014443982d327ed050602f8711032605040c1c72f010a01840d1417780be1cbc042804700c20eb404e414f8e22011c4708051032605041d6886c8283021402e806105a64fc2075c76f03061cbc061c08500be01843bb8890811f023c023808505ee01040bb805f00c2021402382f701860102047c047010a0bdc020808f00be0184061c13f0fe21cbc0d8408f808e021417b8041011e1f3c642813e811f011c04282f70082030c1b4805f00c2023c0a0813f01d61fc20a0c047010a0bdc020853523ba06e4023800b00c6018476f87d91b75023e023808505ee010404786250c5a05043f8872f00f202140308ddd1135023e023808505ee0104061836900c601842e085fb011e04743f8813e823b021402f806101d71cbc04ec7771135023e2f88047010a0bdc020866d00b614d48ee90ad013a35fc8768349051e023c4a286188187018c0309132811f011c005806300c2390c6dd4085808e021403c808f0016030c08e91171101023e0428047011e01e40758085008e047408b83690ca6215208bc1cb0b2103ae042804701863d5c0a7813f008e045c042872d0ca6002c1b480eb0925053e023864900c2215442783ad00a2210c0c9814e823b021409f804681870214023808f827e00f2042c1170fe21ed43c387cd00f202147ab811d1f7e4f54023803d2672034c99981930392003434488d90bbe023c06188e511ce069c1b484350d950476397804700c2226c08e8881001a0ac49ea83091b69060e031805d0bbe3ed2042c7f10e5e011c0429333031d021602380850306063e01e8881023a226a0c1c05f00c20ac499c83091de235ba042c0470306226c042803c8307011c042803d023a2202042c1c905624ce402f80611de202148728d6e823b017c03082ca81870474023800d00b6017c03181c9056209ac99993390332064c472855706d214b43368647004e1c7c6b840278cda030c194802682ef04fc79e8fbe825f01440234117822e04741164117808e229c03c88b3007a177c00693351111011e0bb812f022e063c45584bd109a011c4338079037a2db445983690306480488041bd825e045c0c788ab008e219c2ee85e10bc622e44598217114d063e0978117008e219c16b805f00ba20ac06c84f502621b84372878902ee018c7328f311162406c6e488ac825f063c02382d502ee017c02e882502ca06f443091730e861b8c097812b09e213d40698871107221b20dec047031e20940b282d502ee017c02e82b30af617ac7ed886d092a21bc27a80d9085a1134736812e83471ddc432418f8346063c0b28820831f068c16a817700be01740c7812f025613c427a80d310a620e4428418f8dce1d240d1818f22e621120d1c2d500be01740308247034606f40ff868f025e1b9c3a48cb88347068c0b2819500f220d20d1c24705aa017403081fb037a05940d141bd8e261d1c65c41a3848e0b5402e806103f61c4c3a3818f01f6209a0c7d20b02ed04862788894808f01e40c781c1008e23dc08b81c111620b542f6811d02e637dc27f88cf038e237a023c18f00be018c02e81a30242011c16a81bd02e613fc470842f0da2059441a41bd85aa13c402f805d038e06cc374812f02e6059427f8830808f045c02f806300ba22cc02385df1e620cdc0de87a2824313c408b805f00c6017426a87a30ee605cc27f812111663414455412180be018c21884f100ba018416a81210da2059403e41a3834613c402f805d05aa07743d386e9025e05942f6811d1bee20ba0eec05f00c63cc42f6811d02e637dc27f88cc831f070402f806300ba01840ee87d50fa61ba439b87a503d201e40c784f11e6213542688505008e0b5430f9119025e176c6f288d4808f05dc08e81171156011c456418f8382045c02f8061031d07760bb81c103ba07a403c81de83d3)) (q (ReplayFast.packedGroup 6 0x14049f48bbf0aea26e20bcd3e916f505de07a8027035613ac091813f0fe21ed402a800d0be64fa43878177041604dc12d82ee82ef00cc2a78bd8826f009c9b68c3482470eb45bb80f5027e1fec3a581ef177615d44da40f5875a009c01e8b2316ee290409a8fdf1362315c08b85fb02464df40e980f5273a2f5453a81e10901048e17282650e621cdc642872710363ddc3f08495026e14142bb8c42822f2c8c7ef8c5705ca045c3f240f583a6175c2fd85b327363162047c2230c79009e0bc82d505a227dc59f802716fa03d404793d71ba22b62013c2d113ee05e45bb82d5167e225c09182d70d22194401e85a726724ccc0e4819302ee06647018f2b16f61c742968b790bda11e401382d90786173a0bcc2d502460eb40d082d1167e0fa45be412385ae048a0bbc13f0fe21ed42d8800b0326428c5bb83ad14e105d606c8c3c82d30ac40bc82d9267a17920abcc87049e178454e4135850600f40ab8b41050601045058fdf178614f409a8169176504d609a897a82d332fc5444157850601042f386130bf60b5417086570ffe420a0a7c0d91801052e031805482931e0c0664141859a4f6a035c8bf097605040a48a8b020e165c03581c1178105260318bc7174622fc25d8a11032a01bc07b832d0292179c13e41498b062e8c5e683451c4e14c437741418976052444180490b2e01ac5e041219276055c0904139832a16da097c65b05ca39c2095c64b0bc21c8a093c52f05ca099432c81ad0b3a175414487250e520e6c3e084690af9048602a80790519040e14d8bc481f725042ee89be81df005c27a8169089503ae2808ffa813f13c43e84083813e29d201ac0eb01de312c2fb88ef03420eb403d8035050a0f04041835d0fe615c201acc2b0c9a26bc01a8bb501de312c07583ad00f6086c58e82e1034203ec60690f903d6314207dc0ef189603ac47781a1075a076c03d810305ea1fca077c0ef0bbe1764606889918a103be01a8bb50c9603ec90580ef00f64ffc5b887ef190a0b3416e8ca11bd21f8c264811d82be13ac64040fb963a03ac2f9864b1f1231142d78b7081df04fc07740eb81d62ad403c8c4b0bc2192c01a8bb505a6482c51d8b1d032a091c07d82e1210a00748dc874303fa14142fd81d3023a16a40e693d9181a13cc1b08c2a823b1ed455a8035176a091c03c8c4b032a178416983e1272e155c606853b18a103ae03d807918962ad407593ff18d503ae51d8035176a29a45b84035827a00d204bc4c11cb500d603d8079189600f409f800d0fe21ed49998b710326428c6288899181a177c99a401780f22ea401a8bab012e2ebc2cc80eb0be60474572813f0fe21f340908193002e07040b98bad100217648c084891be9048604b8baf023a2b9409f87f10f6a01e45d4803517561664075852f0aae428c2ef8bad1fa22e5a08ec097175e01e45d482830079025e4ba8079175200d45d58a050b3a03ac2f98f7b174a070404b8ba715ca45c428381ad01c6369c9ae8d6481d701e453f8ba9006a2eac50291010f6639dc075805515ca175459d40eb80f203ac5d78a7f175200d45d5923b23fe2b92075cba914fe178401a8bab1f2e281201ac0791752051c5d78a050ca200d453f91ad00e62eb201ac147175e01e45d4803501cb015401e403583822e9c2f98147175e01e45d48a050b4e1cb43f78de90ca201cc3098bad0bf600d48e8832d24322e92041c34b0105011e023824a819b011c3644013808e004a063cc25154a07545af4055818e015468540c9a43a09fa063c2b3018726c467740b3a1f6031a054c5d90bfa02a204fc39d090102760668de0811f0adc9eb802e811718bc238408580f23812035c86b098a008467b806b245e3bbc083406b821e32c465d40638782018c7f6930310f24eec48188dd0b7e2282031c0b306a234f202dc5e70bc2440403d92d90c06074c90d8616809b01ac4d4864d00c61a1c2d8805b03da01f4026897f05ba2e24055883d27aa01e411689bb163e27044ce810f0366177c37987372732142428582c5058e09141268267081d01ae03186871976016a031c04d00fa016c03189a900a626cc2f989c700f23e244e089bb0c9617644ac4063938e01ac2ec806280d701ac326805b00fa01344bf82dd171220440af85f31f1226ec2178e9b036a1414243899c80d7016c27984ed133a1dd44dd405b80b6018e03c89c080b7018c4d4805b009a25fc055807d128e29a43a182dd01ce06542f0812709da01aa031c05b009a25fc055807d128e29a43a182dd00c6270432581950bc2049c70d806b811607f403d89bb138e074c29e80e480c7016c2818947009a25fc03e80ab108217d45f98357032606940ce8d2d01160fc406d806b138d016e026897f015601f44a38a690e86091c16e8b89133a178c02d89c126c613dc99b80c90c3a074c20690830272271a02dc99d009a25fc055807d128e29a43a1854901ce016c27989a8809b02ac031899d00f22704026807b03de251c02d819513524d8c04289c7030e124a042c07d128e0b3c2ef840d240635d2026c04d010a3c2c3a8408580f22704055859d00fa018c4ce894700b60b3c22f89a8809b01e44e08063133a02ac2ce85df032623943dc8063133a01e44e085df0c9601f427b804c80c726c42a88f571376018c671808f12b60214999408f99c626a4217807d021e) (ReplayFast.packedGroup 6 0x2cba047ca4d14d20704563406d83320f6a01acb3505ca2e1a016cd0100be02b402f802d028e00d2016ca0700da01e45d9852f0b3a00b454085e1011d00b650381ad00f22ecc2ce856b050600b42f880b319b237e2016c07917662e642ef806d0c96017c9058a0715ce1fa40d987e30f821acc3c480a3176e00b4332900f16da035424a80b512ee0ad400b402d806a00b413040a380be482c5738a07014600d42ea8b3c81ab0cdc19980171d320482056d20b15cd023e6e08a0680db01b427b8b9880db017c457808f00da0482047c5f109d605b2036c05f0722203202fcbb912ee017c328806c80bf02b427b8b990416023c02f40ad815a02f602a805e815b082c0198b99017a00f402080ad176502f609f87f10f6a321400681930c9222bc135865101022a041d68199013a067c5d985df1e56428c8379337006a2edc708852d055649ea047c4f71732082c02a406d8ce6005c24592630d623ddc00d87f100da01e45d9406d8f520704540405f80f2039402f89b1008219cc1388135009301240b2895680bf26c4028c13515d5012609a865115d60b54a088f6a806f192c3ca402f827e1fec3a5919d196500ae196833301ee0482013c05501d9007619a8120803701e4015802f0036007415b8e5b097e1c2c31c9086803b00ac0179233006e006c03c8027009201445208abb177612045918c31048e007432691b90bf64f640ab40518092006c028806d177a131c02f8a8280db01440248037003601b452f8b25087a017a036c0510092006c03684f515521c14619406d85c20144325801b005e00ac0958abd09722ac40938a7080a3192c02480370036009c5048d5713ca290c4e882e10bc23f5470787ff1489012601b801b005e00ac03c8027009218dc327903d02ae01b432580511412279405587c9037501460138079006e00bc024864f005618dc81e801b02ae01b40478b25177a2af45248050811f009c03c8037005e0124327802b0c6e40f400d815700da4e142ce808f15d22e6c54191fd035a01bc69990fb1a6d023e03c801b02ae00dc0478a5f17ba017a047c64b003600ac013870505c224fc047854c80db29045dd89b518ae2c8c60982e102ca06b40e18623077101260178e99005500de905802e803700dc017802b097217cc2608d4b04ba1ff400d8e44806f00bc919802a805f00dc0158049005e373c1058b1e809300dc03c8c5b0bb2177c62f8899183100be01b802f1782291c03c8c5b0056009c024823f00da2b041208249017a437460c40bd948e06540268903017a167430d861910b201ec34d860b0c12317c2de84950976357461b40bd80de291c0ca88ff0722035461b833701b2404c1f380bd0f7618ac37386ef02660ffc0b08149084d03560378a47032a23fc481839111c603dc9fa815f065a2f5c62f901307ce19d40b887bb07fe0ec4373842702661df406b80d5002501b601b802f03de2f02024c037005e2f040f7803700f2316c5238ac1032a192c0138dff08da306444c8b7d03aa317a017c037148e01e462d864b005600bc56081950b6e30640248b1f00da04aa017c03700da00dc03c8c5b0056291c017859d00f601cc62f85d90be6192c48180270c3609f411f8b1f1c1d00be01b804d006e00bc3a2857516f900be01b802f00db0b745be402f8f6e00dc0b282f700f2316c481802b004e0bf43a5802f24ee064c8518c5f0d0e041c01b807918b6009c58f81b3045a3062017c027006e059417e87411bd21d0c371874b0dae01e462d802b01a604140858495005e042413b81171892000c58f82bf036604cc60c806d0cc208b208bc65b08ca1a92084c26b01c21c043db8a471a16064c0cc819f039e428c0d48c5f263e46640f884c908ca3122017c0e105ee2ca415c890d01c614146248491070200ba015c055005603d63cb893a80a30b84095402b8c2226c402a812100f200ac5918bbb136a30c40b284a501b2042c8be91728057184408b80f5136201540908027005614444bc89a112aa0b84189812b137224fc3438df9132a079c05189b68057184408b80f5136204840288017066a12940c082b5177e1e2c3dc922b150617b401540518242184402a8051087a2c3c0b28335094a171a028c165004e0b8417e874b121a141430881210212125425280510366469c5ff4051a34e0142084c02705c20bf43a286d70c22042c08480d901c63dec6134117936201540908079148228245178d5713ca02ac0b28335094a0364829917281eb26c402a812100f2009c2d48b23177626d461882e102ca129406c919705f9014627a84f717fd00be303802e806f00dc2f880f523f6014207ac117027e1fec3a587f100aa00dc07a8027026e05dc0bc900b0092048c6ab417994e22a0c2ba893e82ef29045bb8abb14d22eea09bc11704d6015401b80f505624ce49998935182a1c2a08bc037007a04dc03c8b77036e045a09bc03d00f22902091c68f006e03d4328803d027e01543f8808f235a012444c8136806f048c019819301ea194401b863d0f9201e453a8f2b235a2f6438c8a48806f048c019819301ea192401381ab17aa145c01e85e70b2205dc52089d1144a14dc01b4177807a168403c8c56824703d403c815681eb03d409f87fb0e96048c0bb85df03de05e45ac8b9b0aea26520bcc0f502ee07bc09185d9027e1fec3a5850102f2))) (q (q (ReplayFast.packedGroup 6 0x6c0288fdf001e0162028c00f1c022c42021c041001617b401e86510d0e003c7c488d7003630e435889bc8083002c343889919ee00cc11a84e503c6019c32086351d0500f6039800a805f067c019400b80f2002a00fc4bb17f1002e05e803d003e00bc105803309ca002c02080c48017003c005820b158a29d428b4041805e007c1058033046a4d7c017801f041600cc11a80410e42046a020c02f003e082c01984e5046a0f2404c8114807b00bc0078bd0803f00bc0078bd10082007c005800f0a2e00f42404041803e00bc0058aad0e5a1fc43c3800f01f6129c3ef801b007b0f9405e401f805e003c0208bd1008600f400f80688087010c00592a3001e01442404041805e002c021800f016e19dc3f787910082268c5c78aad18522c443768517003601467ab84588083002c0078043016e19dc3f887870016003c27a804105ae145c07d85dd20363132020cab320362502012c0bd020e00941058277006500be01781ef008100be0f785f31f12014405e80331f12006c328800f041600bc02cc07516c900be7c4801b0ca2003c01780170d6225ea028c00f16fe006c0058015032602f40368a750a2e014402c406d8e5a1fbc6f487f70e06003c0e8823f011217ec8958f6723a2141404380a680a3003c028810280d30144313405983ca2e0201ecb810bba29ca00ac01500f200f2028c2cd005e175c02c403d801e282c05582d502ca04d44f3800d194227e200ac0ab001e01e4328801509fe13e451886b10035005603c800f017a4fa40058a4b0e5a1fc4642801503de274a00ac5dd001e192416b808126da289c1058a30801f0054007805100fa19043228437086a00cc01e85ed033201a4049403d817e00f4006813f0fe21ed400780330326428c642805100fa10d400d806d0c9233ac759407d807a014403685df001a04fc3f887b5017a003c019819308761572034c069013901b601e800d001e00cc0c9813f0fe21ed48518051002a01b40f785f327e62e82036c06d0d0e014465d801480db0bdc020800f002a01b45ae85f3005d01b6112872d0fe21ed4007814c80a300f400a80bf00a201b42ef813f190a19240e0801b11da4c2a036c0bf00a2005c00a85f3001e00bc5ab4051802a003c05f806d001a04fc3f887b50326014432888cb0ca200542f981c1003600bc03ac6b100f901b6019800f807a00542fc80bd1132003c1a0806d015a083a036c20b04d6254413f400f807a0054006813f0fe21ed400790a3032640e419688990bf24ccc3b18f89079d003e00a81c1017a0054105803d113202cc03680750122006c05e813f0fde37a43f88787002a0cb400780b500864ccc86080ef185a2be45b4406d9132005405e820b007a02cc03685f904ae02d470f40bf83de005205ac015033e064c05e813f0ff61d2c3f887870f6a0034196800f0ab21574021862b0d1e07bc22589a716d215d45d640b3802a17e407540ad8bf22514103921707e61a6430b916506522b5a007c00f01be0442048cf0b1a75005600a803d0a92007e05e933326720724158934b09ca08d40d38019003e141410182d903220aa2033c5e711324f54049405f83264cca014c4e10035006615883611b6d005601e85890a9202f402f8015041612ec00c803321ca064c0c280670bbe00a2033c13f0fe21ed400686490aba0cb4882809f003500a62a485d70bc231ec56285d114d617ec014405f816600f409f87fb0e961fc42c4805f0122178403380e709ea27d402cc00d00b1024601e80b300be00342c480910d1e13d4536805985ba0162048c05f017a04fc3f885890c921f442ef85d90bae04fc3fd874b012202b453b4091812229b453583e5016a29ba048c5d7005d017e13580bd027e1fc400686730c92005c27a809114ce055499b8a7d09060f9402f80b5918a394a048c00d0b120242059c03d001a16242a4801b09e202cc05a86270a2d02d6278813f0fe2162432480e7013e175c2ec802f14ed02ce343801b007a00342c484f10166145c1168c7a8167006c278803d027e1fc42c480e70356177c00d84f10356175c343802f045a29aa056c029236632ca04aca9908561f7c214408f886211bc74680951bb5005605e84bb0416056c00a81a7006501666368517023a429a028c5df091d013e01e8050808b013c02c801b149a01145e389b1170613c4168810f096a0184597865d05ca09949b087310e6a1c9c37385d5051604b403d80e1187a0e0424885051469013e02c8b83008a2f1c4a1808f165e4ce415881c90036043c7788d73245e013a047cb8304ca0b9402c8c4f003640040264059811e313c02c8b2f1f12175c4e08b8305a2400c0c48c3c80b31a240228bc726720ac499980ad00f613e44ee82a913de128c9e384e3269a0dd402c40ad808a2f1c0e4933305624ce4135868912163e2427c80bf02fe4d2c06883f71bf217b40eb408f808a2f1c1f289b080630a0c018807a808b023c00d82f7009a05945c19131008a05d43834045811e006c27882f7170644c40228c730e0d028e39b8f10811f0bdc5c191310146313c32d82d50382023c5268ac70e86091c2c390830a0a17ec0568435187a1bec66b8e1519a902b604787430e5e1d2c56382d509c6043494d92e10dbe2cbc632862300aa3e042bc8cd70d29028e5c181c1158e4b74086808f0e861cbc1f2929b00aa) (ReplayFast.packedGroup 6 0x29407180751ad2141c04d852281db14a4070c0e10a3a26c404b809d01da0c3c11f80d90a0202dc00a807903de01143608a0f010103b6070851b0a3a034c0ae80ed1cd5038628280d9013a26c404b80d326720224026801f007e1a742eb80e105b2014416880fb0196027c0878f21121e1cdc7a340fb80a2099407186ae8117022c35740eda67223ea070c9b1012e027406c80ed01c20b4402840ed9362025c04e830f0a3e05ac0699339009a036403a80ed1e16222c13f8ecb1a9203fc69781251ac103b64d88097013a036406993390112014413280750fe9038606980e1060e03ae188828081c3036406989b1012e027499c803f0d3a175c282804d003e0224028807501c2099435780fd1979038603a920881b326c404b808e80ef3dd4089403f807e034c593888b0dba31c201fc0d303de4ce4593803f19161cf403b8eb9061d034620a80a8813b034c01dc9b111c6071401d83070c3100a604e802881830ebc38d807a81770e4420f40ab87220342054c4c50795006e1e2801a813f143c00d409d89f6006a04dc4f900350266344801a807318cc01c4019803226c204ac59d0151018e3b88062807300e4153409389e6125a047c0d90099007e04d809909ee02b407d8093011e1a4c00f804d016a400c04a401f886a1a2402a86cb003d026e049820b09d602ea04cc09301360bc404c409b8136023c04984af01f627ec64a409b8126086421984af06ae16341a583e301f5023e049808f01f6152c03c84f7011e0254022809301f601ec34580ad0086049c05a805527ea2a5a047c09300f613ac347865900f2011404c85f100f6026c2829189041604842cd86a110261ed4244808f0b29026e21a820b0242166c293872121c63e041d78e59000a40c42fe8346813313c400d409589ee0192049c0e11eae03b2047c327000901d604482e500a1001e003877f050d01a6880807a80a712d44c1888f1da9003e3048612801b02d402180c100c9001603a801b001e027403482dd001a00142788d8700a6024a03ac1c1001b01d40478495012a0014105800f013a01540068099028a479a04ac09500e9023e03a808f012b02ac27b800f013a0b4c03c804503661c5c1a7800c811f0254002800f0416260c0af808f01260b6c0df4095801e027403a800500f212ec2578045009a024c0b2808f015627f43a18cb90019023e03c80450c960484075800f013a01d4169800507a2023c00d8069035e026a047c65b09e2027c28387eb22921e4c7a98e6505c6023a002c095000a045204dc0550131025604a800500e9025604d800f013a1bec3a1800f012a027208bc2471eda0132002c0050223070400d4005800a044408ac07901d50446007809d000a01d4169809b09da19343e88743012b00345348068800b0014034403182ca0132002c1ed0136043c0188085000a04641164005813607b401880850a0213b4007809d05ba361c0498055247e003c04e82dd02be00143834031821e003c04e82dd059a13b432680950de61bec3f5850b0a121d0c7838777058a05f47078c9b254100260048030808b0024022410d8012052a035c00900d502160048084818f002406340638012018a02dc00900b50136004804c80af002402b40058012001203dc00900f5042e00487388213002471a410780120cc2082c0090cf9040e00485cc8203002470240fb8012373a07bc0091a8d03be004887a81db002458f40eb80123352073c0091695039600482e681c3002468340df8012335a06bc0092525035600488ea81a3002425540cb801230ba062c009164102fe0048b74817b00245a340b78012301a05ac009161502ce0048aa4815b002460840ab80123092053c009174502760048bcc81370024620409980122cd204ac0091221024e0048c5481230024578408980122c5a043c00910bd020e004885a81030024557407d80122a2a03ac009159901b6004887880d300245c3406580122d7a030c00914f101660048ade80a300245b5404f80122992024c00913fd010e0048a2c8083002455c403d801228fa01ac00913b100ce0048a10805f00244f64015801228da007c1ef00f200245298b87159a0114007807b22021ecc73b85d500c22cd2007c00f26660724158826b0cda0a9a007c009170e2cd4132804d13622b34167800f18aa04bc392872f0f0e3c8480d810f18822a5c00d400f801200d459a8b87169212d44fd8c41003628d428287e6801b0024529400b886a006a004c015008605a40058687008632ec0e080bd008200cc0cc801504d600bc1d6800d001e002413b803d096a07c4320854318ea3b441398111106e019201ec00b0bce005402180410066003409f87f10f0e0eb43438cbb0382006c007808316fe06ac2cf820f0bce00cc0078205040e185c2fd85cb007a05ec86083d7029e265a01ec00f28263d9a004c0430382006c01e80410066002c2f384530d0e32ec0cc801504d600bc1d6813f0fe21e1c0078e8b0012034c0f88951108e167c1b38093054a05ec103809b18020f1c6a040238046062c27240438016179c0208015027e1fc43c38687001e01e49f493d511ae13ac00d8bd1012a06aa004c0cb0012056463740419132002a012d33326724d2c154401580f2005400780430b42009409a8049009d00960208feb004a010402881010015014602180150ca2)) (q (ReplayFast.packedGroup 6 0xe41164001802e07bc03c933309ca072487293391cd206140338005001a4d2c000804b02e208d400c802505b2017c007804506ce004c02080bf015a075419b8dae8027001403c8045002e00fc2168093085a01e402280050a621b0400b89b1001a07bc1b391e50166031c0328daf1b62196c6d98339065e0ffc05d877d002609a40518630801f005c4d8807903de0354065800f01124ccc99c81c90046439411a8e690032061403380ef1b66336c11680b706ce47946d783d31b61003e00a801703de02040048073000a0144057804c801b005c4d881ef056201340068081002a022400780cb00a2007603c8045015e16d4002872500e61ed4034400f80f20114044801703de020401a805100f6440405c85d4801b011c00b804d03de00fc00e8073000a014c007800d00b61a6c03680ad016602bc032406d80f20114279833700ba038c24d8fef089e1e3c28286db22c6149a02ec03d008202fc0ca807680b701e40228017007e016c34e8613013617ec036833700b901b6022853103f21e2c3e585b90766017602480ac801b01cc34b809905de186c0068a7a801f005c2f8822d21ba003c1808f0b12a5014e00b801d00e6001403c8045007e0ac40f7804f020a2c3437580b50be208b41fe86b6803b01e40228017007e013415881ef00f614bc00e804f005e0314586859d220213643dd80b50f1a01747f7401d83de01ec03c8045007e007401e8041220203a43dd80050f1a018c44c81f9066e02b200ec079008a00fc02682b103de10b40248063000a0074132832b0b69012624d853f0dd9011e00b81ef13620ac401a84b500f202343f38007249d00d625a807924321f740678d0e803b016403080e90091006e326842d0cb61aa200bc05b003600d402286c1002e014400f80f710061e34023832d003a0cdc032808f022205ec24a87630a02469c68f841500a638b2023c05b10061e34028808f03f2044200bc01b006a1b04023806d01ee016c00f87d10e8601c4041801680e3256408788030f1a1b9c02a8035008a07b4217808f04ea07e409481310b16057c050833900e2125435d8799015605944c180a680db006c01a804701ee1b0402d801f0fa21d0c2d780830121011e088801a806b160401a855100a900d60d090f90be601b200dc03500f21b0400d80e700b601e4022801f20161d0c02381170215011e00f8031102100d600d806100f21b0402d801f0062050200dc04700fa00d407380bd003600140ea801f036e08aa02ec4ed0115006e00b803500b602f403e803301ce007c00d807f00f5006e38d83af0036043c04b403580b600d400f80e700f20114360805d00ea029c03e83370023065403f81530182004203ac05b01ce007c03c86c10fa21d0c01a804500ea0184041c575009901d634a87170fa21d0c53480752049017605b80810272005a023c079008900d600a864d00b600cc01a82d3008613cc3e8881301060424024810b02824e640b38163048601e402283370d4e054c1ff8047019a1eac3c188d100aa041c01784610fc216bc286405b80b6017403c80de80db066c0d081d9159d018e04d93e880bb07bc02d8079010a01140b9807300b9016e03c80450bb222640024057910a09fa010c05b0a620012008c0b10009000e0088321000603d2008c063002201b40088003070237f4010827f046a3082008c32100420394190807b0042000c04380570466011427f93e9000a025401a80110091021e190801f008a01ec297820b0042037c273821880db12c400184330471000e001806d0ee20152036c10d000719bc001843304d6027c06e80a901924ccc0228003086619bc04f80dd0152039c21980030cde09ac04f805501ba036c06484b10152082c06f806d000a021c06b829d0702159486f809901a203c4685406d8866000c337809f01ba02a400f80db04d61a1c036929c81af01ec325801f0fd61efc3f187b700ba44241968e51006a381c0244087a796040a036ca8f10c601ec043807f00d903266608277007102a60fa8cc107e9027e3378003086609ac02a921f091a1a6406440978c9a025a02ec07b0c9613ac34d80f7013e177c054805d021619648c48f00813f026c04f84ff0a0202dc05382dd011e01340b287068153177c32584ff002e035c052c1c30099027e03d85010092167407b806508be13fc028409789da44f2006c4170151001e67b89b1012e01141c0807b0a5e0de404f8419007e096478583a71daa216430c8e6b1c7a17ec56b8c7f1116001c3bf800c813b4fa4002408b813208b203ac06100de019201fc09d01a600fc4d88097003e036402693390112029425a80cb01c6022c070852101f21a742eb805100ea0b442da8c93275103864d88097013a0364069933900ea022c4d88097013a036405284b50196125407080d326720224026801f0a4e026c2838d7b023e198a045c9b1012e027406c80d32672022405280e1002a0b64075804d096a032c07184950a4e026c283808a81d74ce404b83031dae09ec00487f91d6e33c2052c0e11362025c04e80d901a6029407d80ed019603f418180ea81fb0b6404b85250136230c02840eda4a603b207dc0a501c2034c99c815901e609bc076c27b060614a2052c0e101a64ce407680a50ed6494c7c740a581da034c04e89b1012e0364075830701c24ce4044804d0196) (q (ReplayFast.packedGroup 4 0x2004d2310001001e8cf8000800b3c4c09e8000800704ec000c0790012003406180450c960014000801f01ee000c408815f11c5000e022864b001a001407b8009003e1fac73280070002000c0078507099a13fc04e400980120004080856f01bd001e00380090222037a003c1110002002c00680c3001201143258005003e039c34a874b0dd24f7447180d3000e057c16e806119720424099400f801a002416e8064801b00040028009001e0034002800100d602f2007c00500fa011400480a70bbe0004325801f01ce00cc01580108007000400182dd017d003602a82ed02de32ea003c00d01be0014073801f008a192c00080030fd21dcc007802d014e196c8a4806f1e0a14140158007075e050a007c01f008a00c401b400d81be0014022864b00fa029405940098002082c0018026800f002c01440058002393c01d4001801a005c0f78001136212d403c870b04de09ac34680070a52494c0b580f28003003403c8045002e00fc0f7800f0002013400f870b0c7e098c1168013066e0054002806300e60024024803c802b0a0c91b853100ba126c73c4013815a010c059801d00c90006006800f00f2011400b803f03de0004027802f018a041402c82cf009a007c3858fef04c61e2c3c287b90e26008400d4001801a005c999826b0002) (ReplayFast.packedGroup 0 0x180050002186c31c8f3900ad001634d80070012054400240018cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32471 : (runProg 6 (evenMask 217) (s32471,get4 s32471 0) p32471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h104 h112 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1101,(R Z5115 u84 84),Z1101,Z1101⟩,⟨(R u7 Z1984 7),Z5711,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z310 7),Z4347,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5238,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2232,Z6112,Z2232,Z2232⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z553,Z4643,Z553,Z553⟩,⟨Z1637,Z5454,Z1637,Z1637⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6644,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3510⟩,⟨⟨(R u65 Z843 65),(R Z4838 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,(R Z5573 u93 93),Z1799,Z1799⟩,⟨Z2652,(R Z7512 u28 28),Z2652,Z2652⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3979 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R Z5136 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),Z5743,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z336 7),(R Z4408 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z5263,Z1386,Z1386⟩,⟨Z2252,Z6244,Z2252,Z2252⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z654 14),(R (R Z4757 u76 76) u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1695 65),Z5479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2493 112),Z6894,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3551⟩,⟨⟨(R u90 Z908 90),(R Z4860 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1830,Z5604,Z1830,Z1830⟩,⟨Z2675,Z7601,Z2675,Z2675⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4044 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,(R Z5166 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),Z4469,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5290,Z1464,Z1464⟩,⟨(R u112 Z2285 112),Z6324,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3384⟩,⟨⟨(R u7 Z719 7),(R Z4778 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,(R Z5515 u93 93),Z1739,Z1739⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3614⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z4892 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨(R Z2745 u61 61),(R Z7728 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4195,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),Z5216,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,(R u57 Z3033 57)⟩,⟨⟨Z493,Z4567,Z493,Z493⟩,⟨(R u63 Z1560 63),Z5431,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,Z3451⟩,⟨⟨(R u14 Z759 14),(R (R Z4815 u76 76) u93 93),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1760,(R Z5542 u93 93),Z1760,Z1760⟩,⟨(R (R Z2607 u116 116) u122 122),Z7179,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3651⟩,⟨⟨Z1056,(R Z5091 u84 84),Z1056,Z1056⟩,⟨Z1942,Z5667,Z1942,Z1942⟩,(R u62 Z2790 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R Z5119 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5717,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 Z318 71),(R Z4371 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),Z5243,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2236,Z6156,Z2236,Z2236⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4687,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1653 u94 94),Z5460,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 Z2415 63),(R Z6668 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3521⟩,⟨⟨(R u65 Z851 65),(R Z4843 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),Z5587,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2658,(R Z7562 u116 116),Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u76 76) u93 93),Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z5143 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5755,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),Z4428,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨Z2262,Z6260,Z2262,Z2262⟩,Z3321⟩,⟨⟨(R u14 Z667 14),(R (R Z4762 u76 76) u84 84),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u65 Z1703 65),Z5486,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),Z6898,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3577⟩,⟨⟨Z917,(R Z4866 u76 76),Z917,Z917⟩,⟨(R u68 Z1853 68),Z5611,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2682,Z7634,Z2682,Z2682⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4133 u84 84) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,(R Z5178 u84 84),Z1194,Z1194⟩,⟨Z2151,Z5794,Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4495,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),Z5303,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2299,Z6368,Z2299,Z2299⟩,Z3390⟩,⟨⟨(R u7 Z725 7),(R (R Z4799 u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R Z5521 u93 93),Z1744,Z1744⟩,⟨Z2560,Z7005,Z2560,Z2560⟩,Z3618⟩,⟨⟨Z977,(R Z5058 u84 84),Z977,Z977⟩,⟨Z1920,Z5643,Z1920,Z1920⟩,⟨Z2758,(R Z7742 u28 28),Z2758,Z2758⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1254 57),(R Z5223 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2200,Z5918,Z2200,Z2200⟩,(R u121 Z3048 121)⟩,⟨⟨Z517,Z4583,Z517,Z517⟩,⟨Z1585,Z5435,Z1585,Z1585⟩,⟨Z2347,(R Z6533 u28 28),Z2347,Z2347⟩,Z3458⟩,⟨⟨(R Z783 u48 48),(R (R Z4820 u76 76) u93 93),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1764,(R Z5547 u93 93),Z1764,Z1764⟩,⟨(R (R Z2612 u116 116) u122 122),Z7262,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3668⟩,⟨⟨(R Z1074 u93 93),(R Z5097 u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1956,Z5674,Z1956,Z1956⟩,(R u126 Z2803 126),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1127 u94 94),(R Z5125 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z5723,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z324 71),(R Z4383 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨Z2240,(R Z6196 u28 28),Z2240,Z2240⟩,(R u62 Z3192 62)⟩,⟨⟨Z615,Z4713,Z615,Z615⟩,⟨(R (R Z1658 u94 94) u128 128),Z5467,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u112 Z2429 112),Z6886,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3528⟩,⟨⟨Z859,(R Z4849 u76 76),Z859,Z859⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R Z2662 u116 116),(R Z7589 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4011 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z5762,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z363 71),Z4439,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1421 90),Z5277,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2270,Z6284,Z2270,Z2270⟩,Z3337⟩,⟨⟨(R u14 Z677 14),(R Z4769 u76 76),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1723,Z5499,Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6920,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3593⟩,⟨⟨Z940,(R Z4872 u76 76),Z940,Z940⟩,⟨Z1877,Z5617,Z1877,Z1877⟩,⟨Z2719,(R Z7646 u28 28),Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4151 u84 84),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1205 u56 56),(R Z5185 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2161,Z5807,Z2161,Z2161⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5419 u93 93),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R Z2319 u61 61),(R Z6412 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3427⟩,⟨⟨(R u71 Z740 71),(R Z4803 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1752,(R Z5526 u93 93),Z1752,Z1752⟩,⟨Z2572,Z7084,Z2572,Z2572⟩,Z3633⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5065 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨Z2767,(R (R Z7754 u28 28) u104 104),Z2767,Z2767⟩,Z3806⟩⟩,⟨⟨⟨Z270,Z4223,Z270,Z270⟩,⟨(R u121 Z1276 121),(R Z5227 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6040,Z2212,Z2212⟩,(R Z3069 u127 127)⟩,⟨⟨Z538,Z4607,Z538,Z538⟩,⟨(R (R Z1603 u93 93) u127 127),Z5441,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6576,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3498⟩,⟨⟨Z811,(R Z4826 u76 76),Z811,Z811⟩,⟨Z1787,(R Z5554 u93 93),Z1787,Z1787⟩,⟨Z2623,(R Z7356 u28 28),Z2623,Z2623⟩,Z3674⟩,⟨⟨Z1079,(R (R Z5103 u84 84) u93 93),Z1079,Z1079⟩,⟨(R Z1971 u104 104),Z5681,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u120 Z2812 120) 126),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z5130 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4397 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,Z5258,Z1376,Z1376⟩,⟨Z2245,Z6212,Z2245,Z2245⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4753 u76 76) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u127 127),Z6890,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3545⟩,⟨⟨(R u90 Z895 90),(R Z4854 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1823,Z5599,Z1823,Z1823⟩,⟨Z2668,(R Z7593 u28 28),Z2668,Z2668⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4031 u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1172 71),(R Z5157 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,Z4455,Z387,Z387⟩,⟨(R (R Z1445 u76 76) u84 84),Z5283,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2276,Z6300,Z2276,Z2276⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R Z4773 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5510 u93 93),Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩,⟨⟨Z961,(R Z4879 u76 76),Z961,Z961⟩,⟨Z1895,Z5623,Z1895,Z1895⟩,⟨(R Z2740 u61 61),Z7659,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4176 u84 84),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R u120 Z1217 120),Z5210,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2185 u122 122),Z5824,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u14 Z453 14),Z4539,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1553,(R Z5423 u93 93),Z1553,Z1553⟩,⟨Z2325,(R Z6444 u116 116),Z2325,Z2325⟩,Z3437⟩,⟨⟨(R u71 Z748 71),(R Z4809 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5534 u93 93),Z1756,Z1756⟩,⟨Z2584,Z7146,Z2584,Z2584⟩,Z3644⟩,⟨⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨Z1931,Z5661,Z1931,Z1931⟩,(R u62 Z2777 62),Z3818⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4248,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5233 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2222,Z6068,Z2222,Z2222⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4628,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1614,Z5446,Z1614,Z1614⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6592,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3505⟩,⟨⟨(R u1 Z825 1),(R Z4830 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1793,(R Z5561 u93 93),Z1793,Z1793⟩,⟨Z2634,(R Z7413 u28 28),Z2634,Z2634⟩,Z3689⟩,⟨⟨Z1088,(R (R Z5109 u84 84) u93 93),Z1088,Z1088⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,(R u126 Z2818 126),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1102,(R Z5116 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1986 7),Z5712,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u7 Z315 7),Z4351,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z559,Z4644,Z559,Z559⟩,⟨Z1638,Z5455,Z1638,Z1638⟩,⟨(R u126 Z2391 126),(R Z6656 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R u65 Z845 65),(R Z4839 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5575 u93 93),Z1805,Z1805⟩,⟨Z2655,(R Z7520 u116 116),Z2655,Z2655⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3980 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5138 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z5745,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z337 7),(R Z4415 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,Z5264,Z1387,Z1387⟩,⟨Z2256,Z6248,Z2256,Z2256⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z656 14),(R (R Z4758 u76 76) u84 84),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6895,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3572⟩,⟨⟨Z909,(R Z4862 u76 76),Z909,Z909⟩,⟨Z1835,Z5606,Z1835,Z1835⟩,⟨Z2676,(R Z7603 u116 116),Z2676,Z2676⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z5167 u84 84),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z5790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z421 65),Z4471,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u61 61),Z5298,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2292 u76 76),Z6328,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R Z4779 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,(R Z5516 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2550 121),(R Z6995 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3615⟩,⟨⟨(R Z969 u67 67),(R Z4894 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1903,Z5638,Z1903,Z1903⟩,⟨Z2751,(R Z7733 u28 28),Z2751,Z2751⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4197 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z5218,Z1235,Z1235⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,(R u57 Z3034 57)⟩,⟨⟨Z503,Z4568,Z503,Z503⟩,⟨(R u63 Z1562 63),Z5432,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2344,(R Z6476 u104 104),Z2344,Z2344⟩,Z3452⟩,⟨⟨(R u14 Z761 14),(R (R Z4816 u76 76) u93 93),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1761,(R Z5543 u93 93),Z1761,Z1761⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7217 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3661⟩,⟨⟨(R Z1070 u93 93),(R Z5092 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,(R u62 Z2792 62),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1123 u94 94),(R Z5121 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z5719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z320 71),(R Z4372 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5245,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2237,Z6172,Z2237,Z2237⟩,(R u62 Z3189 62)⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4688,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5462,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2417 63),Z6692,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3522⟩,⟨⟨(R u65 Z853 65),(R Z4844 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u67 67),Z5588,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2659,(R Z7568 u28 28),Z2659,Z2659⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3999 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5144 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),Z4431,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z5271,Z1391,Z1391⟩,⟨(R Z2267 u48 48),Z6268,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3326⟩,⟨⟨(R u14 Z673 14),(R (R Z4763 u76 76) u84 84),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R Z6899 u116 116),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3579⟩,⟨⟨Z919,(R Z4868 u76 76),Z919,Z919⟩,⟨(R u68 Z1859 68),Z5612,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2686,(R Z7641 u116 116),Z2686,Z2686⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4135 u84 84) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1196,(R Z5179 u84 84),Z1196,Z1196⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4500,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u61 61),Z5305,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,Z3422⟩,⟨⟨(R u71 Z733 71),(R Z4800 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R Z5522 u93 93),Z1746,Z1746⟩,⟨Z2561,(R Z7022 u104 104),Z2561,Z2561⟩,Z3619⟩,⟨⟨Z983,(R (R Z5059 u84 84) u93 93),Z983,Z983⟩,⟨Z1921,Z5645,Z1921,Z1921⟩,⟨Z2761,(R (R Z7743 u28 28) u104 104),Z2761,Z2761⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4212,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5224 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,Z6029,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z518,Z4584,Z518,Z518⟩,⟨(R Z1600 u93 93),Z5437,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2348,(R Z6536 u28 28),Z2348,Z2348⟩,Z3469⟩,⟨⟨(R u112 Z794 112),(R (R Z4821 u76 76) u93 93),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1765,(R Z5549 u93 93),Z1765,Z1765⟩,⟨Z2613,(R Z7288 u116 116),Z2613,Z2613⟩,Z3670⟩,⟨⟨(R Z1075 u93 93),(R Z5098 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,(R u126 Z2806 126),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1128 u94 94),(R Z5127 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z5726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z4387 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,Z5252,Z1372,Z1372⟩,⟨Z2241,Z6197,Z2241,Z2241⟩,(R u62 Z3193 62)⟩,⟨⟨Z625,Z4715,Z625,Z625⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u112 Z2432 112),Z6887,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩,⟨⟨Z864,(R Z4850 u76 76),Z864,Z864⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R Z2663 u116 116),(R Z7590 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z5763,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4447,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u90 Z1424 90),Z5279,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2271,(R Z6288 u116 116),Z2271,Z2271⟩,Z3339⟩,⟨⟨(R u14 Z678 14),(R (R Z4770 u76 76) u93 93),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1724,Z5501,Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z6957 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3594⟩,⟨⟨Z942,(R Z4874 u76 76),Z942,Z942⟩,⟨Z1879,Z5619,Z1879,Z1879⟩,⟨Z2723,(R (R Z7647 u28 28) u104 104),Z2723,Z2723⟩,Z3775⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4159 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1206 u56 56),(R Z5188 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2162,Z5809,Z2162,Z2162⟩,(R u57 Z3020 57)⟩,⟨⟨Z440,Z4529,Z440,Z440⟩,⟨(R u62 Z1515 62),(R Z5420 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2320 u61 61),Z6416,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3428⟩,⟨⟨(R u71 Z742 71),(R Z4804 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1753,(R Z5528 u93 93),Z1753,Z1753⟩,⟨Z2576,(R Z7097 u28 28),Z2576,Z2576⟩,Z3635⟩,⟨⟨Z1023,(R Z5067 u84 84),Z1023,Z1023⟩,⟨Z1925,Z5655,Z1925,Z1925⟩,⟨Z2770,(R (R Z7764 u28 28) u116 116),Z2770,Z2770⟩,Z3808⟩⟩,⟨⟨⟨Z285,Z4231,Z285,Z285⟩,⟨(R u121 Z1277 121),(R Z5229 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6044,Z2216,Z2216⟩,Z3071⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4608,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),Z5443,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2365 62),Z6580,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3500⟩,⟨⟨(R u1 Z814 1),(R Z4827 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5555 u93 93),Z1788,Z1788⟩,⟨Z2629,(R Z7359 u28 28),Z2629,Z2629⟩,Z3675⟩,⟨⟨Z1082,(R (R Z5104 u84 84) u93 93),Z1082,Z1082⟩,⟨(R Z1972 u104 104),Z5685,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u120 Z2813 120) 126),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z5132 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5738,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4399 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5259,Z1381,Z1381⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),Z5475,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2481 112),(R Z6891 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3547⟩,⟨⟨Z897,(R Z4855 u76 76),Z897,Z897⟩,⟨Z1824,Z5600,Z1824,Z1824⟩,⟨Z2669,(R Z7594 u28 28),Z2669,Z2669⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4036 u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1174 71),(R Z5160 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z5775,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z389 1),Z4456,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1450,Z5286,Z1450,Z1450⟩,⟨(R u112 Z2279 112),Z6304,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R Z4774 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5511 u93 93),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z6980 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z4881 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨(R Z2741 u61 61),(R Z7676 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3782⟩⟩,⟨⟨⟨Z194,(R Z4181 u84 84),Z194,Z194⟩,⟨(R u120 Z1223 120),Z5211,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2186 u122 122),Z5826,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u90 Z476 90),Z4547,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1554,(R Z5425 u93 93),Z1554,Z1554⟩,⟨Z2332,(R Z6456 u28 28),Z2332,Z2332⟩,Z3439⟩,⟨⟨(R u71 Z749 71),(R Z4811 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5536 u93 93),Z1757,Z1757⟩,⟨Z2585,(R Z7147 u104 104),Z2585,Z2585⟩,Z3645⟩,⟨⟨Z1047,(R (R Z5088 u84 84) u93 93),Z1047,Z1047⟩,⟨Z1936,Z5663,Z1936,Z1936⟩,(R u62 Z2780 62),Z3823⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z4316 u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5235,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2223,(R Z6084 u104 104),Z2223,Z2223⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R Z545 u67 67),Z4631,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5448,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6596 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3506⟩,⟨⟨(R u1 Z827 1),(R Z4832 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1794,(R Z5562 u93 93),Z1794,Z1794⟩,⟨Z2635,Z7458,Z2635,Z2635⟩,Z3690⟩,⟨⟨Z1097,(R (R Z5110 u84 84) u93 93),Z1097,Z1097⟩,⟨(R Z1976 u104 104),Z5700,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2825,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,(R Z5117 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z316 7),Z4356,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z5241,Z1358,Z1358⟩,⟨Z2234,(R Z6132 u28 28),Z2234,Z2234⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z567 u4 4) u28 28),Z4675,(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1640,Z5456,Z1640,Z1640⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,Z3515⟩,⟨⟨(R u65 Z847 65),(R Z4840 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z5579 u93 93),Z1808,Z1808⟩,⟨Z2656,(R Z7522 u28 28),Z2656,Z2656⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3983 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5140 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5748,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),(R Z4416 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨Z2257,Z6252,Z2257,Z2257⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z657 14),(R (R Z4759 u76 76) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1700 65),Z5483,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6896 u104 104),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3574⟩,⟨⟨(R u90 Z910 90),(R Z4863 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z5608,Z1846,Z1846⟩,⟨Z2680,(R Z7628 u116 116),Z2680,Z2680⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R Z5168 u84 84),Z1187,Z1187⟩,⟨Z2136,Z5791,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),Z4472,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u61 61),Z5299,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2295,(R Z6332 u104 104),Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u7 Z722 7),(R Z4780 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z5517 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3616⟩,⟨⟨Z971,(R Z4896 u76 76),Z971,Z971⟩,⟨Z1905,Z5639,Z1905,Z1905⟩,⟨Z2755,(R Z7737 u28 28),Z2755,Z2755⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,(R u121 Z3046 121)⟩,⟨⟨Z514,Z4571,Z514,Z514⟩,⟨(R u63 Z1566 63),Z5433,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,Z3454⟩,⟨⟨(R u14 Z770 14),(R (R Z4817 u76 76) u93 93),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1762,(R Z5545 u93 93),Z1762,Z1762⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7225 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3663⟩,⟨⟨Z1072,(R Z5094 u84 84),Z1072,Z1072⟩,⟨Z1949,Z5670,Z1949,Z1949⟩,(R Z2795 u56 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1124 u94 94),(R Z5122 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z5720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2863⟩,⟨⟨(R u71 Z321 71),(R Z4379 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),Z5247,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2238,Z6176,Z2238,Z2238⟩,(R u62 Z3190 62)⟩,⟨⟨Z599,Z4695,Z599,Z599⟩,⟨(R (R Z1655 u94 94) u128 128),Z5464,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2423 u48 48),Z6884,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3525⟩,⟨⟨(R u65 Z854 65),(R Z4845 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u67 67),Z5589,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2660 u116 116),(R Z7578 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R Z5146 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4435,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1392,Z5273,Z1392,Z1392⟩,⟨(R Z2268 u48 48),Z6272,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3328⟩,⟨⟨(R u14 Z675 14),(R (R Z4764 u76 76) u84 84),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,Z3589⟩,⟨⟨Z926,(R Z4870 u76 76),Z926,Z926⟩,⟨(R (R Z1865 u104 104) u116 116),Z5613,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2687 u56 56),(R Z7643 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4139 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1199,(R Z5181 u84 84),Z1199,Z1199⟩,⟨Z2159,Z5803,Z2159,Z2159⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z430 65),Z4515,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),Z5308,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2316 u61 61),(R Z6384 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3424⟩,⟨⟨(R u71 Z736 71),(R Z4801 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,(R Z5523 u93 93),Z1749,Z1749⟩,⟨Z2563,(R Z7032 u116 116),Z2563,Z2563⟩,Z3620⟩,⟨⟨(R Z992 u28 28),(R Z5061 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1922,Z5648,Z1922,Z1922⟩,⟨Z2764,(R (R Z7752 u28 28) u116 116),Z2764,Z2764⟩,Z3803⟩⟩,⟨⟨⟨Z247,Z4215,Z247,Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5225 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,(R u121 Z3059 121)⟩,⟨⟨Z519,Z4603,Z519,Z519⟩,⟨(R (R Z1601 u93 93) u127 127),Z5438,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),(R Z6548 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨(R u112 Z804 112),(R (R Z4822 u76 76) u93 93),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1767,(R Z5551 u93 93),Z1767,Z1767⟩,⟨Z2619,(R Z7322 u28 28),Z2619,Z2619⟩,Z3671⟩,⟨⟨Z1076,(R Z5100 u84 84),Z1076,Z1076⟩,⟨Z1959,Z5676,Z1959,Z1959⟩,(R u126 Z2807 126),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5128 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z4391 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z5254,Z1373,Z1373⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4716,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1663 1),Z5469,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2434 112),Z6888,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3533⟩,⟨⟨Z877,(R Z4851 u76 76),Z877,Z877⟩,⟨Z1820,Z5594,Z1820,Z1820⟩,⟨(R Z2664 u116 116),(R Z7591 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4027 u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1169 71),(R Z5153 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z5764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4448,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1427,Z5280,Z1427,Z1427⟩,⟨(R u112 Z2273 112),Z6292,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3341⟩,⟨⟨Z705,(R Z4771 u76 76),Z705,Z705⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩,⟨⟨Z943,(R Z4877 u76 76),Z943,Z943⟩,⟨Z1893,Z5620,Z1893,Z1893⟩,⟨Z2729,(R (R Z7650 u28 28) u116 116),Z2729,Z2729⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4167 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R Z5208 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2180,Z5812,Z2180,Z2180⟩,(R u57 Z3021 57)⟩,⟨⟨(R u14 Z441 14),Z4531,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5421 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R Z2321 u61 61),Z6428,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩,⟨⟨(R u71 Z745 71),(R Z4805 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1754,(R Z5530 u93 93),Z1754,Z1754⟩,⟨Z2581,Z7107,Z2581,Z2581⟩,Z3637⟩,⟨⟨Z1032,(R Z5068 u84 84),Z1032,Z1032⟩,⟨Z1928,Z5657,Z1928,Z1928⟩,⟨Z2771,(R (R Z7768 u28 28) u116 116),Z2771,Z2771⟩,Z3809⟩⟩,⟨⟨⟨Z292,Z4235,Z292,Z292⟩,⟨(R u90 Z1316 90),(R Z5230 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2217,Z6056,Z2217,Z2217⟩,Z3079⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4615,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5444,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6584 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3501⟩,⟨⟨(R u1 Z817 1),(R Z4828 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R Z5557 u93 93),Z1790,Z1790⟩,⟨Z2632,Z7366,Z2632,Z2632⟩,Z3677⟩,⟨⟨Z1083,(R (R Z5105 u84 84) u93 93),Z1083,Z1083⟩,⟨(R Z1973 u104 104),Z5693,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2815 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3918 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5133 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4403 u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1384,Z5260,Z1384,Z1384⟩,⟨Z2250,Z6236,Z2250,Z2250⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R Z651 u93 93),(R (R Z4755 u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2484 112),Z6892,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3548⟩,⟨⟨(R u90 Z899 90),(R Z4857 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1826,Z5602,Z1826,Z1826⟩,⟨Z2670,(R (R Z7595 u28 28) u116 116),Z2670,Z2670⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4041 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R Z5161 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u1 Z398 1),Z4463,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,Z5287,Z1455,Z1455⟩,⟨(R u112 Z2280 112),Z6313,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3380⟩,⟨⟨(R u7 Z714 7),(R Z4775 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R Z5512 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2544 121),(R Z6990 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4889 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1898,Z5627,Z1898,Z1898⟩,⟨(R Z2743 u61 61),(R Z7683 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4183 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u122 122),Z5830,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u90 Z486 90),Z4548,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1557 63),(R Z5427 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2334,Z6460,Z2334,Z2334⟩,Z3443⟩,⟨⟨(R u71 Z751 71),(R (R Z4813 u76 76) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,(R Z5538 u93 93),Z1758,Z1758⟩,⟨Z2586,(R Z7158 u104 104),Z2586,Z2586⟩,Z3647⟩,⟨⟨Z1049,(R Z5089 u84 84),Z1049,Z1049⟩,⟨Z1937,Z5664,Z1937,Z1937⟩,(R u62 Z2781 62),Z3824⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4328,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5236,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2224,Z6104,Z2224,Z2224⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z547,Z4635,Z547,Z547⟩,⟨(R (R Z1629 u28 28) u64 64),Z5450,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2382 126),Z6632,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3508⟩,⟨⟨(R u1 Z828 1),(R Z4834 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1796,(R Z5564 u93 93),Z1796,Z1796⟩,⟨Z2637,(R Z7491 u28 28),Z2637,Z2637⟩,Z3691⟩,⟨⟨Z1098,(R (R Z5111 u84 84) u93 93),Z1098,Z1098⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,(R u63 Z2836 63),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z317 7),Z4363,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),Z5242,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2235,Z6136,Z2235,Z2235⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z569 u28 28),Z4679,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1649,Z5458,Z1649,Z1649⟩,⟨(R u63 Z2413 63),Z6664,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3519⟩,⟨⟨(R u65 Z849 65),(R Z4841 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u67 67),(R Z5582 u93 93),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2657,(R (R Z7529 u28 28) u116 116),Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z3991 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),(R Z5142 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5753,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),Z4427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,Z5268,Z1389,Z1389⟩,⟨Z2258,(R Z6256 u28 28),Z2258,Z2258⟩,Z3319⟩,⟨⟨(R u14 Z663 14),(R (R Z4760 u76 76) u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1701 65),Z5484,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z6897,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3575⟩,⟨⟨(R Z913 u84 84),(R Z4864 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1848 68),Z5609,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R Z7630 u116 116),Z2681,Z2681⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5170 u84 84),Z1193,Z1193⟩,⟨Z2147,Z5792,Z2147,Z2147⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4477,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),Z5301,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2297,(R Z6344 u116 116),Z2297,Z2297⟩,Z3388⟩,⟨⟨(R u7 Z723 7),(R Z4782 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5519 u93 93),Z1743,Z1743⟩,⟨Z2556,(R Z6997 u28 28),Z2556,Z2556⟩,Z3617⟩,⟨⟨Z974,(R Z4899 u76 76),Z974,Z974⟩,⟨Z1919,Z5641,Z1919,Z1919⟩,⟨Z2757,(R (R Z7739 u28 28) u116 116),Z2757,Z2757⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1253 57),(R Z5222 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5864,Z2198,Z2198⟩,(R u121 Z3047 121)⟩,⟨⟨Z515,Z4575,Z515,Z515⟩,⟨Z1574,Z5434,Z1574,Z1574⟩,⟨Z2346,(R Z6488 u116 116),Z2346,Z2346⟩,Z3456⟩,⟨⟨(R u14 Z772 14),(R (R Z4818 u76 76) u93 93),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1763,(R Z5546 u93 93),Z1763,Z1763⟩,⟨(R Z2611 u122 122),(R Z7248 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3665⟩,⟨⟨(R Z1073 u93 93),(R Z5096 u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1950,Z5672,Z1950,Z1950⟩,(R u126 (R u120 Z2800 120) 126),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u94 94),(R Z5123 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z5721,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z322 71),(R Z4380 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨Z2239,Z6188,Z2239,Z2239⟩,(R u62 Z3191 62)⟩,⟨⟨(R u14 Z609 14),Z4703,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5465,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u112 Z2428 112),Z6885,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3527⟩,⟨⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u67 67),Z5590,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R Z2661 u116 116),(R Z7588 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R Z5149 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z5759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z362 71),Z4436,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨(R u112 Z2269 112),Z6280,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R u14 Z676 14),(R (R Z4766 u76 76) u84 84),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1720,Z5497,Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6908,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩,⟨⟨Z938,(R Z4871 u76 76),Z938,Z938⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨(R Z2689 u56 56),(R Z7644 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3757⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4147 u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1203,(R Z5183 u84 84),Z1203,Z1203⟩,⟨Z2160,Z5805,Z2160,Z2160⟩,Z3018⟩,⟨⟨(R u65 Z431 65),Z4523,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5418 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2318 u61 61),Z6404,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3425⟩,⟨⟨(R u71 Z739 71),(R Z4802 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,(R Z5524 u93 93),Z1750,Z1750⟩,⟨Z2566,Z7083,Z2566,Z2566⟩,Z3632⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z5062 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1923,Z5653,Z1923,Z1923⟩,⟨Z2766,(R Z7753 u28 28),Z2766,Z2766⟩,Z3805⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4219,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5226 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z6036,Z2210,Z2210⟩,(R u121 Z3060 121)⟩,⟨⟨Z535,Z4604,Z535,Z535⟩,⟨(R (R Z1602 u93 93) u127 127),Z5439,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),(R Z6556 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3491⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4824 u76 76) u93 93),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1773,(R Z5553 u93 93),Z1773,Z1773⟩,⟨Z2620,(R Z7333 u28 28),Z2620,Z2620⟩,Z3672⟩,⟨⟨Z1077,(R (R Z5102 u84 84) u93 93),Z1077,Z1077⟩,⟨Z1960,Z5678,Z1960,Z1960⟩,(R u126 (R u120 Z2809 120) 126),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z5129 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5728,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z4392 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2244,Z6208,Z2244,Z2244⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z647 u78 78),(R (R Z4751 u76 76) u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,Z3534⟩,⟨⟨Z887,(R Z4853 u76 76),Z887,Z887⟩,⟨Z1821,Z5598,Z1821,Z1821⟩,⟨Z2665,(R (R Z7592 u28 28) u104 104),Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4028 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5155 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z368 71),Z4452,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1433 90),Z5281,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2274 112),Z6296,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R Z4772 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5509 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2538 121),(R Z6969 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩,⟨⟨Z958,(R Z4878 u76 76),Z958,Z958⟩,⟨Z1894,Z5621,Z1894,Z1894⟩,⟨Z2735,(R Z7655 u104 104),Z2735,Z2735⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4171 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u120 Z1212 120),Z5209,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u122 122),Z5823,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u14 Z451 14),Z4535,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5422 u93 93),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2323,Z6440,Z2323,Z2323⟩,Z3434⟩,⟨⟨(R u71 Z746 71),(R Z4807 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R Z5532 u93 93),Z1755,Z1755⟩,⟨Z2582,Z7141,Z2582,Z2582⟩,Z3642⟩,⟨⟨Z1044,(R Z5069 u84 84),Z1044,Z1044⟩,⟨Z1930,Z5659,Z1930,Z1930⟩,⟨Z2772,(R Z7792 u116 116),Z2772,Z2772⟩,Z3817⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4247,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1328 90),(R Z5231 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,(R Z6061 u28 28),Z2220,Z2220⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4627,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6588,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3503⟩,⟨⟨(R u1 Z823 1),(R Z4829 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R Z5560 u93 93),Z1791,Z1791⟩,⟨Z2633,(R Z7393 u116 116),Z2633,Z2633⟩,Z3679⟩,⟨⟨Z1086,(R (R Z5107 u84 84) u93 93),Z1086,Z1086⟩,⟨(R Z1974 u104 104),Z5696,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2816 126),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3977 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5134 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2051 u48 48) u56 56),Z5741,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u57 Z2935 57)⟩,⟨⟨Z334,(R Z4407 u93 93),Z334,Z334⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨Z2251,Z6240,Z2251,Z2251⟩,(R u63 Z3231 63)⟩,⟨⟨(R u14 Z653 14),(R (R Z4756 u76 76) u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1694 65),Z5477,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2487 112),Z6893,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3550⟩,⟨⟨(R u90 Z907 90),(R Z4859 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨Z2674,(R Z7596 u28 28),Z2674,Z2674⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4043 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5163 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5781,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z415 65),Z4464,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5288,Z1461,Z1461⟩,⟨Z2282,Z6316,Z2282,Z2282⟩,Z3382⟩,⟨⟨(R u7 Z716 7),(R Z4776 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,(R Z5513 u93 93),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z6992 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z4890 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1900,Z5628,Z1900,Z1900⟩,⟨(R Z2744 u61 61),(R (R Z7695 u28 28) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1228 120),Z5214,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2188 u122 122),Z5833,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4559,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1558,(R Z5429 u93 93),Z1558,Z1558⟩,⟨Z2336,Z6468,Z2336,Z2336⟩,Z3446⟩,⟨⟨Z758,(R (R Z4814 u76 76) u93 93),Z758,Z758⟩,⟨Z1759,(R Z5540 u93 93),Z1759,Z1759⟩,⟨Z2605,(R Z7168 u116 116),Z2605,Z2605⟩,Z3649⟩,⟨⟨Z1050,(R Z5090 u84 84),Z1050,Z1050⟩,⟨Z1939,Z5666,Z1939,Z1939⟩,(R u62 Z2789 62),Z3825⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4340,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5237,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2226,Z6108,Z2226,Z2226⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z550,Z4641,Z550,Z550⟩,⟨(R (R Z1632 u28 28) u64 64),Z5452,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6636 u104 104),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3509⟩,⟨⟨(R u65 Z840 65),(R Z4836 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z5572 u93 93),Z1797,Z1797⟩,⟨Z2651,(R Z7510 u116 116),Z2651,Z2651⟩,Z3692⟩,⟨⟨Z1100,(R (R Z5113 u84 84) u93 93),Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z5709,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2839 63),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32471 ok32471)
