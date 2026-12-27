import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112162668757003) (lf 155653) (lf 155653)) (node (lf 1908913) (lf 8264961099116549947444) (lf 1908913) (lf 1908913)) (node (lf 990906280989769868) (lf 136354744336504) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 8191246169420499304480) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1144034160575987723) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 837769592020877366) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 7305577262904345001996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 1071978769453793374) (lf 3227927) (lf 3227927))) (node (node (lf 100066162565266) (lf 125357210992668) (lf 100066162565266) (lf 100066162565266)) (node (lf 855787295844221098) (lf 9150449853951027707962) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248821457) (lf 5682272796012252938260) (lf 17248821457) (lf 17248821457)) (lf 3539273)) (node (node (lf 1008911880453079184) (lf 864793394579767354) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 1026940574693539904) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 7674584207470803320854) (lf 1957999) (lf 1957999)) (lf 116553869918219))) (node (node (node (lf 1597587) (lf 981890281211904064) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 864790090273521716) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9371954912317672259668) (lf 16040730831) (lf 16040730831)) (node (lf 140753864720572) (lf 855785095410728998) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1187981) (lf 98967589650460) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 112162400436278) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 828747003226963980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244321) (lf 8560226107782356140102) (lf 3244321) (lf 3244321))) (node (node (lf 981886983952621706) (lf 126457528238108) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956087) (lf 8265096210403906191418) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474425509) (lf 6051252713483388846100) (lf 128108474425509) (lf 128108474425509)) (lf 3424599)) (node (node (lf 1315079680977813508) (lf 1035933478955040832) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 117111747289283) (lf 126457528238152) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449944145) (lf 999900282413105174) (lf 7449944145) (lf 7449944145)) (lf 102266124582923))) (node (node (node (lf 11074183301) (lf 13690912779) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 1008918478797406260) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 1144040757645852758) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153061708850118878) (lf 999900283755282474) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14161191059) (lf 98960878764060) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 6272631652368769122316) (lf 14832804045) (lf 14832804045)) (lf 3260721)) (node (node (lf 4228128799) (lf 1035947767908483100) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 1035953271103864890) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214782563847118569510) (lf 7305658332095684329492) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3285391)) (node (node (lf 125905692565637) (lf 126457528811622) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1035947767908483144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267)) (lf 136350985551883))) (node (node (node (lf 1663115) (lf 1117009263874179083) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 1144013269855027252) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 1144040764491153510) (lf 186922681647172) (lf 186922681647172)) (node (lf 3482023) (lf 936853188446388286) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 125356539822108) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 8486511180285328752694) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 8781442889593360089100) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309887)) (node (node (lf 14966841503) (lf 981883686356729908) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 112163071639616) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500755017) (lf 1044936278552674324) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 1368229) (lf 1035947772606201946) (lf 1368229) (lf 1368229)) (node (lf 12175256455500754599946) (lf 125358554316884) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 7674638256163890004000) (lf 8121147495) (lf 8121147495)) (lf 1144013269854748683)))) (node (node (node (node (lf 286731) (lf 1008908580441292858) (lf 286731) (lf 286731)) (node (lf 10994520702000933650442) (lf 9371765743541136310324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 1144050658485190776) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 8560289137286418513952) (lf 25233924200) (lf 25233924200))) (node (node (lf 1695883) (lf 1117015860944044043) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8486340043499488362550) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 8559955859918876213260) (lf 16644833492) (lf 16644833492)) (node (lf 3490073) (lf 8191237178713918963774) (lf 3490073) (lf 3490073))) (node (node (lf 18790744084) (lf 116553870278684) (lf 18790744084) (lf 18790744084)) (node (lf 855786745484361882) (lf 1008908577555415098) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913024067) (lf 7674521155976508391444) (lf 6913024067) (lf 6913024067)) (lf 3342667)) (node (node (lf 2885984291) (lf 981886984891613242) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1026943873228472384) (lf 15235326147) (lf 15235326147)) (node (lf 13503584176538181550126) (lf 7305658333195195957270) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 123151744991243))) (node (node (node (lf 1409392645) (lf 1116998268757737483) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123812) (lf 9371810779537410097204) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 936849888703545382) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1319057) (lf 11543314460) (lf 1319057) (lf 1319057)) (node (lf 9002857885867424759972) (lf 125356539969590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 18143888236557) (lf 981901273039798300) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 981886979388653626) (lf 69823216672799) (lf 69823216672799)) (node (lf 1099005867797004452) (lf 7231844334202947633172) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440987)) (node (node (lf 12148056227) (lf 116559775957064) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 981901273039798344) (lf 117111747289221) (lf 117111747289221)) (node (lf 860209) (lf 7305793441184017317910) (lf 860209) (lf 860209)) (lf 11543314443))) (node (node (node (lf 319495) (lf 126457528238091) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 1144026467618766900) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1035953273251348570) (lf 1728595) (lf 1728595)) (node (lf 1148553160883421374) (lf 882806693846089776) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013756563) (lf 1008905279020367900) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9371900852629469298742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 828753600296828940) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 4228112407) (lf 1035951066443415580) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 9371981919621785370682) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805324288199) (lf 7453250299084138692628) (lf 135805324288199) (lf 135805324288199)) (lf 3359091)) (node (node (lf 10847144907794593103878) (lf 1008922876307046484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15436669122) (lf 1035951066443415624) (lf 15436669122) (lf 15436669122)) (node (lf 2023635) (lf 7453250302382673575962) (lf 2023635) (lf 2023635)) (lf 837768490630152203))) (node (node (node (lf 1206973497100812292) (lf 15301525515) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 864788446912544912) (lf 9150566944242804670516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804051) (lf 134702523793446) (lf 14832804051) (lf 14832804051)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765))) (node (node (lf 954862087049461892) (lf 864793387331960860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 1144039661892517942) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 936849886958714892) (lf 53332689952801) (lf 53332689952801)) (lf 3440961)) (node (node (lf 4362346525) (lf 1116991675178090548) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389089) (lf 1117004870659801152) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016103) (lf 8560181044298291658772) (lf 16712016103) (lf 16712016103)) (lf 3383707)) (node (node (lf 15637815463) (lf 1144037462198173792) (lf 15637815463) (lf 15637815463)) (node (lf 13758980291) (lf 15302492246) (lf 13758980291) (lf 13758980291)) (node (lf 8523800663) (lf 891813892027105312) (lf 8523800663) (lf 8523800663)) (lf 100064886849590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 8043618184630142189620) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 1144030862041071700) (lf 5302214727) (lf 5302214727)) (node (lf 17249018041) (lf 936849888569327652) (lf 17249018041) (lf 17249018041))) (node (node (lf 927837191354318986) (lf 126459139154022) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 29140480991253) (lf 7822284278442500816950) (lf 29140480991253) (lf 29140480991253)) (node (lf 2031840) (lf 828744804203675660) (lf 2031840) (lf 2031840)) (node (lf 3277083) (lf 8560181067388035842110) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 15301410844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559221) (lf 1144016568389795898) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 6272586620770541846548) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 11476967587) (lf 1144016571477246010) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1144039662563606592) (lf 14161633475) (lf 14161633475)) (node (lf 17114718415) (lf 7305703369191469744150) (lf 17114718415) (lf 17114718415)) (lf 126450682527755))) (node (node (node (lf 4630814725) (lf 119856096297032) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 981883680853655604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1035947767908483158) (lf 5436465225) (lf 5436465225)) (node (lf 141304358953151) (lf 7305766428382346068006) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14027071633) (lf 119858310889500) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 112162400550966) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999920078253801626) (lf 6051252709085342334988) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260711)) (node (node (lf 10477894764999764770828) (lf 1117009263874179100) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405471) (lf 1144016568389910586) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 12148121765) (lf 126455380754504) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 119852807929928) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974947) (lf 8560181045397803286550) (lf 974947) (lf 974947)) (lf 116559776407636))) (node (node (node (lf 1138699) (lf 139651667968011) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 1026937275353301044) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 9371981937213971415130) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 1044936280431722544) (lf 17249018081) (lf 17249018081))) (node (node (lf 3556941843) (lf 1144013269854748700) (lf 3556941843) (lf 3556941843)) (node (lf 106115288719541) (lf 1035927976699150390) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195727) (lf 8781397853597086302220) (lf 123710025195727) (lf 123710025195727)) (lf 3424567)) (node (node (lf 10805829783) (lf 136354743648284) (lf 10805829783) (lf 10805829783)) (node (lf 9371810785588751483038) (lf 105558888218688) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394278) (lf 7674638249566820237332) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 12282290339) (lf 1144030865128407124) (lf 12282290339) (lf 12282290339)) (node (lf 57729259987013) (lf 136354743648328) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 7674584212968361459744) (lf 1728691) (lf 1728691)) (lf 954862082686615563))) (node (node (node (lf 112711552835717) (lf 139646433148939) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187619) (lf 1035953270701211700) (lf 3557187619) (lf 3557187619)) (node (lf 14832804037) (lf 5903624713299868942348) (lf 14832804037) (lf 14832804037)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453))) (node (node (lf 3691175955) (lf 125356808290332) (lf 3691175955) (lf 3691175955)) (node (lf 11584834533905444192282) (lf 864793387868880954) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321437) (lf 8560172032700990390284) (lf 15101321437) (lf 15101321437)) (lf 3178821)) (node (node (lf 6510092321) (lf 112162401255478) (lf 6510092321) (lf 6510092321)) (node (lf 7121298999747529801888) (lf 8486457142587358347328) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040878251) (lf 8781695095570539806740) (lf 16040878251) (lf 16040878251)) (lf 3539327)) (node (node (lf 12416589989) (lf 1117019162968784998) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 1008926176989413466) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 1044936279357980704) (lf 7986667575) (lf 7986667575)) (lf 981884780365135883)))) (node (node (node (node (lf 1597573) (lf 112163071459339) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 9371783757939645825076) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9371927890719907987540) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 8560181053094384680996) (lf 2105565) (lf 2105565))) (node (node (lf 5435957261) (lf 1117019159478976523) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 1026926280371077174) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275530) (lf 8781325796003048243212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 8560289153779092930622) (lf 3440925) (lf 3440925))) (node (node (lf 120409073901723) (lf 116561923440668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1035940076964331578) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 7231817312605183361044) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 12013887651) (lf 105564659695680) (lf 12013887651) (lf 12013887651)) (node (lf 11953868501719538221060) (lf 13690912840) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1144045712428351662) (lf 855785094336987158) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 98967589650443))) (node (node (node (lf 1613957) (lf 126450682888203) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 1144013269854912564) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 126459138850902) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204310388959) (lf 7674737338654227218470) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 136350985551900) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1117004869988712502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 7231844329804901122060) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 1279039888305586188) (lf 15301525532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117047) (lf 1026943872825819194) (lf 140200686117047) (lf 140200686117047)) (node (lf 56631493189671) (lf 7674584206371291693076) (lf 56631493189671) (lf 56631493189671)) (lf 3514795)) (node (node (lf 15369412773) (lf 13691617366) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 136347495612488) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 6125039693076896153626) (lf 811059) (lf 811059)) (lf 119858311290970))) (node (node (node (lf 614411) (lf 1008922874092453972) (lf 614411) (lf 614411)) (node (lf 1369129474381430800) (lf 981883680853770292) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 1144039664711090272) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 8560181059691454447664) (lf 3162371) (lf 3162371))) (node (node (lf 3556941829) (lf 954863182198259740) (lf 3556941829) (lf 3556941829)) (node (lf 16711622839) (lf 8486484158687564480566) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 828759097855049740) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 12819095707) (lf 1144050653250650140) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1035933474257174592) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 882806691967041556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251)) (node (node (lf 127005875298467) (lf 136350985551958) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477237857751474246) (lf 1144050653250650184) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 2007253) (lf 8560036935707285307424) (lf 2007253) (lf 2007253)) (lf 125356405587979))) (node (node (node (lf 385055) (lf 125358956437594) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 9371981916323250487348) (lf 3959840787) (lf 3959840787)) (node (lf 9003002017000365523092) (lf 6493920523659648335884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303))) (node (node (lf 100066162565266) (lf 954868679756480540) (lf 100066162565266) (lf 100066162565266)) (node (lf 103916399583387) (lf 8043645209526441345082) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321377) (lf 8560199054298754662412) (lf 15101321377) (lf 15101321377)) (lf 3260743)) (node (node (lf 105563922088080) (lf 1008906383632629814) (lf 105563922088080) (lf 105563922088080)) (node (lf 9445602264933327044768) (lf 125357211172928) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15973761194) (lf 8560009908611962896406) (lf 15973761194) (lf 15973761194)) (lf 100059182235659)) (node (node (lf 15637880997) (lf 819754093060210740) (lf 15637880997) (lf 15637880997)) (node (lf 112713566560397) (lf 125359359623264) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 7674728328156437577760) (lf 17114783975) (lf 17114783975)) (lf 1116992771199516683))))) (node (node (node (node (node (lf 548869) (lf 954865381221548043) (lf 548869) (lf 548869)) (node (lf 1908921) (lf 1026920782678638644) (lf 1908921) (lf 1908921)) (node (lf 990904631520952460) (lf 139653279219838) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 8560181050895361425440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695889) (lf 1144034161448697946) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 7453151215494289850380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 1071984267011932264) (lf 3277079) (lf 3277079))) (node (node (lf 2214780949) (lf 1035933474257109020) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844221082) (lf 112162668871738) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101206689) (lf 5903633724897170210836) (lf 15101206689) (lf 15101206689)) (lf 3162443)) (node (node (lf 123158188531856) (lf 102266124697658) (lf 123158188531856) (lf 123158188531856)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (node (lf 8523735143) (lf 8781388851895389683734) (lf 8523735143) (lf 8523735143)) (lf 5771591691))) (node (node (node (lf 1597603) (lf 1008911876090232843) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 8043645206227906461748) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1035953272848695380) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 882806693175001126) (lf 2089087) (lf 2089087))) (node (node (lf 10805715085) (lf 100067101294620) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 954863182198407222) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350219) (lf 7010456379322219577356) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 8781587036667273412678) (lf 3277089) (lf 3277089))) (node (node (lf 981886983751221386) (lf 136353133035548) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823350956079) (lf 1026937275755954234) (lf 69823350956079) (lf 69823350956079)) (node (lf 125909316706469) (lf 6125039689778361270292) (lf 125909316706469) (lf 125909316706469)) (lf 3490135)) (node (node (lf 160531180961796) (lf 1116998272247857216) (lf 160531180961796) (lf 160531180961796)) (node (lf 125907840311491) (lf 136353133035592) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449944113) (lf 1044936278686892054) (lf 7449944113) (lf 7449944113)) (lf 102266125246522))) (node (node (node (lf 13221666949) (lf 119860458373131) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 125358017249332) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1144050653250650198) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153061708850118846) (lf 1044936280029069354) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10403111059) (lf 954862082686615580) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 1026937275487518774) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008927827197329612) (lf 7674584201973245181964) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3375413)) (node (node (lf 6375612447) (lf 1117012562409111580) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 1117018064396681274) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407277777123) (lf 7674593213570546450452) (lf 131407277777123) (lf 131407277777123)) (lf 3309935)) (node (node (lf 8412526040113556504708) (lf 136353133461624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1117012562409111624) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251)) (lf 136350985707640))) (node (node (node (lf 1155085) (lf 1144030862041055243) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 1144050660095803512) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 999903583229689918) (lf 3514795) (lf 3514795))) (node (node (lf 98966046916740) (lf 1035927976698888220) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 9371954895824997842998) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1144037465621381278) (lf 855785093665898508) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1008905284121002036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421881) (lf 981896881838440512) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032777) (lf 1071957876316946452) (lf 8121032777) (lf 8121032777)) (lf 3219847)) (node (node (lf 15637733541) (lf 1117012565899018330) (lf 15637733541) (lf 15637733541)) (node (lf 120410416455883) (lf 1035944476218802260) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 8560081971703559094304) (lf 8121147479) (lf 8121147479)) (lf 837769590141796363)))) (node (node (node (node (lf 548875) (lf 125356808290315) (lf 548875) (lf 548875)) (node (lf 1342097980609806346) (lf 7084387492795500675124) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5436465223) (lf 981901273039814740) (lf 5436465223) (lf 5436465223)) (node (lf 16712130793) (lf 828753601907441700) (lf 16712130793) (lf 16712130793))) (node (node (lf 1433759) (lf 1144037459110920203) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 1835220) (lf 8781316788803793485836) (lf 1835220) (lf 1835220)) (node (lf 3522841) (lf 8560172060188781084734) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 5771952156) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 125356808405050) (lf 12953559227) (lf 12953559227)) (node (lf 6913024035) (lf 8781325800401094754324) (lf 6913024035) (lf 6913024035)) (lf 3178833)) (node (node (lf 6644080675) (lf 1008908582655885370) (lf 6644080675) (lf 6644080675)) (node (lf 13624729795) (lf 8486511185782886891584) (lf 13624729795) (lf 13624729795)) (node (lf 17114718439) (lf 8781397859094644441110) (lf 17114718439) (lf 17114718439)) (lf 123154631229468))) (node (node (node (lf 2483134469) (lf 1116998270033264704) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 112162266218548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 9372062998708729348180) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 999900283486847014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1450129) (lf 13691617308) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424759956) (lf 1035927976699035702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 15944730714125) (lf 1008922871206674460) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 1008908577555529786) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003056068993060733092) (lf 7305631310497920057364) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490139)) (node (node (lf 15369281699) (lf 11543429192) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 125358553333832) (lf 125907840311429) (lf 125907840311429)) (node (lf 663601) (lf 7674728322658879438870) (lf 663601) (lf 663601)) (lf 13691617291))) (node (node (node (lf 581639) (lf 126457528541286) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 954862082821095476) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1117018066544164954) (lf 5839167571) (lf 5839167571)) (node (lf 17249067257) (lf 891813893100847152) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161240211) (lf 125356405587996) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 981884780365398070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 7305658327697637818380) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 6375596055) (lf 1117015860944044060) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 9372062984415078187066) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407143526567) (lf 828759098391920660) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)) (node (node (lf 10847144912192639614982) (lf 125358554054740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15436726471) (lf 1117015860944044104) (lf 15436726471) (lf 15436726471)) (node (lf 2023603) (lf 891813891624452122) (lf 2023603) (lf 2023603)) (lf 864790088797028363))) (node (node (node (lf 1206980094371930122) (lf 15301959766) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 9371927873127721943092) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 134705745166440) (lf 14295916741) (lf 14295916741)) (node (lf 3195149) (lf 936856486981271620) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 112162668757020) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 999900281742016524) (lf 193520556818512) (lf 193520556818512)) (lf 3506497)) (node (node (lf 6509830173) (lf 837769597792239670) (lf 6509830173) (lf 6509830173)) (node (lf 106115691323553) (lf 1144026468424073280) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712016101) (lf 8781541973183208931348) (lf 16712016101) (lf 16712016101)) (lf 3408255)) (node (node (lf 1515687) (lf 126459139424358) (lf 1515687) (lf 1515687)) (node (lf 14698520779) (lf 126457528238166) (lf 14698520779) (lf 14698520779)) (node (lf 8523800631) (lf 909828290536620064) (lf 8523800631) (lf 8523800631)) (lf 112162400288779)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 8264979113515059462196) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 8265123246295321624660) (lf 6375989323) (lf 6375989323)) (node (lf 16712016057) (lf 999900283352629284) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187857) (lf 136354743648267) (lf 1187857) (lf 1187857)) (node (lf 169328347856932) (lf 864791189785149494) (lf 169328347856932) (lf 169328347856932)) (node (lf 16644833492) (lf 7305586270103599759372) (lf 16644833492) (lf 16644833492)) (node (lf 3326235) (lf 8781541996272953114686) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 126450682888220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 954875283671515194) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 6493947549655459119124) (lf 15369789603) (lf 15369789603)) (lf 3375445)) (node (node (lf 12013838499) (lf 105564659580992) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 17114718383) (lf 7674638250666331865110) (lf 17114718383) (lf 17114718383)) (lf 136347495137291))) (node (node (node (lf 1155205) (lf 15301410823) (lf 1155205) (lf 1155205)) (node (lf 3288719403) (lf 125356405751860) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1144034160575987798) (lf 6510223433) (lf 6510223433)) (node (lf 141304358887647) (lf 8560145025396877279270) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14027202705) (lf 123156845821980) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 981896881167351862) (lf 1499191) (lf 1499191)) (node (lf 990912328639266970) (lf 6125039685380314759180) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309863)) (node (node (lf 1279039888305635348) (lf 1144030862041055260) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200686117051) (lf 1026940574290886714) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029942616135) (lf 6493992585651732906004) (lf 61029942616135) (lf 61029942616135)) (lf 3408225)) (node (node (lf 11611185285) (lf 136350985551944) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 123151745466440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 8560226081394077073430) (lf 974931) (lf 974931)) (lf 11543429131))) (node (node (node (lf 106507) (lf 116554004594699) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9372063002007264231514) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 8560145030894435418160) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 837769590141796380) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416639157) (lf 1144014369366655030) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 828755799320117260) (lf 140202833862875) (lf 140202833862875)) (lf 3522871)) (node (node (lf 12819112095) (lf 139653278580764) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 981890277923422272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8781695141208057757862) (lf 8560081965106489327636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375481)) (node (node (lf 12282355879) (lf 119858310889558) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 139653278580808) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108019663920054450) (lf 8560027928508030550048) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 98961818288139))) (node (node (node (lf 774698310208405636) (lf 1008926169741606923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 1117018063994028084) (lf 3557187603) (lf 3557187603)) (node (lf 14832803989) (lf 6051198665889813790732) (lf 14832803989) (lf 14832803989)) (node (lf 3326221) (lf 999907981276201030) (lf 3326221) (lf 3326221))) (node (node (lf 3691241495) (lf 1144016568389681180) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 918839889582620730) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025212065) (lf 7453376395475658784780) (lf 123710025212065) (lf 123710025212065)) (lf 3227973)) (node (node (lf 87046201075363972919820304) (lf 954863188104085558) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545776) (lf 9150539929242110165056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040681643) (lf 828747003898052630) (lf 16040681643) (lf 16040681643)) (lf 11542953995)) (node (node (lf 1450149) (lf 1144050656337707128) (lf 1450149) (lf 1450149)) (node (lf 8043708269824413548682) (lf 125358956970074) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114800375) (lf 1071957877122252832) (lf 17114800375) (lf 17114800375)) (lf 1008906378532012043)))) (node (node (node (node (lf 1204363) (lf 954868679756480523) (lf 1204363) (lf 1204363)) (node (lf 103915728511147) (lf 864790089333997620) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1026943874570649684) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 8560226089090658467876) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 1117019160754192486) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 8486367065097252634678) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275482) (lf 6051225687487578062860) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 8781695118660283990078) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 13690912796) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 1117004870257147962) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859779) (lf 7305604288900155785236) (lf 1859779) (lf 1859779)) (lf 3539285)) (node (node (lf 15235113123) (lf 981890283426496576) (lf 15235113123) (lf 15235113123)) (node (lf 1459205866317692932) (lf 119860458373192) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 909417) (lf 882806692101259286) (lf 909417) (lf 909417)) (lf 98967590363188))) (node (node (node (lf 10000375941) (lf 136348770959432) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 954875283268862004) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 136354743648342) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310388927) (lf 8560181054193896308774) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10134659219) (lf 139649520484380) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 1144026467752984630) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853197) (lf 7305631306099873546252) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 1302559) (lf 136347495612444) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 8486511182484352008250) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 6494001592850987663380) (lf 61029808136231) (lf 61029808136231)) (lf 3539297)) (node (node (lf 15369281669) (lf 119860459044954) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 139646433149000) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 828750302701420570) (lf 679987) (lf 679987)) (lf 123156845821963))) (node (node (node (lf 1155211) (lf 125358553333771) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1008905279020646452) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 8560226095687728234544) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 100061329932316) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 9150566945342316298294) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 7305703363693911605260) (lf 140202699612367) (lf 140202699612367)) (lf 3506491)) (node (node (lf 14966579355) (lf 98967589814324) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 1116998268757803072) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 891813891221798932) (lf 1908841) (lf 1908841)) (lf 3473785)) (node (node (lf 1035927981531652258) (lf 139649520484438) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1477237857751474244) (lf 116561923457108) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 2007221) (lf 828755800662294560) (lf 2007221) (lf 2007221)) (lf 1035926877187244043))) (node (node (node (lf 81605370723245044590002182) (lf 1035947767908483083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 9372062981116543303732) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470535) (lf 828743704692031500) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 1044949475108126800) (lf 3260687) (lf 3260687))) (node (node (lf 10604437650) (lf 105558888153116) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276699) (lf 8265006138411358617658) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025113761) (lf 8560226075896518934540) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 123156108132496) (lf 125356540788790) (lf 123156108132496) (lf 123156108132496)) (node (lf 9445602263833815416992) (lf 1116998268757917760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15973564586) (lf 6493992586751244533782) (lf 15973564586) (lf 15973564586)) (lf 102258473926667)) (node (node (lf 1908901) (lf 918834391621746740) (lf 1908901) (lf 1908901)) (node (lf 121509793849485) (lf 1117015866581385312) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783927) (lf 8191237162221244547104) (lf 17114783927) (lf 17114783927)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 548871) (lf 102260353220619) (lf 548871) (lf 548871)) (node (lf 1044936280432230564) (lf 8486322028001467220020) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 990906280989720716) (lf 1117019165116268646) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 8191291205416773091360) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302667) (lf 125359358738443) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248573974) (lf 7674512144379207122956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3408153) (lf 7305793463174249873470) (lf 3408153) (lf 3408153))) (node (node (lf 153933775552532) (lf 1144019866924613660) (lf 153933775552532) (lf 153933775552532)) (node (lf 855787295844155546) (lf 102260353335354) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9445746397716005126304) (lf 828744804740546580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195211)) (node (node (lf 1335331) (lf 112162669690938) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 7449927759) (lf 6494001593950499291158) (lf 7449927759) (lf 7449927759)) (lf 119852807454731))) (node (node (node (lf 873787397950750852) (lf 125357210992651) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390243469) (lf 1026926280236859444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1117018066141511764) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 891813892429758502) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 102266124582940) (lf 11879456909) (lf 11879456909)) (node (lf 101716973625493) (lf 100061330079798) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 7231817308207136849932) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326241) (lf 8781695128555888640080) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539877081226) (lf 139651667968028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 828750302298767380) (lf 128108474179749) (lf 128108474179749)) (lf 3359067)) (node (node (lf 1315079680977813508) (lf 1144019870012129344) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125908377182403) (lf 139651667968072) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449747505) (lf 1071957876451164182) (lf 7449747505) (lf 7449747505)) (lf 105564659515403))) (node (node (node (lf 13221798021) (lf 123158993305611) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1035940076561678388) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 1026943874973302874) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153061708849987774) (lf 8560145027595900534826) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013723795) (lf 98961818288156) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8486457137089800208438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6272640659568023879692) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 4228112411) (lf 1144034160575987740) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 1144039662160953402) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726957799) (lf 8781397857995132813332) (lf 135805726957799) (lf 135805726957799)) (lf 3457393)) (node (node (lf 1368103) (lf 139651668344958) (lf 1368103) (lf 1368103)) (node (lf 13826056386) (lf 1144034160575987784) (lf 13826056386) (lf 13826056386)) (node (lf 2007219) (lf 8560009910810986151962) (lf 2007219) (lf 2007219)) (lf 139649520484363))) (node (node (node (lf 9887580933094851559428) (lf 119852807929867) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751766673) (lf 1026940573888233524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 9372063008604333998182) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567))) (node (node (lf 116558232961156) (lf 1116992771199516700) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 1035953270835429430) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 882806691430170636) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375425)) (node (node (lf 1318945) (lf 125356406571060) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 125358017347648) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835916005) (lf 8560145015501272629268) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 12416589991) (lf 1144034163663290458) (lf 12416589991) (lf 12416589991)) (node (lf 13893214411) (lf 1117009269511618644) (lf 13893214411) (lf 13893214411)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447)) (lf 864791188308672523)))) (node (node (node (node (lf 286739) (lf 125356808953914) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 837768491569725492) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 125358553350228) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 7453250307880231714852) (lf 16712130745) (lf 16712130745))) (node (node (lf 1695903) (lf 1144037459983581280) (lf 1695903) (lf 1695903)) (node (lf 6863008549520194945170) (lf 9371783759039157452854) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644833492) (lf 6124994649384040972300) (lf 16644833492) (lf 16644833492)) (node (lf 3162395) (lf 7674737351848366751806) (lf 3162395) (lf 3162395))) (node (node (lf 50029725442067) (lf 119852807815196) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685107381) (lf 1035930175722291258) (lf 12685107381) (lf 12685107381)) (node (lf 15504023779) (lf 6051225691885624573972) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 2886000675) (lf 125356809224250) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 9371954901322555981888) (lf 14161600707) (lf 14161600707)) (node (lf 16040911055) (lf 7453250300183650320406) (lf 16040911055) (lf 16040911055)) (lf 15301050379))) (node (node (node (lf 4630618117) (lf 1144019866924613643) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123788) (lf 954862082686779444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 1008926169741606998) (lf 16040845519) (lf 16040845519)) (node (lf 141304358953199) (lf 1044936279760633894) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1712273) (lf 116559775957020) (lf 1712273) (lf 1712273)) (node (lf 9002839869819446395028) (lf 1116992771199664182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999920078253867210) (lf 8559982881516640485388) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211559)) (node (node (lf 18143888187405) (lf 125358553333788) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 125356808519738) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099004218327990436) (lf 7674566191972782178324) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539291)) (node (node (lf 99517413499043) (lf 119858310889544) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 1035944469373550664) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047094321) (lf 8560172038198548529174) (lf 7047094321) (lf 7047094321)) (lf 13691617419))) (node (node (node (lf 1187973) (lf 136353133035531) (lf 1187973) (lf 1187973)) (node (lf 12819226791) (lf 8043735278220454035508) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1144039664308437082) (lf 6107603027) (lf 6107603027)) (node (lf 17249067233) (lf 936849889374634032) (lf 17249067233) (lf 17249067233))) (node (node (lf 7748434236364146507923) (lf 1035926877187244060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1008906378532274230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 7453232280287582666764) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 6375858207) (lf 1144037459110920220) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751548590) (lf 112163071524928) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 135805726941351) (lf 7010555462912068419604) (lf 135805726941351) (lf 135805726941351)) (lf 3424627)) (node (node (lf 88859811120685952352403462) (lf 1035944474071318612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457663250626) (lf 1144037459110920264) (lf 126457663250626) (lf 126457663250626)) (node (lf 1859795) (lf 1044936278955327514) (lf 1859795) (lf 1859795)) (lf 98960878764043))) (node (node (node (lf 95117487743109) (lf 126450683002891) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 1026943872423166004) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 5534689831825006821388) (lf 14295916693) (lf 14295916693)) (node (lf 3244301) (lf 1044942878038360132) (lf 3244301) (lf 3244301))) (node (node (lf 116560313360516) (lf 981886979388424220) (lf 116560313360516) (lf 116560313360516)) (node (lf 1414164371814563866) (lf 9371981917422762115126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818464) (lf 1044936278015803404) (lf 193520556818464) (lf 193520556818464)) (lf 3522881)) (node (node (lf 53330676293661) (lf 864791195556511798) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744801) (lf 8265096213702441074752) (lf 141300197744801) (lf 141300197744801)) (node (lf 136355080093924) (lf 8560226080294565445652) (lf 136355080093924) (lf 136355080093924)) (lf 3441023)) (node (node (lf 15637880999) (lf 136354744074360) (lf 15637880999) (lf 15637880999)) (node (lf 13893198019) (lf 136353133035606) (lf 13893198019) (lf 13893198019)) (node (lf 7986798679) (lf 936849888300892192) (lf 7986798679) (lf 7986798679)) (lf 954863182198259723)))) (node (node (node (node (lf 1204357) (lf 1144016568389681163) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1026922981701926964) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 1026940576035717204) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 8560145024297365651492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214731789) (lf 136354743804024) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 8043645207327418089526) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 7674521151578461880332) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 8191291221909447508030) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 136347495497756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 112162668986426) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 828747003763834900) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 15235063971) (lf 112163072344128) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 9371981922920320254016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452495) (lf 8560081966206000955414) (lf 140203773452495) (lf 140203773452495)) (lf 136348770959388))) (node (node (node (lf 1220741) (lf 15301410827) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 1035926877187407924) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 125359358738518) (lf 53331750363153) (lf 53331750363153)) (node (lf 141304358887615) (lf 8781505954281794551846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1543675923) (lf 15302230044) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 125358017265718) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 828750301761896460) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162411)) (node (node (lf 1279039888305635340) (lf 119852807929884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372719) (lf 9150566947541339553850) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616103) (lf 828752501322055700) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 15369347237) (lf 139649520484424) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 15301525576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 8781695096670051434518) (lf 974899) (lf 974899)) (lf 11543863382))) (node (node (node (lf 221195) (lf 116557561380948) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 9150539922645040398388) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 1035953273654001760) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 7305793455477668479024) (lf 17248821441) (lf 17248821441))) (node (node (lf 3557007381) (lf 864791188308672540) (lf 3557007381) (lf 3557007381)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 7305676342096147333132) (lf 123710025195679) (lf 123710025195679)) (lf 3359035)) (node (node (lf 14966595743) (lf 1117019159478976540) (lf 14966595743) (lf 14966595743)) (node (lf 9371806279240076607646) (lf 1008911876090298432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9076843046387410583718) (lf 8781442893991406600212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408249)) (node (node (lf 15503581351) (lf 15302230102) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 1117019159478976584) (lf 57729796874309) (lf 57729796874309)) (node (lf 2040053) (lf 828753601639006240) (lf 2040053) (lf 2040053)) (lf 981883680853491723))) (node (node (node (lf 918813498284261508) (lf 1008926172627337306) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1144039661758300212) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 6124985642184786214924) (lf 14295802005) (lf 14295802005)) (node (lf 3162383) (lf 1044943977549987910) (lf 3162383) (lf 3162383))) (node (node (lf 5838921751) (lf 105557948629020) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559963) (lf 7822284280641524072506) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321425) (lf 8560181039900245147660) (lf 15101321425) (lf 15101321425)) (lf 3293509)) (node (node (lf 123708011454623) (lf 100067101556790) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 9371900858127027437632) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15235375275) (lf 7010456384819777716246) (lf 15235375275) (lf 15235375275)) (lf 11543863324)) (node (node (lf 15637815461) (lf 6863008549512073887796) (lf 15637815461) (lf 15637815461)) (node (lf 114912724082885) (lf 1035947774753685594) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130791) (lf 8560145022098342395936) (lf 16712130791) (lf 16712130791)) (lf 125356539822091)))) (node (node (node (node (lf 1597579) (lf 105558888153099) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 918839889179967540) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 8486511196778003169364) (lf 14027448519) (lf 14027448519)) (node (lf 2007229) (lf 828755801064947750) (lf 2007229) (lf 2007229))) (node (node (lf 5436088337) (lf 1144040757645852683) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 9150449851752004452406) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558297154224209946) (lf 6125012663782550487052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 8560181070686570725444) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 123158993305628) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244527) (lf 1144026468021420090) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859747) (lf 7674539170375017906196) (lf 1859747) (lf 1859747)) (lf 3359063)) (node (node (lf 8338730055520019054755) (lf 1008911881190768704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459212463387459588) (lf 123158993305672) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 909393) (lf 891813891356016662) (lf 909393) (lf 909393)) (lf 100067101294603))) (node (node (node (lf 11074117765) (lf 139647305891912) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 112162266333236) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751244) (lf 139653278580822) (lf 123159329751244) (lf 123159329751244)) (node (lf 140204310257855) (lf 8560226090190170095654) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 819754091852234780) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 954863182332723254) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 7674566187574735667212) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 2214846491) (lf 1008926169741606940) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 9150593969139103825978) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798918) (lf 828753600833699860) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359079)) (node (node (lf 99517413499013) (lf 123158993928288) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 1008926169741606984) (lf 56630687883331) (lf 56630687883331)) (node (lf 1666396739890462770) (lf 7010483408616565243930) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15302230027))) (node (node (node (lf 1269899) (lf 125358553784404) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 125356405866548) (lf 106114751783085) (lf 106114751783085)) (node (lf 981901281160872082) (lf 9371981940512506298464) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 882809992917844030) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 981884780365135900) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 9371927874227233570870) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144037465621479630) (lf 7674638245168773726220) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522875)) (node (node (lf 12819095703) (lf 112162267037748) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 1144019866924679232) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 936849887495585812) (lf 8121032807) (lf 8121032807)) (lf 3506553)) (node (node (lf 11879637157) (lf 1008926174841929818) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 981901280690258004) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 828759099197227040) (lf 2023543) (lf 2023543)) (lf 1116991671687872523))) (node (node (node (lf 1187979) (lf 1117012562409111563) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 837769591081353270) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455))) (node (node (lf 12215050386) (lf 981890277923356700) (lf 12215050386) (lf 12215050386)) (node (lf 105015911211163) (lf 1026926280639512634) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305041) (lf 8781587004781436207116) (lf 15101305041) (lf 15101305041)) (lf 3457353)) (node (node (lf 123158188531870) (lf 1116992774689718326) (lf 123158188531870) (lf 123158188531870)) (node (lf 4765294659) (lf 1144019866924793920) (lf 4765294659) (lf 4765294659)) (node (lf 15168258218) (lf 828752501456273430) (lf 15168258218) (lf 15168258218)) (lf 105557411463179)) (node (node (lf 1515697) (lf 7822239241346715402292) (lf 1515697) (lf 1515697)) (node (lf 121509793800333) (lf 1144037464345657440) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 8560172043696106668064) (lf 16577781943) (lf 16577781943)) (lf 864793387331960843))))) (node (node (node (node (node (lf 155659) (lf 981886979388424203) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9150404814656219037748) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1144040762880540774) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 8560226086891635212320) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 1035951066443415563) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 1026922981836144694) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 8191020978444014092300) (lf 16711950549) (lf 16711950549)) (node (lf 3424537) (lf 7674728344649111994430) (lf 3424537) (lf 3424537))) (node (node (lf 18790744086) (lf 13690798108) (lf 18790744086) (lf 18790744086)) (node (lf 846779546229620890) (lf 981886979388538938) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859683) (lf 7453160227091591118868) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 2617548835) (lf 954865387127341114) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371927879724791709760) (lf 14161584323) (lf 14161584323)) (node (lf 8523735087) (lf 828753600967917590) (lf 8523735087) (lf 8523735087)) (lf 119856096296988))) (node (node (node (lf 1089541) (lf 1035933474257109003) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 8486367063997741006900) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1144039663905783892) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 909828290939273254) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 105564659515420) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 981884780365283382) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066955) (lf 7305604284502109274124) (lf 122610245066955) (lf 122610245066955)) (lf 3195173)) (node (node (lf 18143888236565) (lf 116554004594716) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 9371900854828492554298) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099005867797004484) (lf 7010483405318030360596) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3391835)) (node (node (lf 11611185315) (lf 13691617352) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 116554004594760) (lf 125908377247941) (lf 125908377247941)) (node (lf 860241) (lf 8560145016600784257046) (lf 860241) (lf 860241)) (lf 11543314439))) (node (node (node (lf 188423) (lf 15302492171) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 1117004869854494772) (lf 11745452199) (lf 11745452199)) (node (lf 123159329734800) (lf 9371954915616207143002) (lf 123159329734800) (lf 123159329734800)) (node (lf 1153061708313116862) (lf 855785096081817648) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14161207443) (lf 981883680853491740) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 6494001588452941152268) (lf 53332690034775) (lf 53332690034775)) (lf 3424565)) (node (node (lf 6375596059) (lf 125359358738460) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866527) (lf 9150620990736868098106) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 828755799856988180) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 10846928735012479320070) (lf 981901278542774356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457663250626) (lf 125359358738504) (lf 126457663250626) (lf 126457663250626)) (node (lf 2023651) (lf 828753601236353050) (lf 2023651) (lf 2023651)) (lf 819754091852234763))) (node (node (node (lf 9887580933094851559428) (lf 123151745466379) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460881) (lf 8486484157588052852788) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 1103509461987557396) (lf 186922681532436) (lf 186922681532436)) (node (lf 3383707) (lf 1071961177267748926) (lf 3383707) (lf 3383707))) (node (node (lf 116560313360530) (lf 1144014369366392860) (lf 116560313360530) (lf 116560313360530)) (node (lf 34638576050203) (lf 1117018064128245814) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 891813890684928012) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 4362346527) (lf 1035926881885274164) (lf 4362346527) (lf 4362346527)) (node (lf 106115691421857) (lf 1035940077366984768) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257893) (lf 7674737328758622568468) (lf 15638257893) (lf 15638257893)) (lf 3359103)) (node (node (lf 1450151) (lf 125359359361120) (lf 1450151) (lf 1450151)) (node (lf 120410282221763) (lf 119860458373206) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 882806692772347936) (lf 8523800679) (lf 8523800679)) (lf 100060390408203)))) (node (node (node (node (lf 548899) (lf 1035930175722176523) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 918836590645035060) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1117009263874195540) (lf 7449747535) (lf 7449747535)) (node (lf 17249018089) (lf 882806693040783396) (lf 17249018089) (lf 17249018089))) (node (node (lf 1695919) (lf 126459138850827) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 864791188845625398) (lf 1482805) (lf 1482805)) (node (lf 2031828) (lf 6493929530858903093260) (lf 2031828) (lf 2031828)) (node (lf 3195163) (lf 8191246185913173721150) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 123151745351708) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 1116994970222919738) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 6125012668180596998164) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 11208532131) (lf 1116994973712973882) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1117018064799334464) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 828759098526138390) (lf 16040911023) (lf 16040911023)) (lf 15301959708))) (node (node (node (lf 4630683653) (lf 9328836680) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 98961818452020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 125358956036182) (lf 1712209) (lf 1712209)) (node (lf 141304358953183) (lf 1071957877524906022) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11879587985) (lf 11543429148) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1144014369366540342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999920078253867162) (lf 8781343810401557757964) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227943)) (node (node (lf 10477894764999764770828) (lf 1035944469373550620) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405487) (lf 1116994970223034426) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099005867796758692) (lf 8560009907512451268628) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3318163)) (node (node (lf 125905692565667) (lf 15302230088) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 1117009263874179144) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1657385142991847472) (lf 7674737329858134196246) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 116559775957003))) (node (node (node (lf 1179780) (lf 136353133191288) (lf 1179780) (lf 1179780)) (node (lf 16040452263) (lf 8265096207105371308084) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 9150621008329054142554) (lf 6107619411) (lf 6107619411)) (node (lf 17249067201) (lf 999900284157935664) (lf 17249067201) (lf 17249067201))) (node (node (lf 1220629) (lf 1116991671687872540) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 125356540084278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418639) (lf 8560036924712169029644) (lf 69825364418639) (lf 69825364418639)) (lf 3408183)) (node (node (lf 10805829787) (lf 126459138850844) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588751548574) (lf 954868679756546112) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076870068535266394310) (lf 7305703368091958116372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539315)) (node (node (lf 11745419427) (lf 1117009267364134996) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 126459138850888) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859763) (lf 828752502127362080) (lf 1859763) (lf 1859763)) (lf 112162266054667))) (node (node (node (lf 112711552868493) (lf 136347495612427) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 9371954894725486215220) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 1071964475802632260) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 1008908577555300380) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 9372062982216054931510) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556703776) (lf 8560145011103226118156) (lf 193520556703776) (lf 193520556703776)) (lf 3547567)) (node (node (lf 4362346513) (lf 100067101442102) (lf 4362346513) (lf 4362346513)) (node (lf 106115557105825) (lf 1026937276158607424) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040878283) (lf 8781587009179482718228) (lf 16040878283) (lf 16040878283)) (lf 3506559)) (node (node (lf 1908903) (lf 139653278957694) (lf 1908903) (lf 1908903)) (node (lf 14698537163) (lf 139651667968086) (lf 14698537163) (lf 14698537163)) (node (lf 7986798647) (lf 999900283084193824) (lf 7986798647) (lf 7986798647)) (lf 100061329932299)))) (node (node (node (node (lf 1335429) (lf 105562444988480) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 9150422829054728552500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 8560172045895129923620) (lf 2105589) (lf 2105589))) (node (node (lf 3288473613) (lf 139653278580747) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 8265006136212335362102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 8559964867118130970636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 8560226103384309628990) (lf 3391773) (lf 3391773))) (node (node (lf 120407194820755) (lf 139646433034268) (lf 120407194820755) (lf 120407194820755)) (node (lf 864795044787683500) (lf 125358017298490) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 11476983971) (lf 954868685662224448) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 8781442895090918227990) (lf 140203773452463) (lf 140203773452463)) (lf 139646432673803))) (node (node (node (lf 1351813) (lf 15301959752) (lf 1351813) (lf 1351813)) (node (lf 4228259887) (lf 1116991671688036404) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1144037459110920278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141304358756543) (lf 8560172046994641551398) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1812111379) (lf 126455380754460) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1035940076695896118) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 7010483400919983849484) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 1279038238836817932) (lf 123151745466396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372703) (lf 9371927876426256826426) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273252903) (lf 7010501419716539875348) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 12148056197) (lf 116561924161620) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 126450683002952) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811091) (lf 6051252716781923729434) (lf 811091) (lf 811091)) (lf 119858310889483))) (node (node (node (lf 352267) (lf 981901273039798283) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 9371900851529957670964) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 1117018066946818144) (lf 14295916691) (lf 14295916691)) (node (lf 1157564758855778496) (lf 8560172052492199690288) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 5704491029) (lf 100060390408220) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 1026940574022451254) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862863) (lf 8560054939110678544396) (lf 140202833862863) (lf 140202833862863)) (lf 3391803)) (node (node (lf 10671579287) (lf 1144040757645852700) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 125357211058240) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 855785094202769428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 15503646887) (lf 126455380754518) (lf 15503646887) (lf 15503646887)) (node (lf 12101532530700077023300) (lf 1144040757645852744) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007269) (lf 7674593220167616217120) (lf 2007269) (lf 2007269)) (lf 981883684142137396))) (node (node (node (lf 918828891447050372) (lf 125358956036107) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840803) (lf 9150620987438333214772) (lf 3959840803) (lf 3959840803)) (node (lf 121510330671253) (lf 6272559594774731063308) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 1071965575314260038) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 112163071459356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916399648923) (lf 864793388808405050) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821471) (lf 8781541968785162420236) (lf 17248821471) (lf 17248821471)) (lf 3227975)) (node (node (lf 123708011454609) (lf 981884785868357686) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 981890277923536960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15973761226) (lf 828750302432985110) (lf 15973761226) (lf 15973761226)) (lf 98959536390155)) (node (node (lf 1515685) (lf 7084369478396991160372) (lf 1515685) (lf 1515685)) (node (lf 114912724082829) (lf 1117012568046501978) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743)) (lf 1035927976698888203)))) (node (node (node (node (lf 1335443) (lf 981890277923356683) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 7822284277342989189172) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966989007) (lf 9150593983432754987092) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 828759099599880230) (lf 1810621) (lf 1810621))) (node (node (lf 5436219409) (lf 1144050653250650123) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 9371810780636921724982) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558295504352788506) (lf 6272586616372495335436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 8560226106682844512324) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 15302492188) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 8043735281518988918842) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474425541) (lf 8559982885914686996500) (lf 128108474425541) (lf 128108474425541)) (lf 3408215)) (node (node (lf 1351717) (lf 125357211877440) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 15302492232) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 909361) (lf 936849887629803542) (lf 909361) (lf 909361)) (lf 100067101990966))) (node (node (node (lf 13221601413) (lf 116561923440651) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 981896881033134132) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 1117019159478976598) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773386943) (lf 8781587019075087368230) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 864790088797028380) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 8560009903114404757516) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 2214846487) (lf 125358956036124) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 9371954898024021098554) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 7010510426915794632724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 125906229502117) (lf 15302492332) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 125358956036168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669)) (lf 126455380754443))) (node (node (node (lf 1400971) (lf 1035944469373550603) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 1116991671688151092) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1117019166726881382) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283283) (lf 1008906378532012060) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 1026943872557383734) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 8560081960708442816524) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211583)) (node (node (lf 14966579351) (lf 954862088592457780) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 954875284074168384) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047274569) (lf 999900282278887444) (lf 7047274569) (lf 7047274569)) (lf 3539321)) (node (node (lf 12416508069) (lf 125358956707930) (lf 12416508069) (lf 12416508069)) (node (lf 1486230763019452426) (lf 1008922878454530132) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523817079) (lf 7305703374689027883040) (lf 8523817079) (lf 8523817079)) (lf 1116991672963498036))) (node (node (node (lf 1302673) (lf 1117012563684425818) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 7822257256844736544822) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672326) (lf 7231790286609372577804) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326223) (lf 1044957171689521246) (lf 3326223) (lf 3326223))) (node (node (lf 12215107735) (lf 1008911876090232860) (lf 12215107735) (lf 12215107735)) (node (lf 102816351084699) (lf 8486367067296275890234) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304993) (lf 8781695091172493295628) (lf 15101304993) (lf 15101304993)) (lf 3490121)) (node (node (lf 1008911880453079184) (lf 1144014372453990454) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 130857051963562) (lf 7305649325995941199894) (lf 130857051963562) (lf 130857051963562)) (lf 13690437643)) (node (node (lf 15637881009) (lf 8043600170231632674868) (lf 15637881009) (lf 15637881009)) (node (lf 990906280989769924) (lf 126459139686502) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144050661371723958) (lf 7674737335355692335136) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 102259413696523))))))
set_option maxRecDepth 524288 in
private def p28306 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73207bc04701ed019e029806680d7014c03543e180b20f82390c7590e991c0e3ac87208da31d6436846878eb21a1a34bc7650d2d1aa63a886a88ceb1d8433a40118ec20042377c7610e051bb637786ec8dbb1bbc36e46cb8dde1b2a34ec6ef0d391a2e377868a8e6f1ce439b472b8e721caa38cc7390e311bfe39c86fe8d371ce434d473d8e8e1cfa37ec7470df919663b486588e231da439e46e38dc61c42397c72f0e851a8e3a086a28d4f1d8c35345bd8e9e16f232cc7490b79004632c80109eb701247ad4fbb827a3eea780c05f1e013bde2ea8ef6843f017c10f4ecd81623b321f9c06107e501de02d80768a53175c29442ad8bb60ab2157c5db055d085e02f8216832f017c0cb407580b601d2039c05b00e514be2eb852e8a57175c295452d8bae14b223cc5d908f10aae2ed82aa8563176c15842a98bb60aa230ac5d50c293ad602e8eb4823f017408f411d80ba0472091c05d02453b6e2ed8eda9daf0e2c76b4fc180723b427dfc64d0c411ad635a820a9f7b054407f4fbb80aa02dc09381109f73146c0124fb5817603f207cc15101f11afe11b809b1f691ade35f86b69f6f00cc050804e8dc31b841954fb586b209627d9c15509f205ea7d8c50302f93ebe05884449f5b055476f84e28dc31cbc37043798c32187c1b9437186f2186c1b847098dc61c22346c7610d193eae3a886a903453ea60a880909eb300e4762467b812e3d620e4c049039101ee33d807a9f4f107c0484f6b9ed601a2469c8d3064223a27adc23b1eb51c163b187049f4b017c12080909f4702bc0bd4fa185820d527afc35911e91ac6358807a8cff19fc03d46758cea01ea7aecf5d03911d2e3b2874b0b79196e008807b1ebe196a35dc72f0d753e7e0af80fa8de71d443794f6b9ed601ea33bc67700f53e767c883609f37113c263849a9f33090c1a8420980ae08227cbc31f06b53e563b586d78eca1b5a7c9c7110dc619ca338c6bb0e5e19c27b7c5df09921b4a112c05b014a08947b74f918eae1ba27c7c44d1ea5198e33187189f1b111c2764f8b8bbe1812794c76b0e4f1d9439346d59e521b523abc7590ead19f633e807a8e471c8c39c876e8e2b1d9438a4ee984de0a5235ac6b51dd209627c4c35b0dcb1b9436a4f879e8a0a4a7c2c5e9099618aa7c1c26f05253e0636586ef0ebe3aca7bfc6cb0dde1d7c3034f7d84ea0c9417547678ed21d9c7a34f7b85d61b543b487530c093de621080909ed302847b44f5780fe02147ab4f778ec21ad2357c7510d5d1a06023807b0d0203da7bac7690da93dce7a286049ee300d4768466b8ec619aa7b7c03d00e53d9e02b8049031a3d9c10586ad0ec61ada7b6c0491ecd3dae33a87610cd13da602d803300e519e633c807a8def1d4437b4f67831a07227b2c0b10a060602032c06504b219ac35fc7630d7d3d8e030841b01211a0634087510cf13d8602d8f568d231d0434846ab8ec21aaa347c7630d1d3d7e3b186768d670dac1a846b18d6619f2090c05d02411a0e34187410d611ace0e3865d8cba1aca7aec6b300f6197433e412580ba04927adc18d038d049606181249eb3096403d86bd0ec219d27abc03b00e51d1603f808106a9198633087449df73aec3014eed83723bb275fc05d02490d3e2ef8ebe869b0d3c045834c8da710cc2b18efa8ccb19943694f1f9e3e1b527aac43309d53d4e23187190c0e198e331875c9ea33cb4333c6670ecd3d3e0b584ec9e9b0bac2dd849a9e97043c0994f498e3209bc33186c905293d1e2ef862a9e1f3c3c36a4f458eaa1b163b286c49e7b176c79e465f8eae197c374835a8ccf199c3a986069e87094c1ad4f418896118a79fc5ed077611fa79ec27b05553cee06782949e7316ec14a4f378bbe181a79ac13311693cce0b684ec8dcb199c3724f318e2e118a797c7370cc61bac1ae4f2d8bd618aa795c17106b93ca633386e506b93c9e15c8f258dca1b363b486cc9e47113c24d46c78d8e0d7432f86e89e431d9c78fc7690d853c7613682949e3712ec3104f1981ea0ae23a6c74d0b793c5e34c87178eb21c5a392c7250ed21a5278ac5f30c851a2633186889e271cac39c86da9e231da43924f0f8ed21d4a786c10f11693c2e32f86d105711c4e389871d8ed21c72784c6991e0f1d643634f058be23c0e07a84809e03092410b4eff84ae05bc1b04efd89760fac1ff4efb8c063be627584478eae1d6439a443d887a020c22345278bae149a77bc64b0c293bd62f58321056d3bce22584609de3005401083b08327064c0c88306843f064410f82169ddf0ccc18144e187161382776c5db05b60c441544eeb8176038a774c7610d793b9e18783069dcb10a40af84de9dc7193c770c3130c413b7e041808d02f53b763a086829db70c3413e82a89db302240124195832606542e94ed788460f1276ac61309251176060845c9da712fc2004ed18152013a767c0bb01c9060e25f840482fb060c03f817c9d9b13ec765c41f088905fe045817e9d9309142cc44e180c2108c1f943c787060f1a26ec4e1011a1372763c41d078d3b16056804e9d8710741e24197832e085a760c4bf0c413afe3028ebd8c523aee3a98eb98ed21d9a75bc5e30c0d3ad6065811e9d6717943034eb188aa115c0124eaf8b6a0a4a756c27506360ba2755c197048e076a754c4c71d4f113c24c4bfb88662fea1ebc3bb07ad) (q (ReplayFast.packedGroup 6 0x4246057908f82aa0242846c42b0795422e12082192113064410b508782a6090c1b5834a8ecf1d9c3a95085a0f2024402e8306a10740ec75950819e52126a83fc2350472351283ec49707c141ee3288620a0f3017c1248090a0ef032475f50758c9a1902839c5170d6f17f42e9425984ca0c4c037822c841308cc12c86b7041141c61198189041541be0ab80c3020141b621483ca8717108c1c5506b82b20bf4124834aa0d33c1c3745067865a0a0c1804f51864a3d42832ceb90c4d418e265889d9f0a226627688878e6e1dba436c26106f5217e0d882a88f2312f431040ed817a0472073c0ed002a039a30bc61710be1e4402a805310da035c413c44b026e3c5c23146178f22209c44c8617113a01540298487110e21b4265816b1e9e04d4817c6970e650ede124835287170e2c1e643af875e00641db5027807e0fe480ac3850761223e2e7852c90f71324276484984fa0c1a413c827111d20e626684a0904f20e430b889d104e1d543a987150e4e3ae48178887202a2124831887b204e217c287905907d611247ea8577049616642108461072e3bf2813d02720b5418e02a80592026127c42f844920b541862298478a0bf0c7c176505d837e0aba817c8270eaa1a5c8178790a0b312ec2ef850f07d612b482c8576a0b70e9c23c50598b021314313505784da0c8415c50558b9a14a42938045070e0ec2829c3110c41414613d82aca09f0e9c296504d8db23c1c774504b84223b9a824c7170db1411e2878576a08b0c64181504389760fac256503d8e6613aa819c513004940ae264849ca04f015402c844908a640f2798c05500b2404c2268f310e5140762dd82ee9073033c02a8053104e1d5434b81370f21209e30b8f371139203e12483508f7f05c427746178f7e193c413864d110e185c36d869b20391fde28985110049185e3df864d110e192c44c861710da178c26286d31071185e3fb87550c2d1fde3df864d110e193c41386972039185e813887b20661efc32588990c36185c75987f70bf640ac2e99043101e0d0c32485710601410e02a805705de16d4303502b80aa015c1358283205540ce3df864d110e193c413805500b2112424f872d0d3a4072813c7bf0c96193481384530911409e3df8619206612b2811c45309591f6e2e484ac8f7f2124813872d0dba1f6c44384bf0f7e223c81190418bae1882811c05500ae0c3c18a9022a07f0c3c310503d893e21ea81dcf9106b940d63ab8eb2a04f1f6c4439015204e21ec81a8848a073037409b503783720aa281ac7db110e134c3df888f0bae0fac31084b1095a0c3c06585c902b21912819c3eb1091409e02a8059093e113c436501580aa016425b84bd204d1f6e02a80590fb6405436d872b206540563c887db00aa016480a882720361a547889033909212ec260902790f6404c42f50158fb6405402a8059204e1914262902f0d2a3c4424e887b09762122817c05500a605ac09a47db911e40bc407879100aa015c2eb86210f7e0c5477187db104e09bc80d82ef20633dd434a502f911e175c310830f0f7d40b61088578a0570bbc40750298a1e14a2813c05500ae0c641768333101d40961088300a047203c3ed902184de0bba80fc26106e5406e02a8053202d40562f988990bf61fdc02a8053202a209c75987550d2e406a80ec05500a6406e3c8901782da04d280ac86d0be622642fd85dd0b7e015480b887b1f36405439450178fee21b480b880f0616188425c879110be112c30387550e2a406606b8462a02f015402b827505de1b6480ac7570c0d0bc613a832505e1404e226849ea023012437d86f70cba19e400481c8a01f12ec259500d87060f12805c03f00e93e9e0aa80b11f4d402628a8576806700cc03a40f9818603e2803c05d09ae0242802c15701860472254c4a91d69400e064827d0239032e08e8121019612b2358c055009208f40a286b0a003057407d4f5d883e3d727dcc51d1f713d6e20f84e28d73063411d82e704121ae435782b51eb509a61218268871f0e3c1c685d29fff00d40274ffd8e9a0ec27fdc7210e5212627fcc44d09313fde2e386149feb09ec1544ff3881a19d27f8c3831d853fbe12282689fdb16443204feb8a1e149a7f4c08b02f13f9e0b0834a9fcb1304310411185ce05140884fe386a60a0c1834fe1866202427efc0ab009d3f7607280ed017e0aa27edc5991fb314542be4fd78e9a0ed27e6c42d1f993f56287857c9fa714542aa4fd1817603ea7e7c38308520f127e6c63f1ed53eae7d5866c99e733cc29b8cf89f970a4c36286e706b53f261c183b09f8f008c1d94fc58baa18827e1c47d01ed3dae12885989ecf007c0e14f5d89ea11123b4c27d0516038a3acc75906951d962be850f0a3a070a3b1c15d01fd0f1e21583c68ec300dc027475984a219023a8c08f069519c6015818900ce19c410546b580ae062435a474f8dda0d723a6c389070e174a31ac2510c6a0d4a3a4c15302f11d1e36686c28e871cdc27546bd846a019604b802b00c91aae35586bd0d7d0b360538072858b0b142e582cc8d6b08cc35a406580a6019233dc0530cf51d060298f6a8e7f01247ae473984763d9a088c0550221071e02481c680d3014c034420b80ae082a089c0550225045602a81148783012c1e043df80b20f7a1dfc04b077d0f0e02583c2839701240e541cd8092) (ReplayFast.packedGroup 6 0xc7c0b6889ca387098411851c18ace14a27a9c5e31ea5449e8938eb2a37f0eac8dec1c10a5946ee3ab8f8aa12b160c84a51b9829e02428dbcf071e3946d60cf8298a36706d429751b1836a14a28d7c1b5046146b67b68466a35705b4277902f026546a62b98646a34f17cc32240eb817a03aa8d2c26304613e567ca8628a347059418c83769e733ce42314f518bd63d4289ac5e72269401e0ad900680d300ac03450a1897642828d0c09900cd1c4e2258712a133055484c4839889e20e28b4c40922d1453e0ad914ea2c302948b051438052450a868c4bf21a1467e0a880fa9f4305747d0519d86423cb28c1c0a700e93bbe1858eeea1f3193c87c4f1584fa460a10fc249043d1e7e18a879e8953056c25442478c963c520cbc247032d466e1c28478a333202c8cbc05500ae40828cac42d049602428c9cf09052946462e58300a31f09841bb46638cc63ada8c6c5650c2a15442a78429201a077c29551878ad6461a8c5c283058d46262b480f2a30f0b8407951858666190a87cc33921f1460e1868300a303173c2aa517f8ba20b2a8bec64d0c8945ee2f685e30bd231928bcc55f0ac6317a8bbc5fd0a1a153a8baca3317560374488517397a215745e75171830e08f40e34033814200ca8b7c453095d03b60ad80eca2db174c3a6916b8a32009277dc5df1df6189a8b4c37f07c1459e2a39100806300c41ea839aa21f0c5488751658a360fa42bb5163842208a28b0c21d22bf00fc039515d8072013a8adc0190789440e29d9102a2b3130423c5157889a11828aac73309dd454e8a5875c8ccf199c313465f8cbe18228a8c49509bd45160ff9144a29f12ac08f421f85e6087a8a6c5d721b9452e39b84eea2930d8427787370dd5451e1c083dea28b07c4294513d8976100227ec4fd2279450e096809500cd4506293913f8b9a11e289ec5010c4144ee2868526a27311c43105137830e071a89ac5830a7944ce2c1832121293db638d86cb053108ee11d8f6ca2630d8c31047678ece3e2a897c235030e1d0403483b90cda1abc0e4512d8bca44ae7b98f1c9eff3dfc77451298a1e14b2893c7550d8a3c72892c7550e2a119a6e0c50d0a511bfe37f875c8aaf1b1414c45538aae171c2a94cbba24a37040958cbaa24b04b40938ca6a0b7130482d51238bbe189a890c3eb0aed447e0c391089f1b3e343044f0b9e16182277bc6c71dd103ce2f98ef681e303cc078865a9f9717dc16b87a28d0709b47e540f7839a1a0c07b511d88e61882832d0650e61446e31587438e861dba88cc35b222f1bb43b851158d8a0a52889cf070e694446199830b06ed443e0df888f055144362868554a217036c7a05109846a1cfa792cf2506b9441e1878302a20b061c881c23f03911c1e3798706a20310ac1e650ff8b1a14542a74fa1849a3e8287ec3f921f70e141f950f98bf6190a87bc0a300e50e4e1c985d2a1eb0eb4020852ca1e705c4878d03b0c1143be38b86e8a1db05dc21d8504a1d7162c32150678616419a874d0e901aa036c49650e99196035c52850e781f6006c04850e589361c963928134a1c70c2c31050e18bf2190286fc5e10c05437632a8ee0a16716cc2da90b2a14f17ec19c90a6a1b7054c83c50d985c21e8a850c3eb080540562948527008a40527ecc5010305341e14080df055d340e26484989a030c841ae47c3807e01da3dac06100be3f623d8c5f50f47194c30a479f80b6017c0df822e8f1706c415847758f4642843cf878b0f861ed43ba806100b6006c009805d090e03943d8844b01ae03d43898d011a0e340c262849709fe12c43dc50d780c2016c7694f8181ae3d023e1cf810f853f1618882a88f171e2c3da479b8ca63f123c5c089010a435c26f879f0f36428402e90d901ea35cc86d878b098e1e1a86dc10f0f71436607a8da0a1af435c3d690a3811201f4030805b2145435e25d87aca1a3018402f8fd500b6007400990d0a153018402f8fd49f031e7c7c090a8a1ab06e429450a98f6209d42f290a8a1a7349468a812918f542fe25b90bea153018402f86070eaa1eb4854874b0a0e15f2854c06100ba1124226900f0f713e063cf879b214242ac3dc805d0eea043c6b980f50f693c2e3aa880d8d8a3ba23cdc2e121522034785879f05b61e6c13a8f810ee943461da8402a19f3dfc14a50cd862642b2406c05b00be1e8c130880d219706d411550c984da431e06a82949f0303547c08294a18b34840948c72a1870c941a750c18eaa1b147c150bf80c2017426984b0a17b17947c750bb889a118a855c06100ba12e48554d039a0231b40948d02a17317c478c50b78d921c647a047138be203d406b84810e26118a85ac44d01b642ce23190b1852a42be365871aa15b016c02f822ca157114c25950a98f86016c02f90a90f860c4c02d805f03e208b2854c2610455429e32786448a87150c2e94ca3862a328a785c31300b6017c65b4d2780be016c30f8cb784c208b2651c1b1045d16de65185b71a4e04ac65b4dbd9e161db2651cca31b79429615c86650ebd414e2ed9052a147111420050a180360214080509f8cc6118a655c12d024e32aa390c7210ed921b6189886c9a2f187c1bd4ca39a2e04b465145b7824e04a463e45b18b6216dc23f509d8332066c2e9509b898e1c9c39984eca13313e427150978092061c00850958bce18a2849c1530121))) (q (q (ReplayFast.packedGroup 6 0x48d43a39056a14b177c8528f36a63b17f499085d2a6274c4c98e5329863e29f2993c2cb018f031c2e95325810201fc1a8532384fe0a040125321850a0a1c0124ebd8bbe3af2333c5df0ccd4c7e12781daa63b2c041928a9ca637341c157827f00493e3e06d85e11f1d4c662e882c69f2b0c7c7ca82eca62f0c7c1908a80a62b2b747568b3695eb17fc2e94a9195ea0c94548531386420c7c545531195922c9c7568b74a61f17dc985530d817e03042e9530b850e0b1a984c26f04da2a12860d0c11f154c1e18f9094988317846204a0b93ee0c9450553058c76174a7f0c32f1fc14c0e040807f06a54c061c183c8a5ff1d841024f03899a3c0a97ed2a70c054bee1218352a5f30c841ad4f03889e3c0a97bc74f23e949262279248a10317a4266844f2102189a97ac08309c94bce226844f181d4a361a2928d06014bc621d843901214bbe22a9278a2d7145c8b552ed874211e2391c723090141163aa87530e4e3ae4822849aa5d706a40db8024849b094412685529f273e4c21b52e98dde19a2924c5f124914b2696486c2a49303d492452e78e8e0a52972c44f2493492424d526d852a49b424052e38bd2113c26690810c554b8632591a725aa137a96fc26d01b60a5244cc8990c551ec617087b0a0cb419427652dda33a3c8491a52db85c20dd296cc24b048d41a68348294a5af1b1434252d58c96091c21691a6a493492424050b181b642c2969c03b01d142d613690b4a5a3020c2714ebd9d7a181a232c44d055e14b40678464a31b14348c652cf818e03f2966c5f90c854b2e9248ea8a5933c4424d52c78996474a962c31923f93c1622784c71e090ede18383b706054b0e2f38bb6a58315ac86c523d81b648f295fc3192129004600886f107354af62628644a577131489152b982e20d8277ccef90c0d4ade00b802307611ade2eb850d0d6d4ad61d1852ca56717942f08ac4a24b4a9c8928602a56317ac31452af84da179415b52ad8a7644221f1c41f07c60ffa955c42509c54aa69498300a54f177c2f285e115d94a9607d82c4a547144c0d5852c945710cc515503d9f36131c81e52a1884a109c91c529fa53e29ac2638a60a53f132c2648a58a53b0b142ff529b86ea07c41bb529986060c1402f9292a52f017402f8304a52b020c26f529385120a2c0125223a4464a2a948c33306e94a3e20180a708894a3612586428ae30c042b885d2a517193c1998644a513177c867528783be1852942c4c7207a3aa2941c1f50a594a062658743224549fe2fe81d70a1a159c2a84f3b889216ec79d527d84d60a4a88cd1190c5149ee2669122a3b314348ec52798aaa1544215c42b078949de8fa8321223149d62658efa9e773cec23c52738ad218523d8c5690f6149c61418343060549be141834306013d3e2658f4ea4db1b1438f52498e061ca291cc64b247146a618591a90c9e4922935c16b026549a611f873ea40f1324903501781aa05a480b521d8506487405e8306a4cf26744cd8ea91331472e0b691caa4cb133461a52638b9e0c028c9c26d01aa464c09b52618a2606ac294525f877603d46ce525d8136447a92dc5fd22d9496625c8453008a495e0208478a08b3d1c0859044a4ab0d4c18052539df23e2a928c28306111a0e1908682a49f187c202524d808a0ed2917c1d7245d492e06d91daa43b0a0c183921d023d3f8e08f8fe3060949261999190a48f132c31352458bee0b5c16345618776158492286068e231c443a952458eb61cf429e465984da17bc32c52438bc22812819c52f0a520eac8194f4386323d0a920c1d3058948fe2fe82caa15f112c8578f1c9f0f3e1c759523da162442a345c71b0d16041291dc2d90c2948e62f98640a46f00f403b523584da0a4a1c9c391072548ce185879aa4630c2c141832d060548be2fe918aa45b03748ed522b807a01d2914c26d2451478e1298228a3b742cc8f150178642476a1afc69d0dda05b41878ee70602042c18c901706be018c129822ca453067c1495227806608c2912c45b023612ba911c5cb1ddd48861a185fb0c891d3e3a78770a43f06d41144fe3823e3f8a8c8d1910c89487614183410601486e773830102b2047a7c3c26d1f0d4866038822ca42f40e490ad031232d209e06e8826a4273ba414a826d150d470e18991c2a423043c48845578aae181a907c59f06b548367a28608a337018401280e32335482e0b58900a41302341a95207899630ba8fdc16923f5481616a82c4a4070c4c3cd5201817a038a897c097225d47fe0b6843309dd420e18d9082a3fb192c8d351fb8642420a8fcc15906a140f6393903ca0f7175483d4f9d9f3a181a8fbc0db1f1d47d62f583210c5147ce32690e0a3e3193c32051ef9dd23d147c551ed8336064429451bb8aba474c8dd876ca1bf157486f51eb8ac6180a8f4c5830aba0d3a8f3c2c923cb055c061811ea3c7181c8f0c75523bf1b1438a8f38a15f42bc23151dd9f0e18228edc6c71e3947662b38526a3530ccc8d451d78eae1822232c39708c947562b2850d23a146ce2b591b2a277159489d51af84c246ba8e9c5e70b06189a8e8c5f50a9d473e0fe8230a39b358c2d28d5c8aaf155c3aa51cb86c23e4430251c99e0e1ca27a9c44b1ea546a632791a8888f13bc22386089e3f408478f8f82a38f1d743af87370dda13bc2d58360a38b0c7c5a1489d8996) (ReplayFast.packedGroup 6 0x195425e915d015a00e40c281eb0a0a3f3c0fb820305b60b54050847508d6121c2ec90e30c420d8c6b986390e7e40a41d98ed30ae6162c35c8103192a324c64b83d322e51ae663e8c6d18de31d435c8c768e7f008c010873e9ae7020c04092f50b3212cc8e083f127460eca0c2d15d014211d40c293d519211cfe146874c830b00e48ae80ad014202ac32a8165097a1414235847527ae0dec185837100fe020403e85d927b20e140c2863f06aa4c84066925b1f99061625e915d015a028405581650caa11ac23a80390a0a3f3c9eb93d900a60dec185831306220dc49ed8f01032e061439f8d8f1ae636746d28d9f1b0e04f420592ac8e7f014c09f81031a9635746ad8d631a7a41fc205853b0e7d4f6e25e85790b9e1474066919aa7b3059432a837b06160c4c1b88505010212cc97a863f0337066c2bd53d782ca19541bd830b062601fc0408121023a12ac00f8021227a085c7ea83b2a7ab040c63d53d3825200ac03353d187ea11024a4c94902e2240a0c0c0a902a206029e7c50d0aca14a299ec0c326793bae01a8eeaa79b02a40c053c781fe03f403f9011802a013a005d0110782002c007873ea77705c40b588faa5cf4b9c5c6816b12094b9e0b8816912994b7620c840f09d5435602380490575415e25b84d3095d3c9e06d911485730ae44e18563134d198e3318ef2890301140e142b993724b7486a895d1e4e26dc22582d912e2036c07a826d0be2415c14a89c50d8617cc32586cd0e3a0ae495e84809e4f3c9c24389bca0af09b4170899501ea4b9c82b4f27a5ba4eec4e08f2705b225c2793d2dd21aa257413685f101ea0b844ca93c7138a3c9c18c858b048d3c9e1368f271e554f1e19093aea5bb156c96e86150bea27049ddc55f134d4b762ad80f3138a194432989bd132a269c2af89bf138244ec4dc855b134e26fc2af89c10a1a14a40cf90d512ba132c9dd92dd136e25c41d2935aa777132c2f4855b27761c5477983971fd626fa86ac55b21aa270c4df8ff785be06e49e282a90c363fdc29453c58b9e14a29dfc30d055d435686a855d138143562ad90d5137d1c86390862aa45310941f950738bb641ca861c5830aba430a776c4c10809252e22283e5080523fe19b837091bf0c449df48c991fe4f143aa86c51296251c170856b1f961e8c46f85cb0b8e3bb429492291191252e4a3894b11fe23bc9e388b3279309848b153c7836a22ca4a5c94711fe4f244a593c50eaa1b149e6834f27a2067c0dc93c6a79b251c47f93c50eaa1b1419288df279a23247c1819f27a24f3c18988b2a7a3160c4a491c18a1e47029e7c8ff128e4f143aa86c5064a237c9e688c91f06067c137894b05aa0c643a98eb90e2a1b5c89184c5116609848d783790452081c177810b123a143c296904f072e0fe449584b122ae24f29e6c31103724efa9e5c3f109594f264a58563121d4f169e288b2a78f3e0c46453c5928e098418981b504524f0c4a58f8b0ab614a4286855d12914f0e3d882e10ad63f2c7558204a7830b4479e53bf85a23fd29dec045266d4eee399876b09d6168431352c5898a4b141ae47478bd61d1a9dcc53b0a6a39d26dec5eb1b7a3cb2359c1530d650efe2088381077d066e10b819b0aed0db61b683670c413f0e0a58fc287ef029c20d83f700ea00641f953b78a1e46c29dac50f0af14ece9d386e6a2df12e48b750b7a16e3ba295ec319257935e63098d789eff178c7bf53b18a2a40b29d7c5e91b7a3e129d6d11726554eae733853b1cbd4ea63008490a74f1b5c9cd53a58c0212329d1c3eb201d4e860878f9aa73f037478e539d84da433a9cdc26f05d54e6606e8466a72f040c1ae53958b9e171c16553938972188284fd09f0c054e4613a831b056d4e3e2ec85d308da0aba812c30f20494e36816821124c546be18991aea523193c9485163861e458a034c09700d1469e32591a6a6730c3499c538b8176467a897c04b225d03c602380f0a31b17d48c6425d84ca097404853698c9a12dc9b450b1a21609bc858538980863bc407245178a2e0f129c3c1691e2d469e2f9864104a2469a9c2c0d51dd14e0e0d8823090bf0c5442f45978bf2165c321538181ba3ba29bfc3150c414df602183b0a6f71364282537981623de29bbcf4b26eb3c2477453738c86092c94683050192047a9b8c17726d540ee81d8604a6df09bc867c0d5219d1e4632687909e2f113406b84631e2e3d2a9b6c37321230914848536b867a0cec048536989a61412948c30b252141a6834932aa1ab143486a536789923cb29b2c579032e15629b1c05b00c2100a9b0c2c903be0b3a9afc5c90b9603329aec3a70a4d4d6e2fe81d724f14d6628883a50a4d4d5e99b84b2a6ab14bc294851107614d4e2e785c705914d460e8819c8a9b15342e9532d82c20d420bfc08102fd03a602180e8a2f74cb45cb4c41a2f63102839c27b20e54d3e1d38404a69b10bc1eb534b874a115423c534980ba017c183533780c24cda9a3c16106054d16190831f12d5282618d8a08a687172493c4241848209142bc53418482085a99fc319069d4cf60ab80faa677011429351a1805a468299cc27d05554cde1c28024a66b023c10b439187220fca999c4790b92174422b8eb1031e4cc61659001058d1b1e3638292a5eb01fc97a52aba55612ca997c5eb20ad4cb65a5831b15dd4cae18f835c8e8f)) (q (ReplayFast.packedGroup 6 0x4e1e1e78fc118fd4d160fb8c7a8d7f080c63d46a3a09a4e6a2a2c6bf06b2050435145438a8a150a869c2a91e7a01040724bf3923e2fcc5f08b65270e2c5a649cc9321a547168e28b8e99c333845a4831b15d94c4e5748b9106362d12544ca8915320c9457e4a8986420c7c543498199c20c8418f8a8892db26444b68981064a26924c8d34512fe0c6c4c8517ba62645ea9f7ceb315d12bee54b832515f53b9e1878ee691434fbc45680db11414fbe06a80d712bd3b9e773815906014fb649780db1199234606d80d711a14fae18f832115094fa6064811ca7cf02b47ff532986424ca2593cac9164e0c6c5ba4b3196622b4c18d8b7ca58717a496153e583724702184c06100be017418283090c3e17442595019889a4062787ceb31e1e3ab2651c05b00be328a9f1c4c1074e4d8a0c4cd5d1a6a352c6a3809f031132e665c919ca7c3018402d8400a6930c2c9a450c59e26127a834d0a9112936de189830b0ee9348613790689a1b43146864cb1996236dc0958d209977017c02e82831dcd32ce0958cb2993332ec64c5319a1524c629efc33304c21dd29eec087010a1dd41a551818b9646029edc07d0026013a9ecc7b5010e02242cc806100be15ea9ebc06100be15f29e9c47507694e4e2fe9392996f016c02f936d0eea0c4c65b536d80be01749b6501f8626407a9c9c1d70aaa173c163536d86160c12424c05f00ba0c34424454f8bf214542a753198f6a4c629a3c5150ba54c66448855f106d4b560118021051944fe26083a7227e413a6bccd791aed08260108459201e082425652ad920a42544815299861e0874121830702b20242934c02502364a6292dc50f00420844145902d1faa3b9c213811b07e546f61d691bca4770844187916323c708bc0528074a31b144c0d7904ea29f06d48275143862a06c411440d384e6034c14a513184a215e2891c4271ed544160548760a1231314821507f8b8a187402f805b269208b43ba4fcf8baa17642474fc78aba29c27b9c5e51ee648d2464c8c912993eae0c38fa3846a07227c4c5e5207524c649880db119d371628a85788f3713043cd4dbf829e3e8a6cbc155029e488a6c8c33325aa47f4123830b0c9e36426cac2ff095215c26c9c2e1203d36469b692909b1714542c585789b130c6c756835b040e478a6c2c34901f5360e98680249b0317646bfc2c70596057499380fa9af7193c1898339203d35d619983729ae7403c07684ac8a9f162c2a74d6b802e3f1a6aac58b21f1354e054817a9a9f192c8c692389a8b10b48484d418bee48ea69dc2e3040934ce2168425201134c60ad93469a5f17e42c585509a5709c414a4d29934a42544d0417389d205ca032c359046e0192691c4532745347e2ec93929a37132489147238bd21c8c3154d19889617a47c284cb0e45344e25b811e8e0f0dfc1ef87070735342e192827505d1325610883050602173c064914f0af9324e6858c931929030605e80c1095d34461698ff49a1f017c12593789a1704b464a4d09825a049c64e4cfd8b924c62670cb9515fe0c9454d467f8282027433f4cdf883a0f2a66ecead06363e2266dc64f26d6191265cd1171a013296652812b024e32e2652cca5025a36fa64ccc991901325e64b8c74998f3f4c2cc4cc39a3204a46944c999a5604a468d4c979a1e04a46914c95996a049c6504c93825636ea647cd2f191204a468f4c8d825a04ac6e246c180563eac03446a382e61a8c36046bd803e038a00ec01d07651ae698680e28d4b427410b46a182b20bf40654001812a000234fc6a50dc610da2d0c42521f5147e24a811e86c7427478042c380fe02342204111802a0442160c27505d508260ad811c830b057c07f400b808a00941d284808003059432a84bd0bb200e48ae807f015a02ac282846b00024cf49e380fb05aa0a1c00f802106f60dc4188831306720b0c16092f5264e12cc00582050a3e0fac1d9407980ae015464f400b8a461202000c1650caa12f48ae80ad014211d42828fcf01560d5c273818503d6080c0fb8001001601e41048363027e36542d08d9286c7014c1b18d511a66354c69d8d4f0816061c29b926886c704b408181731b2a36446bd8d850d4214dc35791048413365c0818d5480f301e41048049046a0d8c35c869f1ad51ae609681030d7a360a34fcd6f081619ea1b1c23500920d8c11a80490d3e04b408186bd1afd1a7e6b3840f0cf50826104869f1a82040c6c4469f8472012c1b1c4170cf508266c581031a8901e61b185a5027e01e46c082091a110d8e09f80791b06342c104c12d00c9002e2a982090d3e08d41b1800b027e32542d28c988d3f31d40818c8c8017002c205841719f90d8e64981031901002e0058c890206325a005c5370c2e002c88f83d3198508266478cdb19ba338466f8cc7027e102c1e98533047e002a000c1650caa12f48ae80ad030a028428280ab00fe1764000913106c506260c48208895731e463986b518ed0d8e01c81f704060ddc185902902420474255913d022300841d9400182ca195425e915d015a00e40c2850503ee080c16d82d508ea11ac05580a106ae139c2ec90e30c421ae41b18d73205218e439f83b31da615cc6ba8d11027a04a40b9869f0d1e19ac03393d3000234c40888d369a23344c68886b51a1935d609691430cde1a8c0b98103028204f46ba46b982ca) (ReplayFast.packedGroup 6 0xeca8bfc5c922fd50b62e385cf111d45260b69148a857130481f511b8996446aa14c31b28310ade36882b6a4a707dc297459d8b3a494aa13c50b0021509625d8ee2a70f193c9c3521985fe4864949542381ea506aa10c5f51b82077c886541f9d96107c03f84e2a83b381c3098deca8370c9413a93ae997305b465c41d983b20672a0cc2752171505e2f4831f1f2e445e88b862aa82b12fc7df51e78bf649c4141834323cd504e0b4932aa823075c90252878bea14342b293cf250e49e2a07c5d71d81503625f903e9ea7035c7a9521f8626098490f540b8aca3f2a9abc5d105060a1408e9356a81303740995407875e0ed401f8ed287af10cc1eb540588421112356c6ad0cd601a2a01c3eb024150062c590089b0b17ec1638d85059535ce1f58d7308b60394021803b21414ffe2be8577049616629e9c04327a50e3e96a838ea7fb05ac9fdc0f522e54fe610a819c852f09bc14b53f78ad63f2a818c10f02d20c6c7a5903105814e1e9c38644a7eb0ccc9c3928a9aeb193c1858d74a7e71ac42e693a2a7db0c7c7c253d584ce0dea9e8c0d501b623e29e0c45307d635cc23c46ab8a1e1ac489490a1007a088435553bf8bf2135c2ca8640a70f193c1ba83731a8a190a9bfc76b1e9b1b5c3938f4ca6f30474091815b09594d161c783c49fd302047f4531b80863f5a96bc5691a81294e9f680d701aa294a93fc03f1fad491632a90e28eb31d64322507d86360c945ae4413882641f290dc30f0422496c90d517985be217a3fbc7f7037e14b28b9c0d5020a4b5c78e488f871e0f2223bc1bf0c3e11dc44782aea2e3176c99185d2a1fb4c5c549506589924192873c57d045e109c87e50a5a2f245ca849c5bf21b9423e011821704964592838c211061e08ba82ecd131f7d3fce18d81691f113c8691a8f2123e93f0e18a9323055d3ece1d491589d8f05a48784c318bca178c7638acb0bc230c493f8c2e9d8f3b1c2ef85e318653de618a905c9eef0c540d88d109dbb08ac118861f0ae61002763c5e30bc2162c6184ebf804200640714d0f9a1e24a406a8a4c9a1f035c06d88c699170184212908e99130c2c1ba4c87829e354a642c15b1d7d320e2e485d10591320699e84910bee0b2263fc5150a1e15b263ec6531f9649140f4837298f7053c0bd4c7981ba3d242334477874a0eb423b931a98ef12ec63ac5db26fd31ce1f8857698e30c9413a80f5214931be0cf904e98db058427146fb842215f237cd0a107421afe012851d042a1ac61f5857c8d5f06f407082ae8d5701cc0538efc8d4f1864349c3ff059a100a340c5cf0b8e0b1a33cc1b5238119be12890928cbb02f408f4003881a026424b81130d261a44384866f07c2000c033454d813a3fca2a5c311278112ae2cc84270af90f061f29008847709f49df41cb88364f42004cf7720e1001e9fa80070396322a003c6bf19124c642a58c85015a001c11d841d01220f04129800918e2092c1288c7d06b24d14255423b8a96321405686bf19124c640048c71000e32042a681cb19161084048824f0496094463a8c7718fa1aac11d41cb8d7e072a2a6c0ad0d7e322498c80070a6e14cc63a8c8b049e3de22a5c6bf0b5a3222215c38322cd10460568090881318fc97a42b5856a071a1e1c083009d072631c85d2831b152c2a6413b8c82171c2bb4007800e3204046807f078a003600c804e800f003463a8049039232140038c6d02a231c404e840b02ae31bc02a813b02ba31f411e86790d5e063415993c6800f0724642840b001a31d4024813b001231c404e800708fa321c0b0815b18fa31bc11e82b500aa19e4357818d801a31d403f87610811001e0e48c85001231c404e840b001a31d4024813b000e31f40ac8c6f00aa063421586790dee0f0c1e98411191110ae0068c75046a4fd20c6c00d031a31d2208c20327a9001e0e48c85001231c4205809d001a31d411e8007031b14dc0c641c9a7ea01fc0068c75046a1afc644804f0ec200640138c73030e10440e481a38d5a1a9c0d144118a6214dc7638c80881345c463943c18136002463841cd897a11e20e5c5a3191103e60ae810081ef10241bf83de80130024006c1eb18f5002607c800901ee3202004c411190e3f0463f80f918ea1afc64493190a6e0f441be841507821bec32e823b18ee092c0048c6d02a24de49f98c84801331d435f8c890a6e3f0463f83d106fa1044643841507821bec32e823b18ee1be476e80f9001a0ad463d8c7d03ee07f40a98c73001231e2006c1cb001a3f0a07ccc8b0d7e32242d193f481ef3b4400c842a8013092c02f80a91a1e321407c8090800f052402382b5000e19e434086af001a0732003c007001203da063c0c5018d19d60558090882313e40548ecb190a4fcc0c6c6bf191103e60c382350816012c04f8083085a109c6438c8300b203e4638814309d219d4385818d079e457463f418d881610da07cc0590816012c9c3818d0df61bdc32e8679038e052c0a382b318da03e4637418d870206341e08537191106361c08411077e0f040c68c8b0a7607bc63a418da7ee1ac4636815103191ac6054847d1f66321a0c6c0a901f64cf407f90e7002a31bc159824504a2092c1278ec518f231f463b8c75190a027c0c686b0a7ef02342168c8708fa31b407d80151da14fce9f985ad18f14fd663c93f383fa31ea9f8c5370391)))) (q (q (q (ReplayFast.packedGroup 6 0x42ec1af871a8e973db48854707891e192c2ea8011135e40fc25f8b9e8deb4cf416446bb9f7240b2350ced70ab116163ed9074802300445d5439b82d2035477b4011935e00445cf839b0c962c2c63b8a3322ea42dc5da450b87d612c2065c0cb096112667338ead0216081c9f9439b80222e7c18ec48905d7134c25d83eb297e410c25886b10b921a848be42799eee2aa213bc51526c900465d58011135d082e087901920920b0205bc7b11619004610580110baa2e7c1899415161602dc5df420b975600445cf8b0b177e082c5ab8a33122205a4a28420b935e2efc2ea8315282a02de4888f17178d00465d5801117a22efc05b864f135e0b6c18882611fd902de51980b7155243e42c58f8f179d02de51985e523ed00465d58bbf16162f445ab94c3155200445e780b70ab6075c69740b7a8020f7422680b7098a12648eb8728816f162c2fd91f30c922f1c18c90f280232efc5858bd1089a20d4419855d0bc2427c30187550e2a1c9c00891570b0a00bc3839211093d00462f0844d213e180c3aa875b0dae1c5439e9157005e00442dc850b0a120e6ca1386f5016e1aec17582ef063a082a008c74b0a7a09e413b837d0021530e5e8827506363acc3aa86d724220baa7f6c78b1ee20dea212d2290aed0e462e48391084a3fb2a03c5912471498e28a858b0afd43d610892630df51f0e1d690f508f11be637c83a9214101de03b87c3007a44a277ed4071df93f367e682fd27453f361f586b10af614547e654c1a086173425d83eb0d621a8425853cba9364f2c01254bf896e134c2e685c7095a15bc83a46bf87664e8c08d86bea97b06e481454bb8b164ec283ac4d320e952e61a285930c8552de25d90e2a0bb4a2c2df830b2446046c08c905ca96b162c8704f2f9e5e13baa59c2fd0241031e06380fa87330df41cc54b1837e08c2a57d4a9055d52b675c93dea4db17643c8506181ea09b493641138972418205cc0b9022552ae24a83f28227125408954a98ba211e2749c26d247938d674d8e350a6e3a4a966c64d2599529e18d835ca94b44842e69042a7eb114c75a42ff8ba60bfc352529f86160ccc94b93f48b631c0c2d8503d821e40f28dcc5770afa092c3524a0184ea09bc5004d4f8b16353a8a0c1850ec647f2696c3a709824502686ced7208d063e289818f0a51298e5318d0c996332c409581291a5932c600381271979326e02e91b894c732c409681271935296e94f8a5b14c5336670381031ad9027ea528ce9013e3362a52c09701323932a51cced025a37c2654c05300b232a2253c5d3084b129c2128390a943043c9714351810a21241a8549f861e0c0215ac5e305695266758847889bf526426f549d8ba6526e22d845900495266272864d0c85525e287944f27fd52562b58d40a9270ff480554918df6109c816548f81aa3c2aa46c3bb1931522e23a80e6a91313dc041807f0c5e138aa43cfbf0921521628e820f0af1520e7558578a90313d421e547f861e0844116478b862a1e2a8cac05f232929be0ac82fb27d1239e03f808d0889234e46988e711e5296e53784cd14b549969328c58a8fb13242638bbaa8f717647f2547986660c2c1804ebb9d663aec8fa4d83806a360aa3bce83277238b2898c249226151ce1f79472a8eb0d3494983b6a8e712dc26884b0a8e3367c0818dec816702cc2224cd580ae014c66a546f84224ed23a7c74f212951b62e585cf0aa1457e200915f07fd51ae0cf8f82a6a3083c28e9350a8d317ec269917ca8cf083c0ce546587d64022a31d3450ab151860da9128a29f143c8a74f1782d63c5aa2fc15b0241517636c871721751b5618d86d51ccd44561ee8fd486c30d847ce86e70b6a4452588d329162132b62628f32991b323465f812719590076009801ca8b70f74a2cc2071fa913b639986e702e23cac95e84eca7674ecc1ae44478866158c223545780b608aa7c8c35d1f223e2a468c8d11266035452b54558036038aa29c2071b895146087937581ba4dd2a27c58f20114b2608792c91dd1234e47388d294ab069c0d9802491cf239c52a89049e933bc40744a55864a235250ccf49217524c649880d701aa29524fac321063e27d2504ca091431513606a944a9c8b38cc39c8e449ccf0c6c16048e7863e0c6c4734e479cc2391c2d28e66a89705a4690544987d644f2a04c56b20294dd69ba9408a88f143c2b591b0a36f46dc34c544580e2038aa21cd571bca040c6cc5441a6de23daa1fcddd1aee37946ea8dcf196a08f60c386ad0479187618a861d237a1ae2a1ecfb7080950ee805822aa8733aac0ed824f27694cae093932aa627309c916895295132a24989542d863e4e6a07cc0c501f14de69bc84b288ff113c266847ea7bf0c9479642b58bca177c569423d847a0ad2923c5e9248d0f9e9ef8cb684130f9c1044c95861e32526c9c3131b254d0e2e69342a77f1704a165093897e424a357c3150d5d4bb626092ec9af70b546bd4d2f8a2a34ba359c2430d6531063008c40a1db12fc87650238c9a4efa0abc4b9204501e60298078824b055c0924ff78ad63fda999c4bd26654dce1a29372a64f0a1c993534388b24d0a781c5e91e0531062ef8c4087c712ec1f150ed8caa43b2a1bc383071a11e25d8cbb1178a132c5de4ff19dae3fc420054358146402aa19c23527e150c602381490cf950be01f838507f2) (ReplayFast.packedGroup 6 0x249c49783bb1211196622786588fef0c6c73381271f1111de23b879f037e1fdc7bc934b075a4c8a4cec16b133952ce1d29322a8a317248be544581ae036c4604513a09e4f8c289913ea84324e4480942911e11fde18a8d070fee14b42e786aea4170eec73a4f8fa88a05a49058b8888ff0ccc7c741738bd211fa04ec09d02e54f062e594f0a73b0564a5950f5861e43d2104c4bb0411364e3298d92a6af1934a2845118a22530a654c055195103e615f80f8a5db115497650e7a1ce15e263ec2d718f9486614393569ae712ec6b942f785ee4862869c27b21a54a6602d9298a6e7022c9b9512f805644ba954c565284149a62f2939c8a9b12ec9e04545828615320a3c09b0a89000e0a380028df342ac37c4309861249a20b9c14302e511de3cf84768fef1e7c3fb5297a52e4aa2a76c56729d951164808171128d03060609444aa27035447055119cda39d41e78e7aa4ab0c3c92a550f80863f722b8c5c90ae1469603791a4aa1b13f420252559dce4952a7ec5d1053653f2a78c5d129e2415aa85c5c925dd54267db8230a2d717e48b5474d8ba61d34237937caa0f174422b845525d60ab29ead2f10a0945ae8b593d486a3021c1a8550597223b1c4a955039d8e22d2a80c5d129fb4bb4a7e54ff8aa64bac15854fd84fe154c7d99322a10b0d1c1a29084a9f717e4a4e54f981ea4cbaa7bc0f509050dd607f876302a20dd2a7ac27505dd53ce0b584ee9b7303bc561463582b218d2684c34d02fa058a670d20724c932ce2f285e115c926064c08ce0992f325c6848cb31b71490e2f2924295a317842f185e515a15316a6282289e2b180478a54f189a629bc8be54ef8bb212f492244a982b612a2a76c50d26b953ae1d2827f0aa553a662684c71879539e2ef8628a9cb12dc9bc54e3a936045c80754e1a24e2ba2291c5d70a46531a9b0d33d26c1537e300848ea9bb4ed47ea859107e5536e98680e4a9970e94a6554d988aa535e22b94ce81df535c077855b0a1e46c42b1855d1361535e077855b1fd617f40eb94d58846403488654d3a93612b2a68c1b91a21533e0dd81ab0049533619a82c48a2714442898552a99714341d6933ea99305a44a454c788d6174aa62d22b0459530e1d18526a06714bc1d19032a95f131c62e546389963ccaa28c5fb06921364322542ba5a2457aa13c4b70c4149969328c44a7f7114c25c9379017a12ca9eaceb10ba54f262e684aca5a301fc96853af8bb2114c2e953a7806a11e299fc5d91d624c7246fc33f068202422a9c0e111bd1546271815b0965145e2a985510852145a93fc3ff24fe100277cc5df09923be2917c2c70596057428a80c6a22f02f40915073a14e10b487c4c898632445c1ae48df81be0092077c0ef26c90b3e0bb82d504ce0dc2077c56301de2ed213cc32d191103be2f182790bfa158c98c855b03ae0b5491790ff12222c2c9b78a3304f6237c16780ef177d0b3e9a1907284f317f40eb856316ae180487f827905064cfc18c82cf135e4cf488340ef899a113c16382cb063203bc391538d82164e9a9bfc31f267d4dae28a931ca6cb1804852533f9e6e1d7c3768ebd0b460d6a917c32d05aa48ba46fc27b0a96237c05d82caa503169c2cd92808ccf132c33348dfa5d6237a994cd2f1b17065c6c552bf861e4e3293bc17727a941f605e80e48d4f0fa43534f159e2a47ec5e989af214a20dc1858261173e08448b193b10a2a15f412c81b30b1a0fa47f092a89e2b2f4c8fd8f15135e28cc008907d0eaa1b14554826d0526067c9e44f15802243fc83e8bd3135e1d4c75c821124ee3c5495f8bcea4ef08449d88581267e3c52908c5a90b3649da8fdd0ff23f62aa2099c32526ce1324087937e800304cc0008136a3f724448fd8b5697672ec426484cd17652f4e5e98bd085830c9475c8f7505823cb28ebc0f5275d0b0626291d7058147de07a84cd1b79475e085916e98e312f486e4bd396162aa40088bd318e22ed28e3c4bf18e943fe0088bd2a0fb18147c585e5155d419e2c6858f01212c461da83851da52a3e5888a8f162241f457844238b1a43fc211900896232c4418d9329155d1a8635090089b2b05a48b9480d86660c2c2fd90a721f2365483347258e4a127a008c80d002217645cf89af09823b8a1afc21106bd20364068011238e192c2ec8b9f285626ba8e3c80d23ae471c85294bb135d475e00885d90c9a12f481f89ae901b2d5c488801104f2121c5e38b0b0be6192c5cf84c1135e31d451984ed01aa203284fc5a91f3909e65858bd116ae24445da8eb702d2427c3af86ed06ba26bc18d8278a38f2f445ab8911178e18240b691c6a13f2f444888bb51466178c9b741bd8b16427a0d6c31508f252bc22b8455037a06b4012517184b6098c04850bb8586141285bc081009d427e8b283c50a9d41862e885cf25da3ecc8b8505d890e05f2824c5f90b1619227f6c083011a05e27c7c33927ba4daa7b6c5f120c13c9618d81711e4a506277bd32105953ab62b68d919fbe081263bc20500723f7a383d2d5268915c62e685d128c50046008870706664db424782e11b2112a6254811f051615c241ac177012120ce269905c8fb705a49fd470797562d5c3ed91750e0e2f1c24785f30c96175400889af173e13b481f8715097642ec5df47db8e0e123c3258011178e24445cf827d01ae26bc63b8bbf0422)) (q (ReplayFast.packedGroup 6 0x15e40c68e610a850ac60458fe90561150e28a85310af2150c7224e5d81fa187c67087b52a0e11e41868515062a176c15685cb04fe0a048dc8039266d338607e861f062a0a7c15382db0bb60c340708ce128560d3485b931f1cb950ae23a95549cbb35ac72e531f81fa0c3418a954ea16f03f418a861f072e398eaaa89be99c314543da8eb119c215e485b821699c306342a18d90849f4c7c07e824f053a06dc0dc81a9062a0c3416d85db2a7633847318fd725d70ed42e3908e9cc726bc4b6857f069a53ac16680ad2aa1338607e830d062a093c0d4931f0c3e428c0db81b9054e0b6c97682a125d625b4a1584dd069a3384731542b87d6410ca718f5b9eb650aaa9dc1a9061a0c5430d92730a2a54ec1f5848909ba3b5c16d830d03722f4c30f90a3036e06a4153834d062a52641fa896d19c23a5474781fb07a63a62670cce113dd4c7e07e824f03724c7aa75c1fb1d2d15fe880851b0afd4cd61508478a24b0ecc08893370a3644927b1c61f080a100c47380ad1ec5093e12782ad01fa187ca7590a3062a4cd47b48039009a5542127c48b2aa603f4a7582db061a0c5407080df069a093c6c8896d27ce013c1009557a1fa391aaaacf6927ce1012127ceab0c3e1e8ca98824f0955554e07e861b24e61242aa8c61f12961012a75c0fd062a53acaa8548d91a62a3c598948d1301021e0438fb8aaa35544156828104fe173c2e585d101fa0c3418a85db137e44a401c8d08aaa303f414f85db2aa240a42b3850f225217fc3a6555181fa4c7e18a89bea413526c25751e99fde4c7c10250618ca249ca7ecc08f24112dc65b991e916e138c629a85331c613a5e74b8fd91d0a0f547464e979d22418474b51d18ad2474298bc1b92251478e28d908fa11e53a259fcb3f171a0c6c5715125a7fe023caa350fd8102020c2cc4b31a1fa2cc215bc5eb0c520adc3b650fda1fa0c9498b8af6872b0fc41ca4ed9a2f6449453f4e9b8ada429474d4b27a3c608a2548c5db284d29fe5938a91063e0c8453f438d8a363b5c1c691b8810f017c0438ed8aa9f0b6c4b6553b8afa54cc2bb4bfb97f62e8a684cd09225153fe855946d29fd4e0e25b9224939f550c63142ab88ce273a150c5cd27ae3ac207ed545009a0a84a3e81b12a8a0134150947d037206a40568fb7055603f2830c3cf1d153f661e983d11d0d0b7683e83b6855726fca9d81828543551416d8fb700fe0a8413e8edb26720edc42f81b901be1be408f42a1aa8a3edc05593832a8a03f40568fb700fa0b7415082a9055606a40dc8fd90aa50a86aa285cb00fa013499180fd097a0a84830934b137d0a86aa280810ba202b47db85db0b961a9403e804d26460a0413f80fd05ba0a84a9b8fd980fe020c23a89bf097a08247ec82b0aa9b217c4df51fba3f62d6c556832117b1548e25f907aa9d73fdc4df5037a9d640da684d33723710ac6272850481fb03f403e954483ab17d424840fd89160ac442f828104fa174413f878b01c2547ca36812303620b6c2398c750cae183c07e84dd1b223424a84827f04b6098c0ea81da85630ac4245533584fa4c8c8479548a2030f34880838b011e066a732ce651cc3397c1e98e608d4f0e84353947a85630ac40d481b72a3e008475882db2a4609f4aa2807f25a24cd425c93caaa47146c0d485db2a8a07ec0f080810922548c2fa85551dae46e2a91c51b2a8d51b601084b907e24de237cc6f9137d4cd608f83b68563122c15482b1266a53ac894533585520ac476d827f01c2548c04082172a9226fa2bfc3cb266a15fa0ead0670ad20754a36554b8b22191a9fdc3f127f53c5e4c689cb13be279c78b88b4aa93173ca749322aa87157463054e587e2539276cc51b2a623b642cc54e987d215f2955d2ab095d31b66368370a89f1454a279542a4cb10144df5207a4ca481ca745547842e12aaaa2c761009e00d41584dad9b5a0f3c6d8552f87d23f5293bd3410af11e8e8518fb8862343ec9ff42dda20a54ba16dc2db0f460c44a918267015249dc16e8490aa8742242be5541a4620cb499e82c48aff3b5c2bf553f9dae4234823551fa646547a7e2c4c108051e8e18885db05b61e8c7e282b10b96173c01a94daaa7b08040f391808f4707ec3d1553b875e0ed41c291650042146c2be824b042e039499c5539aa7214d429b8e76aa7338942998e2eaa6f44a499b8fd483ab419c0ea900907db0fb4048457fa11a15fa255c4ab0af154d604193feaa67092c10b55318af215ec0308fb885bb0c4416e865306f554be7b882b0aa5b010ca6d552b8c7617faa94c04307691e8e24782db06221e8c24585cb24ee1d84154552780420064072547d9fba0ac22a4c54926892ece040808b02f52ec65d98bb128fa2f32a92cc3b1896133463155238ec2013c07082b0a4ef195493b4fa3830e1ab47d1552188fa39daa8fc55305555476836908d2471546e3b1818522f93b3e15482ab00823b3aa8cc0f52a2d4f4e02193d300420392a87cedf1f5d443e88781bf2a1e0ac2a8bcda51b3e16946c752738bea0b7c93947118e221812a8ac5fb20e953ee0088a38a65750b49958ee8a9e33e0c54154a7864a425295ad1f50b3e4be28c6c4b71f7d261e89f83a7231a0704a4c48ad915a27244c3816d294d1e7e0df82af0f3e173c95a479f837e1e7c1578fc30b9e46faa61c50d29f53de68358646925f) (ReplayFast.packedGroup 6 0x181c3aa86971e6922ce067907d008600ec4df90a112f6272c85e89de8bbb18b48b245a785b6169c2ee46f982d222ca2d3cf8f13ce43cc2d38f2e8bbb0b6c4cf446783f2077c6974465967e4fac57d438d95ce2d0c7928c3a860f3ee49d742ab860e0f1c32e424f82e23cba105c50f033a54da0e7c2db039e093c01181b9205207fc16f820b22f60aac5a58b9715de09d44f99143040e0ba436b86e706ba05a44ac42ab85b6008c16f81cf0416093c9f29317037240a40ff82ab08ca11d423b838c88cb0e5c155917b0a1e176c1c683152962409c823858121fa402c3cf80cf2a5a1774314876b0ee21b5c38a86ed08ce2c946c48ac6871b27c41c688b8855745ec5c98a9d1602425413a876d0da242e45bd420b8556082c16d824f27ca4a9c0dc90290ab618143af86ed039e4c5c232847508ee3382232c2ab04160b6c011824f27ca4a9c0dc90290ab618143af86ed0eaa1c5436b81cf03fe42a428793170df20c54a589143204e00fc103904727fe4c4487e808d085a402ca4980cb07464c8c23293148df3264463f42ab84160b6c01182df049e4f940dc9029039e07fc98b92a72052156c30287531d720aac23a8477116d0aae15590290ab6143c4d089a5062a1be4a5849a5a54e18143a98eb9116d268695390290ab618143a98eb921520eac1d18fc3116f25b484a8ec7116d0aae95390290ab618143af86ed072e033c76c920f069d082e16d824f27ca4a9c0dc90290ab618143aa8715262e082c155890501ae26845ba42ab85b64c5c1cb82ab13430e9c5b542ab88ce2dd2105c2db0046093c9f281b92052073c98b81ff04164a9c814855b0c0a1d4c75c89a108ee0aaa4d0d2a72052156c30287531d72268418a82aa9343143c15594b10f3e1be681395352015082e16d802305be093c9f292a7037240a42ad86050ea63ae40e7820b262d0aae4b68d28841740a42ad8475019e0e5c9c48ed91ae642549568b7117062bfc1058a9a839f093c98b81b904760b6c186850f04fa073c37c90290ab64f9401182df134227cc16d802305be093c9f293170df206e411d830d0a1e09f40e790290ab626844d280cf072e27c44be91330ed61c544e185130555269616d802305be093c9f29317037240a42ad86f904760c34287827d039e268c4d0c04321524a9c302875f0dda26844d28e61004a0e8c4e24e6184fa0c3405e8303063231fa4d0d2a70c0a1d4c75c804304fa0c3485489a11cc20d3c8fa8319060602f44b883a30049398695389a10c0a1d7c376804304fa0c342c09047266e02f41818319241d2686021827d061a42a44d0834f06320c0c05e8025074a549a4d0c58313410e364be8321071933864b68c7f86ba05a445d4a7f898a1604a5246f984fa0b6c0d8821122c6096c92a41cfa7f208540e783528cc7272c06b88b487eb0fcc2be435386020d4c1e3c30102b20c1a151ca7f1662198c8bd424f80460b7c12790a50ada0b6c14782a31f6e07f40fb81eb04760d341fa83c700724c044b6804f1d2238546778e531c6643f40c386ad22063a6a1e3c34d12da38546b28cef1ca638cc745802f030e06860d086a90cda01a216ec38b078e15da0d6c4bd03590a8e01182df049e0b6c152829b054600d4027807d00fe020c37c8bd50ada0f2c16e8d071f7217fc9c742dd85ba33825eac47527a51be678a91fb16b62f645ea8915071b05a43a7424f804607ac0fb81fd0406093c16f82db1f6e0e341fac31504610e362ed83f504761be42e591810a2a0e3493c46f984763edc2ed82af0c36187c37c80391eb23a5c02780a908d6141497a946d28920eca37cc515091e542c23c43f59f6e176c01a829b0546013c03f86f907ea11d474b43f58bb60fd237cc3b720fa197405e86f897a73b5c804457f836227b2237d42111c10fd64df84bf2a19093e01182df0921063649c83bb129d021e28e808681fb4b44065402381fa093c0c683f500460ac663f8ff7062a0c3416d85db090e0ebc15882ad036e3a5a158c315061a187c30d85db0ba2172c2e7827f0561008e1fa80fd061a008c5e981b908dd0fd607e8023062a0fd47fb89ae87eb03f41868023262e2f4a011c2db01fa0c341a68023062a06a40c6857f0bb606e40db829d07ea3a5c4b68e6129d53a5e7eb92eb075d3986056876087eb093c07e8023054e063416d861f061a0c540d481b7266a0a740dc861b0bb6449415084870bfe0ac40438f690ec24f1c7ac807f019a500c769402381fa0c3416d8315031a008c7fb824f1d2e0ab42e884870bb6186c30f8e610b96173c13f83af056346e4aa383f507ca0fac1584e97849e008c73080fd18ff3fdc18a830d090e31fc1d74e61831a0b6c07e830d069a0c5473082ad0b9e09fc140896d2a8e020404580fb02f2510a730c02301fa0c5430f93e71ed23fdc932402388de008a722c3ad296511be237848e98ff478ca94446f831a176c7228c7f0ada4f5c1d683a526460ab42378af49c8b06347228e5d88ea0ab2011c18d01fa0c5418682db262e15b472282ad19c24404011857e9c8b03f418a830d05b6173c13f9547010209048f49483040933861a68a8927ce3a5a2a1d4a9055906369f2818d049e4184247418d849e03f43da851505b64184186834d062a187c30d85db17a63384a8384791cba06a414e896d289e4ef476b811107ca0fac1fa82b12112))) (q (q (ReplayFast.packedGroup 6 0x303c60b93a1183d20ae9f3951087870b6c2ed878b062a008ca0a82d300860aa43c5802303620f0a3d6c1b90f3d1e2e021878b037227b23c5c78b0f3f010c4f6426984d2191a3c5c3c3004511be0f088b7009d008e011827d0f3e20ac76d419d83c20b12072c5c70b9244c423740238f3e03940118f77137e1e7c072819d004518e62fb827b1d9e0b2c0f186150ca2122a2eed547011e0c422a9d1c518c5150e0e881d32a8d11de21386408427084c012438d8866247214ec43313cd0a062e6851b076611e213fc57d0aee164c84440e5871a09fc140829d006a039213fc29d071a09fc9e0848a84ff1e7c3c5838d04fe172c1fa89bf262e0fb6a6e83851fa90a761c6828104fe17443cf83ed29fe12e48558315053a0a7c2a18e45137d0fb61c685db07da192c23b829f223911de3cf83ed1fee1e2c4df43ed871a09ec13f804305b611dc06783ed0bba18e223bc043071a09fc2e5879f0f160fd4600847729b90e363cf885f071a26fc0dc931727120ab21c6c38d0086154c43f80df01c20c1c2f98c008aa71e7c0dc8e5d262d0e361c6887f2a4e1e7c42f8553137d0e3643f879f10be176c06f80e1071a1eb457d438d90fe038406f879f10be176c1c685f308da121c2e98fb9010a4f74970438d8086300443f879f10be033c16d80431fee06741c6487f8f3e0ab4415c1b92a99204e6528cc3000d1e7e16f80431802080ca5e479589b20d2a154c2a9171d1d3630f861b030a03fc0a890ba8d5f187c30d8121029e056c85d46498b8e18b42bb4639808630022eec8b3262d154e9be931688ef0e9498b43f5842e3c04045808f0b26137c32443ed8f2a204c3fd882b206221fa1c6c9a3131e25f445c903113c50aa61c68c56843b006400b85930b22085c1fa41ed830a19120d6c12102b2056c322415d8c3e186c7bc84ae8087057418a81b1035a0aa413f85cf0b961e2c0218ca30bb607b401a8d832a923f741f483a1043a3f120f6c15d062a06c4a8441ad8bb605747bb81cf062a010ca0a8601091a05747bb81cf062a010c65181b11a0e53f43578fb903da0794a3381ac83db05740218f77194653f435781cf0362450c10781ad862a51ec68394fd1f7200942ee938e8087057418a804303da098caa2404382ba06c40d68043053748ec01d90708087010c14d93a480870b6c021829b02ba3ddc2ed8315039e1934a138bf285370b6c2ed815d062a3ddc0e7879102fa06b465181b101c22c9c107855327f6445c6838fb905363ac42e9820d1f6a07b413183ed08e631d21f6c62d0c5e18c42bb816307d90abe300856c835b06b4300848d05b605747bb83150362010c15781ad0476073c9e08bf2835b05746518477035a4ea223bc15d0c023ddc18a81cf0bb611c4a4341ed82ba0c540d89226808705747bb8ca3039e0c540d885db262e40a428780430f3e144c1d183ab2646217c0ff94b107fa0fe423b94da8087057498b8315036207b431c8043194640dca3e463982ba06c48149317194607fc8a1820f116511de823862d208107b60ae847729bd05760ae93e502ba06e40f68601033a0f0e289848e833b176c13d81b905a6414498b850f0e9a17ec02190a9271206741e1831083db05740dc81ed0a26537a0f6c15d0372143c8149317215218e413e8edb047607b49fc88b3a7120e942a9463982ba0b6c0dc8639205122962c986468c73156c30487530d9a18e445388b3114918e64b889851fe626522d0c64d0ba2172c8dc838527820fcc2d0808d0eb1109631c842493230fcc2d0954a916f4c941634395860222da109d49b0729067682880df01c23ee4688861f04f63b6c16d845328da154c0e8819d042611bc95282c502be40148b748b79f72423c012446fa3f24cb42574351aa62017c7dc8c7300490c7607080df15f50c06042835127ae03ec9a9415d860209ec4c8815d063a17f40eb85151b010c760ae8991063a4ce476d81a9116d0c7616d831d08dd268682880e1211e154c0e88eac8df305c437c431d860209ec4c889a1061a0c7476d49a1860217ec4c880ef04f618044df898d160215b44d08dcd024a2bfa580c2eb09212bfe164834902412bee2fd86939f72174c6c081d11d610c1e8558306863b17ec938834326c10576180827b13220b6c18e86930bfa075c91f82c71d9e057428a8351061a4c9440790670af11a4e16d830101de09ec4c8899f0d260c3499c90d3017a0c0c18c95028d270b6c18e846f860203bc4cf86090ea63ae4237431d93220c0457d80ef137e26343048755063a3c5c25f8693036e00d4828431d937e180418e4afb861a479c938811b21a52a7621693fe8d2726fc38a87271396277c45a9157021e0e5c80983dd0d250b3616683fe88df26344f7930713d50c062378301137d11be16d846e934b17e42c5851523e64b346c584d90ab20d2c76b824924c5268678689de932326fc16989910603073c2ed830d282a0c024c8c2db05a611be0e7895915a2267c30387530d9a11bc4c68169210625ea4acc5f90b16402476b82769167228ca1488ae8cc7198c45a897b2062277a2d3c4d3096e4e0c9e543019166169c76d81b704fa0c3418c830326720c0410a907d116f26fc353c30d109203843538552916709f418685a706320c0c180821505b6073c7c788b303ee08ea459c10b04fa21242ed80cf017a22cc070916b15a2) (ReplayFast.packedGroup 6 0x3b14282846b084a1a92151c3ed0c9e2644823859105460dc41338fa508824dea151c17502ee0aaa10ec3eb224212ec37d93ff085a023406541c9861e0844873415d87d64484358820f004a526c807904301920722043c08722520e9ca6f40cd9de24adc1d8949b29c9021e89480cd028e1804011821d256e3bc41468f49010e0d341cb850f05a6175c8e082dd0bfe18247fe85d305461d5401f84490e2a11840ae8e5f1aae338c497812d21e22d7a10ec21d0972114c894850f019a18040118087028e0d3485482d30bae470416e85ff0c124ebc3aa826b0dae0ac498680c922de131417c92ab25a2022c0aa900b0956523410382e90ece16dc47942f9a2de52040a3834d28e60b8c26a909922e200cc8ae948d2aad0ac625c8453028e0a349bc820f290a0fbc87e8ec92875087604391290a1e470410dc311041b020c8ae420b8c3e08c20a3d23b007e41c2043d4df019a051c9d484530a1e46f481491292152175c8c693c109a6415c0ab808707de15cc106822b03d245c408b820a841b460ca1a9368828f40a42b3814727510576011821c828f033428791bd247644a41d294dd00463aac10685d70c02139c3c882e30446086c357874d22ba01fc054834b08ea324ca1f815d028e510a0aecd8f0206352a066d0290ace44a41cb850f05a6057406682f9072a0ac217cc0cd05a60d42066c15d019a172c2e8802322520e5c28790a905a6175c17c83a307564a4c18b91b9282a0fac30487550ebe1c54376846f12e622b44cb446fa2ae26244588c7912c10be616986090eba1cdc0ae9129019a0e5c23793c105f111be30484678eaa1c544db91571375057628782d3209e05741a84199862217740478199095505762eb80cd0a1e44a41d690a9074a4a4c82782d302ba182422ec75d0e6e0be21cac4bb06390ac697e87531d721d5438a82b122ae266c4bb89e122662792158d2fd0ea63ae4158431d87d644849ff90fd0842457a158c973132e273489989d0819b0334a6f421d8c020b8a10bd1290a1e4adc77882b10b26087410b9536819b143c89480cd06390d4697e87531d7227044e28995226625c2150c5d3275e0a841888215011e12aa180c1870d5a440a066c0cd27510be64558995137a47fc4d340cd8bae1e4428783012252413c1d683a5215211ac23a874d019a53742d393f9038a4ed42c0850f209e0b4c304875b0e7a2b444e0854113720eec4d340cd842a0be406680248603143c8948301063b18042eb830d88d62bd2180c2d3004644a4287904f0bae0c5c28783a508d611c42e986210c9218b431783dd276a081c2eb83170f222b4430187550e4e0c34a6e820706010c564dd88ab13724e844de430da2de042c30487550dae261481082ef04ea27ea180c98524ce3c3c4b842df8caa509a169c55b20510ac69da9047042e023c87d42ad8b164ed2155d0a904f50aa603f9294853b1454350427d9dce047a13dc5930b22024211dc63306a1073e327833b0b2d010e0218ee2837305b436a41b7897a4d2a0aec5cf0b4244a2070cc5712a205b45c740df995a45ba043c15d2769010e25191f08047008c043830d04fa010c16985fd036d010e01181cf00860b7c8c440438372010c01181cf01be14542c591211801037e11d8023039e17e4043827d0bb6037ca93845d268d037e2ed8023010e2124186827d039e08ec07080df22d60854155423b810e08ec0e7933908ce008a043c023010e0b7c93985f50c36192c0e7827b036f075c91f8f3d01764cc2043c491036e008c2fe827b010e075c2ed922e836f06dc01181cf0c9a471c02193e513d906de0118043036e0a7214fc64d0b163714a5a92cd041a1e5214ec2db004626940e741b9a7ca008a0dbc6791801021e02181b905b6010c16981b7010e0aa20dbc043036e06e60dc857e836f010c0db82d3039e19348e3808713d906de0218087180106a62fc8515296a129ca004087a382008e0118087053a06dc16f8edb061a18e2011c08705be06dc76d81a904fa45e499c86a700450a7604381b7039e192c18680230bb60ab20dbc1b70562122a0dbc02309820ac4043829f0bee09ec16f85db214606dc06f80e10d2506de043829f05b60a742fb827b05be41440db846e85630a74011829f1eee021c16f85db097e194431082b12aaa0a7c04382df0ca217dc30a81fb20a10a76180848b0602021c16f829f04f6008c2ed84c121460c74043829f00460c0426090a305be3fdc00880f304f63ddc2fb90512a0e078c165900527460a744ef89d5116a263481e89e68603008c04382df053e09ec24384bf1fee03cc2fb8f770bb607ec1809050853f008c04381cf0c960a7c18a947b238e122a14fc087039e192c01185db053e0ab6a0a8fe509150a7e0118087039e3fdc2f982db0bb60ab42e885cf053e46e403083eb2a02267c331898c855b187c04381cf0be6008c2ed839509160ab406f80e108da1e8c2e943958c3e021c0e785f300463fdc2ed8487055a0c0698d9554855b073c04382df01e607ec15641b1a5e23b4a043c087061a06c4a688f770f3d06c60e785db0046021c18694150921021e0d8878b091e008c0e782d31eee0b6c06f80e10602021c1ca81a90a2626823c5c1b1039e0b4c8288f770f590f0e1dd8d9c83630f0c3c585db062a008ca0a82db03623ddc011804305520c54289910e90bf)) (q (ReplayFast.packedGroup 6 0x16c0389293252e3f64052487f8bca18143aa88498d8a432241ad07108ce01c494945c5a3ea29fc8ce435384220d4a2e0c4bf21a243742e285c10f292036199846e8f5b195418584bf0c4216fc2e283331dde51e4946928b0c86056c803857325e205dc0d883ff22c20dda3d1c58127611e7e1f586fb21ea17342b0479584224094a4882591fc11e4658f939f11d9163e10893b10b1e0d4a3c5c47900823d9c07147679ad6120208fc3dd1a05010e01182a114861d9c077891f023e2fe40218b6502da2fa42f18eb723961d7439b85ab09dd1d9e3b382a100862d9448f811f17f22ad42f2816d213d1d9e150804316ca247c08f8bf9156a48b45f0816d1f120c6c58b827d137d047e01182a114861d9c150811f180603bc48f878b24da26fc187948f162d1e2e1868be08ecf0a84349c91f148649a455a411f80860a845b2891f202e2ad40778f8b09c2047c58b45b7851216da270c7550ebe1b1436b86ed265513463b891f4823f0a0c4df90712476412c8129163014a00540ac811f1a26524426883ef2791119e8128f4322c50a7e24a84e0853752ec14f41a9898a0c6482440438542119c3498467053617e432780230542290c4df8461280209848b1858b296a1764021922925aa06a2349cd7b137d0a6e233829b1af61a4a14dc2a1137e0984659802314860a848b1829a8e971d2c536474d92a649a4574474b928e432456f446788ce0a8460144678d26098401182a11486458c23346d58b2643e2357c2d503ae50449858f9e8d4f476c6dc46a1815a1102349c2a1137d198e133825f07ce0242324c04f22ba00d408942178caa32dc10b83768c73294478e8ac28c07036c3a545dd8c9a4dea2dbc51d27f11466229946c83b314640ec451b8a3653a22d3c0231a7516861ab94c88b2f2034918457f872a4f2a2b0cfcd298115060479496894f0374a2e44a38bd2446a17bc05d05ed0296052929888df084464a919088cf177c14dcb1726de247a13ec2112476051c14d80150032044c1f985cf04fa412a1f9c6fb29220fca230c91f245a2f8222ec5d918e10fb669884e287af0c641d6c581257d0e96128837687274b541c9439580ba01842584363a156114c98e42a1a38201da0b9d33729a5021e154919480ef021c03b85fb0542175c85491290a1e0eb41d29321298d01de0b9912918820b4c302875b0dfa0e5c03b8bef17fa301c1eb8ba480ef05cc62082d300ee18143a98eb900460e541f6836317322e749638ba0872b310422e860482e731040118173124a0e541f68a4926de2c721cac9c502e7310416980770c0a1d4c75c802302e60fb41b1839516064c1c5d0439594362bc49b788f486c70d8c302875f0dda1d4c75c875b0e7a1d5436b86c5072a118458c8a4526562482230c3bb260e44d450788eb0b72433a1cacaf3288228721b1c6050ea63ae41ca417398820b4c03b86050ea63ae401189b9134e05cc4e08461260e26120b9c2d3054244a4043850f21520e941d693211882269c4dc84bd06c6009430287530e3a3ae44e083bb02e626ec8e984c52449118650e88f716ce160c86785b90ac10d8e0e893f88543008c15083ed06c62f6c2f1891914764dbc589436380460b4c89483970c121d5438a8ef306c50fb60a39128872b2d845f5930716290d8e51e922d12350c568f283028543008c894839705a618243aa871505410a8e22984b9062a4eba0a8c151058909e632a84bd25ea14120ecc28503b1086e9858f9f058901de3008077092103360af916e80ef021c0668077238244a41d284bd0a1e086c16a8339054501de04391c1225203341d690a9074a4c842eb84bd248a19543108c710a1e4ebc2fd85431f8201dc120836504ce4814802916f28e61354048407785a6143c89483ad2152021c1d29321275e47042fd82d500ee008c47f837106320cd4aa3801f023a45bc262876701c6324c492421782ea20d2066c6552252021c066826105aa0c4c118943506f503362eb850f225242a404391c105aa3bc413c80cd067251a410b40cda56e03342ee42798caa4914918827902ea344a1a8c3390bf64e1a186c0dd216647843014199872e4d32043c087033200cc8e142b1a41a4e7a150c9b711564e644ae4199a25240a42b38601056217fc18681990912143c85485d7074a0eb422984b9275e0a8418a808b0d4a12aa18ad3e9255506661588601061a40a489484890c02159c2ff850f2152175c1d283ad03320a8694982a0833318040cc430d810e44a485485d7061a0c5416f830b019b00e40664315a2520e5c18690290ace2b4416984670c050c4684e836326820dc2186c601010e44a4814856705620c342eb85ff097a49142878453275e0eb418893b5213a3424064916f098a0b4c4e28efb0b062702188d0290ace1804043912905620c342eb85ff097a4914287845323720fbc9d785810b32022c9f482d322de131477d89c4861b175c25e92450a1e06660cc830c8563537c15890290ace1804248845320ae042c89488ab15a20b4c30187550d2e021c011800101aa2572158c0870c9e44a42eb82b1042e3bc487184c305f2365c279811f24450be6199830b0c9e143c948914506ed0ac689485d7010e193c89c8087061640a42b38ad105a6180c3aa872704060ac418a898485630c2c30f9129075a0e941f6864f0a1e175c151833b06da) (ReplayFast.packedGroup 6 0x37ac05a800289033edc24889d10baa122c2fd84c113463ecc0e993211d8a0aa46bf92390ade1002188c9a31f664c844c282ca845b12442fb81d100ee08b4179ceeb006a3afc77b422d9f6e12442fb8311045a186430f8615040207ec118422d9f6e12442fb82f303f607cc3b0861500fe186c507947f04590c46248848b062212041794311891613044df42f38922122c4e8817d1f6e17dc2ea8479007231dc027860f040201fc0498a0f264a0a0c165933d0c42324c1798310880f41b4846864083a3074424885f703de185430d81e703c254220e8c40703a226fa203c49103de03ca0e8c1ef1f6e12442fb86150c3207449f38bd5080907467db8491091617dc30a861903a2101ca4c8405009a252a203c49100ee05f47db85f70c2a186401c8f59009e100496883eb1f1e481c6f743119f1e37746e78ddb196a08cc3384077819a4fdc24782d50622033425e914d0956101c27f9541162601dc3b0808121fa42249da4077866e01dc9f383a71f6e060a188c311019912ae16a80cd06224fdc255848e89ff17ec19c821b214d12ae25e914d16262d2a203c0cd03de07848144337a27e01da188d3f709210b3e25f89cc84f31ab489b425f8b9226da102c6191a2d033616a80cd0bf60ce4853821b03ce0b540668339214e1b541b881cd82aa354a066c2d5039a0cdc10281d7019a099c100804f002a006407d939526b503360e682d5040a0cb412f8655059e075c19b80cd06f6187c188923f22fe123c0e9804d015a09e4a3693208623195416a8fb710da4cf47e882a3992622d2102c1cd066e097c06682d5059e08141338201214a013c6f88015006a03ec6b081031b45081615182d50caa0dec2b690a525fe38b4102808321fa087c1e58e831c864ee439c42a385aa1954436832d066a0d5c7d081971f6e079c0f790a519da37c472182a31ca2368c1198047027e19ea167c1cd06ce097c32a84ff058f3f3c31041cd84be195416a80cd091e12f40e68371059e17f40eb86af28224c2c163850501f60b0c04689a3078a54f2167c2d506e2123c167856d0ec2079c67e89468547101c1e585991cea105c74141cd819a123c12f82cf05aa3dc40278fc1002a073212fc0cd092107a611a867a831303bc1a741519aba35641e78d5a819b180416a80cd04be194c48c40cd82a2062406641d3809e45749d3418985aa0cdc32981891aa621b20c4c9fb066e0b542fb833512361ec47e58f01031208044fd82d5091617dc151812109ba1ec41ab8fb71aa612ac2e7939526623bac00a8c93009e024c45786b4831317dc48d81c3002a12ac2e7933082a307bc7e540cd93f60b546c987b10bee175406689d1141e0544340808b062212aa066c1d30f620b547e581e906e23b7c2cc8faf1f5a078c4fd8d93032e122c1ab80cd0af2173c9a98c811f524e2c04981890d6a296c06a88ae8d6b393c72086b51c2506266ab8d471a2a0b9c0c4422d901e3e641164be98aca18525f0cc630aa652845a1490f902632641e78cb11b8632c46558d1c871b0e344874bdb99b236ca2cec59d24e92e5e25d920296eb295411548bb8bae143c8df815c839b467c64181cc915f22c445784cd11752dc62fb86510c292dae0fd852c96c31944a4a4b4b8caa52544e183a7254653bc36a850f2252551c5a581bb01163f44999425f93da097c4df4b5f833e44a25a5c543299a551a59fc50f09552c9e25d83eb26f100f601e90f6963b0e5c7f54b1987ba3a9a58ac5670a1a14449ad4b138bfa159c0eb94d51fd52c0e28791209603132c4434affa77e4c04293488789d6221c8e943838bee159489d8dc10a1a17540eb910d264e0e0ca6747c382d224da28cc4530972143c9d785190f864c8237ac2830dea0c0a240c5f7123627440e1848124ad2bee87f84c9177d2bd61d183ab26412bce784813895a330a406e8954953b426c7cd4a7f80222d721a8c31306a1252e4a5843c94771604a32415182a2283a4f2cebf286d246643684ff240523fe06a88b886cb043c9cd425f8bee246c7e587b10baa1b541b28655097e097c31043658baa195425f86210f621b544fd89e50c3e23fc24391e3139a2464272836521da404250ed327004927ee141832d061631f2151c4b913f60a8a4d1cebf25d903360668a1d05890a1614289a2943b4d4c2a14a0fa61e4a924fdc5cd272a4cf4955427982ee09e24e6c08307ca10e48af436581f6139487689fb0121097e185825f06ca07a434095469233273448c49fb866a49024f2c5cd0a8627462fb85d5136f17342e88d7e819b4cf406689b6939b13d482143238646196a4e0c283204926ee76b8ff1080524962fd8924936f12e44ca49a585060d0c81249a3834e4d42166c4c1059a3f124d0d04322421ac49d192d102b646524cac4532555264682183eb11ed261699e93a28dab0ce48399357059e1b54048494798ee364401a81cc925f108c0de48ff82ea23fa492c3432315247602f94569237007c14281d126611d960e181910ec924661f58efc91ef2a742bb48f387d2009223bcc8b08ed23ae8b28579042a009245bcccf0a7633d2459ce910a7638ca268c30f042202942c7851b1165126624c91210dba160426846bfa5da114c0898fb30d7d22ce1458a54915b0c3c108907100e201bc28d805b25264a5c1e3908504f60f942bd40a5861e08448b190710a36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2baa589c06915d707ec7054ad18ae6387209ec13d027e371c99e8d8694ef192c2f992391fce190a52dcc670c4127c64f89028831f15940c749f187d619024aac1b505410eae91286ab0a1e1ac410a83ab0afd24260cf82d291371444a67903289bf1aac28786b1041e41641d5949a831f17dc2ea913b0a1a0eac57a85d3293a063c9a144818bea123a17bd445121203545164297836a40a4287829685cf41e48ca84de852f06d4827856b091d0906219928482674e043618f111eea404ca2d902081bf317c4f880df168e04cc44d8241136e3012120cc5f13e2037c5a3889b0b1e30120dcc2412989037e0998b9305ce2bac18d802314ee255414b8c5b02da06e41ae810b021e1b9c3758c4f0d8a1cdc77480df15a10a5e4aa813317260b9c57582f718ca008c53b84811cce042c0878c4f09a645bc14b8c2885cf0b9c18c8955004629dc52d848106ca313a173c2e7004629dc4aa84812042043c6278a5b93e20bdc63282e51136317c6028209117512060118a770db23c1c7748f83180a033c568819f227e317a173c1331726008c53b820705ce25542408c5b02da4ecc602810b021e4fcc627448185ee31942fd802314ee51a48be8c3f189e1314227810f0902126a173c2e702662e4c17b8c650bf6008c53b82e51136255452d8c5b02da4dd46148b13189e146462f4b13980a008c53b8133172605b49bb80cf13e2226c260898718bd296e4aa82f718ca008c53b8a5b22fa313c61f84c5089e03549644a5b85ee31940998b9306320c6ca348aea85ef0bdc52d4aef88a62c9a253c4c9021e3d3217bc28f02662e4c18f8a770736255214bc0dd27021b2438c8f41187d04ce0998c0484b30c4c8128211257e43d464a851b0b960c1412c842719b63b2417b4133852e04cc5a389f11136317c28791bf204a084428d9292865f0c4c10892bf21ea32548d4842721fa3b24a62429782662d1c4f8832f0666317c1088b3e826725544f88c5f0bae0c4c09980230c9e29dc602850f1e3651ec6278c29021e0a5c2539021033e081c873912889033c4c9cd413398ca25544f88c5f06262bbc5758c050a1e087462781330902316a579c0d5219205ac5794b058da242e2577c05b18bd2a961039115093d296e0118a76945f3a04a908da493a324b4561926914a117be2f785e715dd167626592810b391d0e2658743248d0dfe1bf841325d2019a074c47501d11e3e3c789d11b5a36ca4e8c3d107a636aa3c7cdb11b5e0f546d446bd856603d4359c00d278e0cd63098db0833711ac1da4089804629d202fc0170d79017624a84dc80b7008c85480768037008c03b89d100462734009801b2152038c02d90cd139a274419a833900bd016e02d805d06720b543598c930f1d017e044806100be3f6c0cd4a0f825233b24e8c2d5004601dc02f801b00c2021407d93530af927361419349004601da47bc8f709591e56a6c85d28b1f143c8df85d7061e1e7c108902d0df654bc94b92932246412c3ca8ee70b1e3ad49b549ab889e13347fd49858bea2fa20a3c50f042244a40e486b1028d252619291d6928f067c814446f861e11ba48cc0db23be13b2417c98500210ff69d693ec8183251c417828f12922d440608077154903064d5894916a203043278bb512322edc1899041139a2ee42ae8f73033e2e6489483fd235d2736a238bb4921703540b5937681832eec4a48b51176a0a3c48c8bb712162e9c4d5921f04c206d48d789cd2786186432a8bb923760a8419b84c501822ec24e6c90b174e25245a8831328f62e62485c90b12922d445da89ab243e09840da93c3245a2ee24a4c919176e27345dc855d0bc218144d587550d8a2ed42878949177606d4150904f115a2e9c5829381121527364e68bb4936f269425549858c9652524a4c919176e160c4a48b05176a26dc7908aa5130a2ee44e6d447135526160c48319130926de4a48b0512324b0c0cf89b72232094c8b189aa936f0c84552831912922c144c2c9c11355252648c92c3063e252431487710ff6242a4a4c9190b062eda4a3c023145d246648c8bb4924b4d142aa491b8bfa175ca6582831ff9246633c89aa915f2f4c8e8480f9a1a47523fdc6ed0d961b7499547078c0a3e2c2f08bd68d6b4894a6746818ba6065406493bc882f14ec20b91088c3f187c8e745a1929216840b58b8a8387064401181c28cf70c3c327880c89cb2b9c272897c863b12ec10e831c8ce3412c2e786fa852f09bc0878297094e0f74a2c82ee8c833f542a09088852f037408782972392404a27fced719be4c041ff44e58ff60e8a255c30f0bae1e7c287946f042246fc28d9297252609448258ee706a63ad498244818caa503a1d1d461074619e428788bb04390d2e38383c48693020403f834a862317ec27242fb85f641da0aac15302aa47f2123d1fd048e136413d42f38b160a72154c651238d090e1218246801b0f2c1e48083001909e64f283c8845b106420b8e7283a747346a541d1846a09e2001c22d03a2000c2fd82f2800708b40e8849103a60d244e8848b0bf6000c08984b9062200e408892191b09000e24880f303f608047db807703a227442fd891b0902000c30f8231137d074e2fd821b23f9000e21e892502fa3edc2fd84910c9606b4079855b091611e40e98039022201fc15480fb23363e3c6498d251af232d4a0e8def1b76) (ReplayFast.packedGroup 6 0x8ce99d85288437528c6b042139b9a283c6f8414182820c5a0f6c993136a0d3c77d927b063e13144d689832706084a099c10f02650696a9c94768283237c928413d82ee05d40e79023012104a63b181ec823b139456d4101a0ce4ec207ccd69211a35c207bc0d701aa27f2062c64f0bae162c0e794b50bf20312075c1b5028d03a628786fb035e070492d83f10049032601d9200818f1434293900d255103161568d33032e15c435240bfa4223e4204ec023013a29444658f5314b9027623080c5013a032407480be813b0a3c04e80c7017d027606280eb184e177c79b875f0dda0a3c87489d10aae2734141819f08ce0272075c28f21d2476a074c9a5115a067c7c3924b1585032614780c7a1d2449c3538f0a818b492c4e540bfa4962c8a05cc5e10e2214fa04eca2524962dba04cc3bd0a1214f2035cfc714e501162fa913b279e2fa495480451f91019e03389c9288e306a033cc1b183e27244aa8c1f00ce2b044e48023149e01ac61085e510b2027449586050eaa1d4c7b986d71d72067c0a384df1642304c0878f7c80d7307c0338ac10bca27240118a4f1836175c0358b21013224ac04e8f73225618140cf87550dae1fdc5b683131dc612ec609810f2042081c11783fb1fa902764e481b505a5026660d8c1f12aa2722035c9c9036a051c4e4406780ce307c077809916da027459080b90b0202fc610858b183a17845ef86050eaa1c9c36b89c910b209bc60d80c5040e0e8c495806b05dd03162c080bf184217ec4e488591836175c2878fd507ba2f7c28d88bb237e24ac6099321021e174c224849e817f0c7c0c440b9983e02645b6809d164202e46108023149e306c2fd8bdf208e0f749da82070a1e175c4e48859160645948df892b18264c8408785d32042112486240b981de0274590831f03123e2c055c75f0dda483a04ec9c9134a2704610831903121604a378c1a8133016c60d409582a6354a035c10f1825019e0118a4e80cb12fc02140378c9e4612018c5e10bdd00be71e8ea50a763a82014ce3f0a6e3a8a007c55109b9002600a828b209601ca002c0091baa00140078e290a06239c0bd400f9f6e003c71180091f823752007c005001e0f3c1ea8e251c5a013c10080191c3e459c11c400f999200bc0098019006e00d47058d3d00ca38b401680091baa001497f802900ce1aa43798031001e0e7a033c09900123754336870f234210dc09584e7190e371a032c02d0132080470f80690cda19cc37986e30b4a38bc8b38e2508160e6421b845f09ce122a017c005009d00a6207840d1c5e3514715400f801e036c0d24009800a00246c381031ffe34f2004d33d000a00248088f9f1c5634f4002915d1c4600bc6e381270ec23edc7058cc9012a0dfc71380291c5a080470f806520023882014ce231dae38941e89129122100267ff80058a8e02ac71580a91baa02b471484e9081a03dc04984370e1a19ac03580291a7a02a46ea800500fe04a40044029815a38a40558e2b01523754274840d01ee024c014812d1f26019a002c09d0172371c0028cc9025210aa002c0ab000a174405c916f096a371c04e807d014637540938d3d017e00ec96983f1264502e62a38005013a032403f811d0152375409680b91a79027621580a1199202b471480ab1c56103400280f7012601fc274809d1c4203146c380c701d2388a063cf93234102760558e2b015a38a4063809d06b21c2a063c0ab1c5602b471484e9081a03dc049869e818b031415f8100815702a46ea800500fe028466480ab025204b46e38d3d27d202e601a8768815703ac71180ad1c52028466480ab1c3e00140548dd5027a4684334868d0b4a38bc06380f914de10246c380b91b8d031e0558e1f000a02a46ea85cf0b9601fc6348e2106e20d6447d80c70436361c092c0f511a903ae0548dd50072028466480eb0156001407b814101f204946c341419c3e375471083711ebd03ae002807f025204b46e38d3d200611d4075413d828204fc71080f91b0d049600280a91baa03a60818d3d004602fc07440098cba371a002c0ab1c3e02b471480051c4a169471785ad001238b2002c70b000a02b47148c69010604f42a4906c800b0494002413d8b5a38b2092ce2b015a38a4274842a800b38ac0028e25014233242158053009602b4714840d01ee024c09285450279049633b80ad1c52103407b80ab1c3e08dc1198e211c3a1bbc387870d0dee1c142b98e2707020efc20983e108fa371c24a8d8705fa049211cc5a51c5d00167158005092e389c0558e1f047208cc5688e2e892f02b4714840d0dde1c3438284970e1702ac70f4497815a38a411b82331c42387424b870b1c45125e8b48495092e4e746e3470b81064032377c0f7015a38a40498436800b00142a3c0a119910016002842b81523752002c053015a38a4715840d08561bbc2a280051dae0f7c713442b81ee02b47148093027b1c2c21b40f7815a38a4041813d01ee38b41ea8aea81ef04f40568e290cee10ac2a38e23071602ac0508e271c3e332458986690dde03da33bc6771c5d2bae8068e228cef02b471480ab0b4a387a09ec0ad1c52024c71280ab014202a4025840b07a6387c6648dd51c5a014c589866b001238bc11c813d0ced00260558e1f015a38a420580a119922c4c33486ef0012451c71340098156387c2b98e1d0012)) (q (ReplayFast.packedGroup 6 0x12d625a87b1099d053e26784b509a62d34219814f0e85134e3d884b4899f133c2ce884f05ca132c27384b517f6128c2758325063e1ccc55c8b690d8a1c9c2fe82db2742291c5fb93810a322f92267c59d180112d626984b517424b1c3b787371e9d12d626984b505ca132c2f486d30866108c251884b01be13ac192831f0e662adc5b386c50bee0b6c5ff8a450a324e045f144b589a6133c25a44d39242108c48344cf8996043c9d090810e4e160c3998f55174112d65fa8423173506e62878579167e43f40dc4227844e3d82258c50f13e2159418e42e380460b8a254c5b5093303bc30244978bca3c1c3ab923512121812244c2d90046000a23bc58f0cf626da233d187002111861f5800f2085109619292b0884710cc58043878a1e4d720dec3c103790456854811483370e1c0cd441388ba17020bcd3e302f10bee0ac82fa878316341e043858952517a140c50f05010d8e2e384248647175ca614173872a05ca139c5d906c509c606e844d021e4b2495e86a283db035493541c9850603a490d414d87ae02660668413070a42a42118099029a163c4d9414d829a26cc854850f036a04540e4414da8c226ca04cc9cd01de118415081b5037606ac06089b501323fac2b381ec81332734150819f01de42a406085e30c0a1d54362829304e609c414c875f0dda1d4c75c875b0e7a246c3d387a9132626c48e98583212a036477f814d099e0264191446181822734854858f01de2c540f683a7135248b445441ed8bc618143a98eb92a7e42a428792a30a5a06ec4da81ed0b0626c2211d0a90a1e104c24480c1084603bc2f1860507321d540cf81bb03561b147588299019e416c2878399036a27142ce89bc88270e141418b610ad617dc8148feb0a46122a1c2c413070715ac93082d90bee175c28790a9288e40a47f582330706150c3208385143910de2878398885703bc3044337833e033c19b44239366453c5d14337a3820cda209c05b084603bc20889830826067c8e087070ea63ae44da8993260e26c2211c9b3052e2e8a209d0c1136910460da82970541103e5e58bd9161e245444e8b5a87af03341eb93b712dd0f5e55787e90ab615ac5568f8b0eaa1d4c3628eb91542235c1eb819f12de143c0a384df209e29f4553813315450f5e46b87e90532033c06e8aa302f225ba175c0ef1f1503361eb8aa905d62d5c16d883701990f5e1eb82b31e2a2f441758b57135e2e7c189879a87af0acc78a8bd105d62d5c16d8a33081e0f5c585891122ea1a8c4d78b9f021e2e5c5df440fa1fe0c9458583d785d62d5c18583d705663c545e889af173e10445cb8afb178d0f5e1758b5705b628cc87f85eb1222103c5d5939f0d8626bc75c93df1e5a189c1eb8b0a881f0bac5ab82b31e2a2f442078b0b06161e6c5cf440f85d62d5c16d8a33122243fc9ef88490ed50bae1758bc7081e2aa448890ff1972132c06042eb881e3c545e882eb135e0c3c208d523173d0bae2078b0b155243fc5cf891108222f3c28a8499177e043c17580c0881f008c2074411a1fe4c1c3b880230ff628ca207ca3321fe26bc5cf8411081e2c2a208d0ff05061e7c4e0904b177e0c6408592e30181103e18f839b12210cbe32892d684b30964197435185ae0d42206c261243e06d49e14353861e0d4a204c26b0ba50db64b18a6d052e29021a4c6130bea0cb621180c6818b0b641c140378b1617e401b80c485eb08240ae42eb864a4b8a051c261062648c419682d506e60dc48e18655014631ea08ac0e9028d02be08a8067161202bc59e85630046284c18688ee8397184c6ae41798982261a08ac0af167a2ce42878399036a262a057cb39161220242b580af05b20e0c57f8b3b02f2482c59540af967202bc33c898a815f2ce42b580ae80d301a408a812e82f32cec2af8b08829f160440740af950a2c245958b3b0776157c07a86b3001a39d2047c08f09a602bc9b48179096e42fc8d391fd029e10420abc55f129d053e0ac850b0585023e0579369029e134c047807f091e055c0e58112811f02bc9b48179217e10442c9808e84d322dc67f417989a612dc20d84210b09053e05793e726d1023e269808f297e1934a8a90750c8e172482b906b0af102be057951526ae42fc054827a819712dc83d40af815e02a4269864d0c8e45f42e49057029e42fc13d40af84d202bc047817901460d24175947f137d02be04780af0e92032a0bcc153011e05e2065c0af09a6193425b917d0c8e172412284ad084e032a134c08f09a6193425b82f5015e09a4820830f210e191c1228fed019509a67f7826885eb175c04784d30c9a12dc1b684b1095a053c2e486450eb20bd4a13436d89a60db4047864d0c8e41d42e4905720d64ed21b6c4270ae6164c175850f07e2032c051836d090e50221f0d3d1117d0db625b85d70c9a1884175836d054206d40478023217e134c25b86b5062d0db617590cb1385032e85f84d3193619bca289056811f42fc269864d011e032c0ba937102ee229404840cba6d202b4175808f08824da2047c4d3106612dc046808f26d2106c065408f8c9a0234041808f09a620cc25b80cb084e11dc32385bf06d90efe03b8b8e877b4b2c782439f821619c21ccd04f05410e06a3d84c10c3a261a1bfc64f22210d668e8916507890bf62f9848e857f114c82a42ad87761af211cc023146d) (ReplayFast.packedGroup 6 0x12dc63a87d30bd23e5451d87ce8a8b067c78f453f8262015402b877b20be1df2154c3a302621ff440c8823232e0aa43e541bf837e4f3a1d1c7c10a7e014442683a3112514fe3c9813110520154029887d0a7e04d60b481348a7f015402c86951e22127c227886e8a7b1e8c30b45378642015402c902b1e524d9a28cc0db00cd14261c581a4896314ec65340a180a202440508078877b008c3e5435180aa015c7ba8351103e220482f880686a33dd4788805500b2015c815849f203a2052112c2d90005086673387c6826304c4112821885a301540298773104e1eca120c4bf2405089616d848700aa014c11287d10f020354269880313f6464c3f6422585b608943bb82db044a036c26982410e361b2c96f877b13f61de2120c0db1e821e0a112c2250d323c1c38b824101ba3ce2120cf810fa5089602a805301ae04da10cc7c102620c4c22e886104821b6c10c88110826213210cc3130262195402a805300ae0b948cb82ed05de1f7418c82750bb61fe416f82d11fea152c88b8373044a086464f42418f2604c432a805500b2014c34d872b2072404c3ee8a9110f904c61a8813104820ef40b58792877b04c41a8824110fa008c3ee846310c2008c1a88131048221f43ee80530bb20ef444f879315e6242c3fc859710210ef602a805920561c9c399887a8483008c258824100b201541de849d098a3aa4815805310e2429c29b8782877b0154394872d0e061a7436e81ed232e1ec430b878300b2113c26383bd1e7e1f9c4fd87fe848301643e982410f9912c6258886489a741348cb44b18faa01542588807232e1b6c34d81ed0f0912c63ea89fb0fe24ff43c24351826222244398867089e015402c8023093e0db439686dd232e02bc4fd83510fe617cc94584c524910d4644589fb0fe60d44433446381b63cc21a8c055099a4922098c35109a612c401189fb00aa014c2849233097614643bf816b01ae04c434c8f070e2e118c2dd82950f9d14de57987ee8a330154029836d0fe6464c3c4450989620c2c32985091a3e019a284c4b1004627ec18586531a3e014c3e887ed15e61e02258c02309621e845cb88008963015402984b10a120db43bb87cd01ae0f8c81781368a13015402991970db61a6c81c8508896314dc258836d11161fcc5009197064a1b645828866896314dc28c826f096214f4428884112921faa29ec4b92406114c1f58aef20864e8c08b8f5a896320fc5cb84b10f7914de02880768a331f843e980fd0eed09a630b805300ae09a429b8cc5199615cc2998cd084d3185c28c805300ae335c2b982688a6f014c29a853719ee15cc66a451980b2014c6798ccc89a71e4c26980230fb9134e3e0851909a6218228cc05500a640e434a8f75232e20443cf884c89a721343cf854d074e224a1a8c05500a6008c26983510fba146440891970db61a6c3c9903910c2176425c8ee30f8114663278023061621bc3c987dd00aa014c68f882710c10d4601183510f322e5c3e7450b80a62bca1a8c3510a131dcc5cb877e86a301541a884b9240648cc3d084e5a42a07b21a8c05500a6139409b83510d31139606e87af172e20fa1a8c7171e0e014478e82950b76118c3f683510f5d134e011805100aa014c444836d0f121eec1a891930fe5133e40f882d011e208a25ac21121ea19c431a857a894f1d141b8401380265152251d01b0eed0b5e16b836c88c33dc423c419d83ee0672030c06111e5108e19c82d527250de61bc80950409103e47f896887ef28d45d68e9315550f8e21994f2807f0ed401f823081ef03dc46c80db11790d664f283c4863b30ec5f08c4a85f7140c0c1429d8bfa0a72043c5fb061e49c41a1926f2442056c043864285af3ba4057427780460db2121c1f91fd5088e1228242824b4eec0b5812482ab05547b2422182aa4f320a7c6f9133a229a095c2fb190a47f207ec2d701fa08840a783c10a2a04ac06684330e8616041ac422187ee09dc09587272742312207ec2d7029e04ac172862309ce12ec1f580fd063a1734821846125a23b2c1f1842d22be44f42bd822122c2088ca8440fd87d612ec2ea8515078217d44d085d108a649fc22288e701f90b5e0a782770256167431184e701be145416b84bb07d651944d085810b8617242e8845324fe10bc3a142d785ae0fde3998f4e85af167439393a1189509de0958423019904ae0a784a3063e0c942ce84cb0c46139c207843308461d0c27585810e661b1436b87272742129c16d82770a1e2c0c2bc9047101e13741038ad914ce408416b8ee9025639e41fb8cea84ef1c9c36280df05ca2c0c8238a6915b63b5c9c08ee90bfa09dc42f80cf02f1129e2c084a716062e12253c5811606203c5c1440f829e128c18f83250b3a0b9426585e90c46139c253876b258e189c2c084b5081e203c5ac44b58b020b6c2878b030af2411c1038ed7096a043c9d0872d0dba408451b91d5146912d65538bc328162f02253c14f09460c7c2ce86c50e4e4e8425393811dd23e0c067819f227e2d3c5d48baf172e26a2253c7272742053c251831f099617a47a787311d72189c2c084a705b62c0c51844a796062d4a251c59d099617a43118f850ed61dbc36286d7094e1cdc79984a3113210cc09384b50046286a25ac2e505b628dc5188b970961049e9cd81271dd1053e25a889d029d12d625a889d16c9))) (q (q (ReplayFast.packedGroup 6 0xbb48cb818e85db1c9c36b8803232e04da0f6d1c10c2d063e8098806826f015402c818e82631d5436b80c9026207b409b802305da19ec287827d8dae015402b827d0f8e53d43e442ed80461f648cb867b101504de3aa81ed0dae04dc3fa889705e20bb440542a98c52425415442f180aa015c17842ed8f1a1d5439386c50d2e021c02a805900a6008c3ec9039246a216c0cf845d008622143cf902b10ed0aa62c08dc50c2d04de0f687531d72014401181370b020aa43e387e1084a1f2423b87ce8553143c0f6875504fa1b140288477028e03a40cf927d243509f636b91970d8a1a5c043805500a61f8c3bd92352072067c1cc88028373084423b81b8826f143c0f687550dae0aa43aa86d7232e1a5c02a805304fa40e409b80cf205a0b46400817910050aa6011805500ae1f1c3f0946f05e21f2213ed46f0ef5092e81c877a83db015404387550d2e014c3de879d0a1e07b401183990f321ebc10ed0390ee507b63aa87270d8a015402c819f03da1edc80987af0f56087432786550f8a40ac3dd421d8982414c91a879883db1d4c75c87ab0a1e175c0438b0309761ac42c0824b211252dc32783ab25761f120c7c7d120261f52098c1310191062607385d90d7104c63aa805b0dae008c3ec9197139a202a064c7a50262021c0c787531d7207b441680c913820c640c490950a7903260c787550dae03220f6c18f0eaa1b5c0988023134a0aa20c7c087085604c61de87a5051e1f940438051104a125c36c82a909562062064c0230551021e09880c9010e1e92064c087019204be0118798819304bc04383a30262014c147818f0f7605b40be80d515e61e7416c805500a632d46dd80c91a49063e04383a3090e0b443d741358dca3e5a097c773010f0e8c02c812f031e008c325821d026a07b43c287890eee1e0c75487290e5a3c1c36e91970ef60c3c043947b0ef248d40cf827c83db063c1d18135043a192c011812f02620bb40f68873103e406c34a8f75232e201c187947b108507b6098821d00aa014c0f68823103a131c227816b21c907b60c7821d0746015402c805306a207b4433435180aa016480d816d0d2a1a6c78886eb258a1272176c05500b2014c3ea87cb06da1f4c0b6844f0e4908761d18487026b015402c81350d321a547838f111eea0874809849f089e214a10ec3a3031e008c09787850faa215c8cb80dd100e3c7418787f105b2479a09ac023025e0154029821d026a1e143ea903910ad0876098805500a61df43e59039103504d602a8053026a008c3bb84630f01063e0c78797026220b4097888100aa0164029887103db113c176418f831e04bc02a8059043a21cc0f686951e2220e443341ed831e08740f68131104601540298134843b0e8ca23812f10ee07b40c7821c85db05a439242a98f96465c3fe421d874604c402a8059043a2064a91830f0552207436d872b1071087602a8053043a1cb434e8134843b015402c883910d107b60c78789025e1e1410e872b03d9087602a805910721e0a0f6c3a30db614fc18795230efd063e097813100aa01640c7877d0f2e1e1481585370e5a1de437686dd0a7e0a0c81283191e55063e098812f00aa0164029818f110220b40b68725089e21c20c7c12f0046015402c8131031e406c34a8f1120560d4409780511086163c43b418f825e04c402a80590f96207c815872d0d3a07b2097c12f031e13940c783a30262008c04787770f9608741b6418f831e0e8c098805500a60bb425284cf0c96134c3fe830f1a3e206c81c80dd236d134e17684d30746133c10ed01b02da1a7434d873b0dd60d7418c821c89a7133c25282ed00aa014c26986c90d36152c09b44d38a963c72267c4a505da04bc28584cf111512960c7812f094a20543cf8850899f063c0978815061e032c1d144a5831e0e8c2ea808f0c96133c05787f3061e129481f44cf8746192c2f982ed031e175409884cf097240fc3fe901b0d2e13b2267c3a30c9617cc0c78131099e1ff448c8802899f0e8c32585d5061e40fc25d84a50fd50bb60c7812f07461e5c3bd864b061e347c17644a5a4e2129491042ed82621df40978797011e1e241d1864b0be624643c0418f825e063c176879700461ddc8cb86d7011e1e241d1864b0be613b2176c12f07460bb426784d3090e222a269c023011e0db4269854b811e008c06a836c899f0bb402a8053099e008c047836d242e019a267c12f00aa014c43184cf0db61a6c81c84e4899f04bc8cb84e485db04bc0c783a300aa015c80d86951eea465c1768319099d151e01187d0899f133c272c0230fc1133e80d869d0e76087665691fc831f12540988055099e1df401184e50f9504be098812f031e1df410e879f0ffa03f440e421d831e04c440c418f80aa015c097854720361a547ba905f1d72188c1d180510a921e7c2e2880b0fc6143c0c7821c8a93200408a88468a8f151c3cf81150f19151e097877b0a7e1b5c373831f1e5504be1d185d502620154029812f0efa208c32884b7207e31d43fe87cb232e1b6c34d9039090e206a097c3a3025e0c3c3cf80cb108904be1d1805500a6151c3bd80af0ca212dc63a88050f9205a406a812f0d321c5c7c084871005151e2a3805500ae417c36e8771260e185c28a83a3289a1e0c2f48f950b0222ba2a3c05500ae417c36e8771260e185c1d182770ca2) (ReplayFast.packedGroup 6 0x7141ab86010b4d014e01d8755010e182401187c700ae015478f819f05a61fd2028c03b0eaa021c0288f8b00aa015c06480870bbe3e5401d86e70b463e5a028c03b0eaa021c06487e31f161dac8fa86e70b464be201dc023017200ec043805300a2269417584990bc621c2028c051033e02e40298087008603241ab8059915a0292029c6d701920154029805904321f2202cc05300761b5c04391971d661f8a029c03b0dae021c24c85e30fa6465c40240518076021c02c805100f21fac362805300f201cc02880b90076021c2f292350c0a156c3ec850f022a4d641f940738fa248d43f6405180e601e405c86c501920d5c02884ab05e101e605c803b0d8a021c4d282eb09323abc3f040738076021c02cc0730dae1b14064805500f1014e05c845f025e014c0ae80e880a7014c02c80550e4e404c22f80b90d8a063c09b89a5246a1fc2074c0e9026203a401d86c5010e0bc4039c073093103a6029812f01721b1402889a501d20bc2029c12f0d2e06bc0e0805500a60e8a098c50f025e117c05c824b026209f20e0c45f017205760ae8208835f016402a87272026117c01d86c5010e04dc440923505d61fc2097c05900aa1c9c809845f017200ec0648357010e04bc0f68209035e063c44082eb014906be097845f017222b4104818e825f00ec09740b981720872097c08705a6182205cc7bd010e143c1cc819f004600ec36280870f3248d414984a90f3901e603c8e67232e0cc203cc7c9246a1f8a039c6d70d8a015402b85b505de0a4c3e4403b804601cc01d879880e701cc01d81c10ea63ae434b80c9004601e4251836c80f30c3c10880c9010e49b43e987e10bc60aa418c832113821f1a039c02300e600ec0e085d90dae0324043805100aa015c3e4905f1cce0bbc3f087c704d617ec0e4850f073246f42e981af1d6101ce097803b8dae465c01d87a100e600ec14781c10dae01e40cf82ed01430e9c89440798dae465c147845f0d8a0a6406782d105d901ce01d86d7232e200201dc1c10e4e1b1418380730076067c14c8293019e16ec089805500b201e201dc03b03d901ce01d8307010e070403982a10f7901ce362819f052648d413587bd0f3a48dc04380ef0a4a0164029835119f233b476b917704d20af4291403b860e021c14781c10d8a014c02b803b033e48d403983a9074e1d940e187f5285e03bc66b81f919a501ce0e086c50076067c14c80cf25da0a4c2dd8051098211e40898457299e028201dc1c109821b1403983a922523cec01d83eb01431c9c204403b89821b141d48f3b0e4e3f1401d8113081101e624f87b680e70704183807307d20e84166407383820c1c1e383bd00e63da40288215004a02f42ec80c906ae021c300805500a632a465085730aea0b8c657933f261a185c15e838b09623272039c26d0b72021c02881d9014201cc03c80bd1f7200941cc84248143014402a805900ae37242be80bd1f7101ce02883e507f244a43fa80b9004a02f40398f57010202820ecc26d0b721304028913f03b20a441fc9499084b02e43fa429180b2015c70682911a910766029805719820a4400340b9810e03bc028801f0b6e14740ec88eb038a185c2c080b8878f0c1c0e086c5052a033c1ded13f0f790c1e06481c10ebe1bb4362805104220c1c28d8835061e1e7c26080c90422016402b819f05320a4c067826b209640941e3831906ba0d6c129947f27ea479423c83f902063632183c6c50382021c1de830f0ea63ae402884251a3e010c0cf9259052609ac825902502360c6418386bb0c5a1604a738896884b021c212819f0085109636281c1077a1c9c14985bb0813015402c849f10ed0ef60a3819f05320a4c067826b02f20eae08a921a83831b5c028821d038220fc1d5880308ee216a1d5d1970a8d07063a98eb9043a1c9c34b805500b2014c80981c107560824011813720721e121d5c0550d2e014c01183a38f9e40e43bf42098f3e008c12587d88383016402a87272026087436b808700a2175c2878023038246fc0ae8147031e092c17a84df0fc1070601187cf1086465c2a4415d835e0704011850f0bae014423b818f04fa08240ae949b0d562bd435b8990843b1ebc09780550d2e014c10e41ed8086021a0e4c02305d904c639386d70192014402a80570fb204dc2eb850f038206bc0e4949b0f92417c3f082ef0bf61022064c0870262181c04380c90bca177c2f0861703da0cc40118d550fc10cc601187c683db021c2f185e50fde07b406480870bc2185c2ef89cd1aaa20520f6c05500ae465c36d872b07463c7c0cf81ed010e177c2d983310192015402c889710ee429c26284a083db021c2f081ec8747465c36d872b010e17942d9833100aa016424f87f08663021c09883ab010e04c41988eb710d10cc606483a30616008c2eb82df238206ec0d5850d0ace19e402883bd09720c2c2938d1f26b2002c327830902360cc44ca43bda74a021a1d5d0df0c2d0e8e043802307461f6420887988747021c1d1813107563acc3fa43ab8746021c09883ab08221e742f281310192021c302855d006e185a1d5c0870756185c953855d0c090eae0438f3700aa015c44b88150a8a47021d1c087026210aa1a8c05900a6015c67c857319ad092e36b869700aa014c8cb824a85e31fd491a87d885db46643ec418f8e4e1b5c02a8059026e)) (q (ReplayFast.packedGroup 6 0xfc2eb827d0c9e008c150800b0036143c13f8391072606541fa94dc801700fc1508053007a193c199864325164a7c9b685d7061609f401183851dde064c14590e30986002c1214053807a193c199807d25164db401f830b04fa13649b9809102ee0be201ec03f2752008c05980b1007e00f4150827d0192537401f803d054209f43279089032254cc19d80528193193c1858333253502c69d4803f004602c4059cebf036e0bf2058c03f275205d40bb864f016249b41b384f9019102c601f803d054206ec0d593a90bf605d407f85c704fa008c1d880e70a4e02c40fc81f51ae902c63ba812126be009201ec03f2752171c05880b30a5a00f417d40b18bf6193c9d4803f281e36dc2e380b101c6149c29681f90521038e01f80b3874e0bf2058c4bf0c9e0cec19e863d27a9029e5b58fea813b4a0c7f5407d8c8a10b4321405386c6191a01fc64f03be0c4c40681df007e193c189947b013900fe01f90f9039d00fe0ef803f1af6073a01fc1df04c2077c0298313215a00fc766842101623ebc8498cda807f077c6bd813d211a077c029813d0c02429403e8591014e193c189947b007e085c24940a78c9e0c4ca3d80230102022c0bd90e901ce12fc52d403f86260044011863b06d231aca88873f249a00fa029c1df00a609840ef83130c9e0ddc19c81ce80a716440ef80a700a6193c18980b304620974048837b00de07dc07142319a4e4f82053c64f03be0c4c19e918e80a7193c0ef831301661084053805309b20cf416190930c8902ce12283a4814f10840ef8d7b014e0f9c86640a783be014c6bd92f1039d014e0ef813d0c024294189827d0c9e008c0598445215a0ddc0538053063208c40cf8cb3055618147a282a683bf180413e801b027a4294659860512f61d4c38e8755004600440ef893f1272063422794f683bf1b14864896480a7429c19c864f00a60dda09ec58b027a17e403e864f0c860ccc994413d855e408c2fc807d0c9e0c4c2c590e10a2e1ed409e826506f6077c0de804284cb097413282bc855f0b34199807d2652008c32782af06264e94a3d8692859b17e432790ea855f01f413e90a706725044772842280fb0abc2fc807d06721abc853407d80fa4ea20e7c0230d2501f603e81fb008501f61579023097e073c03e8cb707ce41fc771847e839f180415784bf204604f40e785dd091e198c2ec837f1dc625620e7d023039e17e421d92f1057b136466d42ab940629944658a1504ea043c7bd42a9950e432447842a79f063e1c54342a58bf20bca148c1f506e109f6300808f0921092e1258e3484d30e549044029805214d42998e3882e748940b9425987ae27e20e2c9d71872071412c895501bd096661c89d7036a30e4814856b1871071661c829713ad026e8fa919d08320c8413686ed0d9619941ad835d246a3bd404d81430389092e71888b2846f2dbc4cb8237288e2dca11bc99708222dba113c4e700462d3c03388f9143e4f440b583e301ce05f469287330c261b145b791b52051087e25f914c843b19e44ae42199332269457b421594720c94506403b8076105a104c03b24b907b601d943083b300ec33f41c98076196a0e2c03b223d03c601d80f0838700ec84b407b807601ea0e0c03b0cf906be26b82e6831f3dd4788810f154a40820b1cdc501bd057626484cd159905660b5816916fd05260ac815b23f905063098e58826f05a449a40e9810e01a42f9864b01d221e461782e10f621b54624951d15ae04a492f4131800a184c71d40e9a30e01a205ece9321622a0a043c9ad010e03a44aa80bd106211da05ec0bd12aa2c1c486922d175205e406080cf1efd04be91a94f0822b18143aa86c51f0623b49168b1e81d3004403440e39dba010a069c33329760962043c069010e2f0a064c2ab0c8d02f60118a3081772c744a391ac81732f9c5598e9317b9021e043864b004628c40088ba9292a2a9c74980c0810f030400880231462192c4869495090e2a9c9fe8bbc80d32f140118a6b010e314c0348b87128a035405d86090eaa1b148648ee901722b7205dc0870ac6314a05cc9cd166d01a60118a6b010e314c61886070eaa1d743af86970d8a1a243768945219205a406a80d326de3e74082835d0aae052411b832b0dbe1a3c3358068810f008c5358c33010e306422580db01722e1c3d88c5101761b147938ee904da2cdc4fd8adc817717b41dd871f090603d400d8adc8173008c5358c1901b6313405c8b61215e2b7205ccc19188e05c4219807922a9021e0118a6b1106121c04380b9292a122205cc2d9090e30cc441860f09124d640628c510792157c9054087890e311c6198add27fa251203cc0db23bd01ce2dd872280af3e1c4b8405598c6023c62b405397663e9a028c2a52916090a020c4bf09ea140424380530872140c2eb843b09fa0e9c1138fc5052e0e1c0f1852129da01049f185d70d72038c05e80bb00aa15cc02880770281014602885fe80ab15e410f86472539014e2eb8513054e1882028c27b2a56058a01dc08700761d54215803b0eaa021c75980510fea03ac3ce4051810e014402987e300761d542f286050ab620542ae880b0c2e19e4994405380761d5436780870192014c2f293910c0a07142ad805509ca34bc2ae861680ab015c04380c900a6015478f819f00761d542f286050ab6337412986cf2722) (ReplayFast.packedGroup 6 0xacc30089cf01c60222052c0ab016614c42f28601139e18143aa802301560acc53a80c112a602cc29885e50d8a1b5c91a819f014a2a245a29543024e40ea060c0ab13dd02ce055814d13de06fc15980ab029a02cc9b293190046134406041bf8156300c0a6c0b30ab64d94a008ed70a9d02ce05585e50c0a1d5436b80b31ee644b40cf8043029a253c63087f7168222b44f5414d9ee6067c021814d036f17e449781ef054905361598f73033e010c89685e50c0a1d5436b80ab12a61fdc5a280a513dd02ce15980ab004629d44658a71029a02cc1b6414d85362592055c5e50642053430280ab069d05360a692f9206a1ba20a6c5a31d7503f607e830f12f503f62ef8a9912f6084482583050b9e0c648168581069e16a488c40c78bbe15742d4859b2232539c5128a9915fa1dac13686d7056e1ce417440c1951229d45c88ae9168a15742d48cdd06b61ce437486d1255d02de0568f5c813302b4a02406b81de10ac37f83d8807b3e1c03540118046031c05b8099007a030424384e7029a0bdc77486c90e3200440e78f81122500460db8010819b17a41928f18816f026401e80110182121c0a680b713f61ec41fb40b7807a00440a680b6802300440fa80cc802300440a68b5901fa0c64190831f15562c344e089b081fb05345ac8913029a0044063862307362c340ef80cc8023031c07e803d037e1ec406081f5002229fc55780f51b2a245a0fac03d0bea02643288569065a18520dfc099029a00f45558bd7011e2f0424390b5175903f601e80990ca205345b092d700222f5a063c03d013219440a68a3501fa28e4a7d90230aca031c4c240fd818200f404c80fd090e28b207ec03d029a28d404c865108be03f425f8045146503f60df8a1b01fa27e446081691f0243bc68041bf81fa27e4311803d2466085450694190d9e1c5411840fd829a28d401e832f013303f40118099042e03040df809901fa008c0fa8a1b007a17dc30d864b147217a4265817107fa28343088c890de9085e0a68a3525ae00f20fac023029a02640db8a3483bf05340fa89b0813303f401e882f013203f20dfc03d029a2f2424580cd22760e9c5ce40fd807a090c3d880cd037e2d5447a823916ba077c57880fd0181077e0df8817132612ac5a641bf804606fc11c8a39179a090c48b8aaf04da20f41ab803d02da26d40668ba5279e11dc0cf8a8f0d8d06fe121823903be00f40668259037e25ba0efc243007a077c4d793cf033e085c790859f0d05090e066814d007a511c4d84239807a00446a780c10046053451a8aab17924ff448942319f0223020a6c14d03bf077c01e41f5a7b20c3c0dc41dfa88e03320a6c9af03ea077c4da8583136a00f4011856b12b605344a38f2083eb264c16d895b03be264c4da803d019a0534960856b0b8e14a4060819f246a3a4c36189a91d72121c9ae92c71379077e01e80110c9652540fa81df132625bc10b80c101ea365445442178046256a0fac03d288e00420efc4670079073e01e8bc9090e2eb20dbc7b1007906ae515836c83533dcc19b912c807b00f4066419383ae17f428a8924807b064c159850f215206a40a6803d08561d5436285d729be17ec1cc819f052609ac3ca41a9807a008c28781a912b5026e899809a8327064c4b78411007906a6a6f81b50731064e01e8193054206d44d34193807a008ca6f850f07324d740cf81b50ab63dcc4ad417b8732537a01ec239122a05ec0c98bd9007a2d6c3fd8771260e037c06686791365064e0bd80110a1e064c5e5808f178604cc5d780c1089e063c3618f8318de2e8a0c9c0110a1e175c0bd82e5107626cc0c98ba3237e0bd20c9c03d16b626cc0b6801102f62f0c0999377175e033c0bc8ba282f72c3c0bd89b2807b26cc01e8bcb019a087c5d1403d974620ec0c98bd901a62c3c00885d70c9e139c18982db146e2454a12947b178600f41388bae8327245406080fd161e05ee41d80cd08ee2e8a095c12b02f606a2095d4df184a0bf409581ab046e43643d8855b032506ae0958ac30046294460680f51b2a24b2095d4df184a192c96b812a83532b0c008892d00ce008c09e8a508257308ca6f8c250c960bf4008855f0326101c0d494df184a004460683bb05b2192c6a0808f182a06ac0db828302562c8c6e5810f125906de0f78d8483570bf414381ef059506a6a6f8c25184600442af8193181a0eec32582fd080e0b6401193571fa243a46ad41939586004461194df184a192c17e8c0d080e546c1dd80f5055a36720bdd4df184a2174244413da192048688983e281c73dcc55a40c983ee080c29440b382da43c40d48f8c80af067c011805712b902c6011896080a711dc1d5403f8e3a1b34136865901ea0aec29c8482807b17cc24640378b8e172c8b182111dce52448b8402f8a12411a014c029005d002e01f8411007e016c01f90a9001600f42eb827d0c9e00dc1858333253e1eb4945947b0c860e14777828b1daa226a01bc023007e00dc02982d30a1e0e640589129072e09f430287550e2a02cc4af915712c102ce01f805305a6008c01b850f073202c401e827d0c9e02cc30287550d8a3c7401188a0816725ac4b988a304e225da058c5e50bc24acc921830d11c5014e01f81ab0016478c01f90a900a6535ca6f4053807e002c01e85d70a1e008c2e9828d261a416ca6f400b807a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a404381b513c5021e0298069010e02845fb406980d2029406a8087186202240b486070eba1a240844089986202245c08557033e10da052c02300a629a44b0841114c9021e029848e80d3014c0348943127e143c1cc81b5116101a602989430046231c05291db1251014e02980870162121c0598169125201a40298e9311ba2d8449f40b380a6021c058848700d2022411b8e93152a2d845c040b1811204dc5bb408780d2014c24380a5010e302c03c86850211021e044802300a6121c0738069014a021c309865102121a146a080a50d8a3c7438a910b157d021e6928fed1f623f04768915b02a101a6011805300d22d845324069804629640448a23118e05a402989ff01ea121c5268d0f0d163e02029c0bf00a6022401180b1144623f457c80b3010e03045c28069044e04849c04069811201a404380c1170a2e0432585f31042266c5b1850f0701030604480231446537c2b18f0b1702266c067817916c502ce058808900a62be40118a2304de23f40598b850bbe433a059c08901622e04a23899a816302fc01180b1118e05b40298a11016601a40438447086629a43258a6501820c6ca4a89fe8183008c463816d1e5d02ce0588023118e014c50880bf14ca05b418f874f14ce19e44b040b1817e014c05888ed0166014c05f80b1018e250c0608623070624fa063c053017e02c447680c1063e3af49bf859f0cbd030602980bf016223b413780870182250ca6f85631e164774067819f008644fc49f40c180d2014c05f80b111da192c49f9495016723747928934816305b40598069010e10cc22380b109de1ccc362864b018215aca4a8947025d03069c28b328163312c59a89e317ee02c4219816d1dd2452c36440b382da030406380b31669031e137831f09c23484363819f018e0b4c7c889e301622fda063c0890046312c21580c71f150306a268989288e2cca05fcc4513ba0a5c5f840538112008c06080bf00a603a45bf836d024e192c0ac90c90d8a1b9c4ee835d063211ba093c0e900a6008c1b680c101122dfc80b806881d303a409340b98e6e02e2093c02314ca03ac4b040e98182014c074813d010d03a602980c1017e0224074856b024e03ac4cd412784da05b419089470d8d03a602980c10112405c5c0405380a6049a05fc0c100a6022401180bf14462e1454a922d007a08dc05581a8817f03a409380bf13c603ac62540bf811200f405f80eb13b902fe190816d017d049e4bb80eb15ad03a604380e915aa2b6c08ac16d088d03a60438089022a03a401e8c4a822b008c534836d0bca158c302816d0866454a074c08701ba03ac4f140dda9be158c0d440cd8352537a060c053011223740608943007a03ac45840c1927e511c4584053818222c43c3828300a624fa060c08905060304410899b00a62e02060c0c1188a03044ee88750506014a060c0c101d201a41418115019a05b44f187b901ba0c643a780c513c103762fb828301ba0b6430d8315059104564ef8fcf19760c3c0b68069050602244e0904b04220c6419f83411fc61d3c75a801500424dac62440e981820d0c07489c113c503a632589a501bb52544ef40c1818226940608623010e10ac3ae87370112266c4ee91ff1161030606089df0856030449f875f050602245c0835f1889030614180c1019b32ec02940c180d227742ce89d2817b3f3ca0640b38b3a2ca2044c01b0111029606a80db1251022604480a51896029404489e30112029414b8bf68163033c06e8179182d029605280b1001601a401180b30fae27fc4aa84771e6e28443aa8275064a430c36b8ebd05d2299c2c09452816702c40528955016602c418980a5001601a405585df215211dc05e819f022902f67c587550dae1b14287912908ee439c10380bd1a161e4205ec8dd061a2afa059c0b1014a002c03485df015602cc0bc83a7043e033c05e8b5f0aad02f603480ab1f161d7439b8023118e0db405cc3e3002102ce021819f004628fc7b98ab2816302cc0088563016225dc45882b1138d02ce05280110ac602c40d48976814b2b5c05280ab8ac60042052c02314ca21fc49f4089814a02244e9824117cd02967e78089090e03a405280ab12522afc13690c90d861b340668bdd163e12fc92240ab9f9e022424380a50ca602e425f90e3017902960118a65147e087c4b04089814a0224034914100d217cc05592c115ad02ae03485f30022194c07a87b105c24b04624840707850296008802314b22b2c616813d1269022631184dd0ca6008c05284cb011227fc07a941b01562842044c0a50996188c26e86530112035446e942301ea23b4055c30b05c20dd46d04089899617a400880ab11ba03d478e86c30e3a12141dd80888157132c2f4816b27fa3d3c44c873306321a5c362926b052a3ba4085826b1506441c4bb40a58ca6008c1b6893d15aa09b486480f50d8645cc3668165019a42e4057831906164b6a044c7b1128100f6011803d120249a4512403d81661804298856d056602cc01e855d29be008c0448a5d098214c4300801109fe0292044c5e50166022401e855d0c0a1d5436b8f73225a067c05589390fee2cb445689d4815700f4059855d29be44b406792ed0a620acc3008011079202961dd82e31ce900f6021819f004602cc01e8f73148500f60cf85310c0200f2044c0b301560294021819f0a62) (ReplayFast.packedGroup 6 0x4ac2b580f3090e056c25f803903ee4d520adc1150ca2056a095c08f090e1944095415b9f8214120a8c8a102a104ae01189d50256259474990b112f648844c6411589ea48e421091a70be645f4047802327b61a8405692f1022a11fc1a3831682b315a4a8e408f811e07dc0fd80f2811f0564047415782ae00420acc1fd040203ca047c5f31f6e08ac0ad808f280e24747db820b0be608ac0ad808f247245f40ac90db0bba15cc220915d0805023e04784d9035d056e7db891d015a056c0c1891d1f6e082c0ad91b3015a194405484870022020c04785f3004603740d6814701ce243c48f415f9cae0f4c72a415b809a121c0ad83af0ad64d520adc07f01020a5c0d883e907690566048907925b1051e2f980232a3a4b5c09340ab96f202aca238998815702ac5bd40cd811e014a055c8fb16f202ac3048755028e2df40118a21019a03545498f0b0431051e36289990046288406a829923de067c0a38af6829b3f3c0c9413d9f9e509209bcfcf071d04be7e78ee0824f3f3c1a541219f9e097a08dcfcf26d5045e7e7888e822b3f3ca0a40fd9f9e360a074cfcf268903967e7924481c73f3c7df40e19f9e1cfa06ecfcf207d032e7e784fc818f3f3c8b640c39f9e4372060cfcf21c502fe7e78ec081773f3c77140b39f9e174a058c6a3015d01ee4a880e114e64ddc5a1406594e62b9c62b8c3b27fa254202dc3dd1f89015e7e880fb08ae11e2019c283075500860198021036a07ec287935d00ae00ca01ec41d06b100ce010850f02f500be25d805280430084017803d153100be7e7802329be00cc0178a0300b612f43268acf1d6e1d54362897b207e019202dc02f00222b7c08a88e0806700bc4bd80210046537c01e88e114062ba40198a8709c23cda019c03d159e3f3c187803d15d23adc3aa87530e4e3ae40198adf097a188425a80fd07ba2ad4085879f1072014a019cf850cce0c641d68a88805f00f4010c021005e00cc00580b10eaa01e44e54033804200cc005874c8067016c0198053005e008479b87550ea61c7403d8f0313a901ee3628fcf097a4914032d5132425016e017897b00220084017803300a6016c00580b10eba1cdc3a986cd1d721d5439385e504da43544f389ef09923d4426493671a363be443d8329064e4b7421a81d900f61c243488fbb2056126c22883de80b7002c05887550d8a5384774912700a62b7c543928909920c2c2dd826b208900ce010800b002200cc058875d0e6e016c8938adf07c6238202dc2db005e016c067800b01621d5485586bf00c902c679b93ee80cb008400586c50e9a01943a98f3680cb0aa4a8982c10e9900ce010803301661d543629213004200cc05987550d8a0aa400580652a260c9406a895280cb019401980b30eaa0084058810b1a4502ce008800b056a47aa058c6c50dae4e6c1544065805e0b6c02dc4530972010c3b3878a80673f3c25c9244805f0b6c349800b005e008416d80110e9a3cdc01987550d8a1d2a019cf6f00a6177c02d84530065016e00590e926263cdc3aa86c50e2a18e47a0922d127100ce84886d2805f00840088fcf0ac61954189862100ca067c25f80e280433f3c16d8011140617948f587550e2a0084189802f08ba0b7c4658a512032014a017ca030bca002c53a836d0da6132c52e402185b6259200fc0530166498405d82bf003e008430c850f04663fac99b88f6804318642878233004208ec2bf40219f9e40a48f681950c5a4ed200fcfcf01760afc2878feb05ba18648148233003e008425684af02e61a04061802f0c46193431685fb0c6210f42bc9439211600140d281c5006628bc04f822d047e1624397951703da391a017cfcf0c3202ec15f8021095e030c28784ad20523fac340801f046605cc058861b005e016c16f80e52539016e05d82bf0a1e186401090291fd612bc119801f02e602c402d865703e6321c253804e80b73f3c05d801f057e186401084ad1fd6143c1198173205212bc340802f01860b1402d80e4805f143ca1c91b10a85008601084f70a1e08cc968804e80433f3c9db8feb01763bc401090a90c36143c119801f2a3e0afc00880b12052193c32686330c6e18bc2bc85770612527498686810d4a065c990808102fe48ac0178c9301be238c06e88cc8177143c119902921520fac58186b10322526c821842d0c664ffa059c0530cf2143c30d80bf01764d641198273205242a493094cf0166513c76b854f2052143c119861b017e02ec9ac827324c242a4a6780b3289e3b5c0608117018e09341aa40c79f9e186c05f80bb057e42a48149359299e03047f5850f046609cc93080b3289e1a0476b801103aa0b7c280896d1cc90306814850f0466186c05f80bb26b209cc93090a9299e02cca278ed707de02c430c8feb04d2030488681dd09ee426463686568183186413480c109c6057c23a935e8183186427b82688167186c30c90a92526489408d83231a6602ca05fc50f046640a4854851107d6513c93083092936158205dcfcf0c32143c85482bf202a50042a090471faa12b4259815b05fe522483340b39f9e0c241f68d3105be51d2058c61b01961864854850f04664984a4d944701e63fac05888f7266e013c04092d1244a551a058c5f51fd6029681481e129a9022606d80ba810f157c00840698b02160c0b14053802201a40298c4b00a6)) (q (ReplayFast.packedGroup 6 0x7b624784810c2906c620f9150835301dc037413b8b2206c40d4813a80230f6400841e387b600420efc3b9002107761e7801083b30f4c00841d7886200420eac3d50021073e1e88010838710cc00841bf87760042091c4950245014e2578052837712cc02941b387d6014a0d8c3ef00a5046608c8052835f0fc402941ad89aa014a0d4c4db00a5069e22c8052834b116c029419b8972014a0ccc4b700a5065e047822082031ed4080409d8a1e02720c1c4c1269d044e854847681c7002409c8297030500861d392a327c606ec0fc81b500425262028c011074e14bc69680511055029e0718113064a029a0cac6131bd1064e7ff8479091502c6137826d0175002e058836c8013002c004411d801604720c8c00b081d063600589d881bf002c06f418b801641a20c1c00b12d105fe00589c282f7002c6004179801627b20b1c00b1261057e00592f282b3002c3ef415180162cba0a6c00b14bd05060058be4827b002c55c41398016291a09ac00b17d904c60058b688257002c4914121801622e208fc00b142d046e0058a068227002c563410d801627ca077c00b181103960058c4281c7002c61540d380162c6a065c00b131d02ee0058a8a814f002c592406b801629ea032c00b12f9015600588ce8087002c49d404180162392010c04100c9002ea6f802108561d5436280550046002c021895d033e0a6406a88aa8017002ca6f83a70a1e029a005c0550016537c010842b0eaa1a5c362806b133e22d406a8169053234ac09c86c106c101ae071805580d602ec02a406b80d60156a6f802108561d543628055008606d401180d3148501aea6f8021050601ac18c902480d7537c02a8043036a008407793a9097a0c3c21587531d7206cc06594e71e8e160426282112a6240b414092252439015602a81f700aa4ea40d9806b0876013a035c06b00aa06d4a6f802101de004426080e509fe544473a8475031a44147db821a81cb537c01080550366008c4d184c127c2069c758811a80d7537c02a81b3004206d40f181210046268c300856d0f6a046a02ad4df0982015406e80e5004210ac3ad86fd0eaa1c9c07780110016117c30081130256047c00a8027075201c42488405080610bc21d8fb107ba15b41ed8fff0c9201ac7d98053024606341be844914c6084c1ce849f03d61bc408681c3192d04ae9b1886b27c20664448411f9fbe180407294df0042008c4d193210922130402a8ed1009e3edc03f80830876101411584010a0a066c1f583110aea02ca089d4df0042008c3da8113023e268c990411fa9be008408982870b9e10ac26087b503ae17f43ad866101de00641d480711376100c2028559085e16042b985af04a62dd2089d4df004213043da81d70bfa044c00a8019075201c49988403080a106c14e814d0ae607fc5ba4113a9be008401189a302260a140124113a9be008401189a308ae046a065c00b2a090156065861b00aa537c1d4804e8197186ca6f84c12752032ca1e40e5a29e537a03bc45300a5002ea6f80210016008c9ec807681c7008c4b240d3808651ac58b40c9897e039205dd4df134a008205cc11300a501be256805280d345bc02940659ed2101202ad1a50085002602a80c900d227b40118a73187600245c78065139a2b9c136812b2a4a01bc22e89510e263092037c0530422019463185e918ae01bc2c0857b07ba40b428389aa80df113c92390810ed6042c393811f0ce100264f6806518c601bc0298009180101ee0c581c880cb30ec0118a7300aa01a4032812b00a5019602a8c5700ca008c539895101aa02e45c7816900f62a7414183430216441c4f64055804601545394065804629cc02a8064817327b405c889501a502e605c813d180102e60118a7316860c4c327805312a23004a3d8c2505fa09c2037c12b06ae154c5a189510736032202ac95100de12f402a805301762d0c4f680e5171e0c3c60080e3017102ee02984bd01aa3ba408793770d8605a47888b8f187627b479180bb2a49015603784e712a20354147889500aa04ac5a18ee90d861b1416086e715ce504c1df406f984a01bc0958b43216230ea095c9ed0f3e3002037c05300de2d0c4f68c01061e104c25f80e3171e02e60048c6280df30944a880d5143101a65a1826f18ae254406a829501721b22004c357092a04ac5a1830f112a0844034851b026a04c4129822928fe01bc52a80090216420461d413586320c844e08ae6826344642f48c3a8257188c172831d12a1045609a942c8193008c53940c3897e030a047c12b09ae13649ed808f044619d2047c13102b2184c06481150022121c047802301ce0542098c13101e604ac83681eb1a5d04c607981f71f6e045409881411cb6386c67d86c103d6061c71e414182c6023c15c4131811e004408a80c91f6e03cc0fb812b09f205e40b186510262057c15c80f303ee3edc0088cf11c2e3a740798d4103d6450471b878f027e44ba098c3d5079e33d470c81410d82061c0f5813082f305e46ff941d07a237e20bcc1791bfa0f4c6fb417987aa0f3c70140c9890e058c0bc8389075e15ac06480f282f300e41d8416382c6020408a90d7011e17cc0118651017e52e4123833b062d058e2438163022a435c09584d909ae024427881739f6e0134588840482c715ac079815b83ee40a2095c12b0ad6056c92980f282b7) (ReplayFast.packedGroup 6 0x13e46828d5f08fa356c1e580a58ad207b2033c00100120b642458b710046039c32892d716c208dc52880090002023c0b480d51a4a3fa47f685030b3208040e9401f8002002411b80a5181a215455e856b292a2d8416c80c501e6019c0e28c1102da160c2f39065003d02960008009046e008c52590172192304436285f30149029e0e1824e814b192c04784ed00cd028e16c80088143204c64c81cf191a323a038c13b00e102762b58008802f10a48a84001802e00042454095815a252a03ec1c3110d01d628c836c803713342648936802f002400b84712406002400b82db090e006c03a83a7012901d600482db090e279c4b2897b116a4ff44ea401780120b6c24380750c264f6c7db820106f201f4189809d0006005c05c93e7080a02564b8895d137a26e49fe88aa802f002403a861300fa121c04e830b062608041bc85690c16194c05084790b9a115c091809506e22ecc0e68ed10c8a005caa340959f6e025415140a1801201d403e809d0c26121c189820106f2398a04ec00900ea182c960407d801201d41008613090e194c1bd809506e501d60048fcb05c2436407985c900ea01f41b88205246611e43a28ffe80fb002403a90d90b920b8407987b11f960b6c243835704ce3f7c9e381f31ffe3ecc29780b9087a01740b19471035603540ab88c91cfe13a46f84075801201d486c85c70b960b843d8848700fa0dbc1b58dbf060600245d98edf01e616647ef801724ed01f6004848721b21724170837908c101d600482e1090e194c4368095203d01c6947843c80df39bc73e81dd1ced01b600480a5227501ae00485f50aca535489d4063838a2b842658aec80ab1d64029875122a100ce2b48008804302bc1b68937289a30da004c023001201ac33c806300aa008407180df006601b484a877102621fec095403380d60154010862300c600cc069406d80420154031831f026101560358009091e06d4050805501dd01ae0bf8021892200242478387074e44a4260802080cb17a431584c5099a01a2030d417022a1314266810b00d1003e1e084c100ee06cc007806080c700042484061836601dc037403f83661002012c0af004a04cc01740258a1e46fc9c081330d8606cc7ba857d040e083c810810b007e06ec0d2802480b715bc0dd405580aa033424840558046038c02a80d304de04ac0bd8135089e063c36190c680ab05fc075817a80a7454403e805c80a3071426694ae808706640d68052806700cc00440418422527c144828b257e43d4213830f060a4f64020804302320144038806080a301d400c94aa80870844a4f828b257e43d4213830f060a040428f8ec903665312020c211293e0a2c187830521ea01fc036851f035e4a4a019c1e9051e044c0198041022603ba020c18b01c60c3c10881130372371402081310b02067c790813c808344a4117822904c6402a01fc1a7035e06ea018d2cf00a50006011814301c6010c00d84bf0caa0b1c18580410286000409c80bb01621b0c366806500a200c406f818d247a42e405394ed02f100c675c805500621b34058923d2172029c01f81b30351015607294a702a101460a180010082006c02184bf0caa0b1c18591e31b6e0b3c876809d296a11fc66d80df079a191c2e382fd04f605d40288370807f113c01f4051810e002402881f9209d010e0b98041828619541898041017e04aa020c0230286038c04e81390caa01047748f1d0532067c02180bd014604f2021c0c301a5010601180e3062604e432a86c30d923dd434d812f018606640bd804101d6034a020c36523463d2a000c1430046038c0a180430002010416a84c50272195409e812b1e3a1b0c788845d025e05040cc844d1ff24b2424d83dd073e034a021c14302fe00060a1804105aa00040618064800312fc32a812f00d6050c2628023019200040ac8055029a17c407a92e5021e1eb408f4001897e195406081390086000402d81508087010c02dc44f1ed9000609c8f1d0d921a6c3618f112592043c0af9193093a0004031805a8193008c0a1804105aa131409c80c90196038a035c04105aa030c06684c50046050c09c80c9023a03fc035811f029a09d4192819081ff0474065c0bb0d860434a5680ca808302740a18655039612fc020901f06e205940bb84fb0192457c0f481b3027204849bb80ca817702c414a4041839602740a1802302720c640b080c3017603346ba8339067618fc07f93dd25e2046c05880410529046e0a69519023502ee0e580c302c2072c0a1801b01920d541288249276a05e2020c6c30d9a3dd402090b902a20d94021404180820d9405d41e98046038a0e5c14302fe195443684f3025d05ce0a1817e813b05cc133915d013905ce0a1826102f1050e24387b105c2008c09c81430ad6039c0b1c1631ac1050e24387b105c2008c09c865506ae039c0b18d6102e6356410a81cb09ea140c66f8d5f10da34946ad84150286012c7b4820103de001c6a581e9000908560ee800d1ab505ce24383af097e3d640b9915c82c7058c6ac93011ab607647ac8d5c82c707540e78d5d19be356a09cc02302722284011813902c61034874419181ea36f2039c0731b7904e609c84870046030c0c84139890e008c09c80d5025502962fa855b014902ce28a80b280df066c03742138b9a4bba0ffd3031fb211120fac48f0ca2))) (q (q (ReplayFast.packedGroup 6 0x2dc04c8120807f000401f4071a49e51ea004c097001e051403881bf01e6156c004803b1b3a03d40bb80b102e22b7a04bc0710012003c01d806702e230f40df80670386009c66f950f1bd100f601e806680e3003c01d807115da0714033802314f24ff44ab40718012003c0e2800f00763154572817101ea070c6bb8155004d002600480aa805f10f4017811d036601c2004c00f0076025c07180cb018a03cc0e18145037e009c6ce950f024a002204bc023001e00ec07a8097028a36740df810701de4ff40824097804602fc07293fd020100f621e81c3004d003e00781c3007600cc08780cd0c3200f401190e9012d00f6013950f004600f40a18df11bd23d640e78de6801f00ec01980f300ce05e4011836d17f203c456f8c3504da0c848fb800e82f300ec0118075012f008c03680e702863492023cadf215e30d201dc047001a0324011803b01ee294c04788d1032e06740028179012e14ec6cc818f1b4905e604781791b3906767db80231d5607840f3822b114105e672f813102f2040c6f4409794a606fc29d810325ee02aa01dc19700460324073808f1aae058c682815102620f2c0bc8d5b1a4a04fc7db81fb040207bc0038d351a96001404b8f6b030e00ec6b1419780460324073808f0322058c68281959f6e001c0fd820103de34d46a5823d0009064646880f7064205fc06b80fe808f0324023418f82a23daa0c6ce731cee189472f418ba7560012042c0851412039201fc02f007d06160e1838c80ab131c26680668003000402a4181800207fa0bfc00107c100260ca8008811f023c0044147828e00220bec00109a105ee00085a082930524004417980021d220aac00102aa00220bbc001032e0022092c001024905d61a4800882e74a1c004416d870600220a7c001029d05a600092fa808b01140044165800229dc0044161866a00220afcb7100110566000835280b3000402c41538002267a0a8c0011fb105360008464829700045984145aa3a00220a1c0011f1d0506a4a8008827b511c004413b8002234a09cc0010eb104d60008980826700049dd413180024c0a097d2a1001104ae00083b6824348e4004411fa3fa0022079c0f30011047632580088237194400441158c1a0022089c5f70011043e2fa8008821b17cc004410980022352083c0011715041600089028203000448240ab800202aa07fc001046d03e6000834c81e300045c440ef8002289a072c0011451038e0008a9a81bf000454c40d38c260022066c6150011032e0008a96818b000454f40c180022e5205fc001171902ee3088008816b000447440a9987a132461a4093804e07ac6a181f71a72061c0498d51040635b47db80070b4635bc0528fab286614c48468d66814b00ac0d1409383fa009a00fc01f11b1021600089f5141500c600482d920de0614018407d803e230a023c0090ad207d2013c0090046009c02394711aba01f424380e680fb0024013804728e2357401a8fdf1c9a3edc6748fff0126367c24584751cd600b403e856903de07ec00680051c2239c40c38fa3046a1ab41be81df01e2071a03ec023004e011ca388d5d091611d473584731ffe020c73d81cf06b239c2023c009008e008c7758d5d09164f1c5b090e8808f002400080271bda121c9ed93c7091215ac06285a1010e39ea013c0090002009c2fb8047279a06040428153058a0b240ce81ef278a1222023c009004e0acc5b891051f6e07bc1008e1119d200140e88e4c804f0024054806d0ca23ef48828fff1f6e013c8ae8d9f1c22357400c80271cd6011c05a848709f239e40a5807d1ce202941e4407d839e0df420a8e7b03de08040028e4d013e061c11a81c880db00040be4067804600961b6894d00ce007c62c888d13d22ff4089802480cf00044a68b8d000205f4000800900ce4b9c03680d500fa30dc62e888d017e1b24344810501ea02ea05fc009111a432405dcae3018a089203ec1c301aa13bc39a8687021101b600092e700ce14c4006806d009606fc0ef80d5186e070c277824f229246ac399825504ae051436281c121923ba4370406d801206540438e0280cf002403380bb02d201b453080bf14f2021c0df80c301920304260807c8193121c00440c38012000482e40bf80ce01b4524806700da53b453a406d8002002405d8169011e05f405f806d036e0306004843d03565072036c55b00da06f452140bf82d2030404380be818302fc05880c1147902fe4b38a71052e291205dc0090002019c0558a29011e0db40be816b0176289c04380b1801254740df80b081770024047836d02d6192c0e194f30e6a1a1c96b8001015627dc07a810680fb09e405840678012121c033836d0182132c06194630e661cc43938eb9248e160405d80bf208e01f453840c38002132c0e1807d0e8613ac51385810e66402439380be8183002452e83a70ad63faa05fc3dd1d4e06ca05dc58106da132c31190091632003a058c1951c05019e004848700ce0024000836d02d605f421e81ab283a021c5224067843a290a00fc48b00ce007c0588009011e008c52b8ac900021f6c11b40b18002008c00f823700ce02c44fe80f502d234043748687020d02c6004800100ce007c11b8169202e035405886130046039c05d8ac5037e160c04380f8817700241a48ac281630004004802301ce19446928fbd1fda) (ReplayFast.packedGroup 6 0x4e00293e7015a3d648ac843e801b02c47db8001013e00340a7820b01b900360588fb700160f2c0618013002a37446f08dff197a038c006401580160f2c06181d90b5a377a009c0b11f6e002c1e580c30146381c7018de31ba632fc0718dd91f4606fc81480b6801b375c11a8187014a4fc2005c0c3000a028c041808d0ec2013c8ae8fff1f6e003429780151f6602e407d851f014210f40054005819201b4009808d01461724071821300521734002807708aa009ca5593fe8053004c06488e680273edc23480c908d602540094027813e3edc23580708027028c2e48fb708da4fd4234846b00ae1734058852b000a008c06485d100020024071812b0426493c13c80a10017055c0144005813e028c2e4846908da032403b846b0b9a0024094800b1f6e02c4071852b0aaa004c00293f5025e02840ab802707fe00a60c28bda804f06c40174013814617342e4800b0012038c2aa809f08d602c42958fb7025211b406485d10002022c0a4834701420c0c0ab8f63030a239c5ed40058b92038c05893db00ee00040028345012216dc0268eb0801717242e8814500a203a2000c001013a0414000c00b000200cc2a7800b013e01440a340018002004c0058009011e043404f8fb71eb2457403f803e8027009c7db8eec8003002c004808f0046043404f802908ea11b423980131d7e017c07e8193006a020403f920102ca000402d402980160024011810d005202e40708039076500a6005808f014600a4004810d013e000403f814922ba023c21e806d1f6e204c0c281571d3d00a600580a3028a0024047810d013e0e5c01381771f6e3bb4014800100fe05247ff80a1030a055c7038ea100a600f2014c00b072e00240478023021a027c0cd80770172064c01a808100fe059409c80ed00b60622013c00b0012023c086809f11ce009a005c009001500867028e0903aa37ea005c0210016139c03640218016008421780290156052c1274029804202b402780191d86028c7ac93e7017200a400584c700c205c40b5805c80c3380470481cf1bf5017605a810128460422014c0210016139ca0f40218016139c010805d25a2066c03b80288043034c05180f9004217342e8846b08da4b3c22b807708aa01847db80e324f2048c09d8117014101860719279022e01bc6fa8da702063592010c0a30042130423880cd1f6e02c4105852f137d008601080610146018e06980e31fa501860698023024e020c00584e7005345740c9402181a6008c010813707910086014847901a6028c00580f9019a45747db80b101c602040418cc70042092c03580611d2a07647474061838a139c265806316923c94060402981a6028c00584e701f211d4066819301623edc07180810106331c010824b012d008609a81c30051002e00580c90299002e064800b0156008c010400b8016032405780f90046019c1b680a301a63d6403080cf0172017402a8e891d32073c747841d024d01863518ee902161b0c75c80648017032413b80c902264c2405780f90146019c2f480cb00c201a40cd800a80d317a422780550e423a6474a862b03b216c43b6400b80ce0a3c05180af01f201a4001810b00164ecc9cd86dd0ee218a408185a31b4d032e06591f7217201a49c686ce8227017403b819b25a2131414780670bd218ac3b586c505ae033c8ae8478820f458c95f902d042205a42e78ee6806309b43b5876d0ee21b1436886ed052a4e5c99740038062000a082c15b000503ce0ba800281e3187c00140ef82c2000a071c1eb0005034e08a8002819b07f400140bf83ca000a05dc1f1000502c60fb80028147034c001409f8176000a04cc10f1fa5025e035806f80de07540e78e8c80df3a1c0ec8e8480d738cc6778e151f46394a022c0450a2205ca029c1bf02f501462ca842902410016047811d000900260518002800b014c08f4003a7b60014047811d0012008c0a080028077023c245402f88420482002c02f0046002406480e7023605040af90e91f6e08040fd81ef0076001201ec0ab02661f0a01dc0090566352c00381d11a6900be017848b00120274089816d20523fac1418522805f002401193db0005009e000802e80134f1c004401b82a605c44f340098012009c00d81e100d5009e01d848b0036002404e80f3220a00343b08fb7015a43f409892d10306009c01e806f0319006e004809d2382498400d40498e6600b695c85ab0f7d006e2978c7703b602048ae400f958a036c50240098076122c01d806d0012188c01d802d27ce3d6405c805d001e37bc266815d01560c840c08de4801f00b49f380090c4600ec7ac80b900ba3edc0078c911a0a3684096801a801f0024311803b005a3d649f380b900ba003c006810302c6357c0f78099032a01440c0818a805b003c0068027005a01bc73a81d5009101be0ec81dd1b4637c4736810308ea058a016c027001e00347db80090c4607bc10081fb000a027c0168049012e01bc6ee8de7196a373c8ae830121fa37ca04bcfb71b3632446c78d7d22ba0c0487e8da480df009c205800d1f6e040c04b8e4919ca356470783011ffe43f40374097827e003423a915d1a9634d40ca90fd02624eac10440499b3a39a46f484750206356a016c04903ba36746f48ce71c9604fc016823503ae1d02004c03b012e002405b80b1004d02de0e18c348163)) (q (ReplayFast.packedGroup 5 0x2c001800701b603fc06880d901aa0034081816702de0054136803123ea17ac9978f2d0e8e026c2c384190da21c04374835b0b46169400881e3001e012c23d837d00f616f2007c001124d003600080070006036c07f800b001a1d3c1ae86e90da2003c08d8012801f000406d80ff001e53e40e24013808a43a2006c001014e01d2005c001000e00140c840038002000c002800700120642001c001000a001c46880010016005c07a8013000e01cc26681990006003452990e9000219e445040178002001c52580d71189004e000836d000e001400b817101fe039400980aa802f001c000836d00fa035c0e18f2f02fd004e68c810320c5002e0008007001203da003c0e301620004004802300160014009808501ce03e469f80cd1a9a34dc0c380171f6e001a00bc02b0341004e0008013000a4f6401180090016005c12d80bf0176098c0ac805920e2041c01b85d10b9e0a2ca4886fb25a645c4663829f0232010c22181ab0125005e00980050012005ca3f8211061e4f64004804102620544a62817d1ed5005ea3f8211061e4afc2bd8131298a0fec04f80dc80270414011800b12c900362988583010e06fc6da908d01dd002e000800d01fe002c004808901bd00360058013002e00340048acd216202bc02380eb12f100360068017001600244ba8603033e40a44bd400d823600340058019003602f40048ab080370024540944b11b5006600b800b0012046c8588019097e0a5c06e8a86803304f455a40178016002400ac001003d004e00580010012004c3738079003d004e0008009003e01e4024400d8002002c002800d00122b22006c00d000a002c009801500122aec08d90b112fe02f45464015801600140048ad2802701e439986e7051e00b4012400d8016001400480c48017000400580ff04da48f4055400b9e3a1b1437386c31d724ad40008005001630440008f1d0d861b3407a932f1b2a24ca005cf1d0d921c6436286e70d863ae48858005256a2fbc61e829713b5001601d80018002023403f80a30016013c00c80e3078a0262000d3db0016043c002800d002a00047d980231346004a00ac005001a005423c8017041a403200bc01701e6002a00bc005001a005423c8111003a002c08780050072005c06340158016043c00280150166005e051800b01c6460200ac00b1dae5004051800b01623edc078819b002e11c48ec80150192030c013801b0041009e005847123b2066c06480550151005e0648016802b0034005810f0192008c0028001087a13044d18fb32146004e94980b2801b002c01180a308e600341ac8062801b020c7ff400b8192002c00980cd0019) (ReplayFast.packedGroup 0 0x28c01180090002001c00288d10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28306 : (runProg 6 (evenMask 217) (s28306,get4 s28306 0) p28306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h100 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4379 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u68 Z1015 68) 84),Z5320,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R Z1974 u118 118),(R (R Z5741 u38 38) u50 50),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,Z7471,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),Z4647,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z5422 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),Z6894,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,(R Z7767 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4985 u50 50) u78 78),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1495 u125 125),Z5519,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2497 108),Z7037,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3660⟩,⟨⟨(R Z809 u76 76),(R Z5222 u22 22),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5626 u50 50),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,Z7210,Z2825,Z2825⟩,(R Z4083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5343 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5773,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7588 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4921 u22 22) u78 78),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1322,(R (R Z5443 u38 38) u100 100),Z1322,Z1322⟩,⟨(R Z2321 u61 61),(R Z6922 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3471,Z7825,Z3471,Z3471⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5007 u38 38) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1560,Z5544,Z1560,Z1560⟩,⟨Z2590,Z7068,Z2590,Z2590⟩,Z3719⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5242 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1743,(R (R Z5658 u38 38) u100 100),Z1743,Z1743⟩,⟨(R u56 Z2884 56),(R Z7254 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4519 u38 38) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5366 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5810 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3258 u125 125),(R Z7649 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u78 78) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6947,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3548⟩,⟨⟨(R u7 Z713 7),(R Z5031 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R Z5572 u50 50),Z1591,Z1591⟩,⟨Z2638,Z7100,Z2638,Z2638⟩,Z3823⟩,⟨⟨Z909,(R (R Z5263 u22 22) u38 38),Z909,Z909⟩,⟨Z1788,(R Z5682 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2951 121),Z7300,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4583,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5389 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5856 u50 50),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3335,(R Z7736 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z486,(R (R Z4960 u50 50) u78 78),Z486,Z486⟩,⟨(R u84 Z1438 84),Z5489,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2450 u107 107),Z6991,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R Z5200 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5599 u38 38) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2674,(R Z7135 u28 28),Z2674,Z2674⟩,Z3866⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R Z5287 u22 22),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z1897 u53 53),(R (R Z5711 u38 38) u50 50),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3020 57),Z7439,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4396,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u22 22),Z5326,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1981 7),(R Z5752 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7486,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4667,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6899,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3437,Z7773,Z3437,Z3437⟩⟩,⟨⟨(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R Z4992 u78 78) u100 100),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z572 u4 4) 12) u28 28) u44 44)⟩,⟨(R Z1499 u125 125),(R Z5525 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2521 57),Z7048,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5227 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5632 u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2851 u53 53),Z7220,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u118 118),Z5351,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7592 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4925 u22 22) u78 78) u100 100),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1336,(R (R Z5448 u50 50) u100 100),Z1336,Z1336⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3491⟩,⟨⟨Z654,(R Z5013 u78 78),Z654,Z654⟩,⟨Z1572,(R Z5551 u107 107),Z1572,Z1572⟩,⟨(R Z2608 u118 118),Z7074,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3737⟩,⟨⟨(R u84 Z892 84),(R (R Z5248 u22 22) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,(R Z5664 u100 100),Z1756,Z1756⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7265,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4207 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4535 u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5372 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z5823 u50 50),Z2083,Z2083⟩,⟨(R Z3263 u125 125),(R Z7689 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4945 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5472,Z1390,Z1390⟩,⟨Z2404,(R Z6961 u28 28),Z2404,Z2404⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R Z5037 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z5580,Z1598,Z1598⟩,⟨Z2647,Z7112,Z2647,Z2647⟩,Z3833⟩,⟨⟨(R Z940 u20 20),(R Z5270 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5688 u100 100),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u121 Z2956 121),Z7337,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4259⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4599 u50 50) u107 107),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1232 u120 120),Z5395,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2163 108),(R Z6410 u28 28),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3372,(R Z7741 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z490 u76 76),(R Z4966 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5498 u50 50),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z6996 u28 28),Z2463,Z2463⟩,Z3616⟩,⟨⟨(R u12 Z770 12),(R Z5206 u22 22),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1638,(R Z5606 u38 38),Z1638,Z1638⟩,⟨(R u84 Z2701 84),Z7156,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3881⟩,⟨⟨(R u84 Z1003 84),(R Z5297 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 Z1903 117),(R (R (R Z5719 u38 38) u50 50) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3030 57),(R Z7446 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4324 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z5332,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),(R Z5760 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3116 108),(R Z7526 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4676 u50 50),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1296,Z5433,Z1296,Z1296⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6907 u28 28),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3446,Z7780,Z3446,Z3446⟩⟩,⟨⟨Z620,(R (R (R Z4996 u50 50) u78 78) u100 100),Z620,Z620⟩,⟨(R u126 Z1539 126),(R Z5531 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z7056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R Z5234 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),(R Z5642 u50 50),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2865 117),Z7241,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4484 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u118 118),(R Z5355 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u56 Z2036 56),(R Z5791 u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3244,Z7598,Z3244,Z3244⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4929 u22 22) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1340,(R (R Z5455 u38 38) u107 107),Z1340,Z1340⟩,⟨(R Z2345 u125 125),Z6932,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3503⟩,⟨⟨(R Z674 u46 46),(R Z5019 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1582,(R Z5558 u107 107),Z1582,Z1582⟩,⟨Z2613,Z7083,Z2613,Z2613⟩,Z3758⟩,⟨⟨(R u84 Z901 84),(R (R Z5253 u22 22) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),(R (R Z5672 u100 100) u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2939 57),Z7276,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4216 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4551 u38 38),Z194,Z194⟩,⟨(R u71 Z1175 71),(R Z5376 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z5831,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),(R Z7695 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4951 u78 78),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1421,(R Z5476 u107 107),Z1421,Z1421⟩,⟨Z2429,Z6970,Z2429,Z2429⟩,Z3575⟩,⟨⟨(R u71 Z736 71),(R (R Z5045 u50 50) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1603,(R (R Z5589 u100 100) u107 107),Z1603,Z1603⟩,⟨Z2661,Z7123,Z2661,Z2661⟩,Z3854⟩,⟨⟨(R u84 Z945 84),(R Z5276 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1821,(R (R Z5696 u50 50) u100 100),Z1821,Z1821⟩,⟨(R u121 Z2963 121),Z7406,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4275⟩⟩,⟨⟨⟨Z292,(R Z4619 u107 107),Z292,Z292⟩,⟨(R u57 Z1244 57),(R Z5403 u50 50),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2173 108),Z6886,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4973 u50 50) u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1473 u61 61),(R Z5509 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2481 108),Z7014,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3632⟩,⟨⟨(R u12 Z777 12),(R (R Z5211 u22 22) u38 38),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1653,Z5612,Z1653,Z1653⟩,⟨(R u117 Z2758 117),Z7172,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3886⟩,⟨⟨(R u84 Z1007 84),(R Z5305 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),(R Z5725 u38 38),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),(R Z7451 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4427 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,Z5339,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5767,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z7550,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4703,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5437 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6916,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z7794,Z3454,Z3454⟩⟩,⟨⟨Z641,(R (R Z5002 u38 38) u78 78),Z641,Z641⟩,⟨Z1553,(R Z5537 u38 38),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z7060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R (R Z5238 u22 22) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u38 38),(R (R (R Z5654 u38 38) u100 100) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2876 u120 120),(R Z7248 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4495 u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1139 7),(R Z5362 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R (R Z5802 u50 50) u107 107),Z2058,Z2058⟩,⟨Z3254,Z7613,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4935 u22 22) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5462 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z6938,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5023 u50 50) u78 78) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1586,(R Z5566 u50 50),Z1586,Z1586⟩,⟨Z2629,Z7090,Z2629,Z2629⟩,Z3763⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,(R (R Z5678 u100 100) u107 107),Z1771,Z1771⟩,⟨(R u57 Z2946 57),Z7294,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5382 u107 107),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2126 121),(R Z5842 u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7716,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z454 12),(R Z4956 u78 78),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1429 84),Z5483,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2437,(R Z6982 u28 28),Z2437,Z2437⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R Z5056 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5593 u100 100),Z1614,Z1614⟩,⟨Z2665,(R Z7129 u28 28),Z2665,Z2665⟩,Z3861⟩,⟨⟨Z958,(R (R Z5283 u22 22) u107 107),Z958,Z958⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5707 u100 100),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7421,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4291 u50 50)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4628 u50 50),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),Z5411,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2187,Z6890,Z2187,Z2187⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4981 u78 78),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1481,Z5513,Z1481,Z1481⟩,⟨(R u108 Z2487 108),Z7025,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3647⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5215 u22 22),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1657,(R (R Z5619 u50 50) u107 107),Z1657,Z1657⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7200,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4063 u78 78)⟩,⟨⟨(R u84 Z1011 84),(R Z5315 u100 100),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1957,(R (R Z5732 u38 38) u50 50),Z1957,Z1957⟩,⟨(R u121 Z3055 121),Z7463,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4383,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u68 Z1016 68) 84),(R Z5321 u50 50),(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨(R Z1975 u118 118),(R (R Z5742 u38 38) u50 50),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7472,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4648,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),Z6895,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,(R Z7768 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z547 12),(R Z4986 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1496 u125 125),(R (R Z5521 u38 38) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2498 108),Z7038,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3661⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5223 u22 22) u100 100),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2830 56),Z7214,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4087 u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z5344,Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5774 u50 50),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,(R Z7589 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4922 u22 22) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1326,(R Z5444 u100 100),Z1326,Z1326⟩,⟨Z2323,Z6923,Z2323,Z2323⟩,⟨Z3472,Z7826,Z3472,Z3472⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5010 u38 38) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1562,(R Z5545 u50 50),Z1562,Z1562⟩,⟨Z2596,Z7069,Z2596,Z2596⟩,Z3722⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5245 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1744,(R (R Z5661 u38 38) u100 100),Z1744,Z1744⟩,⟨(R u56 Z2885 56),(R Z7255 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4523 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R Z5367 u38 38) u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R Z5816 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3259 u125 125),(R Z7650 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4942 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z5467 u50 50),Z1386,Z1386⟩,⟨(R Z2396 u78 78),Z6954,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3563⟩,⟨⟨(R u7 Z714 7),(R Z5034 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,(R Z5575 u50 50),Z1592,Z1592⟩,⟨Z2640,Z7102,Z2640,Z2640⟩,Z3824⟩,⟨⟨Z915,(R (R Z5266 u22 22) u38 38),Z915,Z915⟩,⟨Z1790,(R Z5685 u100 100),Z1790,Z1790⟩,⟨(R u121 Z2952 121),Z7302,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨Z247,Z4587,Z247,Z247⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5862 u50 50),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R Z7738 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4961 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1443 u76 76),Z5493,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2452 u107 107),(R Z6992 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3613⟩,⟨⟨Z754,(R Z5201 u22 22),Z754,Z754⟩,⟨Z1633,(R Z5600 u38 38),Z1633,Z1633⟩,⟨(R u56 Z2683 56),(R Z7136 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3868⟩,⟨⟨(R u84 Z1000 84),(R Z5290 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1899,(R Z5712 u38 38),Z1899,Z1899⟩,⟨(R u57 Z3021 57),Z7442,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4399 u50 50),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5327,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1984 7),(R Z5753 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u108 Z3105 108),(R Z7491 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z330 71),Z4671,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z5429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6900,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3439,Z7774,Z3439,Z3439⟩⟩,⟨⟨Z599,(R (R (R Z4993 u78 78) u100 100) u107 107),Z599,Z599⟩,⟨(R u126 Z1530 126),(R (R Z5526 u50 50) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2522 57),Z7052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3689⟩,⟨⟨(R u1 Z821 1),(R Z5228 u22 22),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1698 65),Z5633,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2862 117),Z7226,(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),(R (R Z5352 u38 38) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),Z5788,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1337,(R Z5449 u100 100),Z1337,Z1337⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,Z3498⟩,⟨⟨Z657,(R Z5014 u78 78),Z657,Z657⟩,⟨Z1579,(R Z5552 u107 107),Z1579,Z1579⟩,⟨Z2610,Z7075,Z2610,Z2610⟩,Z3739⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,(R (R Z5666 u50 50) u100 100),Z1757,Z1757⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7267,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4536 u38 38),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5373 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5826 u50 50),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3291 126),(R Z7690 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4946 u50 50) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5473 u107 107),Z1391,Z1391⟩,⟨Z2407,Z6964,Z2407,Z2407⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R Z5040 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z5586,Z1600,Z1600⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩,Z3835⟩,⟨⟨(R Z941 u20 20),(R (R Z5271 u22 22) u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5691 u100 100),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R u121 Z2957 121),(R Z7355 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4263⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4600 u50 50) u107 107),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,Z5396,Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R Z6562 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3373,(R Z7743 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4968 u38 38) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6998 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3618⟩,⟨⟨(R u12 Z771 12),(R Z5208 u22 22),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1640,(R Z5607 u38 38),Z1640,Z1640⟩,⟨(R u84 Z2707 84),Z7157,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3882⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R Z5298 u22 22) u50 50),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u117 Z1905 117),(R (R Z5720 u38 38) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3031 57),(R Z7447 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4327 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z5333,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),Z5761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u108 Z3117 108),(R Z7528 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z334,(R Z4687 u50 50),Z334,Z334⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5434 u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6910,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3449,Z7781,Z3449,Z3449⟩⟩,⟨⟨Z621,(R (R Z4997 u78 78) u100 100),Z621,Z621⟩,⟨(R u126 Z1541 126),(R Z5532 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z7057,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩,⟨⟨(R u65 Z845 65),(R (R Z5235 u22 22) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2866 117),Z7243,(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4489 u50 50) u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1132 7),(R (R Z5357 u50 50) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),(R Z5795 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3245,Z7603,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4930 u22 22) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z5456 u38 38),Z1341,Z1341⟩,⟨(R Z2346 u125 125),Z6933,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3505⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5020 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1583,(R Z5560 u50 50),Z1583,Z1583⟩,⟨Z2619,Z7084,Z2619,Z2619⟩,Z3759⟩,⟨⟨(R u84 Z902 84),(R (R Z5256 u22 22) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),(R (R Z5673 u100 100) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2940 57),Z7285,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5837,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),Z7703,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,(R Z4952 u78 78),Z446,Z446⟩,⟨(R u84 Z1422 84),(R Z5480 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2430,(R Z6972 u28 28),Z2430,Z2430⟩,Z3579⟩,⟨⟨(R u71 Z739 71),(R (R Z5046 u50 50) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,(R Z5590 u100 100),Z1604,Z1604⟩,⟨Z2662,Z7126,Z2662,Z2662⟩,Z3858⟩,⟨⟨(R u84 Z948 84),(R (R Z5277 u22 22) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1824,(R (R Z5697 u50 50) u100 100),Z1824,Z1824⟩,⟨(R (R u121 Z2964 121) u125 125),Z7409,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4623,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5406 u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2175 108),Z6887,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3380,(R Z7751 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z499 12),(R Z4978 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1475,(R Z5510 u38 38),Z1475,Z1475⟩,⟨Z2484,Z7016,Z2484,Z2484⟩,Z3635⟩,⟨⟨Z782,(R Z5212 u22 22),Z782,Z782⟩,⟨Z1654,Z5615,Z1654,Z1654⟩,⟨(R u117 Z2761 117),(R Z7178 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4055 u22 22) u78 78)⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R Z5312 u22 22),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1919,(R (R Z5726 u38 38) u50 50),Z1919,Z1919⟩,⟨(R u121 Z3045 121),(R Z7452 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4431,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1104,(R Z5340 u100 100),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5768 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),Z7559,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4704,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1317,Z5438,Z1317,Z1317⟩,⟨(R (R Z2318 u46 46) u61 61),Z6918,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z7796,Z3456,Z3456⟩⟩,⟨⟨Z644,(R (R (R Z5003 u38 38) u78 78) u107 107),Z644,Z644⟩,⟨Z1554,(R Z5540 u38 38),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7061,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3715⟩,⟨⟨(R u65 Z856 65),(R Z5239 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5655 u38 38) u100 100),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7249 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4508 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R Z5363 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R Z5805 u50 50) u107 107),Z2071,Z2071⟩,⟨Z3255,Z7616,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4936 u22 22) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R Z5463 u38 38),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2382 126),Z6939,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨Z705,(R (R Z5027 u78 78) u107 107),Z705,Z705⟩,⟨Z1588,Z5567,Z1588,Z1588⟩,⟨Z2632,Z7096,Z2632,Z2632⟩,Z3764⟩,⟨⟨(R u84 Z906 84),(R (R Z5260 u22 22) u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,(R (R Z5679 u100 100) u107 107),Z1773,Z1773⟩,⟨(R u57 Z2947 57),(R Z7297 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4567 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5383 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7725,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4957 u78 78) u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1431 84),Z5486,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2441,Z6985,Z2441,Z2441⟩,Z3595⟩,⟨⟨(R u71 Z746 71),(R (R Z5196 u22 22) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5596 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z7130 u28 28),Z2666,Z2666⟩,Z3862⟩,⟨⟨(R Z969 u67 67),(R (R Z5284 u22 22) u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5708 u38 38) u107 107),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7424 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4295⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4631,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z5417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2200,(R Z6891 u28 28),Z2200,Z2200⟩,⟨Z3386,(R Z7761 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4982 u78 78) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1485,Z5514,Z1485,Z1485⟩,⟨Z2489,Z7029,Z2489,Z2489⟩,Z3649⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5216 u22 22) u50 50),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1658,(R Z5623 u107 107),Z1658,Z1658⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7204,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4067 u78 78)⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),(R Z5316 u38 38),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1959,(R Z5736 u38 38),Z1959,Z1959⟩,⟨(R u121 Z3057 121),Z7465,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4387 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1018 84),Z5322,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1976 u118 118),(R Z5745 u38 38),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7480,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4651 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2214 u44 44),Z6896,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3433,Z7769,Z3433,Z3433⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4990 u78 78),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1497 u125 125),(R (R Z5523 u100 100) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2504,(R Z7043 u28 28),Z2504,Z2504⟩,Z3663⟩,⟨⟨Z811,(R (R Z5224 u22 22) u38 38),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2831 56),Z7216,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4447 u50 50),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1114,(R Z5346 u50 50),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5777 u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z7590 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4923 u22 22) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1328,(R (R Z5445 u100 100) u107 107),Z1328,Z1328⟩,⟨Z2325,Z6924,Z2325,Z2325⟩,⟨Z3475,Z7848,Z3475,Z3475⟩⟩,⟨⟨Z651,(R (R Z5011 u38 38) u78 78),Z651,Z651⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨Z2602,(R Z7072 u28 28),Z2602,Z2602⟩,Z3733⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5246 u22 22),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1746,(R (R Z5662 u38 38) u100 100),Z1746,Z1746⟩,⟨(R u56 Z2888 56),(R Z7256 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4527 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5368 u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5817 u50 50),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3260 u125 125),Z7658,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4943 u78 78) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨Z2401,Z6959,Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R Z5035 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,(R Z5576 u50 50),Z1594,Z1594⟩,⟨Z2644,Z7106,Z2644,Z2644⟩,Z3829⟩,⟨⟨Z917,(R (R Z5267 u22 22) u38 38),Z917,Z917⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z5686 u100 100),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R u121 Z2953 121),Z7305,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4591 u107 107),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1222,(R Z5391 u50 50),Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z5868,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z7739 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4964 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1447,(R Z5494 u50 50),Z1447,Z1447⟩,⟨(R Z2453 u107 107),(R Z6993 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3614⟩,⟨⟨Z758,(R (R Z5202 u22 22) u50 50),Z758,Z758⟩,⟨Z1634,(R (R Z5602 u38 38) u50 50),Z1634,Z1634⟩,⟨Z2694,Z7143,Z2694,Z2694⟩,Z3875⟩,⟨⟨(R u84 Z1001 84),(R Z5291 u22 22),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1900 117),(R Z5715 u38 38),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4400 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R Z5328 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R (R Z5755 u50 50) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),Z7506,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z331 71),Z4672,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1282,Z5430,Z1282,Z1282⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6904,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3441,Z7777,Z3441,Z3441⟩⟩,⟨⟨Z606,(R (R Z4994 u78 78) u100 100),Z606,Z606⟩,⟨(R u126 Z1533 126),(R Z5527 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2535 121),Z7054,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R (R Z5229 u22 22) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5637,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2863 117),Z7232,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4099 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u118 118),(R Z5353 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5789 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3242,(R Z7595 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4927 u22 22) u78 78),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1338,(R Z5452 u100 100),Z1338,Z1338⟩,⟨(R Z2342 u125 125),Z6930,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3500⟩,⟨⟨Z663,(R (R Z5015 u50 50) u78 78),Z663,Z663⟩,⟨Z1580,(R (R Z5553 u50 50) u107 107),Z1580,Z1580⟩,⟨(R Z2611 u118 118),Z7077,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3741⟩,⟨⟨Z895,(R (R Z5250 u22 22) u100 100),Z895,Z895⟩,⟨Z1758,(R Z5667 u100 100),Z1758,Z1758⟩,⟨(R u56 Z2897 56),Z7270,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4547 u38 38),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u71 Z1172 71),Z5374,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5827 u50 50),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3293 126),(R Z7692 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z436,(R Z4947 u78 78),Z436,Z436⟩,⟨Z1392,(R Z5474 u107 107),Z1392,Z1392⟩,⟨Z2413,Z6965,Z2413,Z2413⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R Z5041 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1601,(R (R Z5587 u38 38) u100 100),Z1601,Z1601⟩,⟨Z2657,Z7119,Z2657,Z2657⟩,Z3837⟩,⟨⟨Z943,(R Z5272 u22 22),Z943,Z943⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5692 u100 100),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u121 Z2961 121),(R Z7360 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z285,(R Z4603 u107 107),Z285,Z285⟩,⟨(R u57 Z1239 57),(R Z5397 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),Z6884,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3375,(R Z7746 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4971 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5502,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6999 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3619⟩,⟨⟨Z774,(R Z5209 u22 22),Z774,Z774⟩,⟨Z1642,Z5610,Z1642,Z1642⟩,⟨(R (R Z2713 u100 100) u120 120),Z7165,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3883⟩,⟨⟨(R u84 Z1005 84),(R (R Z5301 u22 22) u50 50),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u117 Z1909 117),(R (R Z5723 u38 38) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3032 57),(R Z7448 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4419,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5334 u50 50),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),(R Z5762 u50 50),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,Z7537,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z336 7),(R Z4688 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6912,Z2295,Z2295⟩,⟨Z3451,Z7788,Z3451,Z3451⟩⟩,⟨⟨Z625,(R (R Z5000 u78 78) u100 100),Z625,Z625⟩,⟨(R u126 Z1544 126),(R (R Z5533 u38 38) u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3708⟩,⟨⟨(R u65 Z847 65),(R (R Z5236 u22 22) u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z5646,Z1706,Z1706⟩,⟨Z2868,Z7246,Z2868,Z2868⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4491 u50 50) u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1135 7),(R Z5358 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R (R Z5796 u50 50) u107 107),Z2048,Z2048⟩,⟨Z3246,Z7604,Z3246,Z3246⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5458 u38 38) u50 50),Z1358,Z1358⟩,⟨(R Z2347 u125 125),(R Z6936 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3517⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5021 u78 78) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1584,Z5564,Z1584,Z1584⟩,⟨Z2620,(R Z7085 u28 28),Z2620,Z2620⟩,Z3760⟩,⟨⟨(R u84 Z903 84),(R (R Z5257 u22 22) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),(R (R (R Z5674 u50 50) u100 100) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2941 57),Z7292,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4220 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1191 56),Z5380,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2117 121),(R Z5838 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z7705,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4953 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1425 84),Z5481,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2431,Z6975,Z2431,Z2431⟩,Z3589⟩,⟨⟨(R u71 Z740 71),(R Z5049 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1605,(R Z5591 u100 100),Z1605,Z1605⟩,⟨Z2663,Z7127,Z2663,Z2663⟩,Z3859⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,(R Z5700 u100 100),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7413 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4283⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4624,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5407 u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z6888,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3382,(R Z7752 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4979 u78 78) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1476,Z5511,Z1476,Z1476⟩,⟨(R u108 Z2485 108),Z7020,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3639⟩,⟨⟨Z794,(R (R Z5213 u22 22) u107 107),Z794,Z794⟩,⟨Z1655,Z5616,Z1655,Z1655⟩,⟨(R u117 Z2764 117),Z7179,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z4056 u22 22) u78 78)⟩,⟨⟨(R u84 Z1009 84),Z5313,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1951,(R Z5727 u38 38),Z1951,Z1951⟩,⟨(R u121 Z3046 121),Z7459,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4347 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4435 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5341 u38 38),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z5769,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3206 126),(R Z7568 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4707,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1319,Z5441,Z1319,Z1319⟩,⟨(R (R Z2319 u46 46) u61 61),Z6919,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,Z7801,Z3458,Z3458⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5005 u38 38) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1555,(R Z5541 u38 38),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7063,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩,⟨⟨Z859,(R Z5240 u22 22),Z859,Z859⟩,⟨(R (R Z1737 u38 38) u50 50),(R (R Z5656 u38 38) u100 100),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7250 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4512 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5364 u38 38) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5806 u50 50) u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3256,Z7625,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),(R Z4937 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5464 u107 107),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z6941,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R Z5029 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,Z5570,Z1589,Z1589⟩,⟨Z2634,(R Z7097 u28 28),Z2634,Z2634⟩,Z3784⟩,⟨⟨Z907,(R (R Z5261 u22 22) u38 38),Z907,Z907⟩,⟨Z1779,(R Z5680 u100 100),Z1779,Z1779⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7298,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4568 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R (R Z5384 u50 50) u107 107),Z1210,Z1210⟩,⟨(R Z2131 u107 107),Z5846,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,(R Z7733 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z459,(R Z4958 u78 78),Z459,Z459⟩,⟨Z1433,Z5487,Z1433,Z1433⟩,⟨(R Z2448 u107 107),Z6987,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3596⟩,⟨⟨(R u71 Z748 71),(R (R Z5197 u22 22) u38 38),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5597 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z7132 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3863⟩,⟨⟨(R u84 Z997 84),(R Z5285 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R Z5709 u38 38),Z1871,Z1871⟩,⟨Z3018,(R Z7434 u28 28),Z3018,Z3018⟩,Z4307⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4643,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),(R Z5419 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4983 u78 78),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1487,(R Z5515 u50 50),Z1487,Z1487⟩,⟨(R u108 Z2491 108),Z7030,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3656⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5220 u22 22),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u1 Z1663 1),(R Z5624 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7205 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),Z5317,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨Z1968,(R Z5737 u38 38),Z1968,Z1968⟩,⟨(R u121 Z3059 121),Z7466,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4391,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5325,Z1023,Z1023⟩,⟨Z1977,(R Z5746 u38 38),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7481,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4655,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5425 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),Z6898,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3434,Z7771,Z3434,Z3434⟩⟩,⟨⟨(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R (R (R Z4991 u38 38) u78 78) u100 100),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u4 4) 12) u28 28) u44 44)⟩,⟨(R Z1498 u125 125),(R Z5524 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2507,Z7047,Z2507,Z2507⟩,Z3665⟩,⟨⟨(R u1 Z814 1),(R Z5225 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5631,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2834 56),(R Z7217 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨Z35,Z4451,Z35,Z35⟩,⟨Z1119,Z5347,Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5778 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7591 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4924 u22 22) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1331,(R Z5446 u100 100),Z1331,Z1331⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,Z3489⟩,⟨⟨Z653,(R (R Z5012 u78 78) u107 107),Z653,Z653⟩,⟨Z1571,Z5550,Z1571,Z1571⟩,⟨(R Z2607 u118 118),Z7073,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3735⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5247 u22 22) u38 38) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,(R (R Z5663 u100 100) u107 107),Z1755,Z1755⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7263,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4205 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4531 u38 38) u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5371 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5822,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3261 u125 125),(R Z7688 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4944 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2402,Z6960,Z2402,Z2402⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R (R Z5036 u50 50) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1595,Z5579,Z1595,Z1595⟩,⟨Z2645,(R Z7108 u28 28),Z2645,Z2645⟩,Z3830⟩,⟨⟨(R Z938 u20 20),(R Z5269 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5687 u50 50) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u121 Z2955 121),(R Z7322 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4255⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4595 u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1225 84),Z5392,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6162,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3341,(R Z7740 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4965 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1461,(R Z5497 u50 50),Z1461,Z1461⟩,⟨Z2454,(R Z6994 u28 28),Z2454,Z2454⟩,Z3615⟩,⟨⟨(R u12 Z764 12),(R Z5203 u22 22),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1635,(R Z5603 u38 38),Z1635,Z1635⟩,⟨(R u84 Z2696 84),Z7153,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3880⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5292 u22 22) u50 50),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1902,(R (R Z5717 u38 38) u107 107),Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z7445 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4323 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4403,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R Z5329 u38 38),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R Z5759 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3114 108),(R Z7523 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4675 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R Z5431 u100 100),Z1288,Z1288⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z6906,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3443,Z7779,Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R Z4995 u78 78) u100 100),Z609,Z609⟩,⟨(R u126 Z1535 126),(R Z5530 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7055,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5233 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5641 u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2864 117),(R Z7238 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4100 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4480 u100 100) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),(R (R Z5354 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,(R (R Z5790 u50 50) u107 107),Z2030,Z2030⟩,⟨Z3243,(R Z7596 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4928 u22 22) u78 78) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1339,(R Z5453 u100 100),Z1339,Z1339⟩,⟨(R Z2344 u125 125),Z6931,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3501⟩,⟨⟨(R Z673 u30 30),(R Z5016 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1581,(R Z5557 u107 107),Z1581,Z1581⟩,⟨(R Z2612 u118 118),Z7080,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3756⟩,⟨⟨Z897,(R (R (R Z5252 u22 22) u50 50) u100 100),Z897,Z897⟩,⟨(R Z1759 u100 100),(R Z5670 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7273,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R Z4548 u38 38),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u71 Z1174 71),Z5375,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3294 126),(R Z7694 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z440,(R Z4950 u78 78),Z440,Z440⟩,⟨Z1393,(R (R Z5475 u50 50) u107 107),Z1393,Z1393⟩,⟨Z2418,Z6969,Z2418,Z2418⟩,Z3574⟩,⟨⟨(R u71 Z733 71),(R (R Z5042 u50 50) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1602,(R Z5588 u100 100),Z1602,Z1602⟩,⟨Z2660,Z7121,Z2660,Z2660⟩,Z3841⟩,⟨⟨(R u84 Z944 84),(R Z5275 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,(R (R Z5693 u50 50) u100 100),Z1819,Z1819⟩,⟨(R u121 Z2962 121),(R Z7401 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4271 u38 38)⟩⟩,⟨⟨⟨Z289,(R Z4615 u107 107),Z289,Z289⟩,⟨(R u57 Z1242 57),Z5402,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,⟨Z3376,(R Z7747 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4972 u78 78),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z5508,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7007,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u12 Z775 12),(R (R Z5210 u22 22) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1646,(R Z5611 u50 50),Z1646,Z1646⟩,⟨(R u117 Z2757 117),Z7166,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3885⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),(R (R Z5302 u22 22) u50 50),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u117 Z1911 117),(R (R Z5724 u38 38) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3033 57),(R Z7450 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4424 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,Z5338,Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z7544,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4691 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5436,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,Z6915,Z2310,Z2310⟩,⟨Z3452,Z7789,Z3452,Z3452⟩⟩,⟨⟨Z638,(R (R Z5001 u78 78) u100 100),Z638,Z638⟩,⟨(R Z1547 u78 78),(R (R Z5536 u38 38) u50 50),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u65 Z849 65),(R Z5237 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨Z2869,Z7247,Z2869,Z2869⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4492 u50 50) u100 100),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1137 7),(R Z5361 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),(R Z5801 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3247,Z7610,Z3247,Z3247⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4932 u22 22) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5459 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),Z6937,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5022 u78 78) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1585,Z5565,Z1585,Z1585⟩,⟨Z2623,Z7086,Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u84 Z904 84),(R (R Z5258 u22 22) u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),(R (R Z5675 u100 100) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2945 57),Z7293,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4559,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1202 56),Z5381,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2119 121),(R Z5841 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3315 u120 120),Z7710,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4954 u78 78) u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1427,(R Z5482 u50 50),Z1427,Z1427⟩,⟨Z2435,Z6980,Z2435,Z2435⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R Z5050 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,(R (R Z5592 u50 50) u100 100),Z1606,Z1606⟩,⟨Z2664,(R Z7128 u28 28),Z2664,Z2664⟩,Z3860⟩,⟨⟨(R u84 Z952 84),(R (R Z5280 u22 22) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1839 u44 44),(R Z5701 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7418,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4284⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z4627 u50 50),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1253 57),Z5410,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2180,Z6889,Z2180,Z2180⟩,⟨Z3384,(R Z7753 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z519,(R (R Z4980 u38 38) u78 78),Z519,Z519⟩,⟨Z1479,(R Z5512 u107 107),Z1479,Z1479⟩,⟨(R u108 Z2486 108),Z7021,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3645⟩,⟨⟨Z804,(R Z5214 u22 22),Z804,Z804⟩,⟨Z1656,(R Z5617 u107 107),Z1656,Z1656⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7192 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4059 u78 78)⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z5314,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1954,(R Z5730 u38 38),Z1954,Z1954⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5342,Z1107,Z1107⟩,⟨(R u71 Z2012 71),Z5772,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R Z7578 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4731,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1320,Z5442,Z1320,Z1320⟩,⟨(R (R Z2320 u46 46) u61 61),Z6920,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,Z7810,Z3470,Z3470⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5006 u38 38) u50 50) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1557,Z5543,Z1557,Z1557⟩,⟨Z2589,Z7066,Z2589,Z2589⟩,Z3718⟩,⟨⟨Z864,(R (R Z5241 u22 22) u50 50),Z864,Z864⟩,⟨(R (R Z1738 u38 38) u50 50),(R (R (R Z5657 u38 38) u50 50) u100 100),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7252 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4515 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5365 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),(R Z5809 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3257,Z7626,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R Z4939 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6944,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R (R Z5030 u50 50) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z5571,Z1590,Z1590⟩,⟨Z2635,Z7098,Z2635,Z2635⟩,Z3789⟩,⟨⟨Z908,(R (R (R Z5262 u22 22) u38 38) u50 50),Z908,Z908⟩,⟨Z1787,(R (R Z5681 u50 50) u100 100),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z7299,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4571,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5388 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R Z5855 u50 50),Z2136,Z2136⟩,⟨Z3333,(R Z7734 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z476,(R Z4959 u78 78),Z476,Z476⟩,⟨(R u84 Z1435 84),(R Z5488 u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2449 u107 107),Z6990,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3608⟩,⟨⟨(R u71 Z749 71),(R Z5198 u22 22),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5598 u38 38),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z7134 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3864⟩,⟨⟨(R u84 Z998 84),(R (R Z5286 u22 22) u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5710 u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3019 57),Z7437,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z5421,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u44 44),Z6893,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3390,(R Z7766 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4984 u78 78),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1490,Z5516,Z1490,Z1490⟩,⟨(R u108 Z2493 108),Z7036,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3658⟩,⟨⟨(R Z808 u78 78),(R Z5221 u22 22),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7208,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R (R Z4079 u38 38) u78 78)⟩,⟨⟨(R u84 Z1014 84),Z5319,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1971 u118 118),(R (R Z5738 u38 38) u50 50),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z3069 u107 107),Z7469,(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4375 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28306 ok28306)
