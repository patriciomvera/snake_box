import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s23550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 828759098526138390) (lf 97318390292621) (lf 97318390292621)) (lf 16711885013) (lf 3522869)) (node (node (lf 113261375897744) (lf 1130500273425743892) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076626847213796245654) (lf 882806693846089776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 843875) (lf 3252619)) (node (node (lf 1777801) (lf 138001998348358) (lf 1777801) (lf 1777801)) (lf 11953940565910645915652) (lf 17114718383) (lf 119858310889516)) (node (node (lf 1843393) (lf 7305793433487435923464) (lf 1843393) (lf 1843393)) (lf 6375989319) (lf 1126034063100707004) (lf 116561118134336))) (node (node (node (lf 2483101701) (lf 136354475212896) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 7010555471708161441828) (lf 7449485359) (lf 7449485359)) (lf 9224371956933029609626) (lf 3178821)) (node (node (lf 1712273) (lf 1130493676758532122) (lf 1712273) (lf 1712273)) (node (lf 1564735) (lf 936856486981271620) (lf 1564735) (lf 1564735)) (lf 65428391780423) (lf 3359103)) (node (node (lf 1286173) (lf 1130525565817438282) (lf 1286173) (lf 1286173)) (lf 113263121064130) (lf 2023669) (lf 139649520484396)) (node (node (lf 303139) (lf 7231790286609372577804) (lf 303139) (lf 303139)) (lf 1513254010252492816) (lf 3187075) (lf 9371981922920320254016))) (node (node (node (lf 13221798021) (lf 1130480481410842632) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 7969885242734605287460) (lf 16040583343) (lf 16040583343)) (lf 1008927827197329564) (lf 3424597)) (node (node (lf 5704491029) (lf 1130507971080994852) (lf 5704491029) (lf 5704491029)) (node (lf 1144019871287591070) (lf 7674728344649111994430) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 9076870067985174806694) (lf 8412616103305648078876)) (node (node (lf 121506572181645) (lf 6125012661583527231496) (lf 121506572181645) (lf 121506572181645)) (lf 114912455614661) (lf 2007253) (lf 109963377180726)) (node (node (lf 127005338427555) (lf 828755799320117260) (lf 127005338427555) (lf 127005338427555)) (lf 981901281160872082) (lf 3195149) (lf 9150566955237920948296))) (node (node (node (lf 95118293082253) (lf 1103463281961631756) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669825044) (lf 909828290939273254) (lf 20669825044) (lf 20669825044)) (lf 1843297) (lf 3424613)) (node (node (lf 1237141) (lf 1130500274902138922) (lf 1237141) (lf 1237141)) (node (lf 4765294659) (lf 7969930297422576746566) (lf 4765294659) (lf 4765294659)) (lf 7449698347) (lf 7379517379178834346028)) (node (node (lf 12819095703) (lf 7305703361494888349704) (lf 12819095703) (lf 12819095703)) (lf 7969930299079227113608) (lf 25233924214) (lf 123157516910646)) (node (node (lf 385067) (lf 6494001592850987663380) (lf 385067) (lf 385067)) (lf 9002984002601856041108) (lf 3293463) (lf 2031736)))) (node (node (node (node (lf 548883) (lf 9150566961834990714964) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 828753601236353050) (lf 97318390243469) (lf 97318390243469)) (lf 1117015867454554312) (lf 3359035)) (node (node (lf 5435957261) (lf 1130488178931875862) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 1071957878195994672) (lf 136902151184567) (lf 136902151184567)) (lf 1035953273856082082) (lf 3449251)) (node (node (lf 1269787) (lf 138004682702958) (lf 1269787) (lf 1269787)) (lf 125908377182341) (lf 1958097) (lf 136350985551916)) (node (node (lf 2886000675) (lf 7969885227341442498568) (lf 2886000675) (lf 2886000675)) (lf 14027448519) (lf 1720444884563640414) (lf 125357211287616))) (node (node (node (lf 4630618117) (lf 139653278580836) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 855785095276511268) (lf 4228243495) (lf 4228243495)) (lf 6510321755) (lf 3162439)) (node (node (lf 1812111379) (lf 138001058578458) (lf 1812111379) (lf 1812111379)) (node (lf 8523341879) (lf 909835988728627270) (lf 8523341879) (lf 8523341879)) (lf 15504007367) (lf 3473791)) (node (node (lf 10537361557) (lf 1130534363252768862) (lf 10537361557) (lf 10537361557)) (lf 126457663250626) (lf 2023651) (lf 9371954890327439704108)) (node (node (lf 827429) (lf 7969660049559096819724) (lf 827429) (lf 827429)) (lf 15101206735) (lf 3260675) (lf 123158724870216))) (node (node (node (lf 319495) (lf 1130493675550572552) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 7969930278730879074340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12913288357382577569822) (lf 3277145)) (node (node (lf 14295408773) (lf 1130525563267301412) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028272) (lf 8191246185913173721150) (lf 175926223028272) (lf 175926223028272)) (lf 2040039) (lf 119857237147676)) (node (node (lf 4228112411) (lf 7305649318299359805448) (lf 4228112411) (lf 4228112411)) (lf 119311039013063) (lf 8121147447) (lf 116560447045686)) (node (node (lf 126456052433063) (lf 7969786150348663422988) (lf 126456052433063) (lf 126456052433063)) (lf 48933972254741) (lf 3211535) (lf 9372062992111659581512))) (node (node (node (lf 94567664820356) (lf 1130494775330652172) (lf 94567664820356) (lf 94567664820356)) (node (lf 1396180759832092710) (lf 1071957877524906022) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1585320401457348688) (lf 3457383)) (node (node (lf 1515671) (lf 1130514568553513002) (lf 1515671) (lf 1515671)) (node (lf 13624713411) (lf 8191327260602071187536) (lf 13624713411) (lf 13624713411)) (lf 892973) (lf 9371765739143089799212)) (node (node (lf 15100797085) (lf 882806691161735176) (lf 15100797085) (lf 15100797085)) (lf 13826089154) (lf 16711884985) (lf 139650191573046)) (node (node (lf 11678351531) (lf 7305658332095684329492) (lf 11678351531) (lf 11678351531)) (lf 53332287332425) (lf 3227943) (lf 136354072559706)))) (node (node (node (node (lf 1335429) (lf 9150611997831264501844) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 999900282681540634) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 50033349713947) (lf 3277119)) (node (node (lf 9731940489) (lf 1130500273559961622) (lf 9731940489) (lf 9731940489)) (node (lf 4228210715) (lf 8781623053369664536624) (lf 4228210715) (lf 4228210715)) (lf 1603336999258325028) (lf 3219847)) (node (node (lf 10404368998033204142098) (lf 1130517868430622782) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8412670170696942895236) (lf 1941681) (lf 8412670155297269645356)) (node (node (lf 15235063971) (lf 5534689831825006821388) (lf 15235063971) (lf 15235063971)) (lf 14966972619) (lf 140204310388959) (lf 8265096213702441074752))) (node (node (node (lf 10000343173) (lf 9371954915616207143002) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 936849888569327652) (lf 11879702695) (lf 11879702695)) (lf 6510321693) (lf 3342663)) (node (node (lf 12013707411) (lf 1130514567479771162) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117047) (lf 936859785516154954) (lf 140200686117047) (lf 140200686117047)) (lf 16577781959) (lf 8412490002516081475612)) (node (node (lf 86322065875085) (lf 6051198663690790535176) (lf 86322065875085) (lf 86322065875085)) (lf 40136939708425) (lf 2056403) (lf 9150620983040286703660)) (node (node (lf 94569074278532) (lf 828752500785184780) (lf 94569074278532) (lf 94569074278532)) (lf 1008921229322158224) (lf 3449251) (lf 116561655005256))) (node (node (node (lf 9740205138888510980100) (lf 138001058430984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686289) (lf 828755801064947750) (lf 11879686289) (lf 11879686289)) (lf 140202699612367) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 134702523793446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 8781623061066245931070) (lf 106115691389105) (lf 106115691389105)) (lf 1876169) (lf 136349911810076)) (node (node (lf 6375858207) (lf 828753600028393480) (lf 6375858207) (lf 6375858207)) (lf 13490512009) (lf 17114800375) (lf 125356540198966)) (node (node (lf 3288653833) (lf 6493947549655459119124) (lf 3288653833) (lf 3288653833)) (lf 119311307530437) (lf 3326223) (lf 125358553464916))) (node (node (node (lf 647199) (lf 1130507969470382092) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 7969885243834116915238) (lf 105015777091735) (lf 105015777091735)) (lf 15101321425) (lf 3457387)) (node (node (lf 14564139159) (lf 138001058758704) (lf 14564139159) (lf 14564139159)) (lf 14161600707) (lf 15906676909) (lf 8412580083304722071596)) (node (node (lf 1286289) (lf 972878683709308936) (lf 1286289) (lf 1286289)) (lf 1695823) (lf 893021) (lf 8486511180285328752694)) (node (node (lf 26941055131685) (lf 882806691967041556) (lf 26941055131685) (lf 26941055131685)) (lf 1549291054346960968) (lf 3522857) (lf 136354475212896)))) (node (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 7969741127546529169444) (lf 1433647) (lf 1433647)) (lf 122610245066907) (lf 3408193)) (node (node (lf 1187977) (lf 1130514567211335702) (lf 1187977) (lf 1187977)) (node (lf 12953559213) (lf 999903583229689918) (lf 12953559213) (lf 12953559213)) (lf 15906676901) (lf 3441021)) (node (node (lf 981871590655615122) (lf 1130517868967493702) (lf 981871590655615122) (lf 981871590655615122)) (lf 12027628456416746422278) (lf 974947) (lf 123156845821996)) (node (node (lf 12013887651) (lf 6272559594774731063308) (lf 12013887651) (lf 12013887651)) (lf 16040845519) (lf 1148555360443678910) (lf 136352327729216))) (node (node (node (lf 11074117765) (lf 9372063002007264231514) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 7305793448880598712356) (lf 12819226795) (lf 12819226795)) (lf 14832853149) (lf 3211601)) (node (node (lf 12013756563) (lf 1130494776941264932) (lf 12013756563) (lf 12013756563)) (node (lf 140200551833759) (lf 1071971072872398928) (lf 140200551833759) (lf 140200551833759)) (lf 127008828350631) (lf 8412535038512355262492)) (node (node (lf 10537312397) (lf 7010429355525432049672) (lf 10537312397) (lf 10537312397)) (lf 48933703852101) (lf 1728691) (lf 8043645207327418089526)) (node (node (lf 125355869642884) (lf 828753600296828940) (lf 125355869642884) (lf 125355869642884)) (lf 14295916739) (lf 3227913) (lf 123158724870216))) (node (node (node (lf 9887652997286160605188) (lf 1130517864806744072) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388627) (lf 7969786164642314584102) (lf 12282388627) (lf 12282388627)) (lf 1144037465621479582) (lf 3490145)) (node (node (lf 10256632915856606773254) (lf 1130514568285077542) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559217) (lf 8191327254005001420868) (lf 12953559217) (lf 12953559217)) (lf 7449976907) (lf 125354795368476)) (node (node (lf 1826975) (lf 7969741112153366380552) (lf 1826975) (lf 1826975)) (lf 14564270277) (lf 17114783927) (lf 116560447045686)) (node (node (lf 162730942431240) (lf 828752501322055700) (lf 162730942431240) (lf 162730942431240)) (lf 119311307415701) (lf 3162391) (lf 1785946))) (node (node (node (lf 1695889) (lf 1130525561656688652) (lf 1695889) (lf 1695889)) (node (lf 135802505322663) (lf 936849888971980842) (lf 135802505322663) (lf 135802505322663)) (lf 1013431976714764496) (lf 3342703)) (node (node (lf 12416360585) (lf 1130517867491098672) (lf 12416360585) (lf 12416360585)) (lf 8338874188302428700867) (lf 69826438291535) (lf 109962706092076)) (node (node (lf 15100780689) (lf 7305766411889671651336) (lf 15100780689) (lf 15100780689)) (lf 7449747535) (lf 2056381) (lf 7822320312737077985344)) (node (node (lf 11068532859376786292772) (lf 7969849205141493235732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 136904298930389) (lf 3391797) (lf 139653278580836))))) (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 999900282413105174) (lf 95119232770189) (lf 95119232770189)) (lf 15101272265) (lf 3359031)) (node (node (lf 1187857) (lf 1130507970007253012) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 891813893100847152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369789635) (lf 3375481)) (node (node (lf 1777849) (lf 138002266783818) (lf 1777849) (lf 1777849)) (lf 117111478853827) (lf 140203773452463) (lf 123156845821996)) (node (node (lf 15101075601) (lf 7674728314962298044424) (lf 15101075601) (lf 15101075601)) (lf 7449731143) (lf 2089087) (lf 1572928))) (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 7231916400593078714404) (lf 3154468903) (lf 3154468903)) (lf 9224362949183415074970) (lf 3195205)) (node (node (lf 14027202705) (lf 1130494776270176282) (lf 14027202705) (lf 14027202705)) (node (lf 4362592311) (lf 972885284000301124) (lf 4362592311) (lf 4362592311)) (lf 61029808136231) (lf 3383707)) (node (node (lf 15944730714125) (lf 1130534361910591562) (lf 15944730714125) (lf 15944730714125)) (lf 1035941177416278210) (lf 2007267) (lf 8486484153190006341676)) (node (node (lf 3020202019) (lf 7305577262904345001996) (lf 3020202019) (lf 3020202019)) (lf 1513262256791076880) (lf 3195139) (lf 116561655005256))) (node (node (node (lf 7231862348606289805445) (lf 1130484879457419272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 8191246171619522560036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1826911) (lf 3490133)) (node (node (lf 10182981046450943836164) (lf 1130512369127571492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9371810785588483047582) (lf 7969876249829001691198) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1892581) (lf 9150485866255372320796)) (node (node (lf 8117414155484147122316) (lf 828747002958528520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119310502125765) (lf 2023543) (lf 109963377180726)) (node (node (lf 100067236438178) (lf 7969759128750899150860) (lf 100067236438178) (lf 100067236438178)) (lf 1744981) (lf 3244301) (lf 9371927884122838220872))) (node (node (node (lf 95118293049477) (lf 1130484879725854732) (lf 95118293049477) (lf 95118293049477)) (node (lf 20669825044) (lf 936849888703545382) (lf 20669825044) (lf 20669825044)) (lf 53332690018385) (lf 3457381)) (node (node (lf 10134659209) (lf 138001058709546) (lf 10134659209) (lf 10134659209)) (node (lf 5033730115) (lf 8191327255104513048646) (lf 5033730115) (lf 5033730115)) (lf 1630363545496207402) (lf 100067101294636)) (node (node (lf 14966579351) (lf 7674638242969750470664) (lf 14966579351) (lf 14966579351)) (lf 1663051) (lf 25233924184) (lf 125356540198966)) (node (node (lf 96218878664867) (lf 828753600833699860) (lf 96218878664867) (lf 96218878664867)) (lf 9003002017000365523092) (lf 3326231) (lf 2080894)))) (node (node (node (node (lf 548899) (lf 9371927890719907987540) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 882806692369694746) (lf 130304007577741) (lf 130304007577741)) (lf 1794139) (lf 3391803)) (node (node (lf 3288473609) (lf 1130493676490096662) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 7305793455477668479024) (lf 16711622839) (lf 16711622839)) (lf 1876069) (lf 3506553)) (node (node (lf 50029725442067) (lf 1130511271360757822) (lf 50029725442067) (lf 50029725442067)) (lf 1026937276696404162) (lf 1958065) (lf 139649520484396)) (node (node (lf 11208532131) (lf 7969930263337716285448) (lf 11208532131) (lf 11208532131)) (lf 14966989007) (lf 1720444884563640382) (lf 126456722931776))) (node (node (node (lf 2483200005) (lf 136354877866086) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 882806693040783396) (lf 7449468967) (lf 7449468967)) (lf 6241869909) (lf 3211591)) (node (node (lf 1812127763) (lf 1130507970409906202) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 936857586492899398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15504007335) (lf 3506559)) (node (node (lf 10537361549) (lf 5460866824533992112136) (lf 10537361549) (lf 10537361549)) (lf 1646665) (lf 2023635) (lf 8486529189186280128556)) (node (node (lf 6778363941) (lf 8191020978444014092300) (lf 6778363941) (lf 6778363941)) (lf 15101206729) (lf 3285391) (lf 125357748158536))) (node (node (node (lf 581639) (lf 1130494775062216712) (lf 581639) (lf 581639)) (node (lf 11879702701) (lf 8191291207615796346916) (lf 11879702701) (lf 11879702701)) (lf 140202833862875) (lf 3342681)) (node (node (lf 117108525670533) (lf 1130534359360454692) (lf 117108525670533) (lf 117108525670533)) (node (lf 21475369022) (lf 7969903271426765963326) (lf 21475369022) (lf 21475369022)) (lf 1892553) (lf 123155772080156)) (node (node (lf 6375596059) (lf 7674584199774221926408) (lf 6375596059) (lf 6375596059)) (lf 14027399367) (lf 8523800679) (lf 1490998)) (node (node (lf 1035927981531652258) (lf 972878683977744396) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12544200349672429731908) (lf 3244303) (lf 1736788))) (node (node (node (lf 94568470151309) (lf 1130496974353940492) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015777091763) (lf 7305793449980110340134) (lf 105015777091763) (lf 105015777091763)) (lf 15101321437) (lf 3539303)) (node (node (lf 1777815) (lf 1130517867088445482) (lf 1777815) (lf 1777815)) (lf 14161584323) (lf 7315693613) (lf 105564659515436)) (node (node (lf 1581215) (lf 891813890416492552) (lf 1581215) (lf 1581215)) (lf 14631420107) (lf 1121531563521802424) (lf 8486484158687564480566)) (node (node (lf 11544125602) (lf 8781397857995132813332) (lf 11544125602) (lf 11544125602)) (lf 66526963769429) (lf 3260711) (lf 139652607492186)))) (node (node (node (node (lf 1597573) (lf 9372062998708729348180) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 7969849208440028119066) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 122610379350227) (lf 3309887)) (node (node (lf 1187981) (lf 138001058545686) (lf 1187981) (lf 1187981)) (node (lf 21072691242) (lf 882809992917844030) (lf 21072691242) (lf 21072691242)) (lf 13134568224772871192612) (lf 3375485)) (node (node (lf 120407194837147) (lf 1130525565012131902) (lf 120407194837147) (lf 120407194837147)) (lf 1026937276495052932) (lf 15906513073) (lf 8486457131592242069548)) (node (node (lf 11476983971) (lf 5682263784414951669772) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 140204310257855) (lf 9150539929242110165056))) (node (node (node (lf 11074084997) (lf 9150612001129799385178) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 972878685588357156) (lf 12819243183) (lf 12819243183)) (lf 6241820701) (lf 3195211)) (node (node (lf 14161191059) (lf 1130517866014703642) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117039) (lf 972888582535184458) (lf 140200686117039) (lf 140200686117039)) (lf 16577781927) (lf 9150359765465805717532)) (node (node (lf 103914386186389) (lf 6124985639985762959368) (lf 103914386186389) (lf 103914386186389)) (lf 48933703852103) (lf 2056371) (lf 9371981911925203976236)) (node (node (lf 125355869642914) (lf 7010501415318493364236) (lf 125355869642914) (lf 125355869642914)) (lf 1728595) (lf 3547567) (lf 8412670170690432434248))) (node (node (node (lf 9731907717) (lf 1130507969201946632) (lf 9731907717) (lf 9731907717)) (node (lf 12953460881) (lf 828759099599880230) (lf 12953460881) (lf 12953460881)) (lf 140202699612319) (lf 3342687)) (node (node (lf 1252017190627065862) (lf 138001058676774) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953575609) (lf 7674737355146901635140) (lf 12953575609) (lf 12953575609)) (lf 16711983305) (lf 139648446742556)) (node (node (lf 1302683) (lf 7231871349203642138632) (lf 1302683) (lf 1302683)) (lf 119311039013061) (lf 16712130791) (lf 126456051843126)) (node (node (lf 3288637449) (lf 6125057704176870785044) (lf 3288637449) (lf 3288637449)) (lf 121510330785989) (lf 3178773) (lf 126458065109076))) (node (node (node (lf 9961593105864873607174) (lf 1130512367516958732) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101717107859607) (lf 7969930279830390702118) (lf 101717107859607) (lf 101717107859607)) (lf 15101305049) (lf 3244399)) (node (node (lf 1220745) (lf 1130507971886301232) (lf 1220745) (lf 1220745)) (lf 15235342531) (lf 1957999) (lf 8486367059599694495788)) (node (node (lf 1581213) (lf 999900281473581064) (lf 1581213) (lf 1581213)) (lf 5436465227) (lf 25502253148) (lf 8486529194683838267446)) (node (node (lf 26941055131661) (lf 891813891221798932) (lf 26941055131661) (lf 26941055131661)) (lf 1549304248956297300) (lf 3457325) (lf 139653010145376)))) (node (node (node (node (lf 106663500726404) (lf 139652607492186) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 828755800930730020) (lf 3288719403) (lf 3288719403)) (lf 122610245001371) (lf 3440961)) (node (node (lf 11879456905) (lf 1130517865746268182) (lf 11879456905) (lf 11879456905)) (node (lf 12953559197) (lf 1071961177267748926) (lf 12953559197) (lf 12953559197)) (lf 15369543845) (lf 3473789)) (node (node (lf 119857371906203) (lf 1130525565549002822) (lf 119857371906203) (lf 119857371906203)) (lf 98531217785703672605851654) (lf 974931) (lf 125355869110316)) (node (node (lf 15235113123) (lf 6493920523659648335884) (lf 15235113123) (lf 15235113123)) (lf 8781650092566125297862) (lf 1148555360443547838) (lf 8486484164185122619456))) (node (node (node (lf 13221601413) (lf 9150621011627589025888) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 7674728330355460833316) (lf 16040452267) (lf 16040452267)) (lf 15101305045) (lf 3244369)) (node (node (lf 14161240211) (lf 1130496975964553252) (lf 14161240211) (lf 14161240211)) (node (lf 864796144030826654) (lf 999917876880851032) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805726941383) (lf 9150449837458353291292)) (node (node (lf 12684861581) (lf 828744803935240200) (lf 12684861581) (lf 12684861581)) (lf 44535120437257) (lf 9224480056518695862450) (lf 8265006136212335362102)) (node (node (lf 1368103) (lf 7010510422517748121612) (lf 1368103) (lf 1368103)) (lf 14295916691) (lf 3260681) (lf 136352864600136))) (node (node (node (lf 1206980094371930116) (lf 1130522262853320712) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 100067571941522) (lf 855785095410728998) (lf 100067571941522) (lf 100067571941522)) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 12282159251) (lf 1130517866820010022) (lf 12282159251) (lf 12282159251)) (node (lf 12953526449) (lf 8781623064364780814404) (lf 12953526449) (lf 12953526449)) (lf 7449976875) (lf 136349911810076)) (node (node (lf 10671579287) (lf 828755799051681800) (lf 10671579287) (lf 10671579287)) (lf 13490495625) (lf 16577781943) (lf 8412670160794827784246)) (node (node (lf 1400875) (lf 7305649324896429572116) (lf 1400875) (lf 1400875)) (lf 121510330671253) (lf 3211543) (lf 1835104))) (node (node (node (lf 1433759) (lf 1130534357749841932) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 972878685991010346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1859683) (lf 3482023)) (node (node (lf 14563844233) (lf 1130525564072607792) (lf 14563844233) (lf 14563844233)) (lf 1613893) (lf 13503584176538181550126) (lf 9150485875051465343020)) (node (node (lf 15101075613) (lf 7674701293364533772296) (lf 15101075613) (lf 15101075613)) (lf 5302214727) (lf 1941725) (lf 109964048269376)) (node (node (lf 11068532857727317475340) (lf 828752501456273430) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15101272277) (lf 3424565) (lf 136354877866086))))) (node (node (node (node (node (lf 548869) (lf 136353669906516) (lf 548869) (lf 548869)) (node (lf 103915460059277) (lf 7305766419586253045782) (lf 103915460059277) (lf 103915460059277)) (lf 16711950553) (lf 3424567)) (node (node (lf 1140957193) (lf 1130514567077117972) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 936849889374634032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789603) (lf 3408249)) (node (node (lf 14564139145) (lf 138002669437008) (lf 14564139145) (lf 14564139145)) (lf 125908377182403) (lf 1144045712428351662) (lf 125355869110316)) (node (node (lf 1008911880251736208) (lf 7969876220142187741192) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 7449862223) (lf 69826975227967) (lf 119859653066816))) (node (node (node (lf 1409392645) (lf 126459138850916) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 7305703376888051138596) (lf 4228243499) (lf 4228243499)) (lf 9224371956382669815962) (lf 3227973)) (node (node (lf 1204243) (lf 1130496975293464602) (lf 1204243) (lf 1204243)) (node (lf 8523358271) (lf 999906881764573252) (lf 8523358271) (lf 8523358271)) (lf 13208400242012121219142) (lf 3408255)) (node (node (lf 1279038238836817932) (lf 1130525566220091472) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 126457260597442) (lf 2007219) (lf 8412724198492798189612)) (node (node (lf 368677) (lf 7453151215494289850380) (lf 368677) (lf 368677)) (lf 12396644407632502259728) (lf 3227907) (lf 1638472))) (node (node (node (lf 73735) (lf 1130485978969063432) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 7969903257133114802212) (lf 1450033) (lf 1450033)) (lf 69825498701915) (lf 3539285)) (node (node (lf 14295408787) (lf 1130514568150859812) (lf 14295408787) (lf 14295408787)) (node (lf 1144019320927797406) (lf 7674737351848366751806) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16711999717) (lf 116558702215196)) (node (node (lf 1302559) (lf 828752500516749320) (lf 1302559) (lf 1302559)) (lf 13490512069) (lf 8523817079) (lf 8486403093894271664182)) (node (node (lf 126455515504802) (lf 828759097855049740) (lf 126455515504802) (lf 126455515504802)) (lf 51132995624981) (lf 3326221) (lf 9371954905720602493000))) (node (node (node (lf 774704907479523460) (lf 1130488178260787212) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1499191) (lf 972878685722574886) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3539301)) (node (node (lf 14563860629) (lf 1130507971483648042) (lf 14563860629) (lf 14563860629)) (node (lf 5033746499) (lf 8781623065464292442182) (lf 5033746499) (lf 5033746499)) (lf 1941613) (lf 100067101294636)) (node (node (lf 14966841503) (lf 7969786148149640167432) (lf 14966841503) (lf 14966841503)) (lf 1486237360290619458) (lf 16712130777) (lf 126456051843126)) (node (node (lf 95669055742114) (lf 7010510426915794632724) (lf 95669055742114) (lf 95669055742114)) (lf 9003002018649834291348) (lf 3162395) (lf 123159932829786)))) (node (node (node (node (lf 9518817198302440767492) (lf 9371954912317672259668) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6936768500368374268044) (lf 891813891624452122) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 51133398212635) (lf 3522875)) (node (node (lf 5435957257) (lf 1130494776001740822) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 7969876242132420296752) (lf 16711688377) (lf 16711688377)) (lf 1603340847750594628) (lf 3539321)) (node (node (lf 6107144219) (lf 1130512370872401982) (lf 6107144219) (lf 6107144219)) (lf 954873085387358340) (lf 16040730801) (lf 116559775957036)) (node (node (lf 11476967587) (lf 8191327221019652587528) (lf 11476967587) (lf 11476967587)) (lf 16040730831) (lf 1720444884563509310) (lf 136352327729216))) (node (node (node (lf 4630683653) (lf 139653412798566) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 891813892295540772) (lf 7449600047) (lf 7449600047)) (lf 6241869853) (lf 3227975)) (node (node (lf 10134659219) (lf 1130511268944838682) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372719) (lf 972886383511928902) (lf 106115691372719) (lf 106115691372719)) (lf 16040911047) (lf 3539327)) (node (node (lf 12684861595) (lf 6124949611188743929864) (lf 12684861595) (lf 12684861595)) (lf 44535120453701) (lf 2023603) (lf 9150611975841031946284)) (node (node (lf 125905692565667) (lf 8781316788803793485836) (lf 125905692565667) (lf 125905692565667)) (lf 14027399313) (lf 3318163) (lf 126457259802696))) (node (node (node (lf 1122313) (lf 1130496974085505032) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 8191327236412815376420) (lf 12953460911) (lf 12953460911)) (lf 140202833862863) (lf 3244383)) (node (node (lf 954848892909928580) (lf 1130496976098770982) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21475369008) (lf 7969930293024530235454) (lf 21475369008) (lf 21475369008)) (lf 16711999689) (lf 125354795368476)) (node (node (lf 4228112407) (lf 7969732104954111623176) (lf 4228112407) (lf 4228112407)) (lf 114912455614601) (lf 8523800631) (lf 119858981978166)) (node (node (lf 3288653861) (lf 8191327223218675843084) (lf 3288653861) (lf 3288653861)) (lf 12544200349672429731860) (lf 3260687) (lf 119860995244116))) (node (node (node (lf 253969) (lf 1130500272888872972) (lf 253969) (lf 253969)) (node (lf 101717107957927) (lf 7969876236634862157862) (lf 101717107957927) (lf 101717107957927)) (lf 123710025179345) (lf 3359083)) (node (node (lf 12416376969) (lf 1130525563669954602) (lf 12416376969) (lf 12416376969)) (lf 15235326147) (lf 1941733) (lf 8043645201829859950636)) (node (node (lf 1843359) (lf 909828288926007304) (lf 1843359) (lf 1843359)) (lf 14631395522) (lf 2089211) (lf 9371927874227233570870)) (node (node (lf 11678343330) (lf 6494019607249497178132) (lf 11678343330) (lf 11678343330)) (lf 66526426865737) (lf 3309863) (lf 125359358771296)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 828753601907441700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122610379350219) (lf 3350935)) (node (node (lf 11879456909) (lf 1130507970141470742) (lf 11879456909) (lf 11879456909)) (node (lf 21072691226) (lf 891817192172601406) (lf 21072691226) (lf 21072691226)) (lf 15369789637) (lf 3391869)) (node (node (lf 120407060603027) (lf 1130534361105285182) (lf 120407060603027) (lf 120407060603027)) (lf 1026937276696404100) (lf 1712305) (lf 9150539918246993887276)) (node (node (lf 12013854883) (lf 6051198665889813790732) (lf 12013854883) (lf 12013854883)) (lf 14966972615) (lf 140203773386943) (lf 119859653066816))) (node (node (node (lf 13221568645) (lf 9150621008329054142554) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 999900283352629284) (lf 16040468655) (lf 16040468655)) (lf 15101305051) (lf 3244363)) (node (node (lf 10403111059) (lf 1130525562596212762) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 1071967774337515594) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 7084369465202851627036)) (node (node (lf 103914386186381) (lf 6493920521460625080328) (lf 103914386186381) (lf 103914386186381)) (lf 44535120453641) (lf 1859795) (lf 9372062976718496792620)) (node (node (lf 125355399856260) (lf 7969732107153134878732) (lf 125355399856260) (lf 125355399856260)) (lf 6107603027) (lf 3178761) (lf 9150539933640156676168))) (node (node (node (lf 109960827576452) (lf 1130512367248523272) (lf 109960827576452) (lf 109960827576452)) (node (lf 864788446912544912) (lf 7231916401692590342182) (lf 864788446912544912) (lf 864788446912544912)) (lf 1144037465621479630) (lf 3408225)) (node (node (lf 1252030384766599174) (lf 1130507971215212582) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953575601) (lf 7969885260326791331908) (lf 12953575601) (lf 12953575601)) (lf 2040009) (lf 116558702215196)) (node (node (lf 1302679) (lf 7305658325498614562824) (lf 1302679) (lf 1302679)) (lf 14027399365) (lf 16712130743) (lf 136351656640566)) (node (node (lf 162730942447652) (lf 6272631656766815633428) (lf 162730942447652) (lf 162730942447652)) (lf 117112149942421) (lf 3195157) (lf 136353669906516))) (node (node (node (lf 1302673) (lf 1130514566540247052) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 828759099868315690) (lf 135802102669479) (lf 135802102669479)) (lf 15101305041) (lf 3285391)) (node (node (lf 1515669) (lf 1130512369932877872) (lf 1515669) (lf 1515669)) (lf 14161633475) (lf 8523735143) (lf 9150449846254446313516)) (node (node (lf 1843357) (lf 1071957875511640072) (lf 1843357) (lf 1843357)) (lf 5436465223) (lf 2056429) (lf 9150611981338590085174)) (node (node (lf 24741897609229) (lf 972878684514615316) (lf 24741897609229) (lf 24741897609229)) (lf 1549304248486494280) (lf 3309873) (lf 126459138850916)))) (node (node (node (node (lf 872488965) (lf 125359358771296) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7969759141945038684196) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029675210) (lf 3522881)) (node (node (lf 14026940553) (lf 1130525562327777302) (lf 14026940553) (lf 14026940553)) (node (lf 12684992669) (lf 891820490707484740) (lf 12684992669) (lf 12684992669)) (lf 9003074083391570215076) (lf 3506557)) (node (node (lf 119857237680274) (lf 1130534361642156102) (lf 119857237680274) (lf 119857237680274)) (lf 12027736546106405347334) (lf 811091) (lf 126455380754476)) (node (node (lf 8338730055520019054755) (lf 828743704692031500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1712209) (lf 1148555359906676926) (lf 9371927879724791709760))) (node (node (node (lf 11074183301) (lf 9371981940512506298464) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 7969876235535350530084) (lf 12819226791) (lf 12819226791)) (lf 15101304989) (lf 3342673)) (node (node (lf 7748434236364146507923) (lf 1130500274499485732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019871287656622) (lf 1071975470918910040) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 131407143297191) (lf 109961632350236)) (node (node (lf 14832345229) (lf 7010438362724686807048) (lf 14832345229) (lf 14832345229)) (lf 48933166948361) (lf 2040053) (lf 8486367065097252634678)) (node (node (lf 6912663591) (lf 7305658327697637818380) (lf 6912663591) (lf 6912663591)) (lf 14698569923) (lf 3326217) (lf 139651399532616))) (node (node (node (lf 1206988890464952324) (lf 1130525561388253192) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 2523172) (lf 882806693175001126) (lf 2523172) (lf 2523172)) (lf 1144037465621381278) (lf 3375461)) (node (node (lf 12282224791) (lf 1130525563401519142) (lf 12282224791) (lf 12282224791)) (node (lf 869299194305118384) (lf 7674755370644922777670) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315480619) (lf 9150566931048665137180)) (node (node (lf 12819095707) (lf 828759097586614280) (lf 12819095707) (lf 12819095707)) (lf 14564335817) (lf 2039929) (lf 8486457137089800208438)) (node (node (lf 3020251171) (lf 7969732111551181389844) (lf 3020251171) (lf 3020251171)) (lf 9003002018649834406084) (lf 3227927) (lf 1867876))) (node (node (node (lf 1695903) (lf 1130494775867523092) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 999900283755282474) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6913040483) (lf 3359091)) (node (node (lf 14564139157) (lf 1130534360165761072) (lf 14564139157) (lf 14564139157)) (lf 55531042054213) (lf 17114718439) (lf 116559775957036)) (node (node (lf 1581201) (lf 7969849198544423469064) (lf 1581201) (lf 1581201)) (lf 6375989323) (lf 1941693) (lf 8265042170506912530496)) (node (node (lf 97318390292645) (lf 7453223278585886048278) (lf 97318390292645) (lf 97318390292645)) (lf 136903762026697) (lf 3473717) (lf 139653412798566))))) (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 7969849206241004863510) (lf 103915728511141) (lf 103915728511141)) (lf 16711885001) (lf 3522871)) (node (node (lf 3288473613) (lf 1130534358286712852) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 972878686393663536) (lf 12953526455) (lf 12953526455)) (lf 15504007331) (lf 3424633)) (node (node (lf 972878684649324680) (lf 138003608961118) (lf 972878684649324680) (lf 972878684649324680)) (lf 125908377215173) (lf 1958125) (lf 126455380754476)) (node (node (lf 1335331) (lf 7674737322161552801800) (lf 1335331) (lf 1335331)) (lf 14027448523) (lf 69826438225983) (lf 123158187999296))) (node (node (node (lf 2483134469) (lf 136354743648356) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 7969786163542802956324) (lf 7449468971) (lf 7449468971)) (lf 1810525) (lf 3342661)) (node (node (lf 1543675923) (lf 1130500273828397082) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1071964475802632260) (lf 69823350956087) (lf 69823350956087)) (lf 13208400242012121219110) (lf 3441023)) (node (node (lf 1279072873654468628) (lf 1130534362313244752) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 126457663258823) (lf 2056439) (lf 9150593961442522431532)) (node (node (lf 6778363941) (lf 7674512144379207122956) (lf 6778363941) (lf 6778363941)) (lf 14027448521) (lf 3252619) (lf 119860189937736))) (node (node (node (lf 188423) (lf 1130488177992351752) (lf 188423) (lf 188423)) (node (lf 4362477613) (lf 8191264186018032074788) (lf 4362477613) (lf 4362477613)) (lf 12913153249393756454942) (lf 3178841)) (node (node (lf 14295474325) (lf 1130517866685792292) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 7969885257028256448574) (lf 1581121) (lf 1581121)) (lf 15504023753) (lf 1277980)) (node (node (lf 2080595991) (lf 7231862342004387381256) (lf 2080595991) (lf 2080595991)) (lf 110514274869385) (lf 8121147495) (lf 9150485880549023481910)) (node (node (lf 126456052375714) (lf 7010555458514021908492) (lf 126456052375714) (lf 126456052375714)) (lf 46734814781461) (lf 3162383) (lf 9150611991234194735176))) (node (node (node (lf 85771571798148) (lf 1130493675819008012) (lf 85771571798148) (lf 85771571798148)) (node (lf 34638307581975) (lf 999900283486847014) (lf 34638307581975) (lf 34638307581975)) (lf 1585320401457348696) (lf 3424615)) (node (node (lf 1237129) (lf 1130512369530224682) (lf 1237129) (lf 1237129)) (node (lf 13356277955) (lf 8191291228506517274698) (lf 13356277955) (lf 13356277955)) (lf 893029) (lf 8412535047308448284716)) (node (node (lf 1302685) (lf 855785093397463048) (lf 1302685) (lf 1302685)) (lf 119860593516738) (lf 16712130745) (lf 136351656640566)) (node (node (lf 95669055742114) (lf 7231871355800711905300) (lf 95669055742114) (lf 95669055742114)) (lf 1777753) (lf 3440925) (lf 125358956118106)))) (node (node (node (node (lf 1204357) (lf 8486529211176512684116) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 972878684917268506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 52232909840411) (lf 3244351)) (node (node (lf 5436219409) (lf 1130496975025029142) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 7969885249331675054128) (lf 136352328261814) (lf 136352328261814)) (lf 1603340847750594596) (lf 3187075)) (node (node (lf 6107160603) (lf 1130514569895690302) (lf 6107160603) (lf 6107160603)) (lf 1026930679425286276) (lf 1941713) (lf 8265096202707324796972)) (node (node (lf 12013838499) (lf 8781623031379431981064) (lf 12013838499) (lf 12013838499)) (lf 13893198023) (lf 1720444884026638398) (lf 139650862661696))) (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 909828290805055524) (lf 11879702699) (lf 11879702699)) (lf 6510321749) (lf 3260743)) (node (node (lf 10403094675) (lf 1130512368456482842) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 999907981276201030) (lf 106115691372703) (lf 106115691372703)) (lf 16040911015) (lf 94568469331996)) (node (node (lf 14832345243) (lf 5682263782215928414216) (lf 14832345243) (lf 14832345243)) (lf 48933166964805) (lf 2056419) (lf 9371972904725949218860)) (node (node (lf 125905692565637) (lf 6124994649384040972300) (lf 125905692565637) (lf 125905692565637)) (lf 15101206673) (lf 3350935) (lf 136352864600136))) (node (node (node (lf 4899086345) (lf 1130500272620437512) (lf 4899086345) (lf 4899086345)) (node (lf 12953460909) (lf 8781623046772594769956) (lf 12953460909) (lf 12953460909)) (lf 140202833862815) (lf 3277151)) (node (node (lf 1237015) (lf 1130500274633703462) (lf 1237015) (lf 1237015)) (node (lf 12953575613) (lf 8191327250706466537534) (lf 12953575613) (lf 12953575613)) (lf 2040037) (lf 126454307012636)) (node (node (lf 6375596055) (lf 8191093033839028895752) (lf 6375596055) (lf 6375596055)) (lf 14564270279) (lf 7986798647) (lf 123157516910646)) (node (node (lf 2617548809) (lf 6125012668180596998164) (lf 2617548809) (lf 2617548809)) (lf 12544200348022960848916) (lf 3293455) (lf 123159530176596))) (node (node (node (lf 647185) (lf 138001058463756) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 7674737338654227218470) (lf 105015777091751) (lf 105015777091751)) (lf 15101321433) (lf 3391851)) (node (node (lf 14563860617) (lf 1130534359763107882) (lf 14563860617) (lf 14563860617)) (lf 13624729795) (lf 1941677) (lf 8265006130714777223212)) (node (node (lf 15101075615) (lf 936849886690279432) (lf 15101075615) (lf 15101075615)) (lf 119860593516738) (lf 2056411) (lf 8412724203990356328502)) (node (node (lf 1417261) (lf 828759098391920660) (lf 1417261) (lf 1417261)) (lf 66526963769417) (lf 3457321) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 7305658340891777351716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 122610379350171) (lf 3375425)) (node (node (lf 14026940557) (lf 1130512368188047382) (lf 14026940557) (lf 14026940557)) (node (lf 21072527386) (lf 972881985465417790) (lf 21072527386) (lf 21072527386)) (lf 15369789605) (lf 3416479)) (node (node (lf 86871888846994) (lf 1130514570432561222) (lf 86871888846994) (lf 86871888846994)) (lf 1630279) (lf 130857723101360) (lf 119858310889516)) (node (node (lf 15235080355) (lf 6124985642184786214924) (lf 15235080355) (lf 15235080355)) (lf 16040714439) (lf 1148555360443678942) (lf 123158187999296))) (node (node (node (lf 10000375941) (lf 9371981937213971415130) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 1071957877390688292) (lf 11745452199) (lf 11745452199)) (lf 14832853205) (lf 3178833)) (node (node (lf 14161207443) (lf 1130534358689366042) (lf 14161207443) (lf 14161207443)) (node (lf 140200551833775) (lf 972891881070067792) (lf 140200551833775) (lf 140200551833775)) (lf 131407143526599) (lf 100066027552796)) (node (node (lf 121506572230797) (lf 828743704423596040) (lf 121506572230797) (lf 121506572230797)) (lf 48933166964745) (lf 1859763) (lf 105565330604086)) (node (node (lf 1026915284114751620) (lf 6494001588452941152268) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698586323) (lf 3211529) (lf 9371900862525073948744))) (node (node (node (lf 1155085) (lf 1130514566271811592) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 7305703377987562766374) (lf 12282388643) (lf 12282388643)) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 1252030385236402182) (lf 1130512369261789222) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 106115557171377) (lf 7969930296323065118788) (lf 106115557171377) (lf 106115557171377)) (lf 136354878750920) (lf 123155772080156)) (node (node (lf 1564831) (lf 7674593206973476683784) (lf 1564831) (lf 1564831)) (lf 114912455598217) (lf 17114783975) (lf 139650191573046)) (node (node (lf 162730271342600) (lf 6493992585651732906004) (lf 162730271342600) (lf 162730271342600)) (lf 121510599237829) (lf 3227925) (lf 139652204838996))) (node (node (node (lf 1433745) (lf 1130517865075179532) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 7969786166841337839658) (lf 105015642742935) (lf 105015642742935)) (lf 15101272273) (lf 3309935)) (node (node (lf 1777813) (lf 1130514568956166192) (lf 1777813) (lf 1777813)) (lf 15235375299) (lf 7449927727) (lf 109962706092076)) (node (node (lf 12953297041) (lf 7231979435594699227144) (lf 12953297041) (lf 12953297041)) (lf 6376005711) (lf 2056413) (lf 9371981917422762115126)) (node (node (lf 26941055082509) (lf 7305766418486741418004) (lf 26941055082509) (lf 26941055082509)) (lf 1549304248956297288) (lf 3375413) (lf 136354743648356)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 828759099465662500) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 1450129) (lf 1130534358420930582) (lf 1450129) (lf 1450129)) (node (lf 105565801250972) (lf 909834889216999492) (lf 105565801250972) (lf 105565801250972)) (lf 1892455) (lf 3539325)) (node (node (lf 119857371898002) (lf 1130517869235929162) (lf 119857371898002) (lf 119857371898002)) (lf 12027736546106338197510) (lf 203417570787410) (lf 136350985551916)) (node (node (lf 1351717) (lf 7010429357724455305228) (lf 1351717) (lf 1351717)) (lf 12396644407632502259728) (lf 3162371) (lf 9150593972437638709312))) (node (node (node (lf 13221666949) (lf 9372063005305799114848) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 7674737337554715590692) (lf 16040452263) (lf 16040452263)) (lf 14832803997) (lf 3391829)) (node (node (lf 1220629) (lf 138001058660388) (lf 1220629) (lf 1220629)) (node (lf 1144019871287656606) (lf 7305793463174249873470) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 135805189808295) (lf 8265042150715703230492)) (node (node (lf 103914386137229) (lf 7305586267904576503816) (lf 103914386137229) (lf 103914386137229)) (lf 48933703852041) (lf 2007269) (lf 9371810780636921724982)) (node (node (lf 88859811120685952352403462) (lf 8781397853597086302220) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14698569875) (lf 3178765) (lf 8265123239698251857992))) (node (node (node (lf 1206988891270258692) (lf 1130534357481406472) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2523156) (lf 891813892429758502) (lf 2523156) (lf 2523156)) (lf 1144036915530023070) (lf 3391845)) (node (node (lf 100066162565266) (lf 1130534359494672422) (lf 100066162565266) (lf 100066162565266)) (node (lf 1597507) (lf 8191264204709729747014) (lf 1597507) (lf 1597507)) (lf 7449894987) (lf 9150611967044938924060)) (node (node (lf 14966579355) (lf 7231916385199915925512) (lf 14966579355) (lf 14966579355)) (lf 14027399305) (lf 206716307161176) (lf 119858981978166)) (node (node (lf 368683) (lf 8781388850795878055956) (lf 368683) (lf 368683)) (lf 9003002018649834406036) (lf 3277079) (lf 1884262))) (node (node (node (lf 1695919) (lf 1130496974890811412) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 855785096081817648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 827491) (lf 3391859)) (node (node (lf 1515657) (lf 138001461477438) (lf 1515657) (lf 1515657)) (lf 11953868501719538221060) (lf 17114718415) (lf 1409068)) (node (node (lf 1843345) (lf 8191210127429340741640) (lf 1843345) (lf 1843345)) (lf 7449731147) (lf 1810621) (lf 9150485886046581620800)) (node (node (lf 103915728511147) (lf 828753600967917590) (lf 103915728511147) (lf 103915728511147)) (lf 14564368585) (lf 3506485) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p23550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74c45c44f9848a13e45ba85a696ef12bc28244f989f22dd61208b848c1315b45de850489f303fc27c45f586de17ae1c3851689f313e45bf8b7916ee2e1403f85eb03a221322f5c4e103a205142b7884510ae051c1b78847002e2d4227ccb7f043a01245bc8b770c122dd40e880ff01ea211442688430312029c06885df0cea13e45d785f48b5716ac27cc0490b9a17ac03984f9037d2dd62b6826516e918265bf82a10ada073430486e9057a0a3439a8bf38a922fba304c56d05161cd412e86010bee187c35186650d1a18242b082930a32151c26d8733091e130c3974beb97e62fac4354c0b8ade23a459388e698131a042f44c0181a2223a5f6c08b010e21022fac08b0bea2fb25fec1cd03a221225f9c1f703e622ea2dcc6810b71169e5bb84c717fa15d42b7856d111a3004263888d17e6011c5bf8c05044215b403985cb0b4e177416982bd04ca0342603c4e111b12efe2d38bbe980b15bc1bf83831807236459388d69803053c5da88dc97ff011c2d64bfd81162fee07f884a97e702940558bf297f3023c0394bf784ba17ec14a4bf58d4618225d7cbdb175d2fce5c188a297e301f41624bef84ba2d0e5a1856097db2de4041808b010e2134435802f00d12fae0f8886697d315b4299852702ae2e1414082c497cf2364251891697cb1a442e04be38ade228c45884a3164e22ba57bc51f0ae62bdc33e4be181ce21325efc395178d2f762e3868f0b7d2f6e1c38bca97b30dfc1c189168b5f18c403985af0ba12f5e2d38bd58b9601ca5e9c2e100e60c6c2e58bd18d0218b25e7c0490096235a5e6c18703d92f2e2b7836a97930b9418f4bc78ade15b422f4bc5802a07b25e1c23903d92f062b7837f07062e8e47b8b2711e921be593891a898f131c5ca8b79174621bc4714bbf8bba03425dcc56f0ada0de41c288eb160223b2478c0a501562e0c452486f91e22dfc2638ba3047a15b40ab82c1058a09dc5dc886e977700cc5884bb991262ee40a38047010e07cc1638227177602045dec37104912eee2ba80a10a2d2ee64548bb782e62e22478cba311e12e9e1c38080974708f45c244c7847a2e8c0c58ba702ae131a2d6c5ad00e52e9634085dc9743177434085ca8b5b16ac2e644c7847a024c5d1818b00722e845bf856d05820b1404082c704ee2e5c5d281ef038a2edc478822106e2062c2638893008e16b404582488b5b011c1b8884d0b5a0e1c2fac4e110ad16b61108baf049301cc2e782490b5a17d25dbc893028e22a25dacb010a2d2ece5d888b5029e22225d8c14702962272263c4c700a92ebe047808b10b12e960c5803903612e8e0ab8ba28bb31a3c2ec4ba38ada08f4162826f174a00bc5d14bad805e2eae265805496df2dbc2da4ba9847a2e9e13781c2974b15e42ba823d1742083c2b682c1012605cc0324ba3917e23c40e988509743064c0f64b9f893e0c7a5cec1a910392e6e2b682d104de0af22d5c5ab0bbe03425ccc14701a12e5e0958b88898f131c0da4b958af215d4109821704722e425c9c217172306340f64b8f8722117a5c6c68f0c512e2e0ab856d04660b541604b7f96fe24225c4c56f02352dfe5bf8b84970f01d412a4b858ada055c16982c0970705745a84b7f846623f411e8b7f11bd2e062ef86750bd52dfe07f81d110bd2df634885d48bdb16b42f64b7b81fe217a337c6970cdd2dc62b78b7096f308e40f441b9960224a20d9c1b3002206e25bbc56d04e22dd616982bc96e7117c4944b71816a047a5b7c68f0b8d2db62b7838106fa2dae48e8b2712452da60ab82c496cf01d403b82c496cb08f45b1c18b03852d8611e8b5f831607125aec09b16b700d402a4b598a8a162c578caf10abd2d5e173832496ab004c5a9c01903612c0e01a8b028d271a4c2b94b518ade047a579c39508bd0afe2a28af2857b0afc03d82bc969f15b41208505169b01f4160460789fa16622d9c5b30c0d17ee2fd8608832f06540cb853a969715445a4c4010a7a0a342b54b478a8e157a093c10d024d2d162a2858c96871a142fcc6970bf116c634385b10c360b222d0c5a10c6e0e825a0c0a103092cfe29e828b0ad52cf62aa853d051215aa59dc54d0b19185e30b86038d46180a59cc6a10bf71a8c2fb41918ae606442fd46418d12190259bc56d0aa2166259ac96712b60a444a14489891214ea2f3c5e716671a242fd4b3184a6093404045078a0e1602244c015002e1222597c29b0b01195e34386890cad2cb62a682a704d12cae007801706192ca61ca8b12964f0e3c177836e964b01d403c845696470e540b18456964315b458fc2990b010006002800300020dd4199831901a62c7631784b18cea177a254c323095212c429d4b1b8ae619840c8c6890d31063e0c781910a752c661c78320962f0e640404b1587162c4e0ac845688d311142344b1186be0152587c53d0aa215aa586c07b03092c2e04d805496130d6c02a4b078c521a3c31b4b0588ea160222cc857081e21721b3c2e906cd115622c807d08a92c0e04e835700a92c060ac8aff88e20e2c22d4afd87120d341914367870e0d9a57dc389069a0c8257cc57305921a5434b861895ef1a8c3494af5847607a20f2c19303c9197e2b0848f0d0a1a5c32f4af38ac2162c578c68315df1a8c3504aed81760462575c3b90776006a3cbc193046e072a3bdc77b07de1e5a0eac1bd03a9) (q (ReplayFast.packedGroup 6 0x302c4768c7d11dd323647382911219322e002805099132e6c47145d18ba201ca641c89d081e226263fcc7f044a089c486887d122931fe61788e511ce21f463145a58d021692632cc6318c9319e03e807b0ade31fc5b6891b18ce31e263fc87d0a1a246c1bb891896d715bc5b54c598ade24344898b27081e243a619cc0b081e23b2616cc591866033c6178157185931964728227122930b64728915185a3186270890e985b033c6178c2d028a011462c8c33122a2394113807300fa01ec2b7836f18c20ba44854c59985a30cc0678c2f028a011463180730b96173434086750c5a193c63f8c83019e30bc0a9807d008a15bc62c829118ca23ac474833506de0b7c18c4c8798b20a444768c858b0e1122641cc2d1866033c0a9807d00f615bc63d836f18c20ba44564c81898606d263fc515117531ee0678c2f02a631ce5d988b698cb05140ac8c7d11d9318e1128c6498c3172c340862d05be0064022833118c20c6a62fc265038530b66198383070205644944c2b98560e925dccb9b120d22ee06788bb177223cc62f84c6983f138447e487d8ada21f25dcc1531176229c0678c2f0522238245dc0cf18be22ea5cfcbcb122d22ee0a980cf185e011426388bf173e30b445d837f18f522ee0ac80cf185e30b40a988bb0b0e31dc63a48bb819e30bc26388bf028a011403985cd0cea18445dc82ab04ca307c0e988ba983f054c067829118c6307a616c153019e30bc62c4bb9819e30bc26388bf02a601146398c59008a054c06784c7185e22fc639814500fa15bc5dc84e118f601cc2e586810c5a0a444588b2706de22bc16f82e9185a0c6263dc56f070a31ea5dcc145114a2ee40aa8073111e172c05586810bba0a8c06c4c7d8b0e103c2244c7b8706056439d4c79964e2482639cc2f173f0564455891511ca244c0aa8895015613840a2879d00e6172c340862d173e09945ff4bd997b224741bd892298d7171c0394c5b97b6243a619cc5f019d22fe634821f11c9033e0aa80ce911712b447a486f8a16229a3cec56f06fa0e044878b2712191cfe39f822b045a235239fc8df0452245239dc86f12411ad628a88ea8c1f15bc2b688e511d2161c2078836819f033c03d888d0c1e223c0f6818d039e222a307c0cf111a183c44f81d10a162242307c0cf18d6138444c40cf8a66149c067879d18e6316c150828504ce08a40a9814500fa01140e881cf0d6a31d445388a1189230cc30788a48d6b073c0e8826702b231e403d856d0522184c45f82db0e721cfc08684450d6a05a439d48bf91c6312445f4c7398e6316e3ce80cf00f607440e78be911e6316c460467f8d2e19fc28f4c738f3a033c299852705420a146394c7983a2073c47d88c9189231de14888ec98eb056445a4c7384ce3176152856d0ead1e76067815300fa01ec2b785330a4e228c5f48159050a235446e879d16ea103c46c836f003207b414888cc96eb0a8c62e479d82b223745ba807b019e2fa446a85330a4e0a140a988a3028a01f4022856f18e623340f681e9003207bc1b788d9081e1ce412788cf0116087c12447398ade15b439c82a90f3931ce03d80cf17d223540a98291114531c616d88d298df0b9c1ec830c982701ec0c38189182531b624f8504919723bc62488ca98d701f45e54c69844a086c4794c6780fa01ec2b6837b06fe246c494887d897a1412098c01d003e21a4098887c96eb15bc5ba4c65845a23ba45dcc2f18c622ea5cfc07d00f615bc4878b2706de243400c82df173e072a631c07b16c5318624f81c498bf01f403d856d16ed2db61c28b6c98bb15bc2b682a50ed9316e62488e500fa15bc285891509c20dac48748bd91e6099c4484613917a2e44470460f8312183c15582910b0e142c45b460f8ada183c30986810ca217a42e781bf00e6127c1c28b6d046a141262ccc59116d31260c68c4898b30a4447746258d02189262bc18d042518c630a863098ab08040f44c5397ba01ca628c039040606340d84c4f91c2313614888f298971a1c1664c4983fa07aa5d4c18b1751311e022808500b20144622c5b90b85310e05580d0988308cc1604c3f8af215d461ec217042a08bc0f6460b8d2e182a61dc63d0c2a171261cc389186f0b9c1904c3586960c9a619c08d0a2a22ca618cb8b114d1a1e343861a985f064c11b81ec985b0cc44564c2b88c21152614c2310385309e2b08c258ae61a1434b86948bdf19ec2f74b6f80e62dbc0284c2384622d8a610c65708cd307e0e988a0983b15142b04b8382ae2e2c5c18b97002a003c5ca81b08b4f169c46746878d121a1a60dc5cf00e530664558b711129305e4498c1596e222a231fc6970c7d304e0f688e49823243c1bf8914981f05741624c0d83d607a400a807b16a1300e0a980af023d2dc60ad8b70826315bc09848838ade007400f8871110604c6057813102391a8635186a1168917562ea86910b6d2ece45284e1116113e61228bb3098e13e446981cd03a222fc4288099048a15d45dd8516976713e429985270ada09040ab82c517660a0446981d101ce214222cc459108d2ece120856d02ae0b1427c8b7904ee12bc28281c506e20e341cc801517062ecc2b682c504ee0b041638893008e238c482821b011e09225dec38d01012ebe10d821d119923c602388ed11e2053c06c4b7587020df460142718ada058413882c49173) (ReplayFast.packedGroup 6 0x8ac0854639803a016c2e086910c7230aa66bc38b072a2462462c271118a0214046808b19b20a4466b4cdb8462020266cc56f0ada2c0447c4cd78ade15b45808cd590ee30d44754cd391de30d443d4cd186760e7a43ec23f10f9332e2b6823f16ed331e0e8888a977305245dc4cc5872a0e6448e4c8b808a322a462c291118932ce1c58399124d30ae2b7856d185523161388cb3118932ee2b78cb787220daa659c56f0ada033c5c748c584e2033c5eb8cb7196608b40a48271019e01142b7856d00e6171c3478637118a30bc65d8cc3985e15bc2b68cc3178f033c5e34cc3871623ac615c33518552316659822d029209c457f810b118a09c466180cf0ade15b457988d69987033c2b7856d15e6332a462c22d02923274067856f0ada23144678cc100fe117a660c1ed031a22e2462c04500e6172c340862d019e15bc2b684a3194a117c1c5886783a223e2085c04500e609c4067822f189230d40f481ed03de061c0858bdf0b8e1a3c2df8cb510e5042e02280730b921a442d185c70d1e16fc4338021039e236443482e50215219e2e486910b46171c34785bf008a231443382e5003a042e085805895ff08b40a4804500e6172c340862d019e15bc2b688e9119a2bfc65dcaf311cd2bfe067856f0ada128c6528aff11d532ce1388bd7196532de5ef8bd8996723bc61788df1946074447e4ca391de30bc46f81cf1195326e648891706e6142448c4c9186f60dd4284891e98b7087c11488ce98b315b411d84ad0a092f5e2b7856d019e2f5a62ac56f0ada2f5e1cc845e977302ac5c2c26717fd09c65c2827118aa0a444898bb917ae2e6a62ac27111da30bc46e8b9b045e326a61ac22f18a92ee646e8bb9098d2f5e067856d0466328c1604b9b83a223ea085c10b001909c65c2827119220a445cd808d17ae316a5cdc271170a30d46488291122a089c5b6814b008a15bc03985cb0d0218b45cd84c718b232ec667891097372e145b6814b04e230d46488291122a089c02280730b961a0431680cf046232fc5cd856f164e32ec6614cb18ade32c25cdc91117362412658ccb1194d324661a8cb7186a3304648808b011a316c5c58cb2992309c45c28cc1122a089c2b78c35164e2db40a5804500e6172c34085e9198e33346488cc5199f0e1c1b54c9196da052c48a8227008a01cc2e586810c5a333c2518c90999f23542d3c5a711a5333646b8ccb83a223d2663cb8516da052c1388cc1122a089c02280730b961a042f4862d0ade30d459380cf197e331c2b78b27019e15b465d8cc9921a0b041688900998f2464662c227019e01142b688db1222062425182c504ca06fa661cb8b121933061488270997f0e1c65ec0a3010132ee0228335197315bc18c8cb185be0db2138cb85196209c461788e517af2e2c2634271996209c45eb8239045e31ee46a8c6783a223ca5ebc271186a15bc63d491596fe2452138ccb1186a2e145b6814b008a23bc46688e5045632e46338bd704e132e661a8cb78ade32da138c5dd019e15b4162826511e2223c13888e2996330d42b78cb1196f01fc1b54cb397b623e2658cc35170a319c6588c43985e2db40a5804518c601cc2e786510cee23bc2c384fb093e15bc62181c498cf033c041808b010a02346338081070e23e462a887699632e142b78c35196231ec6594cb5803a0172659c587170a2db40a582a10e7e011403985cf0ca219dc61988cd094613ea658c56f11de31ee0f68c4380320db261ac40f188632c42078cab170a2db40a58c4304320114207822f11ee022c61789230472243c2c3807f18f632bc24f8c3517cd32be03985cf0ca219dc27d4cab852223a2621cb85081e248c65588e9044e31ec5b6814b008a310c039808b0a2a23da621c40f195623a40a580cf008a15b46214c7b970a103c63d8caf11d20a44658c90f047a08cc64ecc9d11b132be2ba822f0a2d31ee207891f011a2e144918b6d0296033c022856d18f623a411380731887172c34085dd195e0a4448782c504ca310a657c0cf0ada2364148890f058232b60e8890305a223da655c40f18f532a61c98bca994b0dcc02282e51949329e0228ca5866a0c6a651c2d1120d310e13b8c431905328603985a10b8d326e6178c9a90db022c042886c993f074446c4c9d83a223da64cc8e918f730bc63d4c958af215d40f481ed0102063464c4c9186ee011419a831c970b32445c28241193a244a5c2cc9d12262e144834c918ade324464a840f121e09045c28902993b0a444768c2f0476326e0f688dd031a073c4644c99812e085a64bc23b03da00642b7839306dd3256148840f0ade3244649c8e9185e08ec63d4c9187260daa63dc1ed11b2063445dc1cf1189033e0a988bb0116023406788a711662f6c2868c7a98ff12d41934c2d90fa23d42868918819f05640ab88bb011a033c6178c2d18fe3244148891512222f6c6304c918ade15b447288ed11de323e2c3881a98ff05640ab88bb011a033c6178c670522316e4898911081e316a633c8ed11d6103c5ed88e8985b055c45d808d0116033c6178c2d18ce14346274c6785222442616c8e10a1a23aa45dc0cf02a601f403d856f185a22ec4578b2710fa31ea45dcc2d1176033c617814500fa01ec022815702b231fc63380730b9a19d43278c8d10fa15bc6468b27191e32441488c6099230a4448a4c8f91ca))) (q (ReplayFast.packedGroup 6 0x2c02280730b961a043168c7b0c1232b446c4609808a01cc2e586810c5a329424f81df0c1131ee02288f705ca0c6263bc07f173e002c3cd81ed031a31ec63b821d117131de03f800b18ed31ee03f80cf0ada0b04163879b03d207bc1c9804500e6172c340862d18f6182424f81d1194a236263dc07f18ef233c0e78612973f0e4c0058b9f18f6310e005810b008a316c6498c2d80e60b946214b9f866a002c022890598d232823cdc8e10c670744466400b819e09140058c2f046218cc1b8879b173e30b463b891506fe32f44824c7796da033c63b8bcb97be231a5cfc79b06e208c418b837b120a32fc2868bd8920b2f2c48f479b86e20dd41bc837316d621f45cf46338f3618cc0a48b8b120a17a2319cb8b0c661e6c0058231185e033c63e8cc30522328a661ccbd1221328e65e88ea98fb31e4148891107122432630cc61124e0e2448e4c7991d60e244734c61871a0e5c48c463397161e6c0058231185e033c2858c650c6623944888915197e3182319c04500e60a442e486910c661e6c0058231185e042c06788eb197e2f344744c4399c6172257fc45f0bd11e6e3cd800b0462033c480c09f01011e6e5c5879a90370e5c48040d98632002417280d911311e6e3cd881b029217a41ca890c90371e6c0058c2f0a1615bc40d88e5121a24545938c609037002c617850b18ca011403985cd0cea193c3cd8cf310360a44476839511cd206e617829118fa302a3cdc00b019e206c0a481470f36225240dc00b185e142c632810b008a01cc40d85c90d2218cc57f89130722243c5e6c2e506c92bfe0058c2f0a163194022807310360a4461788ed0b8e1a3c31b8cc290370cd4285810b008a01cc2e586810c5a2bfc40d89148f371e6c47f481b8ade15b418e84f510352bfe1ce831708860e6c148800b0462310a3cdc2731852005406f45e98292052c48942718b961a043168ca5194e09c4487400b9716002c2f48515122117a6067856f0ada17a41b8845f0f35231e2b7837106d62f623cdc3710ade142c5b6892907060dfc63c8cee8bd317a40058bc7021615bc29785270ada01fc1c5839507320e446598cd711b6247c26084a3106e13841528aff0f361ad612781e88bd3002c2f482910d6921ce05188c28d6b033c04f8081045e1ad22f4c00b0a161cfc2f48ceb0712236c14888eb1892073c46345e98292011403985cd0cea193c085852f0a4e0c5c26085e911ba321446f45e98292011403985cb0d0217a403f810b0ade15b467984a3106e0a44154858711da2f340df400b801621cc1b88bc690e721cc46a800b019e15bc2b68ca308bd337e31b83a49947042c1ca83990722243448a890f09460b946728ca498571a44319487390e60dd41bc83730a162daa439c00b019e15bc2b6887308bd230e11780809177011419a8ce690e705240058045072a0e6439f80730b8e1a3c31b88731856235a439c399072a0e4446182910292011403985cb0d0218b46518aff0946312465288ba8017042c022856f19be323c005891311aa24340a58b27121e142c39f80730b921a44319887306c9323e2b7837706e61cea005c00b19be033c285873f19de15bc5938149008a01cc6768cf10522172434886330216323c6514cf186560b7c1904ced99da0a442e486910c66042c067890b06ca302a677c29111ce242e117890a99d30114650490b83d221c612880808017337c08580450ade01fc1b8800b122624340a58b27072e243c39f891500e6171c2e4868f0d2216fc3198365000a21c427088e490e330d40f48ce910e121ce2b78b27121e0b7c171890b039e23041a2849b00820c3a005c37119be042c022856f029221cc39f80730b921a443198ceb164e33cc0058c8f8ade15b464783651241002e66f8045021621cc1b881490e7e01cc6798ceb0b9a19d4327856f164e33c4677832b0b9e194433b85cb0d0217a416f800b064a127c0df82a909f533ce1488ca299e305241b888dd11b231f446f4cef8b8e1a3c31b8371074133b62e3868f0b6a322a675c8c311ad21ce0a4837100fe0e4c1cb891711ae08a403985c70b921a3c34885bf0c660d94002829111ce30d40f4887319d307bc02e48c38522239c0e78c491185337e0228375066a337c285873f19d6244c0a58ce899d7337c285873f066a0dd4022814919d301cc2e586810c5a339e18b8319063a0b7c172863917ce248a66fc33506ea011466f891311aa052c28589150e7e128c03985cb0d0218b418e4ce58c56338e348863306c933864388c3511c9337e1ba8317073a01140a4850b0e7e0e6c462c8c500e532e600b836c918b172c340862d066a0dd40228cb884e30b941488c92821709c4462810b011602346448b8b19b133760398ba101a5222e2b682410a0a12b44458cc983a2235a085c2710ade15b4067810b08bd32262b7856d16022442583c277058924162b7856d16022e2c48846398ade0dba087cb070749042e138857507160e6428b80cf0ada01fc4628271072a33241388399071615d428b80cf0ada01fc46282710716042c48882c105a22412085c371118a09c41cc89150216089c022810f00e6171c34786371855042e1388399071615d428b88c5021630bc64488e482172314138837100fe033c2b6810f021a18e40858c3511ca0b0416888e2821723141388399122a0e441b8886b10d2) (q (ReplayFast.packedGroup 6 0x22cc45b8cbf176516b600585a70f3a0afc03f850b019e15bc39f85ad18c220b45b8811f002a02940f68c7909c2219443acb27197e2462432c8770bd20e2448b482d91660e24457479d80fe002c067856f071632cc1c888b3123e047c270801503da23aa2d6c5270a1614bc18b84c10b4e01fc067856d0b5a32fc49388db124a128c327c587105916b600582bf0a161cfc03f80cf0ade14cc29385ad16e2047c1428015014a07b443b80850c2620dc2708b9710e9184e293852f062e130447687c30f3916b600588b71146193c5d945a786e201fc285800b019e01142b7808d0c26169c15f85ad185e318c4328b71023e005405281c511422c9c44b80731852172c1328bbe91430e7425a839a8b5b002c30985a7057e142c39f85ac8b4f01fc0678cc517be0e442d384e1122d16b6046837100fe033c022856f10ca2dc408f8015014a07b443b8b2711ae225c13385ac90ef0dc4022887700e6172c34085dd113a138446c887b11312276022889f10f6237a43bc371008a2334447826700e62e846004865811a0dc403f800b008a15bc45788b7164e2ecc6248c3503d2228443281ef00e600845ee805c8c2701fc28580cf0ade184c5b8811f002a02bc0f68c630b56071424f88770722222c19a808d06e2011406c8885003e2dba43bc50b10ee184a2d5c07f0ade033c08f801503da02945b885330a4e0a1443b83910b56222e0a6889f1132206e270888e8b57318c0468371008a16ac3e180730b961a042ee881b008a128c44f887b84ce03422d5c3170a4e14bc260808d06e201fc022856d01b2248c46c8c990b56226243bc3170ade033c08f8017073a0db41cd4837972e21ea2d5c18904ce16ac3bb47c391de128c466479d8ada23bc466888f0b0e099c3bb4613811a0dc40058045116e08b43098c2f17660e4415f88c48c27002c45b88a30f3a2ecc1c886128f3b002c327cc49039e2282309c00b116e228c2518317045a02341ce8371008a0afc1cd80730b961a043168cb08bd3002c0678085011a21dc5cb88b28b9f2e342da450d8016033c2b788ab0a1a23922d3c00b019e15bc45788e70a1b2f1408f42bf829a054444e8b71116909c619a8ce881b301142d78ca48017033c00580830116023406c827111f2173c1208bbc84e32e2c06cc00b011603642868c4c821703a414240d98216002c0458085011a09c406c850d19b223cc47e88e111f630bc2c382bf11ea002c085856f0ada013c1a587c28a1b002c0458085011a145406c42718016023404580cf04e20e342868c4d0b4d09c6005808d010a022c06cc8f912220a4466a400b801609c42f480d916fe131c32781d118090366284800b01b209c41b888f91996184a2f4c27106e2033c2b7856d0bd21e7422f89128bd30a442f4473996ea1ce22f4c271019e17a45b6883703720e0c1bf8bcb0e7715bc39d41b98ade15b40dc483784e203642b7892706fe231c593891e8c9f2f0447e45e984e217a43278c0b06fa2f5c476464f8702324465d88ec8bd30dc464b8c591935169e47c88e104763252138c00b04e217a432784c70b4d193e2f4827101b2033c2b68241058a193c10d88370a12099446d8277113602ac0a38bfe8c9f09c406c850911d630bc30945e98bd2222c06c856f0c9e244448a84e1199e243a327c2910bd118261a58c7e8bd3182461780d911d6239444585e9008a09c400588bf00e6173433a864f021604242b7856d1602321a445c0d90c1215b411f88dd0522222c48848dd847e30bc2b688eb11170e345bb481b980e237a304c27111e209c4304810b01b2206c2f480450e7e01cc2e686750c9e09c441b88df119a222c5e38c8511b9222e03f8cc0906f074413845e9829232242f4481b8a1209c406c861383a2236a138c0d9001623e4138881b0b9f131c46788fd039e173c2708bdb11ed173e47082390c2509c606c800b11f201144798149103623f411680730b9e194433b827111ea0e2447988fd045a2f1c47d858709f60d2c24f832684e3002c40d80d9021620dc617827111c120de47c82bf07162f1a40dc00b01b2142447c40d981b20dd41bc8373191e2f5c5b546338ade2e8a06cc39d001615d406c85168b4f07442d340d981b2033c2b6863304820b1441b8ccb04de206a41bc00b106e2414445483791ea0e5c43e888a8c6703643198c2f19960e5c646463381b220dc30482910016036441b89050c6631646664905872e332241bc00b11ea0e5c62c8c4e81b30e74005857501b2145a15fc3170a4e14bc260856f0ada23cc46788fd11f607862c384a3106d036606c8335021615bc2b684f303c20a841208505099613243e182bf0f81078606c8ccb019e15bc2b68aff03c209c4478c2910c13074446a4271801631320f0c00b03c209c462d821d11a909c60f080d9008a15b40398633192e08ec636827083c3002c47988e1192e310a06cc39d001615d428b860900fe033c2b6839901b217a45838bb081b30e4c1cc8609185e01fc19a80cf008a15b448282c504ca09dc47881e1066a011403985cb0d0218b42ee80d891e323a444782e511e2178c3188318920b0cd40058045120a0e4c3048c2f0016042c02288e511c223a410f8c2c8c130e7400585750a2e002c1cc860902962e6c46e4609801631dc0ed8609175e088c467460998ee033c2b6807f173e0b041638393066a) (ReplayFast.packedGroup 6 0x33c2b7850d023e005c1b7807f0b4d002e098800b0b562e2c39d400b826209c4067856d047a0b0461785c7176e04c400588a5043630c22e3c13104e2033c2b6823d058201142b785ad1712047c052817701020dc40398131019e15b411e82c504ca01142e586810bba034409880cf0ada08f4162826f0016305a2dfcb8b026116b60988271019e15b411e82c504de002c45445ab811604c40058c3084e309c4098850d0b4e08e4120879d16fe1e6c2708c9e8b4f2dc45f481308a1b184c138c1310016033c29985270ada08cc16082c505a2305414041318016033c2b781311156047c00b827106da243a138c00b02623064455856f019e047c05280150a1a1cec13888d5185e239431684e1122a08fc2d585a7029e244c1cc8cca8b4f01142d380728b570dc41bd887d1219169e02285cb0d02177462f80d084e304c42868c668263143400580cf0ade15b40988271185e18b465485a70ade2c9c00580cf0aea16ac457811f002e17d22d5c56f019e16ac65c811e8b57002c02288a7116e022c1c180730b8e1a3c2da85ab0c720ba44568023066201422d5c5750bd5169e5c782be84e314342b78131164e0d8c1388cc90c6509c6286813104e215bc06785330a4e15b43098b71023e0a1400b836f0b560e1c1c8889b11b6249c49282670b0e1da2138c00b019e0e4c31c801716a217a2098c271026230bc2d68b71111609c40988c2f0b5a15bc067811f015e029400b80150a1a1cec5b88c630dd201142b685a7122e2264442801f0b7e01cc1b88b6d08be24822dfc0450b8e172c34786810b6a177402880d1065609942df45a784e204c461785ad0ade033c08f80af014a005c00a850d0e762dc463186e9008a15b42d3807306e20df41bf8b728b4f30bc02285c70b961a3c34085b50bba169c27088e710fe300400f826500a20cac2dfc1c300fe0c822d3c5c70d1e16d40228887123a007c028832b037312d419241318dd2143400580cf0ade15b43098b710262053415f8af3112d04c628686e90262327c319413184e21cfc286861316e21cec2b780cf023e005405285a70bbe04c41be837f06e606e44934131981a07bc2b780cf023e02945c481210e762dc402280730b8e172c34786810b7e177440d81d10262016443482031171206e022889110f6233a2efc5df178e20b2374c2710a1a1ba461785ad16e21cec4458c630b5a15bc067811f014a2dc418b8bd9008a20dc03985cb0d02177440d804501a5206e40d889e906f011466e88988f3b23dc60f88e08dd309c4286800b0c261ba415f88370b561e72374c2710e7e14343098b710e7615bc067811f014a0c5c5ec804500e6172c34085dd0dd209c4286873f0c262dc42b780cf023e029439d831717b2074445e8bff1121169e03f81ed10ed09c61388ccb0a1a09c42d38613019e15bc08f801710ce235c435c4ad0651219e28682710b4e184c067856f023e005c0e8850d11ea331c1944613801617a6451800b03a2229a2d3c271199609c42d388370a1a1cec2f4823b0c26327241bc00b019e15bc2b6845f057d1cee0678b9710d9184e172837b18b615bc067811f014a2dc402280730b92172c34886810b4617743cd86130dd3034c44646138ade033c08f80af014a01140c4800d003e074444045e98ade033c2b685050102127c041850908be316c00582bf193a0dec06c86128b4f09c400588b10a1a002c45380cf0ade15b422f800b06f6087c0458045057e01cc2e3868f0c6e14244598335074109c6286800b019e01142b7807f06e20e341cc83970bd20afc2d38b71023e005405281ed0c5a09c447a889700e6172c34085dd03a2034462f88d684e3143403f856f019e169c08f801504e2193e25781c48c5b31a445f88e084e314341c682710c27219c46d427186e2143462d800b07320afc1c685e904e1169e0058399057e0e342f4839706e2011445388b1116622bc10f833505ca01cc2e586810c5a0c62286c00b019e01142b7850b0b4e22ac60c8915023e220c00b850d044e13844878b2706de24341b88387072217a44888913066a053c5b7450d8b4e143411788e48b4f033c2d3861304622402309c5a70016033c2b786130c9e2c9c1b788af002e047a327c6130a161cfc2d380cf0ade14cc293856d0c9e2dc4480828508be08bc5b8800b0ada0afc41685df18161cec46c88990b0e099c0ef824b0dd1177e2b780cf023e02945b8804506fe1384466888f04ce03442ef86750b9a01cc0428b9710d520b600582bf0ade033c08f80a516e20114494889d16da177c33a85cd106e01ca327c0cf121616b2309c5a7019e15bc2b6845f0a161cfc2d3800b019e01142b782bf0c260d8c1b7801705be0ba45a888ad116e2f8c1988383063618b434085cb00e62f6c2f446138a4e142c297831709821cfc2d380cf0a6615b45ec882d10e62dc44808285045e184c43a84e117ce193c49048758ade033c08f80a516e2002c15f889f11be099c5ff8837810a20da439c00b019e22cc43985ac905b142c18b8bd900160afc39f85a7008a023403985cb0d0218b445d45ad801631ca2d3c50b0016033c2b7807f0b4e1e7415f85ad185e318c4168c6118f2138443a89170712247a416c07f0a1630bc4168b710ade033c08f8015014a1e741b88317185209944328cbf0bd22ffc44d48658a2a0e6a416c00b019e)))) (q (q (ReplayFast.packedGroup 6 0x2e005885e8c1f002c42d45f5801621622f9c00b10ad17ae005884e8bcb002c42645cd8016212a2e5c00b10811726005885285f3120c17c45c18bfa16ae33d85f28b4b0a64107458588e22c522bac09300cd104631b83a2881b056422e42718afe0b7210fcb8b00e5033e34785e480e701cc48180cf00e623fa067c0cf16e201cc0a985330a4e09fc10f8c2f0ade047c00a81c3047e161210fc0cf0a66149c5b8807304fe09c42bc82dd0ae901ce13880cf001603fc42b885302a62e240948121172e2dc4005856f0ada213c4228bed1082210c10f8047029a009420680590b821a442e485ab00e621641be8b0110b9103600581ef03e630344264271882208c461780cf16e2002c2b785330a4e054c5cb809f04e22e2408f89010252005400783711852071413f82db04aa12bc28a84b503de2eac6328855108a2164420884300960534044840c89bf005c1894411819e2dc42998527050a002c26f815317122dc420881730ae91686005885088230b6c07f800b1096211413384108b0b238c27089088aeb224c208826711a5104662e8736881b00942d340cf8822033c47f840d019f0a44067800b185e213407f88e2898f062c0da40bd81b602f222cc5a10c51033e06784119152002c07f8846819f033c138440d801603fc429413184761412085c03300a9033e06781310aea15bc2b68bb502150aae208840d15ed042e085800b0be9042e15581310016042c2f5885c821714cc293840f0b0a042c39c42ab8262002c2bc82dd055603fc42b42ab826215e416e80cf0016131c5fd85a50b960b1c02482ab01fe31445fe42ab86fe172c62d814901fe002c42e8bed0b0e01cc2e686750c220aac13280e908b1172e00580ff109d16960058b7a8a1b15e42ba8b9303d107861c58516819f002c0f080cf0be907862ba85790262078411d81e903da063410b80930ada01f4282850d175a172a067c5750af204c40f0823b03d207b40c68217012602041cc85a50c1e03fc06785848c1f08ec0f6818d0b97002c5fe884a8a1b00440058bab109d078665581e102b2131e09885cb0a1a131a0f0c00b03c217d642b80ff120517ae07f89068b4b002c42785a511f5172e476840f0b0a002c07f884c8b8f173403945ad81da0a120f0c1e118aa14322d5c37317f11436148850c8b4b103c07f85858af214cc293827d05ba1ce2286c56f0a66149c2b688ed081e1fac15480ff04fa1d320f0c00b05222132098c5330a4e15b40f081311156228c28688b718ea161c0aa82851112099c3b4450d848a21ba098c13104e3002c26f413183c20564299852704e20a142858131062e078403d858503da184c22cc00b0ade15b4425884510be116442e82670a19161614888ef119a223c1338584826307845e7850b17b204c448788d5122a243460982e50946055444a80ab09c223946708c491182009c2d641318a2a149c0f0850b0a5e130403d85330ada04c446c892317ce0554142889904ce1ddc14882a511d21ad439e413183c20564299852704e20a140f0850b0a5e13045e7807b052204c46248c3503d207b42e381ef030e02ac2d285cb0bd6103c2fa8c710e7109c60aa81e0826304c447641e1801609c411781ed03c2211c30981e10a1622dc45188ab0a6614bc29384c1115e128c2d582850c1e22222d5c1e10016211c07688a883c309c411781ed00160784429861304e2076c0f08ce11892230401388d50092142c6088915121e08bc0f68187121a0b9425185ab112a02ac2d6c00d0b461a443158bc88b57002c2d6885283c3142c138822f03da07a40f78c35189205240f085dd0b56184e04d801106a201522d5c00b0b56215a2eec0a30b7f0e2404045ad84e208bc2df81ec8b57002c42f837f109601242d541e18292142c138822f0a6614bc29384c10b5a0a142ee85e903c2236444c892317ce183e133875283c330d4624822f03d207bc0f6814903c2149c29784c1179e061c0ed85a50bd617d407f88d28beb15b4133889709460aa43fe45eb8ada1d4c27a87568b4b227c4938cd31196247405585a48bbb09c41178c49186a07a40f7850b0292078404d8865010107865ec8bcf0b5617a40f045ad8a4e142c5ec8bcf04e208bc0f6801503d207bc61a8c490a6617742f485ad0b5517a605185df871602022eec50b04e208bc0f685bf03c3149c29784c1001615bc2b6884b10be215422c81e110b9172e492891b119221e42d2c2e5004e022402e800d0b4a170a2e3c56f0ada320c3f582a90e9916fe00a85330a4e16b6076827d01bd16ae005884b10b221244208229004e02242d3cc5300b909c6005827109bf214c07f88fe84e3142c138829118e509c62858c730a66149c13882850ade15b447288e9119a223c477826709be0c5c57985858ade15b44768c330a1b161c3b644df91de15bc29785270ada239c26087c30ed61ddc208840d0b0a137c26c8af684e309c42858c7301ce131e005829110a509c60058be0826323bc297852711ce13043e1860e819f103c483400b82622e2c00582710b5604c2005c13104e2033c61785ad0b7e2e5c5ca800b09f22e0c5f5400b84e204c42df84c7019e16b411e8b890ada0b04162817701020e6413b800b1122053c47d42718262033c2b782710a1a2dc408f801706de01fc5f4400b8262002c2d385bf0b5732a426345a78016) (q (ReplayFast.packedGroup 6 0x28c22f7c51f0d05075e2fe85ef03ad2c6623f84e7091d2c5e23e848c962b0cc455048b38a7e22ca588c3d1081103f61db843701fa0f8a474c14711d12c260d4825c960f24442b14b0592d62c0619a833b15392bfe2788b2095ef13c42c0488185c2220250bca1703a6295a4b2c1cd039e2592579c90b04b92bb631182fe95cf18743564adf8b0210fc1864add83fa095255ac4390b012a3e0e881cf143d185e30b82ca833b14d429c819c8c6b0b8419783188c4b10fc1ee436586e60d9417f86250c692a361cb8322951712d45af4a21847a2c1a507c2e906dd27f62ac85988833106408f49f585ee14ea4e3c41b164d270611181be816f02dc06f49b3812201520bcc1790ac504ce09988ba925319b42fb492789fa155c2cb48fb8a3623ea492c5590562166a491c157119d137e00784de92430a9c165491f92a229741988a5e923b294453084e114d1246e200856a8c0f155c303491983ee270248bc4050ad5245622b859c922713cc150859892231a142fc825e921f13cc2cc490d891e242e33185fc921302fc0a1437f86fe32ba483c1f503e2271a0c8c19104b9241634289038bf2097247fc9b303e6288247ec47f091d0f361da83cc91f70f3412f88f98c02191247bc01d00a2311465a46418c8216a234ac695079523d64fa8a0f0246272a479c23703260712478c23116bd23be27481df0d262fd4149419b8332066c29d48ed8436306a475c68f053a019a474c0ab1191239e2a5858a91cb027c471c1570101238604f88df82b2020246ec397064d1a863508682892711fc24948db8142024c4d348d9803a016a46bc23304a92356046837311911ce60168738919f08e404045d5867a0f242ea8050919b029c05589928bab175406148cb89de01a2464c04719b9231e020849b03692316020801a916f0e3c45b48c182ba08e415d48bf88fa123a355c6590d5522f621d83dc917702bc08b48b9876e0f7245bc2ef064522d62b78580916713b42c048b18a7a0c5614e84ef0b010c2e1858013062922be0208314915b14bc2c048ab80760ba418646958c861a52454c437076e0f7a453c3b707c5190632083cc914b15142af48a384720b02450c4850906006a44fc3b708392276295841c90e3092c438489b8a0202020bcc687059505a60bc81690101226606383de912f093c28b4895831a079a449cc250abd224611c8c0e911f024c040488d801e06c2445c2e706860c82444c03b00cd221e01e81b4909f0284427488597ca18aa43ec39502a621f420c817908ad220e0238679163a03422d3c0870052169a440c02306620c6c2e7805090ff21fc547833d151521fe1988337151921f620c8aec90f7026c43cc035161121de05781530252045a43ac08900520172439c117023602ec20e486f807601a2436c38b08b912ee25d837707022b7225dcae706ea2b7a25bc017016202cc19484b7097614ea434c43f0b010bce17982f10a75219e07489fc90cb0b642c0485f87120c8a105c20b00d1217627f859690b708cc04f82d504a91ad611986b490b30de41ba8ab5155212b41a2832285af0b5c2c04853803a0cec4294857867e014442ac5bd0c7a0e92429c7eb00a1144e289858090a301fc1d8484f88e20612426c1650575212e01b80668413025401c82088bd308cc0b285e884130824034484382ca210a424c2e10631211e05680de908b0e54194484384822c5a420c395064d20de173882d872a0c8240dc175053e2c123f5c5b717ca016a3e1c25d0bf717ec149479d813a2c423cdc03f18dd1e661a583208ef709742fc86190591003606984b100191db61c483b08ed7143c2c0413f827e16023abc0970282019a3a9c4cf03651d36173830c8e7f0064187473b8a7a160239cc3c901851cde2ca82c48d371a6c15d46e985ce0ca235ac15705751a8e24f83288d3f00e403341b7831e06da34ec59505811a6e12085968d330b8418d4211805e019a106c2110afa0832032c13b00c91a5e01c8691812e019a347c09700d11a262b9861d05951a0609d82ed827a1602175c2ed05d614ea2bac0a107610a0e01b81390ae909ee13d852d050503661bd80d88cfb0234668467b84522ee233cc37d179119de3bd87988ceb0dd46534051808a014218dc04b06350c660258318863f012c18f431d80960c720dfc049037d034e02380d281ab011c06a40d7808e035a068c04701a1199e34486668c0b1a2430246618d12198232dc6970cf9175e34085d68c3f1a3c635459f8d1e167a30ec61f0c39183630f860c8c03187c30045f18c3e17c232cc65b0cb1190e32d86428ce319ec33846698cf619a2331c67b0cc5147e351851e8cdb1a8c33646158c2a19e2329c6150ca5192e30a864a8c7b185431e46278c2a189a328c6510ced192633a86488b471a442d146238d22188a2b9c69f0ae51a5634e85728cfb1a542b946398d3615ca2d4c6990ae5147e33e851e801b16a400645a38b4600322cfc59f001918de0558047173118261c486088c0f15b4303459d8ada16722ccc56d0b31165e2b685968b3715b42cd43df8a820f7a20fc56f083d10862b78420884715bc211441d8ade107224ec53f09390f962a083e487c315041f043dd8a820f721f1c54107c515ae29e856a884b15bc212463386c6087a316c375191d0afe0a482be8c530bbc58c461380662c2a308c09d1775) (ReplayFast.packedGroup 6 0x14fc0b388ab05d210fc45a836c93f3110c65e481394ca28cc0e789708f93083c28b885103d9059e14e84ed02ce083c4d9853f05db18cc176416780760a74276853f02ce01fc03e87c903d9059e030803b13f210fc063816707be0fec01d80610402204c27688e682cf2bac0f1816693f3080401d881300c20a74276853f061a00640f6823900e632d4473c3b10a2d0a5e3c68c1d0d0a182c14b48d595962b3450389f911aa25f241dc42f0fad20d60e981cd12a1204e14e84ed197613b429f823b026207b403e83930f930064451807315bd1f1648288a48f6f1f243e287b68b1f163c4738835088a20ea3cfcbed0ffd1df629c827c8ef31de43bf879307d21e7a3bcc77907da0fac3be47c98f92204c1f4883e8f8b0fb41f587c492bb294c547895c9983096c1754cbf82e2059a65ec439083917ee12e82a50bf532ee285820e997311143f447fd84ba18043468561183a1ff265ac43d0b0132ce0798360948b287452284e1149d1e561da879499632b9c2c54cad85fa1eba655c44d0b391e9e17e87a6995310fc1ef4ca7885e1f42651c4e7177120c62a6882283ab19942f881d4901b20c44064c9797be325c22b480b885e10a44054717888a1c5a650c0c708020f7a64fc4450f291bce27a86f2993b11fc27148fd835223f2579c1ab11fb2bcc47e4c9b84762cda64cc1bd094d325e59b839917bd2436486825c992b01f41d84c9380fe08ec48a4b7d96fa18aa5a9c04116a60c3263fcc7f0845324600a80190781323e1c88368990b32145dc47cf8886166a215c42b0f9d323627486e2991313a437e4c87802200641864c8589d21c02623c4e90e051bb622286ec8f6f20341f787b69003152413447798ef21e423ddc24705911de61f787788f6320043dd87b1100920064008c4710412e3e00c801309062e3a641c3910726311263fc39108b931f61cc8b1291ab029c46a4c7b845e079a63cc07f08ad31be1748368966713a438545a9887e16a2484c3ef0f7916ae27487088363063c0d845a9880231ba0fdc5a90c722ccc2d5826103f6015c4844c77834a097263ac2e906d931ce2a3889298e3241460e4c6f818e0f9245fc90b117d2056222881498db1fa421487f098d7025428b4c69888a20825e4c43f17911e163c384290f09319e21b83b707ba22a4174803f061d30d62768c3498c71e7c21886ba98c3069439445458a8a1ff62a387fc989f139c6274c5f87fe0f7a62ec7ed08621b3262dc437076e3166020803d07c530962768c248f9f1f3c3e64c5589ce1f4244bc4ed06d60db41c38393112e3092629c4ef112d16c62d885608ef70a9c3bd47cf88521f3a4efc3b5103119861f587da8c37198430d458989ea152c2c4442b885610bc3f24831885610bc41849db93a6277c25189da8edf0fac3b74c4f89d21bc2626c3ed07d61afa623c3ed0f7131162a88596986b309461a4c438a8e1b3a4fac2f513e930d661683689867139c6194c258032004c6124c2d80fe01e46164c3389d21c12618c52b083d30b612a8be8984b0bdc1748b8e983f1274268830c98330fac06088fa8d8b306436284310f9d306621784330d9524465b8866491f723ec4884c17839a0b2260ac4e70fd9304e27387f69823139c3664c0f8b0e0b225f4c38717d130361c38368981715642cd4c0787d61fb2602c2f506d13006177838f06d12c6e5668ac7065a2b0a247c47f09ce2c6c247465788ce195c2af4bfd85321cea5fdc10d052d059e0b380808bdf12042a385ee9673155c260415b9672162a08cc15b016a04625fcc19f09392446488855e97db24142b147b187de1ec247cc55110b91a1e47c83ce859b0b34343856097d7004c0da4be98726145a5f3c15301012f8e32d86851839197e2a2865e97c3179c13148f991f2098a5efc5510b352f7605780cc8f770fa41f587ba977315144494907984a158a1b2c2e306c923fe48388fe9107053c44144b7872e12da06cc08d01b1017604f8bb8804f009c02e48cb812e232a5edc08900b5239611988e490a702244294679809619e25d0c01d188d11a621484689727057c5d04a2182be2e4a249c4e7092505860b08a2096770a9c59d48eb812e23aa427c159109d082e04b820a97b3021465a4bd78ade047400b811b00fa0dbc0ae80728833057c20c45238956148a4d9c02f13651d5e01b875683cb08dc0f24bcf873208ec0404bcb876e2f2606383e2978f0ac44fe4bc1834e13ac45f4bbf846207225ddc015001e06d2032c09300c92ee616d8184976f062c0e34bb58a720a025d9c09700d52ec61cc81650b2a116a4e0c18913812ebe01e80cc975b10ac21986c88f6710ec1ef46c18f660304360441981761062108c09104212e8e1db841e824f10b40934af18a8a2bc25bdc4ad1519285e50b81d116f52e861c8841b08b51ac60d281a90d612e7e2778254862b10f418a4b9b82c20b0a291c5290a4614bc29a8197173308c40e245ef8bde15825cbc42b076a0f2a578caf10b112e4e20d8118971f06c424e4b7789f60b445bb460f8c1e16025c4c14f01a52e0e5ba836696ff0a943504b7b839e28925bbc58305852dd6454830c96e714d41f1405d83ee01725b8c60104c52dbe5b7896b067a2a725b7c337065e25a25b6c335156d2dae19f8aaa8d431a8460e4b519686097a208c61f082118ce31985f2879b10ac1e64b1d839e))) (q (ReplayFast.packedGroup 6 0x239a2f5c4ed042a085c24e824b090a07b2176c43d02260a7400584ed05da17ac3db8619003230f40cf8bec8c330a74276830d035e20ec10b45eb82260a7400584ed0bd6006424d8c3c8bd70bb4089829d001613b418681af042e09146258c1c85db05cc21e8439084e1de43c788a50d0a1a2c31f865905f60bb43c8879507950bb664f84668227130c089415b854a056c12e41f983be07e2089c17502260bb43ff8909107a22b4282c54716850bb60b982ed02e6044c60e868d0c3a17ec33b44f983be31dc49484e285db0bb435244db8bd613e42e5411382ea044a176c78d054a09660d282ec8227044c406870a8227130c089817309b6141412c86a50f1a2f2c39842598a0a044c0b984db17960962282c11302e6136c00586f50d4a1e3439882a5076e1ab421181090a0a186430582948d5b126c637807f00fa179416088ff0d591cc62d58c6d0a0a196c30c46f5822605cc452868315de1bd412c8cc708862d141528c730dd509663988259114a1a3430e8505854a1eea12cc259054a2d6428284450e051cc63c286eb09d22ee237ac17309da30b463746ad854a1eec30c860b05251a9637a87310ccf0a942a5848109ea162c35286a70d5a17e4333861d04ba305c253411382261c7c3f885ab034a06423f8c7d5085e1fc2376c4ed0dd91e7e2f285168e6720fc561439b94ea246450d41fb94f62a1c0f989ca82e32a4c5528587154d04d609a8a77139207d4513414389da145a09ac13503e207dc4e14135936a07cc50e41138986044c40687328227044c46b817303f6136c09a84f315e2110c096c12d084104d646b817303f61ff426d84ed0a2e116c09a886d084104d609681138f3e14fc27681730986235c26d88ab03f615bc3b587fd0016050c0848113026a0ef44fc4143828603dc07980f512e22a1c0e98bec8227158c34285f90212044c09a8443197a14d40b88bf904b905c61928409026a158c342860b16a60c3401a803f02e20a8414a417188860e6c55d80e902e2020410c88d50b0e2a4452781d3131d235646a814f140d235e3fe88b589da2fa441c48ad98c20972446c42f0f0120fe56c858715b520ee1228c4b0ac51ff60b987fd0bca20e4039880b09b613b429f81fb0b0204b422e8420907330941b445e580fe17920fdc42b03f5136e21f843d0f62136a410c1df0525136e21e8173087e10e421381fb898607ea22dc075192907ee26d845b054a07ea40cca33139607dc54341d9848e0762405c07b170d1ff666188d68bcb01e412a44f996f213e40f985e48f9300a45ed4735831a07aa391c07700fe239a377c01511191a864e6898d15b2214c574453186da120c174849c83f707ec29886a1088a3212376c0110032307a0fdc1fb0fe1163e05380d28977093c10b437d86fa12ea298c8ef0e1107ee6238bb88017002c4d9813d053613b429f85810ade168444b82d300e5059e17a836e801705d40058167027607ec21f84ed0a7e22b424e41fb82ce002c0fd81ad00720f8e21f80c715d60f8a0fdc12b0a7e059c005803909da130c09d8cc50dda067c21f86ef0a6220fc2c78735107213a421481fa8a631bbc3768c5108aa14c4081869314211bbe0cf87fc8a6310fc1ee85310b011bb621f8bca8d2731a440c45f392e22a1c0e88a64801705d4005450589ea1c8a14bc27d01e20a12030c23d0389002e00585f300c1080e1208504826b0a5c41d406182ce018410184ed0a7e127429a8439026a04ac20f4135887215bc64781348d1f0e54191429783be0a5a09ac135084517ce01c809300d1163e0ef873480c3018401c800b098613b43478069012a32ea030c00b098617cc030845b8ef2332c22d81a51075116e0d286ed0ddd018600585f300c213b40b384c3001612742f9813d0a5e14fc22d851702761daa22dc42b0b1d018612280950a16095411987b100fe01ec22d84090d26208465c80608d2730745bf868d0c3a303c1528ad08b1f13cc3d88cc90b561a4c57782a50b1d17ce00584db8f6e202c59989070ffd0bb666887ba8407002c0b384ed171d01861528ace8017059c26189b309da14fc14e88b500c210f465a852f0ade12741b68203115617cc2f284e10015018626d8485116a018c66684db092e22d426d836d090a0a744d984ed0a7e0184176820e80c3018414e820103da08ec3e441158872045226dc7b109da059c24e81ad116a018c2618ccd09b52aee54b8abb0b0e2af2666c439003604561df8115199a334e647842289b7067c26d479f8ac61e7c3464ccd8872107c08a801a916b05d43d8853f09da059c2618483093a067c09e829d116a136a3cfc61d0bf70a9416544db88561e7c6658bed04ba18042b98ccd09b617ea668c9030c31333612e82a50bee2bbc2c74ccb98e21e320b3c4c302cd156e2ad82570a7533261528b58951f007c0284835906a25145478a14998f0edc65e480d834a1e7a405c80b101933160348cc380ee01d41604cbb92ba145a639cc1d0de71a142fc8c76826b04d42c042598de62bc212bc25704b122ae4558580969f00ec34746f396fe1bca41dc73310761bcc5bf84f50e6120ee57887088e671ca439a8733166620ec639495d80ee01e4282416782ce024c4374835906a25720b3c49b02cd096612c801a94fb0e2c1d84a1194fa28441488a9895bf08fc0e248ab969e01ca0b3c29d09da) (q (ReplayFast.packedGroup 6 0x26b4113899b132214544d38cb5011a054c4668bfe81af035c5c0c1551321035e25789ad096a268c1c1892b01ae01ec0e1818b132a26745c084c9051d2e06495899d03a60b6c4cd40d7934626b424f814504ca035c2f18631063a0c7c027800917fe08b41138b81133d18564ca81d30c2932e628a89a69933027c4cd4b819932266257ec23111e20724548899491db0d3456c8afc8c2b142c4cd408f893e023c4d38237133208c44cd823f135a011c10c88ed0ca213ec03f807b0b06161c4d5847108b9023e11b89990462266c11f89ad008e086403f807b011e0de42e8861509f613842c18587134a26ac22f841b0522264a31bc14d008e099c5ea8bff1812001c0df4189843208c41198997133e062413381bf170218da65ac37306ea26944e489a2996314544cd4ca181360202236c335066e269c23689a8844b08945ea4c9f86ea32761b98379134626944d684ad13912a460e7899d04e6265a462c2eb118908765e8863b122d086e10c821b043a08844cc8997152226b2602c09903a624aa3bec0df132119ce190807900a9130616d899c874b0cd419983a512550b065cd89970316023c3398bd10ca20e0c02582c1093e23cc5af8999047a23b44cf814d1322071c139899c85830cd41c1831c81db08bc12a853903fa30bc4cb89950a6a14ac602807d07260e3c1c889ad134613044d5885d09460b044cf85870e7a1df414281cf01da24aa64cc9cd192b09bc4ce4c85868e2d6a5cdc1d1172724ac553c0ff13390e964d4810513390b7e1ba82df0ce62f4418d82e1154e268216fc391028a0884047837509f6160c16f831b17a218ec1d284611726264c0a48147133e264411e8277010205f45cd42df85be323a553caa70836264c0a38c7193222b5e074899c931723cc4cc4985868a2dea41dc3df107622ea0f0c0810c1e078442e47938f26261419a8ad68f270cb4198898a8eef13ac385473d8e7a0a8c3bb42a5854a1cf235dc79301821aea3bcc3970ef212f400c832898df045c20f4c6d86ee31a6231885698c300dc0664c5f80820c4a628c03f0199312e19d87a490af023442b4c3b872e0ca21d0cc3b074130fe47988f1042916be46485af1873002418c4c2d88ea15d259dc0b9022d105620a8aa68d57004400c831088d31aac234492192422cea610c1f503e6275a60fc4310d1123de04288f683af075c1304c178032005c12d4c0f89de1cea47ec4e711f92fe62b88518812b085404a806697ef0a9465885fa97db10c432d4827891e209a5f4c08b00a12f6e20d8b1281ab029c06a4bcb95da16da392c1a9034a1c922d9c5b30cd52ef65c686468b9f173c4524ba3829a163a5c7c08d0d25201640280c10db52e1e29e87e0913300b444c4b7f835231c25b9c54f193121a62a0829d10d1252e4a58337147d1cfe008873e821b04345fb4519835214621f1c39907c52d660de826896a714fc34084f110dd24fe0228047009624fa5a3c16b056227f45a2c17d0c1d2d0e2a0856f086e1602578c3fb07c92bbe2bd857f042501a601780688f4300fc1ee477d8a561df239ec7a105521cf2574c23b03d91e3e2a781bd0f1d2b9e1c4832695b70eec2cd492195ce248256cc01300a91b9e0d481a50dcd2b4601981b0957700840284059803a0162055c0ab01a5221e0c78886954f0e445074a918326193a53bc3411871293e00e8050943b0e1c6374a11801e005c1874a078032005c66049f98c4e17124e6c193046e070a4e4c38f05de0ca24e1c52311e212724dac2e9191d169627785a4925310d4225841e921b08fc0e4451997de14644864919818210cc47d491786e60e8247fc535083e108c17b8c8e907f15bc41f46a987220dba334c6690d5123be2078a0891af054c08b48d5896a1ba245cc14f0b1d22b61c0863491570dd431a45df813a05942ef48a586f60b9418c40b5816a28822eac01f0ba9226e0a780d091330b8419783c905fd216621b8ba2907f10e439d483d89de2c823e7c2a10f9d20ee21f8898901b10fc0638c5e8ffb0ffc53247c5887e2cba3dbc3ef18422d1a3cac5370a520a023c8c951094625aa3c7c2a304d11e165b9849c8ef312f456f437d88860df2398c43f19411bd62738c9c8ddb15b44594027810e009a356c43711711a962aa828b122d1a861b988588b5f011c2d746938676008c02845038aae140c2cc46198182097a2f3c0a11779049e09385e704bd183e27f889a8bd7113442e43e3846a23821ddc2b505660202048c43108cd01a6048806886db0ed41e742ed8f4610bc3d4411f870e0ec2089c3b70776047a005c11300160a741b685eb035a0bb40d783e286db044c14e82ed001610fc18284ed0a7e126c10b858110f615bc1b6863285db130c089829d001613b41768213042e06340ba861885db044c14e800b0d4a0bb42f581750c26044c14e84ed0c1d0bb621e82ed08721ab43ff86130d4a002c090851508121ec422a86930d411ab63528113053a002c2f546a5893613b4089800b053a12543768c3c8c1f14fc20487b10c1d0bb60ba800b02260a7417686a5035a13b429f84090f62186410986130c1d186662486188d4b17ac276853f092a1bb461f85808cef121437642ed887a002c089829d05da17ac0cf86770f6e240c34285450abd19de089800b05da10f43d8829d0bd6067c3e24619842607b403b807f0476) (ReplayFast.packedGroup 6 0x6417789a511e62b7c137c999045313844d64189977e028c4d38005933a0994139826f04ea09b44c88005133d05161c18221196a02ec068c9a9066e2ea45db899f04e626440a685ae814b0b9c4c2408f84da2672038c01700e2268c0a28993011e0dc41c0837b13560bac4d2408f814a26b40478997031226ac55383e30bd224aa052c0a5031226ac068899b15ae2644047899705a2193c03889a3094618dc4cf8aa711c20b5449583910bca073c4d2899503fa1772068c08f01772e6c4cb40a5811e265c03889a315ae264432780a5017626b42518637133e08cc33940a580fe023c4cb8189135601c44d18ad71322029403688cd196a269c4cd84b9046a08bc06889ad1332178425182288177023c4cb8ad71322193c0528241133e05345c2408f817612f4118899b196a2b5c4c8823d133e053404744bf89c2269225ec0bb0462266c65a8ad7132208f44cf814d0c9e029400a8b80817705144c980bb002e003c00a886310c2070c0e284ab0ab511261c88bda874b0e44175c41b06dd0b4606b8083119a02041c589a683130b444cd8a9103110b4656b8991029e193c0528cb51191062656b89910c9e053c05288c8828b05140c489ad15ae264403889a30c9e035c11a84bf05a2020405189a706ea23a2168c189135a2b5c4c8814700e2268c023864f06e20e4c1c685d1134a269c31882d0828b06244d68ad71322051c03889a3008e193c4cd8cb50bce1744318814507260e344d289a705a30b941d28318828b266c65a8ad71322051c32780470bce174432984bd132e0514133899f04ca0bac0c489ad01ae1cdc4d582c515ae26440a380170b061124205840f05a1179e56b8991097a265c0a28267133e09941758189135a01c44d180d707021cdc4d5414593360bac65a814500e2268c06b837106ea226a175c189135a090411d82eb133d0b461b789a4831312f44cb867305a201c44d184bd132e128c56b8991045e06244cc42d180e2268c25e899709462b5c4c880d70d46194465a85e71336099c4cf82d11339194625e89970ca219ce5cd899a8ca32b5c4c884bd132e19cc4ce8267133e01c44d18383028e193c0238c1b0ca21a8c25180d716ed19ce038867313451a8e03889a3070612f44cb84a315ae26440a3864f014a09945ff85e780e2268c56b8991014a035c04188cd0102269c1c583871356220c4d244bd802a12f42f38cb51732266a2f3c4bd0bce005457e81448bcf01c44d180d707060dd44d689a7047e179a25ec015097a08f464a81c2897b262c4cf84af097a01c44d189ad0ce70e0c0a2cad71322051c0a244bd84ca2734175c291133101c656b899100e20bac4cb899d04ce267c25e892b04ca035c33986a313360b4616882ba8d4712f40e8892a8ce708cc2f4c1d113350bae25a82ea897b0d4400b800f0ce512e656b899101ae12e2175c01705d60ca225cc5e90146267c66d8267132d0bae56b89910c9e02941b88395071226ac4d3814f119a2322038c071072a26ac56b899106e2053c1c489a7119a0516052864f17fd01c600b832100e212c42dd8aa7125605144cb82eb13360d2c4d38cb50d2623544d042eb802a035c25e823105d50516553892b00e212c42dd81d1028a266c03784bc828b0d2c1a28145134d01c6351899f0f3201c425e899b154e24ac25c81d1132d12e611e84b88f332b5c4c880a501a11a8e56b8991014a053406844bd95ae2644023864f002e12f41188233045e265c4cf8999029a1a8c5ea88cd0f32269a25ec0d7120112e606b808115ae264400a886310c2053c0a389ab132621f405c84b903890bae17589ad097a0712351cc090d4627025c0cbff15fb09940e34a91919a32e24c5c8cd134e2a9c661892a9137236c04044bf81ae020c4668081071a269a25cc4b9097e14ea327c89b043200540e1889b0c9e26b41168a908c9f226c10c80150c9d226e4cb8223133208645e24779829e31c233dc04506ee23345ea85b90d25064e00c89c918760c944d289ad0cf6265c0c985dc8cf70d4449581cf132a06342eec4e113310bae1bc8383134e17744d14005829a011c4668005037216d42dc8b8d0bb2034400485c7135a1de44d183750cea089424f898a8373233443188610d262684175805106560cd40dc89a2800b053402388cd000a000c01080d1132a178c5d288f10c62127c33a89a3097a26b42e3c379045a2f5213bc99f029a03a44c8422780460b841c1832f093e0c6c31885bd0a2a2fa44cd410f866a0e0c1138151029e267c4c88277093e043a13bc335070609dc087c8cd01d626a4231810e84ef128c4cb8277177d089e19a88cd0706012c11385c70ba212c43188b810cf6128c4cb8bbf04ca2bf44c88c39113519ee1138383009623342e886310c3e16d419a867a9703012c46685d10c62187c2da8335093e19ee64586748bdb0cb45e942298bda27020a2c6931341035e66289a701ae19ec64e40d7998a269c46680d7132e05140aa815302ae08a44c848cd811a2e4a33dc67b17010c7619688488453267c46682291709043e087831c8cf733144d3837501ae265c553815302ae24ac4c9899f011a19ea662cb9301ae265c0e88cb09987022c6584cc1833607b265ec34915cd32d60458b92952332544cf4615896a071206bcaa7028a01ec49580d716be23cc0e489950c2a266413281d31522))))) (q (q (q (ReplayFast.packedGroup 6 0x12e60d981b5031a2bba25ac093111112ce1a0876c8157051c055405983e60162257c03b05d20c3a255c23b1129129e2958bb482a305442c38cae81e303c43c9833706660cbc4c140f181e2129c19e8339130d129e569833f130103c60788ad489232c145554487847a0722236c4ef10d109a6302826888b3153c5ac441589fa2f1a1c6c45110b90c6e15882dc85d70edc40640b7816e211c1ef42df8a7e2bda16bc38d00090b462778b1e81e303c457041b798b606da0a1c299028502e605c88d68583120427a84a684ef21cc2104275890e07b2139cae9041909be23b857484db305c179423f84fe0a0411e8196844f089c2cd42378a92309a11ac1a9032108be52b832f14a908ae01482ff13f2016a114c4af1219089e16e83e30b31047608b811d02be107202bc05703e60e6a112c2f30641088e11e884c843b1a6c2cd406f8c5616dc18c806f00a1086e1a5876c842b02a42ea420396b216cc5b9408f8532023a0fec0370d21070e179832483830e4c50741bf8352064c13141b989ce14620cac51b086619020c9c90b092106261c888de82cb15f416e41458a5614e413f4143849e0b72087c98d131e161c4be40f18f260cec4c440d98bd605fc04040c38bae030a047c4ef168500860b2845c800f14dc294827c800b090447140038006023c04f821b1335000e0478003193e236a001c003000a265c64a808f154e24ac5b2899503a63262002c08f154e24ac0e88c9880072b5c4c8808f010601e4553892b008a267c0a680071336028c4d38005132e099c0014005800e266c002899f154e24ac61189950042023c0c48ad71322028c4d3814d0106011461489cd032a266425982250b7206e2003c005154e24ac0e981d1000e26540c58996800f023c03b8aa7125607440e18996800b267c0038005132d01c62378448800b2b5c4c8814d011e020c03b8aa7125601145ea8bd101b20014038899b1342074c4ca8a8b16be268c24f84b881b3236c0474071811e01c44318861000a266c4ce826d04ea0364602899481b3062c4624005954e0014495400784ca2b5c4c8899f029a023c0418079154e24ac02281d11336028c4d380038c3e2f545ff85b51812000c003869300a206fc4d08335093e1ba44d140d1865618a205dc34b0c51023e04780d10175035e2ca820281a3023c65a8aa71256011406b8219047e08dc11e89ad1332267c06c89a706f2043c4d1833503a626540c582c101a2127c27d858709c226ac4d288c705be17b44d040d1954e24ac0478cb501ae086411f89ad01b2269c08789a303a6265412280f106f2267406885690286135a087c0f101ae08dc4cc823f135a12d445b84be81e3023c06b821901b2269c0a289a3021e03c20a2c4b50b5e0b444d540f193422a9c495808f133a035c11f89ad0656074c4ca80d9134e0de4022831705c20d840788bb704e626441758bd1063103c6553892b008a127c33a80f117a20bac4c840d981b218244d1410f954e24ac0e989950316231a06ccaa71256036406b823f135a023c0e98995133a040c0a240d981ae08fc4d68237047a267c10c808f038209bc4d28a1d13420b8424f8383196a2a9c495804503a626544ce88c713420cc4113831b13522f440788bd5029a264206bc08f196a2a9c495804501ae218c43080d9134e2e9c4d2810f13460dec17281d30a1226544ce89ad16be2ea45b1827304da09d4110849f0956267c4c8853b029a2f545e8831b0cf20cac19b8331135626a44d0846d0ad22c42087c0d9134e035c2df40d9811e2a9c49580d70326268c1ba810f093e12bc4d6822103a626544ce82c117522d8c13984fb133e26442c3814d135603644d283910101043e0478aa712562d7c0e98994811f266c047810f132e08c40c9c4b50325043e65889a71336035c10a810f06f226b411a8080821f266c11581fd1332088c65889a7119a2a9c4958045043a2f5460489c104ca085403880d7010208cc087899e843b08544ce899b01ae09dc1198080842b07f44cc899b011e0e3c1cb8229134907f6553892b133a073c4ca899b05b603b2047c515134608ac553892b134e233419a8375011e269422c8ca4821f099c3be408f811e035c66d899713462cc4553892b0a1626b44d381cf132a1444431886101da266408789ab03fa16041038b55191d07f6553892b039e26540768999021e26ac1ba88cd0456105444089a081db08bc56e408f934608ac553892b10c6218416b857b0afe13042ad850b0a2a26b44d381fd132e148c61f8215096608744d283911356043c4cc80ed011e14ea10ecaa712560cd4466821d194907f6553892b039e26540fe84bc8ab7093c2604215939a308c10a44c18982179216bc9a310c621842ad85e50a220b5a2adc511154e24ac43188610a1614544d689a70b0207fc25ec55b13310b5e16b899c8457130425e8997154e24ac115822f04aa07f40e789948457142c4d684bd132e128c4d1849f045622dc2ee89a4845712f44cb850b135a08ac1a589a70b8e035c4618999093e272425f45c7872a26ac2d7c34513422a9c49587790cf512f665c849f11e6266406b850b135a08c404084bd13462a9c495855b821e26ac1c884be897b08c40c94197832e071204ec09d11d912e61ba832d0d31064e0c9861485a30e54168832885d7233411e823f133e26b40a685c685a3) (q (ReplayFast.packedGroup 6 0x1e3e500878e931b15f4450849c91af263446b415f95ea2de42cc415d823605740af859a8f9b1f3444949d58c2a27523bbc7770ff11d762a385490eb925de633892a839701fc0e540b782aa02da353c9770d4e27e24bbcabf12ee0cdc56146a7867a0cbc4bc458b9636162c5608333157d162e1978339158915362b78ab484d315342c582690d4d025604a820e9403280440882fd0fed280617e87d493f71f8c3a582a70f0510b621687e588621f924fcc97d06622b1a4ebcc7f083d272e276849c8407120410149a38936135a499c93313460cc419d8ac492672b044bb8335157d24c649881cd12650c4600b831093930f742bd849c938313b4242849c934725e4196897a92cb268c4b2494d929a25424d8cb6111e20b7228ecb6f0a39254e4aa832f12a526b6009832492cb2ab45b68970929b297c19a8a628cf719ec4b2894d03a2289a33dca590cf628624d5c94d14920cd452049a9861603c24d3c30b0921256615981e092af25644ab833312a9256619b833f14dd0c7618e895890ff2564538833514e5099e54c8a0304ce299a18eca6d066229c20fdc1fb13962ab455b831d1545007600f801d00051a561f3833d066e21fc0e98a388923124434a8b1512dd269655c8ab109c229e24d1c9a312de0ccc4b549a3866e2daa4d0c84111ba311228ec51d15451a56580832d12d118e603f8bf08a3b25c41988aac891b18e433182fd091a147434a499f8ade10e416f40cb8612032c374499d933a1f62485c57112161b24462842d0fc9267621686c6933715643bc46cb885a1b2a0cac195112516c62d8874a8edf1dbc3ad467f89ce1d4223dc47b0cfd266624e853507c1265e28e83ce88f711ec24e452d89d2241a292c52d15d214942cc47858afe15f43c246198c321b1a485c90b0f4926560468050932726cc43d8216900313a437f45b18f0615242b086830c061a142fc82a30a9209742d881cd100126465df890d0a2d1c8e5df81c9121a1c8a49dc43f09a224ea4c5c1d114fd231621889068dd713a437548bb8ada11b2364c98b0d910bc619282f107b901660428058822b005c08a42038a9e080a02bc24500ad20ee089883a8dab024c5a943eb8dae0fac36a46338c660da403e88bb1189263e21589068f7b1ef41f68806931b005c1b447cd975a1b1c21687cc931710a436548d58a921d8a40ac81510391dce2a485470ee51cf614c84ef11aa1692152c2a50e79261e4c387d09313301c40149838a8e260a3f6cca70fd91d763b883eb0eb91d3e276853f165d1d263a7842f0e911b4e35b84310e9d10ce36984330fad261e21986cc82a30e140a849858e9210cc35b49838a921d924c0c8d5041d24ee376800a926b024c109492b8c6622a237bc4e90ded246e04b821292170fbc3ed49018bee180c59648ed85ba05ac59847cf856e15643e780d891d30a7416f48e3987621142cb427d8ab20a1c13e42b7856e14044fe42cb85961fba06ec0dd04f5237e62383eb1911236e22d8b4091ab1a7c10948cd890a031243ec07900fa06123e7c559057221f2165c42f0fa5024604887cf059505160a28196918b21641c88633876e10dc1fdc3fb015e108a26dc5410ade0edc29d43ad8c66136a1d3c3a7075a02022d6c5ad04f909d611c827491870adc04048bf877a0efc1b488d708411e863d083de836f0edc0db48a7924a0e645e3400582fe00123bec4350ef906de2a0856f036d0abe1578080913f005c46b489b888a24823e2c45317be057442c46f58a821f12336c1df0de9197632e866d0de90b5e16b8596910b1af421887a88eff31e415d47478efe0a8c3a3488380ee2c32440ca0113f6074c49d487d889e166a43ac59b18fa1662439ca07061d21a62a882d718890a0612b8280844b305c11241838306183a431c253049a05bc3078cab0101218630384d683ab069c5e0824703a9211e5d98c6b00d51f1e5c888348f6b07b457482390b311e661458b0e8f272e44109478f8f6a32b43e3477d88960b5c3bcc44b0b2d1cde4f08935039e275a374c437114d0dbe205836e8d4713c443446a1853a083a34dc35d0a2d1a6603680508d27154c2b54691887611e233dc1d312b1149611c85248cf300c402a41f183e226c2263c033098e015403b8b5f0316320233ac43b07c9131e26884c68ce703141f0445f8b32117a329c1570309194601981b4898f00cc26342d78b360b5c23c464f8516155448d4641807206d21d7c3af0a2d0c7618e888510e918de3d687d305fa1fd230fc9050abd185e1cc85168c2b308400146098b320f8c2cd4605835217b645f8b088b1b152c222858c8bd3185c3c745e782be046a2f0c099021517765198a87039a2992118c1c511e608c410645d7802e004c06645d1828a08f4253453396563142244cb3b0912045a292c52d0a4a14cc29c8cc087f7047421140c98ba20fec1ff840101920c943ed87e107ce1f8c21484c319461f722e8c3ff0c520c841ca85b30fb103261ff8321072a249c19240c5818a032400d42d781420b5a160c54b058107e627481f8822b005408a44c180f613022e3c37b179912f61a484bc863b0dd418e44db972a136a2dfc085149d169612785a4897713bc25d45b3886e227a2d7c0971111156e2778c3c8a370dc43504115801e045227dc4e915e513061598c9289770a6425d44bf8866306225ec38904dd) (ReplayFast.packedGroup 6 0x60460e86850c16001c62e8be30196023c3668bfb0fcd032e60a8c55097e3042062c007018a032c3bb851881972dfc062c0070ff2001c6398704817b2fe43f64091982e27d202ec29b0a99010e14e899e800f130c2688237008615b402e84ed000e11b447486770122127429a853709060a742ad8063026e050405e801a812315b42368677053a1b542ad4007818a01740488237008615642ae893b0196001c27682b70ab21864462885d197d032e08a80cb1142263426d830504ad031604880c50aba1ec4400898e818b024402e855d008608dc2ac838d10721ec42b18683081214fc276854d056e07a407e812d0b2a03141658a450a8e12040d2842f160e147c1e2870e825b10e409640fd808608dc4fe84f3012215743d885630d0a19bc06285710596120427181df01cb10bc38c40c5812215743d88801120d010e021805c812305d402ec09107ce01742918161133a141461340918af208dc291852f09da01742ac842d02c22d0c0ae80fd01c9017611b852f0ab2148c272805d07ce134415b857904a61f7c2a385ef16a20ecc05f83e107be15fc2fd405d8af214bc11b82b70a46158c346861d0d1619642728559000e13a4048805d02ba270424e81ed038a14dc2418297018a0a843c2820f048a0b243c1415d86120c141e8815c80bb1394291805d0a6505762ac856d0a7e095c24a853a80bb148c29785790d8e08dc00385590ac61a2c32c868d0c3a13a404881610ada139415b85fb0afe0c1418482570c2e0f5430c815d0a62017455988f509ba081453d405d846e158c342860b09ca001c02e828310fa2c4c1068c0b03b60a84149461980fa0ae45898c0a8c2f14fc29d88cd07bd17ee184856d0a7e1bb404a83d31981024637580910d5d15e629787cf046d152601b8a06885b158c483842d0d0902460488c468a6712744e08535090619ca297c7e3000e3074346861d0bf61e0a296c0c50dd110b621686c88a471f2c30c86010d1a1584282c5470fbd130633087ca88bb13443d243c798ee1aba18dc07f16990b6650b86fd1291001e268800680170a1c0a14007846e2d1c005824f000d058649588a90d5a0ba4319400782c2002c29f84ed000e0b644328b43112e087a003c00703020f1c129842717c5002e2ae800b046e0c6c22e447b876e10dc282445d800e05840c083e7078e094c45a892b133a2f8a1e3c9091045094e37b8c4682c3157400381810f61010e2ae800a800f130c021824f008608dc22e82370086094c0c082870a7e13b40b0849d0a46001a0b0c2d9168631d42a2821f0abe1604342842702c213a44494253878e094c021823709da19dc126849d038a001e16a800688bb142c5e34253878e321c021823704a609345ad81c505aa09ec0758812847f321c4e0404389861574021847b046e0c6c11f43cb82b2223a18dc28709e20a641078143098227045e1423f846e2d1c18d416182c2196a072c5790a7e272c3c285350a6e039411f431b808622d40b584ed0302036c2d9890b116a05ac276818101b616cc2a2852d02c22ee4393872882c3311c59987170cad036e22e886d0c2d010e2ae823700860f1c14d831b0015010e11b804309e20a6410782870cee2f0c0a14043846e0f1c33b84ed168e211c0b0853f139614d429785370a52120c11f80db01ce0384021801a82c315741e38181081205ac59581170a660bec27686c50a8a15242af81070d0a18fc0b083cb0f9905860b0867a879709c44eb83b30796224a2a4cb031401141641d89d689830a6425a8216844f0ac42ac8226878f0a1c11bc55d046e0f1c2d8847b853624ea1e3c505046e16c414d853f0aba13b433b854d078e13042d243c7878e130c2828749191a1d721e3c2370b620f1c278853f0da62c8409e84ba878f08dc2d883c70536157449d43c7898613b43708505085615242b0875d16a21a1464488df0c7e1c0417d83c708f51b8611b84390b6215bc3a746d38aba280a260ca03098207b2282c175046f08dc3e586d307da141426887428da708dc282898511f61ade06086b68a0b130c11b8677038e16c43b885490ac21a142fc8b510182157463b86af049e12ec10884d1189a102433d423789a208dc27885b1097614141f38283896a0a0c4cc45058b6208dc2d289cd097626cc1278835020619ea11bc7710986141437082370de6151c2a486d30e891bce37985608dc3141437085630d0a1be45f686ae8df31dc438146e18de6158a282c4c30ee21b8428286f90ee20fbc62345058a0a1bde1f786f68a0b1fbc2828c768dc3158c34285f918ee1bfa11bc70307de221411b86e0830728cc4b881d3150d05be0b781828ee306042d84745846e1dc41f78744885b10b432d4a4f8afe085a50eca2914b6073453f4155834a2fca06fc10702aa037a507c09916b5281e04a884b00ee07b2501c4d10015280643d8cbb16b5211e035895d108d1f363e6870189d232245cb8700879715c41e58c8893f323cc41a44eb89d61b8a4efc435083d258628480f091870ae446149558d2e2bba462cb2504aa078234dc69b09ad1bf650b8955039a258232ec65d163110be21786fc8ebb1d74483482b8ada066c3da45038566140a3aec75d184d08e62778077049608e44c043a785660ad41d38c528a9f1d9c2a7882a8e4f231435740a381460ec2218c6b308621c9a1e7c9df079d))) (q (ReplayFast.packedGroup 6 0x7cc50a84ab14a1076e2a88c45109a1662072c61b178102f605e80e503f2076a072c4270d8a10ac2b7874f01ca1fb20efc1df0f85039627d80bd81ca0a1405e8684850b1fc42608562817b17e43f8825d033e001c05e41db911a1e1a072c0e50d8a109c458856f085507064678bcf08bd01ce1d68072833310ec578418d8ae618340c8819f15f20a4c12281db0a9105b6321899682c730bc15b8177114e24943da815f050a058c0c6888f0975049e4d487a4803b049c00e87a4824f007409382050d220db400e8127040a17840e04127803a11e421e857f0af61a442798199033e05b42f082c9099e142c0d983a703b6049c32e86c0824f00740cc86910bc20b2409387a285930db40e0412788f200740cc85e102da10d421e8691024e0b241b6c49b06150b260e084cf0f55070628f8960824f070417e87a7024e1af20e0c19f1222124a0b6c199033e007423c8435087a109c348816d09161e3c36887e903821f520b6c6910332067c00e8479086a10f421382c9100a1a443ea801d0f5e11e421a836d0fd2130c0cc84f30ff60df4322866b079a0cbc0b6817f0c1e1ffc240854b09490db60cc8479086a10f4213869106da202436e80c106fa19141e7436d8d22066423c843d100a109c1be864506da1f521bec19f16e10b263c786df106620440e0c3b501821a1a0ccc19903821fdc348801d033207043d7878f061606a45158a3b147a135c199833f095a03fc4a441c1803a1e9400e851f0d220c2c0788099030205b4352860f057a27ec2c54199899e1f8200ec2c906fa11e421a8199038210f425a84cb040a15fc2bd869108c2142c268821709be1354052835b18a213e44a78a471486292c00e837b10ad0b2623c843d033212d40c084cb0afe15ec348850b040a134410b84df09aa314427c89dd144e1aec12382c886fb11e421a8199038210f425a84cb040a15fc2bd86910a9a15d4102846109a2137c26a80a506b6314427c837d1292157451f457588f210f40cc84b5099615fc2bd85748a9b0cac23083f70c8e2e341c088a50a9a15d628582168a9b134426a84f910ce28ba0ccc17f02da11e421e84cb040a109c2bf857b08c213442ba84d506c2066407f850b042e13e45168a3514561534519457589a205fc10283970aea21c4040823b074d15d626a84f9104d132e2858479087a15fc2bd869109a209d40d984cb18be0e9c0c681b5006630ec1b0455d803a215a2a6c32f115a18bc32483f686df0dbc088454989de1a8214bc29713a9151e4ab887e88ab102c22a44f98352069439644e989862572233c4e909f10bd617a814283f3091c0d281f90b8231da1f5c9ab12960cfc199894885ef026443c42f582fa0a3a176c01d00a1096e1f586da840713442768203093a2c0c43d8516840718443098516835b13b429f8c010a92006400b82e905ee0bd4268849d035a133c2218391196e20e4229844b008621c410185e113fa142430382b716be096c13d80eb02c21ec42f9425b833e03d408186e901e20bb43d887b908ce240c32a42038ada096c29d85910aea145a0d6c4ed093a15340d684d10a920bd400b8c0b0b3a13cc284839315d2142c1b58043040608440858aef00ea31ba101c4ed099e156c14785b109a2151c10184910e8d156e14c83a68407130c268854712661eb410187408a9315241b4454d96aa20e42a4cc8f072616722a3c4c309a222da2a0c1a9034a1bc2111c229044514ce4b68973081e250a298c815105114be44e877c844b089419045258e7e231a291c07700ea0aea28fc4ad11b914663de882e8a0b0dcc33e43818bb22e341c08c391711138e0ab815917bd0bce17988e284472cdc1118c4489071a54241832f12bd13765928a7c897f27345df820c8623003c188449580ee2142244caeb07c11216199896289071bf4512446d890e243459b4385870a0e0c557442f908223742cb442d864a2ab220aca5f0702299a1e8c8a31882084a1e5cae7064e23743cf43c585320b541d343b389e212140d6849c874f24d44c04095831e02520d8c3b703610c162a3881e836315bc2a08c5b03610a0601980ef05010b2e0e28c91032d09f60c5827c85931c5406086b2853706a424742278532089a0a2c5550a7a051413d4297800618540fb89ec8507223c109419b891618da04ac19b0129054636481510fc9041e507810684fb2b7c4788516825b05f409640dd8572037213ac01917d508de0d980c4840b001c0dc87dc83d3152461e4195818206520ccc21111120d820bbc1990a4905be2b686f482a310a4365414197ae122206cc16d01b104de1168150825b093c39e4115856209f207ec1770775032e6188596818b05cc06580c5097603f449288a7056e0f2a07ec0cb0b4a076c08a81a901fa13cc32e40fd8352157400380c501fa16944e684bb18a6025c10d812d13062fba08ac0c50196169425d8211022a2ba4008817d00cd04562ae800701fa16944e684bb18a6025c10d812d18a6157407e85a5139a093c277869b09ae19ec1d38989022a1672096c60704ea2ce208ac08f0b0903f60b7824f09de314c1d783a907560eec43040cb800e032c61985188197031400381810196105462e8c33184e15cc2a3860118ee1caa065c00711aa001c2b086850bf231dc38240c5818a001c0dc87f8818b05cc062851909ce031606285a503b6) (q (ReplayFast.packedGroup 6 0x44f1802514be0ccc1ba82c88193039c4ff4023820200044f1802512a2032401140cd868618a2064ca6312a2214c52e80890656253406882e70a3623642e2863d074611845ab84c905ce032420440b38002278c04180a7029e232410c8be680b300044f18123015216d42db80cf17ca016408840b1870e0d7413740598002278c0918083029605245338a5b0722248c4728058815f0ba401a8357170502b62058366804f22b45be873880030db40568a5f11a2234c0008017016202cc0138a6307120d2c254402781e6254400080ad14be009c52e88d111a607cc1bc84b714d100060138a5d01f62994041800106560cf4092400190ee282407d8a650002118405585e30962192c2dd83f107860ed406985bf18c226e2056c02714ba03ec53280d30002118419780ad078610ec1ee80b301c227fc1f88647171a17641c088a50156299c0fc8a60815b020c069884b137202b45318317000203844ff80af08e21052057c0d301f629940138a5d065e000423088490c5e12c432480ab07ee282410280af175d02b607d8a65004e2974197800108c20dd4044839f0c762f4445540278232298c0138a5f01f629945818951066e04645318b0312a2034c2d789b9007e16fc2da85bb0bb2192409c83c3019a02b405783a0827303ec532800108c20fc208cc02714be03ec53280d301060ccc08c863b0b72212c4dc85bf076904660138a5f01f62994199837501e625440008461011a0e7a013c0fb14ca009c4a883470272298c08c87a48273009c4a882e715f5009e0138a7714c5009e1ea89b901f6299419f85bf0b7a18f42db8be5010a0004230839f06f229a4013828514a503ee1d5831901f61e6c52e40fb800204e418c83ab01f625440f9837305fd0f5604180d310950eae07d895114be0eac531894d06ea07cc52e808d01a600042308083111226e442a85be875711dc0004319880600020f9c00108c20f5209fcc8512a10166528805914a504e623b8a6281a705d40004029875618a2011c5bf010a1faa000c02302420004014832b01a626e41af851512a2294c0f98ba081a7008c06980008047020c42580010052008c1af8950804726e4000802314ba00a419585bf0b6a2e341ae834b14ca297c094c50914d20e0c31a40d3806e232c3ab88d111a604fa011c00106aa00a2000c13914ba298c01480e113fe00041ba834514bd000609c8a5d007e008c0698a5f0002051c504812917b9034e09c8a5d068a00a2000c0f714ca298c014832b0002034c2da80f3132a2542069cb8d0bb20c6400480d287ab2e3c2de863d0cf904e6531813914ce0ddc07b8a6508c603844ff83d5029e2824601840b088e03cc32689510b722e3a1eaca6301c227fc05584b10b762e3c1dac0f312a104e60798083004600a407b82fb14c625441b08139072a175c1ec88448273048409c83b4805303dc01443b590a626e212fc90104bd049633c8950805329940148a5d01e62544063c33d0f4900a6041803f0052297c09280c714c90c0e19987a4824b008c20480e3899e0c2a063c7a5066e0ed2014c023007e1d32011c0bf078600a4531802314ca0c0c07189ff02320fd44a8808d07aa031c35f83f10c8e19242ec85bb015616fc55d8be102490f561ea8a5f07fe0b9c0148a63004629941818463105a299a1ffc3f512a200a4531802314ca0c0c1ea8a5f14ba1ab419d8b8f0b7a18f428282fe87eb0c0c04186788233020c19c833f14ba254401f805481c7008c532802914c6046419f80e312a104660118a650052298c18183d514be0fd45338463018e18a408c43f5906e1ab4591411994c2299c2d987bf023223ba1eac02314ca00a453183330f4a0c0e01183030d5a29741958a650052298c1e183d514be0d444a88b8f0b76192419d83f087ab0c0c0118029062e32ca181c32b004629940148a630786020c1ea830306b60d144a88a5f07ea26e4406884a87eb16fc2dd86490b6a17641d683f114c2118c53380e1074a0e861d089fe87b3056420680810a06061219dc4631652299a17fc62914c1008e1ff83d914ba00a453183c305fe297c07d862912a2298419d8023079b2e3c1718bca85ff0f6452e802914c60f0c19682e101f625440118bcb171d00a604183cd14ba00a43b682ff01f6247c3d242ff94be29940b3c32f0f4900a61e68a5d02ce298417183c301060cac063884b137200a417f86210c4e2e342de85bf12a20d344528a5e82cf020c1c383b10ffa020c1c383b1079a0f9c3568167164e0f743ab89b914be0cac52e835f0a12254453485bf070616d45c68634879b0d541e643cf977a0fd21e6c0830966297c1ec8a6507b600fc46888d308b612545d38a610ed623ac4dc83ad076b01544a843ad866e07da1d0c0ab141107de2e785be83e707bc0f981f714a21cd450a42c981120e8402d429381d627fa142c37906ee29a41f18a6681070b2403c808300ee2384529809912a20a1414988f686fb245c530408394ce01d403b8079111e26e404f8a53052601d403b80790142298c44789b9013225441bb828501060e845ec429383de07dc0f9829314290db607089fe8593024c4dc4293912a2942142c0a114c601e4195828514ca0ce41998a5d186e297a142c28500f20a4c4458a5c85270284531833b01322542142c0a1013225320fcca211411009e47b802703de) (ReplayFast.packedGroup 6 0x299c0128c6914c9009600682e706422dec5ab802701d600341ca8a670046254453b8a63011a29a41b8849f008a002453089ff029e00a40128a53044204dc1bf8bff14b6160c13286388053002448e402594d200341ca8a6700462544046849f008a020c012813714b5009603e807f05aa216c5cf81ff0402249c1e84023801a04a400683510002278c52e802314c6040453283c906721e8c52e800914c2008c531810114ca0ce400089e3005a0f241b2840b001a19d419d87a88047040458180c914ca2974006834d0106042c50a800113c60f240048a6105c600b401181a90601008e00089e3014e011c0048a6105c600b431081a10b3d003600680e712a2009452f833700462992012c00113c6007c01480250012298452f82e50096234446981f7114a01bc4dc8631025616f45048a8f0152022c2d18a5303421a0450a8039041500a6014800d01ce2532014ca63001a00a404680b2805300245308a5f114a18c42de800d0002278c54780b2804b003452f800914c200044f1802514c6039c4a8894d003e023408c4025801a00245308a5f05ca00044f180e712a203ac00f8a65075a0cdc4dc806f0b5e188c44c8a5c804703ac006c00113c627fc053800914c2297c172804b0046176c6158be50b8e102c0068a67081e28240148121025626e4012805b010e017c2d18a5303de061c0ee8c7b14a100a60a9811a801b297c0048a6105ca0dec4ff8029063e008c2ed8c2b0b8e102c5f2849f010605640068bcf14a200ac0178a5b0522179c504402f8732035a015c15901062f3c528802f14120a440158a5b02f62ec2017c1210002278c09583e31372294c012808700b500ae0ac8083179e29441488a5b04821a72006ca5f00122984172837b13fe00a418f80230bb630ac24085c7114a0cac006808314d2128426c810b142a00ac1558a088057012c0048a610002278c05382e50056168c0ac8c2b0b8e102c041802f006a0614427846f14c60ccc53240358002278c0158be5024204ac4dc81a300bd00be0b9811a804727fc00089e3014e03545c480ab174609945338a0914b6020c421800911a2008a014c00113c6029c004808311a218bc25880d5171202ac5d1826514ce282452d88430047247420c88910b2620aa006c9ff14be0024530800113c6254400f800d00462292006c00113c6254400f89ff014e00245308a5f05ca0dec025832b129a1424534802914ce053c5c4800d0bc6061c318831f123a13dc464808b010a294c4dc820118f500a60418016801f2e3c046800e804718bc31884b10b7a1a642c7401788e229f2007c5bd0c7a245a004c00f0162003c5318017001e0a4c1ba800f004e002452e802312a22e3c2da85d90b72023402280831712299c23784490312282410c814717a9009e00089e3014e0a4a011c101001d005e52f834f0c510026007800113c6005c4dc80cd14be008c53180090112048c504810112a2253417685b501d627fc1c0807114cd008e007838706a609ba00bc00f06b200ec041806710de0ba4469830d0d4612ba007c001002e26e4014802f0046003c52e83470069003e013812100460bbc1c7800f141201b4533814b0002278c0548a650e72174c067836e804f005c4dc8029005e020c0334023802e26e4014802f0106019c0368a6714ca297c014800113c6003c50480a90242009c52e80af14c6008c1ad87a4805301b45338017137229941b188d111a6254401480590116298c52980bb0412297c19b80b5027a04ec28940b58002278c2d7820514ba0f241e788ac80db01b40098c8e80db26d452e83910002278c0078a090152005c4dc8a650106019c09087390ba6033c1b5840b022201b40a385d513fe02ce073895080b325440468028801f054c041801713720164033800f022d016600b812b1371005e532800113c602cc4a8808501a2297c19b85bf002e2824091821500b200240568a5c802f02cc1b180d314ce106c2c283630166034c533841b12a229940688a5f066e0e440428a630012048405a8b13002e27fa068c3630166034c533895105de034407d40b3824a0bbc57d8125071e00044f18a630012048c50480e713fe02cc4e38a66816702241bb80b28253020c642412594ca000452f812914ba02bc5318333024904a652f8a650002278c170832f027204a4092413987920094576862a824b297c532800113c6298c00480890242048c50480e713fe005c2248a6708c6049200bc461024a299c20d8a21002e1aa2092c3750702337a069c951010a00a65328a610002278c4a8801f005231b453140298002278c4a8801f01060e1c01483b1065601442da8b8d06aa299452e88ad1802297a014c95101a6299400089e3003e297419e80510b6a2e34456802914bd04662e7805081a7034c28a883481a70d5400080830082126c1d480c306161cfc575826f07bd030e1d8843b061500d61748b75164d008e19980d114bd002653180890002278c012802314ca00d452e833907921f2411585c30012030a01ac02314ca298c044800113c6009404180d305ce0464530837300b60b242e2832b067e18f44a883a3006a2eac231868f14cd046606982e700462994531800113c6009408c8a6708c60ddc42b8951164e00d41a38b748233034c06882e7010604fc07dc5bf164e0e9420580591411034e0118a6514c6)))) (q (q (ReplayFast.packedGroup 6 0xd208ec11d13b504862ce84510ab2155c290852b107a108c1b48019024100562ac809f02fa05ac2ab860f0b3a1144040817305b60014290852b0892105c41e8014823b2864031825a802b047400a8121838e07ac121409f8a560b7404f8155024209340d681750b3a109427f8be68243155c2ac8121000215440b48143036603140de87fa82eb1144470416d8ff618143ba41698ab215443b3855903721d8a0aac2dd10c60554221859d09fe23b20aac5570ab2050c2a8812102d205b43fd871d02aa1d920b6c001027e06e40b681bd0ec210a43db845c82db00b43b14169902e00b43af4165804e11020b1c2ad055d058615a824f09de25620abc3eb0a8e07340e7867b090a0b620a7c4ef049e0e9a0a5cc57042d051e14787fb027f00b43aa413d98b206d209dc6890f19014602887fa82731c7c0dc871a826f062c3204129825220b2095c53d0ada15441794129899a211208dca41147a0cb452440e7837a1b8a070c4b9042d034e24c80d281b706a40884045851a011205fcb7b10be314a041c217006612e2022c173161e2cf407084cf0366036c08884cf09aa036c3d58045017e020c59e8763037a046c0eb833d1455038614c814302ae08e416240db8ad60604295804501ce0a6a022c56b0a4e1a4c59e84d5099e0bdc0b98a1101be31441ed812b036601142be8511024220d2022c56b0a4e2cf458782f709aa133c50880df02e631441ed812b030204a43d5869316ae02fc39d82cf12ca14540b580e101b611ec29887630366099c0dd8a35008a00e2095c299181d04a605f847d05f6020c0df4125863a254c19e833714d5046619283270032072a05fc4cf017d039e21383dd017902fe04180bf035209842fe8663163102fe34988248107020c0738693017e1f4a073c0bf0d2603040b986ce817f04643498b0f167a039c0418807037a04940004083817e020a092c229090e13d41548a9a8243121c5df82dc823715ac2938693167a06f40008797090e2edc0e481c7177e01dc03f80110032059413882dd030621e4194879d17fa01940fd40e78302030426a87a501ce0fa40b986d681cf04640738173099e1b62073c693167a06f40d48001176e28ca041c4cf0ad614ac26a83e114222cf404180e701bd046659e874a822f2394304410f822e043c0138205033e046208bc10f022e0fbc3d28205033e134408cc48f0fb9045e0878205033e064412e8c150c021a342b084c3060904460d2871a821f04440ba810e822326741f38161021e044401389868223043c0028571040a10cc0cf847f0cbd043e0878151021e0f9c0b080bc821f02f43ed842907de1e9417587d8821b183c04085990466145a083c7371262074c0e889d281f7273c49781d113a1039658e896e81af07344a340d593421242069c4ef036503466418368819f03943dd40cd8352098c0df816d0bfd00a614e802881932edc25f40178142005a05dc9830a9d02d61ad89928167142426e85968163093c25d85a5136627e2057c49b111212ea055cbb70f2e1692054c289044d023615c8870811314fc57f40878cda244c4104085833e0812041cb4908020a34083852b07c1001604180051335020e0418085000b020c27f8004810b055c0c0844b086a1de4295841d12520aec03f817511ad020e22584350b36167429584ff0a021074494816911ad01ce27f860f08a62b6a031c0c10fa9017e2678a0280b731dc386402789da009c23a847308d6007428b818100b6165c2ce85590d69016e0c084ed0986009c23a847308d6007428b824500b61514166878280b7133c03140278302009a028c6fb0093120423340278a7e13b4024805b00e213442f0802700a201cc40d4051875220e2013c04900b60144013405b80e205d434b4051999e3034021889f00bd009e29f807100921424238847709a2178424d84c3099e067c039831515ce009c2cb859d0a5e1564150828f0b62147402840278092130c2688ae700e2142423884770bc2126c267845d0a3a03d41f2805b033e151401385190c3d009e3e583ed004e0a840bc8782809301c426885e1093613b402485170a3e1e9403ec96102061242024c07108c2126c26885e11892142c27684c313860824024807d116501262b7821f171631942fa85c90b96173465b862d057e0224024841080fb081c0ba829e80e3133c036406f92b629d40e98a1a80db001c3f040638986016a02fc47508e20ea445f89de80b71ffc0c087fb0cce1e3202cca89146e074c4ba40518d8604343e0404b9316259a023c4f50e0d01162c48669058100e60d481a50e5d00d647e86de805f09e40cb402d837a0002015c041061e0ff462f402980c6084a013c6a7021e1ccc1988ae30b0e2b92012c97503a22a22011c79112e9007e2b6829905be05f40b5860f0b3a314c268838b1859003e12784ef05320ac445389250ab20adc0ac8163050500361a28b56801327644f781d3126d00060118951004a0cac00089e3003e00340078a5d0682298c04680510b7a18f4004837c801f003c5328025065600044f1802312a2007c006800914c20f241e6834b14c5003e012832b00462544006800914c20d241a18a63001e2972012c7a5004e298c006802514ba008c4a8833d097a2992013c02514ba008c6258950804b00044f1802312a2007c00682e714ee0c845318371072a) (q (ReplayFast.packedGroup 6 0x1a444340af80d21daa047c06916410236034818e811312443d24085837a097a03ec2fd0f4901ee0d381d880ef0ce43d2406b83a20002034c027170d018e1cb886a80bb0284491405b804e13e202bc6a70f3a162a013c205033e018a003c0270ab2001c2d840278aa21f8200fc5391676305c6694017899e13543d2801f002e01142648841051a2d2c08089a6803f132400f84d517be0b4c0228101188a142406a87a4803f2f7c02282cf188a14f42b684cf06b20c2c1eb8506802b0e6c02b81f11389003e3c98216800f00540018015004e00540b9800f003e130c03484d102a2001c0cf875d04a6322430f89191885007e05d8015802a007c0dc877300d5007e0428204802b181c27e85030aae081411b8b91053213bc1278c5312360582007c01f00ba003c04780150b2206dc1024015821e003c00f8bc7037223540478005002a1c9430f4015803e06e40b9800518ba017400f8bc7037223542af868b0cb200542218465073a145c2728892801f007c0028205033e016c00781b911aa262430f405d924a06e400f800500ee042442c805d017a08140cf8bf30d721dbc3ad867f032901de02d801f124a06e400280770a42150c087807d040a31740cf807b112501f621c883c80ef24940dc801f000a166c2cb82a100ee13fc07e4077840a317403b819f00f72fcc33f40778ae6183414a405d8872107c0658421077a0e4c1b4405b8246007e29f807b00ba043c03b801f098601444c1855f0d0a17e403e891900b501f608789830abe1a142fc83c680f712640034077886e022405d407388d21632038c1050501017e03884cf033e018c3f0404388a6302a005c9fd011a145a001c07300be000c0b1800a800713c412780430a2e000c274405f89e2093c02185170006017c14c807900cf2604574801100ce052a039c07718a6010e03d83b30086009c268807280f7000c02f849b0b5e12ea03bc0770006017c26780af16ce0bd203bc4d100ee13c41278003008608ec02f801f0532009c29f83b300f6041407c89b3097614340d785810912110203dc4d108ba130c28488dd00f901de001804304762da40a1406d936612ea021c003049e13c402f855a803f13440218299029e0a64021808f003e08e4036401f89a2050c14384cf008604b401382f5015e0ecc00f8c5300e712540f6401f8766010c574812c80070a64034801f00ee000c2cc8073099e0bd203bc077003f13c4127801f056a01ec5a2851680f70454013853f107a13c42b686f5003e01ec07d8b91097616bc074411582e614fc0b2883c81f7093c4aa85a480ef010c04782b309a213c41e2806d97862e4411f4069801e014626780fb056e156403684ed0ada14fc261813300a204d409c849716be1bbc5aa853b022a0f0403c807680a313442ac856d0a7e14e429b805104062b4408b84ff00d101460138559026613b409a807900a2142c598859700ee115a028c4d10ab2009c261842f0272126c29f8539033e01b43d8856d056e065c2f9826b13fa018c028413989da04cc2ac813500f201a209ac2b70ab202040f088a70bc904ce15c81591815045e0858b5b139503ee013806d027101de26184ed004e1344267807707620434229859b057216c414780fb0ff501de03684d1004e133c20484c3085e01dc034819f09362d7c08b806300a204cc2cc405189e625840284133854216ac0368027017a04ea08bcb55033e00cc0a382570b5a0a8408b8063920a018a08bc78d04b21c22034c07500ee01b42688027099e1ec420484c30cee001c0e281e7022e01a465081350e11045e3d88409022e19ea036c4d10266133c09f80bb09da009c26183cb186a01b40a48155036202cc28b827d0f4a05742f080f082bb01f40828281028f16c40a3415589da130c05d83cb186a01b40a48133099e04fc0138007093a27040aa852d01661ebc28b8adf00fa03bc0828795028d055629a8672826704fc05d84ed004e142c61a85e5101616642cb8457046610dc1db8b4308460a7c09982bb17920574654413f817615642a885b10fc102ee05d830700db130c26789a300d902ee276816f017610dc1db86e907f6309431940bb817613fc09f817d077505261dc82f8827f009c43a80bb09e6130c29485430aa213444e588dd033e2fbc02885e10a1201f205dc4c3178e133c05d813f1396067c5f787e0827f009c03d84ed0a5216642cb82b5164a0b540f0413989a2102203dc07b00fe0acc2808914824706cc102412187d21232010c3990b2a008208ecaa1093628c2083c4a31505040e22681c081f7127c243813e81d30ecc5e140c588020112055c5690921020e4d98082813f0cac28480171889022e1d88a7d11f1021600781b280d7158434285f9010a0972031c10f0ac5015e1cd805703ea287a01ac14b0ca1005622884531661000e00285590aa2027c2ab82c70a8603a407a80ff05b6040c0b9817d02d622a4307859d08a2020410c8015024215ec28b821b002e0d5419584d100d607bc0558003037203144c4819f0c3d000e49f85510ab2155c3fd8c1302da00d4031869f000606f4045812311ee2502045c93f137626fc4db892d135e05340458249070626f2001c003037a03ec4f089eb13ca27a44f381490706169a031c063020d01ae0d9806b186603143fd84f902da06f408e89cd02aa0a5c09c415580c6) (ReplayFast.packedGroup 6 0x1d62007c007000a132428a835f0f3a18444d98003002208c44fd82bd01fe2872003c555051604042b54005800e20040024007823613543d284cf000e00d445d830b013e2684092811b002e0a2c0808b0e800b005c007811b099e001432787d0800b046c00282350c9e02f2007c11b000a00d400780070ada007c277829d107e0f0c05e82b70aa2063414582a101f6037464b401f800a0f0c05e811b09aa1e94267802d0242044400283c3017a0642007c00f003e0422007c00f0f0602a400b400f899e007c00780270542150402185410041010e0ef86f0804f005c00f800f099e27f4279802700921bc2013c4cf003e15040078021989e17b200fc173000d003e01a878a801704242678788800f005c003803500a2007c00782b109ae0114075800a801f003c2b68021021e001c14f40218ada001401a8559000e014400f89fd001e2f1c14f8053186602bc150802103661e942ac864f05160c2c518842f01ae28aa010c7250a82307c358401f800e014401a800509aa04fc013805b003e27f45e3848f054204ec0678138803f001c007856d021e2d1c14f400f800e0144213800f09aa007c013400f8af6001c02882b70ab200d4002856d0f4a10bc01081b309ae15a400789fd178e165c15c805700860e34209830b020a019c034851500da20d2034c517013602aa033c00504aa239a021c0050085015e2bd8005086e010e5928134801f14240038559004200d402884d7085e1e94327830b001d008601a800700a2156459f84d680170adc01a856d0ad20512003c007002e046c02f8035000a13543d2842f0c9e0a2c587830b001602cc007c1010155002e26a864f00be0c2c1458b0f006a10bc3d280430016025c10880aa8017010c1c684d5001e00d421780a1008601d401084d50c9e017c185828b161e1e9415b84ef006a15b4055800b01de05142ca827706d2006413a8272801f0a2c587864f006a1354217805f0afe13543d282b709de0014220830b0042010c04180ab012e003a029c027010e040a021c559071a0adc040402d8e4a0642010c2510ab20e34461804310e1007e02d848e802f005c00f802d0aa2001443a84e30efe087200bc0170059007e01684d5005a138c016855100d2011401a89a1003e133c0338b370a12008402b812700a6183a02bc73112ed014e0d987a50ada014c08b805701261b9c1518540804300b40348067166e142400f84cf036601141118035134200841df83bd076e0674093801b00a6183a033c02d0aa201a402284cf0ad600d403389a1071a0014291808b021a15ec05183b7011d028e211883b011f03fc0934069805a01a459b808f0146005c29140a3800a00d401684cf061615a44d087a501160404248408f880200b2034c02d0802007c01684cf006a06cc18589a10f4a0084284850b0ad202ac23689b300020054073870680cf15442b6806901a1007e00f84d50059007e00f800509de00840168551071a022c0518495012e2bbc047850903b5007e00f802d0aa200d42b6812909aa03e4033401f805a1544267803511760edc21b87c5019623fc20f801f09b503e608a8a8c80cf00b4267830b0f4a04a407c85e100cd04a6277802d18a6145c12581da81f300b4267830b0f4a008407c89b3024b02ac07840f98b4a00b4106824b0a16076a010c02d0aa20e34267803501f205dc3da83bd076e04ac0088021166e2f7c22981250626142426a87a50132019e0558960804300b42a880f9000a057c3da81e3002e076c01088c10a4613bc1de80d1084215fc21c850b00cd021e0d5825d0bfa17dc3388bf5010d00b601a813f02520504016828f028e040c63b85f70c0611641508007121e01220a0c035121a121c003859880db12542ef4035898613240a04005800a046a001c299000613bc01a806c828f000c0a0c8fd004f009c3fb413f804e1fea09dc027086104e60138c628267009c1f94129804e1d5208dc0270fc10426013878c8207009c38f4071898e01c206cc3b70fb1035e1968a2c806b26cc309803481ab1b640608802814b236c07840819186010c0404091811a06d2031caa5153e103c5054005880a001426a80a50f322c3c3d282290a16024403180ff02ad0296284800589aa1e64264846d0f4a001458780ff188a2cdc048806308e2216c0ab40918122029417381291889024626a809101aa142459b40d581aa1544264842e81ab154406c87a501aa024428a8063047a035a048c6a501aa15442b6809101e2113408440938236024c51d832f147d024e19983391471018e3a9800581263114002858500c5024e28480638206024c09982750252018c6224133898a134c4d041038206024c20280f1093604cc195852481e303c41b087a48207101406ac0ff161d024e049855109c617ac43840938aa2024c106812302fe035420282d681ab001422781028127101406a857b0afe083c23a84e3012604942268090824b02044678c9a81ab10142b680d5026612d43528551065621a4226856d021200144d9858501e1035e092867b05b2120c34a832f01ad04ce26a87a4824715ec5274091803a3112034c0690121045e0348872812b01a404a411580d209b2017c069005d043e0348506821301a4112410580d2065a07ec06905a103ee03482ca81f301a441540e980d2070a06ac0690629032e03481408177))) (q (q (ReplayFast.packedGroup 6 0xcc04c81b4803b001c2778517003a0e644d981310419009601a8025001a0114573803100be1454277850900ca00541d7852b0752030c185873f027a20d2012c025004602944e6805f006e00d42778137023226cc4c885490b5e00c2012c023004a0322018c0ab00d9009e02a89ad1539009604080648047020c032401f800200940348022802b00540138007008a007c181807700ca020c0478a9d006218e4058401f85ee0056013805f006a0194006852b010601142878ae701561c8c01d873f003e1e840da8834801f01442d0808f106a23cc00780c9002a00fc37282a70e41009e01a80370086009c284851f008a2ab4006804d05ee2a8a021c0370a2a0114006809b16ba01545518013009a10b2013c04300ca020c0134043957a00dc04789b3000e145c27780d31032011a013c5f3176e060a006c0270086003402b8aac804f02cc03b802712d102ce5518c4b12e102c61818a9d072e0e54552817108c61fca021c303008625c2057c01f016d02ae055896b018e2a72055c167005e25a2054c09d014f02a40538027060625e2054c97b158a00bc56640a792fa010c5634099803201e4190805f0142026439f80f0814b00d45df40038006194a005c0030015028e001831a805700ac08d409f828a046a04ec00313f5025e0018882812b22c408d409380060a92047cb0f0235022e145811a810f159408d40838aaa046a040c553023501ee001878080eb000c15e406b80060b0a032c56b023501861fc811a80b7101c08d4053805a0c2a028c0030f05011608d84d500a201145554051800618a402d800100a2018403c8397021625bc0e88a8501da2692022c11b00a2018403c810b12de067c0228401062e0124029811d115d018608d84cf023601440228401115e09d419081010111016e08d80510992034c13e40518236133c51880db146201140288a8503a604044b7405182360114264824b0202046c022840101ca00040e280190d560102022c11b09922adc028805b008a25ba02dc05100620c9403c8ad880a32aac55b802f12de059c17b8aa0808b031c5ab8aa0805b100408d4011880a046a004c01f16ae0bc2001c11b051a046c267811b001213540b9805b000600b406d80450622314400889d8808b046c001803509aa0114080803d807a28aa001c11b006a016c26a817303662eec457827500062ebc05f801100a1002608d84d5006a016c0d4800900c206cc45782990006093c4b489b100d62a02030c11b03521354004805b061628aa004c11b09aa00d402282fb0012040401ec2fb128a01d46258cbd146100b601a80b08013046c01a84d5036609d400180bf0012022200bc07d0199004602d80d48013046c0228173001204042d084c9049e050c07e8017025a23cc3e340098236133c08d84c9023606cc57380450202016c28a8009106a018435580db00e9002608d81b315ce00140b5804508ee21b407b80eb020205cc2b285150a1220d402c800911020b7401e81e5070a029c0a6822d0022099413f8bff017200b459a4011836620d40f2805b038e0044355806500ea01ec00a81a901821c4203dc1b302e61ac403a4007800e046a03aca2d145601244a2406386460222023c0470e15016e062811a807300e40314041864a022201fc967152e00bc0638a9516ae2a4a01ec9671452074c53f403b81c6046a01cc5330092016a018c11b09920c9a00fc11b09aa046c2bf857b0c9e007c26780390ad614ac018803b061e0f6c5088275016a037a01cc11b0c9e133c00f85770ace00e40188117007500e608d84c9087e10ec2bb80450a720f4c07480ff0149007e01e811b007e007c21d800508aa0114327857b0992133c1e581b3008200e408d8a43149a00bc181894f000e292a020c4450fc500fe08d843b099e207201ec00509ce046c24580450c9e007c21d84270072064201dc3dd07c21894018803b00be07f42bf857b0a2a038201dc11b117a0f84312803b09aa046c2b5855301e600f201dc11b00760f841ee85770ace017c05d403b823600dc1ee857f0af6189445e8031007614a42a989c9007a2c2c041403d82360114078887d064d00ee1f083dd006218942bf857b0aee02540f4403789aa046a018c11b09aa046c3d0801300760f84018803709920c9201dc11b00821e8401d81230876007c1848245008a001432787e3007a11143c189210e9500f608d80450f061d845ce877a806f00fc01e803701e21454091406d92e22a8c0248aac80d307440834067837a09a202dcaaf141a103c554405180a227c201cc5410e4a00e444d86e680af009c4b54053954225bc0248aaa80a324dc02489f2809f036400f83de809b0cb43d2404986621e92021c3350f4900be19b87a4805b013c3d24027867e1e92010c4390fb1007e21b87d8801f003c24340178afe08e2007c23d005d001e581835f0f3a00c40808045000e06642d488da800f133c003800f09921454581835f0c220404022801f0f02005c389880f034e091c0cd8a22803f001c26485150c221e740088101038e007c07f85dc803f133c003800f0992145404e835f0f3a00440808045038e007c3fa871b0f4a2c0c3b181bd045e091c3c4401f800e003c264835f0f3a00440808045038e1e9417e87df009a007c2758b170cca17c43c1807b0dc9007e0de80ff0001005e401870d03aa) (ReplayFast.packedGroup 4 0x222000c00100fe028c04f400782020032001c05f000209d4006808300e2016c01688af064a02240758001001a09d404180710a2a034c2d081b30142001c0468091001e09ec051805d0052000a007c1c511e600a404b4007800217445af84a6800300d4006805b001e0004003805f002616840068015036609d427780950056005c00c8089151a145a00cc005001e125422d885f0a1201ac00e40178042003402f802b04a2010442f811f14fa04bc01c401580be0034029800f000e017c00988350a2a003404385a10112045419240138392071c03f849500321cfc0314007801a00b402d805f0616001c0228005002e0154009832500ea005200bc04500f22d9c1938015813a0052000c00d005a017c00780bd006a006c000801f000a1f2c01180171051008e02880850fbd007e05e87cb002e1d8a000c035003e000401186b70f95008e0de87de803f003c04b81c88037016c00640159526013454a400f8022003601b8015001a1454032852b006a2b9c011805f000e06cc0188b4f001d003601a8045006e0054006801b003e017c06d401b82162d5437780330132006a00fca33060601dc5168b571455005601b8014803b0004025801f0125005601a8025000e011400a804301362d741818077004d005602f803f011e007400a403f8216)) (q (ReplayFast.packedGroup 3 0x1cc2f48768801f027403a8037006a1f7c0088035078610ec03080af0012003c2388012801f00d4030800e8027001c02783e50f6602b400a80170002004a00bcacb159e103c509401582a6044a009c1330c8e1764009802f1592281445c89f6802725fc49e88b9127100460288761104620c427a8bf6801f002400080a6801b064c12e400181fe0002003c0f50001000e0458001800a0034008803500020284006805b00020ec4006805b000e000428a8509197a000c0168387007600f441a805911e601bc007801309c225b2009c04903a62a0a007c96903a62a02000c00d01d6003402d80070b4200b400083270076) (ReplayFast.packedGroup 2 0x80350fbd000600180010015000e02f80030002001427a80070ea1001600080050ff1001e153806680030004003807b001213d42a581a902b500260038001000a1f5a003c03700fa11f40d4800c80030014001809d006a003c03a802d0002001c0278037001202a41ce80510fbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23550 : (runProg 6 (evenMask 217) (s23550,get4 s23550 0) p23550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R (R (R (R Z4518 u38 38) u43 43) u102 102) u107 107)
  have u5 := (R (R (R (R Z4519 u38 38) u43 43) u102 102) u107 107)
  have u69 := (R (R (R (R Z4520 u38 38) u43 43) u102 102) u107 107)
  have u20 := (R (R (R (R (R Z5139 u38 38) u43 43) u84 84) u102 102) u107 107)
  have u26 := (R (R (R (R (R Z5364 u38 38) u43 43) u90 90) u102 102) u107 107)
  have u29 := (R (R (R (R (R Z5533 u38 38) u43 43) u93 93) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5721 u38 38) u43 43) u102 102) u107 107) u117 117)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s23550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5754 u43 43) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,(R Z7238 u28 28),Z1105,Z1105⟩,(R u76 Z2284 76),Z3570⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6128,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1391,(R Z7689 u28 28),Z1391,Z1391⟩,(R u57 (R u53 Z2518 53) 57),Z3854⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z6544 u28 28),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,(R Z1737 u38 38),(R u120 Z2860 120),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z6856,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R u7 Z1995 7),(R (R u126 Z3210 126) u128 128),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5800 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z7513,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2345,Z3632⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6240,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1553,(R Z7743 u28 28),Z1553,Z1553⟩,Z2630,Z3880⟩,⟨⟨Z652,Z6664,Z652,Z652⟩,(R (R Z1813 u67 67) u107 107),(R u121 Z2949 121),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6893,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,(R (R Z2053 u38 38) u56 56),Z3318,Z5646⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5956,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z7548,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2396 u102 102),Z3710⟩,⟨⟨(R u26 Z459 26),Z6368,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1603 u93 93),Z7771,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2665,Z4996⟩,⟨⟨Z696,Z6766,Z696,Z696⟩,Z1845,(R u126 (R u121 Z2997 121) 126),(R (R Z5443 u38 38) u102 102)⟩,⟨⟨Z956,(R Z6972 u28 28),Z956,Z956⟩,(R Z2131 u107 107),Z3373,Z5685⟩⟩,⟨⟨⟨Z287,Z6030,Z287,Z287⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z7591 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,Z2454,Z3778⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6452,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1663 1),Z7823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z5210⟩,⟨⟨(R u71 Z748 71),Z6832,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1866,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5474 u43 43) u107 107)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z7096,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,Z2186,Z3428,(R (R (R (R Z5723 u38 38) u43 43) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5766,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,(R Z7322 u28 28),Z1114,Z1114⟩,(R Z2289 u107 107),Z3589⟩,⟨⟨(R u7 Z338 7),Z6172,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,(R Z7696 u28 28),Z1427,Z1427⟩,(R Z2556 u117 117),Z3861⟩,⟨⟨Z599,(R Z6568 u28 28),Z599,Z599⟩,Z1758,(R u120 (R u116 Z2910 116) 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z6865,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2010 71),(R (R Z3232 u61 61) u64 64),(R (R Z5602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5806 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z7522 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u62 Z2351 62),Z3642⟩,⟨⟨(R u1 Z392 1),(R Z6256 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1566 29),(R Z7748 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 Z2642 116),Z3884⟩,⟨⟨(R u80 Z679 80),Z6708,(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2955 121),Z5297⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6897,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u120 Z2064 120),Z3323,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u56 56),Z7557,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2427 u43 43),Z3729⟩,⟨⟨(R u76 Z481 76),Z6392,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7779,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),Z6799,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1849,(R u57 Z3022 57),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6988,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2151,Z3384,Z5707⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6052,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z7596 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R (R Z2478 u16 16) u64 64),Z3789⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z6472,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1692 65),Z7843,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u53 Z2781 53) 62),Z5221⟩,⟨⟨(R u80 Z788 80),(R Z6840 u28 28),(R u80 Z788 80),(R u80 Z788 80)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u116 Z3117 116),(R (R Z5480 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z7100,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2253,Z3501,(R (R Z5730 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z7359 u28 28),Z1125,Z1125⟩,Z2313,Z3610⟩,⟨⟨(R u71 Z361 71),Z6192,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1461 29),Z7729,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R (R Z2584 u52 52) u58 58),Z3868⟩,⟨⟨(R Z621 u5 5),Z6584,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1762,(R u120 (R u116 Z2917 116) 120),Z5271⟩,⟨⟨(R u65 Z847 65),Z6884,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2018 71),Z3254,Z5610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5822,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z7526 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u62 Z2364 62),Z3651⟩,⟨⟨(R u65 Z421 65),Z6272,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1586,(R Z7754 u28 28),Z1586,Z1586⟩,(R u116 Z2647 116),Z4931⟩,⟨⟨Z683,Z6734,Z683,Z683⟩,Z1822,(R u121 Z2959 121),Z5305⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6949 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2078 u102 102),Z3333,(R (R Z5663 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5992 u28 28),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u120 Z1224 120),(R Z7568 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2441,Z3756⟩,⟨⟨(R Z514 u12 12),(R Z6410 u28 28),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,Z7793,Z1637,Z1637⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),(R Z6808 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u116 Z1854 116),(R u121 Z3045 121),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R u20 Z976 20),Z7057,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2164,Z3390,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6068,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z7614,Z1373,Z1373⟩,(R u80 Z2489 80),Z3806⟩,⟨⟨(R u76 Z582 76),(R Z6496 u28 28),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u65 Z1700 65),(R u126 Z2816 126),Z5241⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z6844 u28 28),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,Z1977,(R u62 Z3191 62),Z5489⟩,⟨⟨Z1077,(R Z7129 u28 28),Z1077,Z1077⟩,(R (R Z2264 u12 12) u43 43),Z3515,(R (R Z5736 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5794 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z7497,Z1129,Z1129⟩,Z2334,Z3615⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6212,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u126 Z1541 126),(R Z7738 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2599 116),Z3876⟩,⟨⟨(R Z647 u69 69),Z6636,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1787 u43 43),(R u57 Z2939 57),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),Z6889,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2023 71),(R Z3259 u128 128),(R (R Z5623 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z7539,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2384 126),Z3690⟩,⟨⟨(R u65 Z430 65),Z6352,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1598,(R Z7762 u28 28),Z1598,Z1598⟩,Z2655,Z4960⟩,⟨⟨(R u80 Z689 80),Z6739,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1829,(R u121 Z2963 121),Z5435⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6961 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 Z2117 121),Z3353,(R (R Z5673 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6012,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 Z1277 121),Z7584,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2450 u107 107),Z3762⟩,⟨⟨(R Z519 u43 43),Z6428,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u80 Z1646 80),Z7812,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u53 Z2722 53),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6814,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u116 Z1858 116),(R u121 Z3057 121),(R (R Z5464 u43 43) u107 107)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z7085 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,Z2177,Z3422,(R (R (R (R Z5717 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6092,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1385,(R Z7647 u28 28),Z1385,Z1385⟩,(R Z2501 u128 128),Z3825⟩,⟨⟨(R u76 Z586 76),Z6516,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1706,Z2842,(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R u80 Z799 80),Z6849,(R u80 Z799 80),(R u80 Z799 80)⟩,(R u7 Z1987 7),(R u126 Z3199 126),Z5588⟩,⟨⟨(R Z1098 u30 30),Z7141,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2280,Z3564,(R (R Z5742 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5755 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z7254 u28 28),Z1108,Z1108⟩,(R u76 Z2286 76),Z3572⟩,⟨⟨Z334,Z6136,Z334,Z334⟩,⟨Z1392,(R Z7690 u28 28),Z1392,Z1392⟩,(R u121 Z2541 121),Z3858⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z6548 u28 28),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,Z1740,Z2869,(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u80 Z804 80),Z6858,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u7 Z1996 7),Z3211,(R (R (R (R Z5599 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5801 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z7514,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2346,Z3633⟩,⟨⟨(R u71 Z370 71),Z6244,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u29 Z1554 29),(R Z7744 u28 28),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2632,Z3881⟩,⟨⟨Z657,Z6672,Z657,Z657⟩,(R Z1814 u67 67),(R u121 Z2951 121),Z5287⟩,⟨⟨(R u26 Z869 26),Z6894,(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R Z2054 u38 38) u56 56),Z3319,(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨Z87,Z5960,Z87,Z87⟩,⟨Z1177,Z7549,Z1177,Z1177⟩,Z2401,Z3713⟩,⟨⟨(R Z462 u12 12),Z6376,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1604,Z7772,Z1604,Z1604⟩,(R u120 (R u116 Z2693 116) 120),Z5000⟩,⟨⟨Z703,(R Z6769 u28 28),Z703,Z703⟩,Z1846,Z3018,(R (R Z5445 u43 43) u107 107)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6978,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2136,Z3375,Z5686⟩⟩,⟨⟨⟨Z290,Z6032,Z290,Z290⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7592 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2459,Z3780⟩,⟨⟨(R u76 Z574 76),(R Z6456 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1666 1),Z7827,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),Z6834,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1871,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5475 u43 43) u107 107)⟩,⟨⟨Z1050,(R Z7097 u28 28),Z1050,Z1050⟩,Z2187,Z3430,(R (R (R (R Z5724 u38 38) u43 43) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5767,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z7354 u28 28),Z1118,Z1118⟩,Z2295,Z3591⟩,⟨⟨(R u7 Z340 7),Z6180,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),Z7705,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2560,Z3863⟩,⟨⟨Z606,Z6572,Z606,Z606⟩,(R Z1759 u102 102),(R u120 (R u116 Z2911 116) 120),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),Z6874,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2012 71),(R (R Z3233 u61 61) u64 64),(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5809 u43 43) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z7523 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u62 Z2354 62),Z3644⟩,⟨⟨(R u1 Z398 1),Z6260,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,(R Z7749 u28 28),Z1578,Z1578⟩,(R u116 Z2643 116),Z3885⟩,⟨⟨(R u80 Z680 80),Z6713,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1818,(R u121 Z2956 121),Z5298⟩,⟨⟨(R u26 Z882 26),Z6898,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u120 Z2073 120),Z3324,(R (R Z5657 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5980,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1212 120),Z7558,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2430,Z3732⟩,⟨⟨Z484,Z6400,Z484,Z484⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7783,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u7 Z720 7),Z6801,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 Z1850 116),(R u57 Z3029 57),(R (R (R (R Z5455 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R Z969 u67 67),(R Z6997 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2157 u58 58),Z3385,(R (R (R (R Z5708 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6056,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1368,Z7605,Z1368,Z1368⟩,(R u80 Z2484 80),Z3792⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z6476,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,(R u65 Z1694 65),(R u62 Z2790 62),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z6841 u28 28),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z3120 u128 128),Z5483⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z7106,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,Z2254,Z3503,(R (R Z5731 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,Z7366,Z1126,Z1126⟩,Z2322,Z3611⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6196 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z7733 u28 28),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R Z2585 u58 58),Z3873⟩,⟨⟨Z629,Z6592,Z629,Z629⟩,(R Z1763 u102 102),(R u120 Z2920 120),Z5272⟩,⟨⟨(R u65 Z849 65),Z6885,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),Z3256,Z5615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z7527 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2367 62),Z3663⟩,⟨⟨(R u65 Z422 65),Z6276,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1588,(R Z7755 u28 28),Z1588,Z1588⟩,(R u116 Z2648 116),Z4935⟩,⟨⟨Z684,Z6735,Z684,Z684⟩,Z1823,(R u121 Z2960 121),Z5306⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6950,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2083,Z3339,Z5666⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5996,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u120 Z1228 120),(R Z7578 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2443,Z3757⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6412 u28 28),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u80 Z1638 80),Z7798,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 Z2706 116),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6810,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1855,(R u121 Z3046 121),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R u20 Z982 20),Z7082,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2167,Z3412,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z6076,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1375,Z7623,Z1375,Z1375⟩,(R u80 Z2493 80),Z3821⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6500,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,(R u65 Z1701 65),Z2825,Z5242⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z6845 u28 28),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R u7 Z1981 7),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5494⟩,⟨⟨Z1079,(R Z7130 u28 28),Z1079,Z1079⟩,(R (R Z2265 u12 12) u43 43),Z3531,(R (R Z5737 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5795 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),(R Z7502 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2336,Z3616⟩,⟨⟨(R u71 Z366 71),Z6216,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R Z7740 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2602 116),Z3877⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6644,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1788,(R u57 Z2940 57),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u65 Z856 65),Z6890,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2024,(R Z3260 u128 128),Z5627⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),Z7541,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2386 126),Z3691⟩,⟨⟨(R u65 Z431 65),Z6356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1600 u93 93),(R Z7763 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2656,Z4989⟩,⟨⟨(R u80 Z692 80),(R Z6754 u28 28),(R u80 Z692 80),(R u80 Z692 80)⟩,Z1831,(R u121 Z2964 121),Z5436⟩,⟨⟨Z917,Z6962,Z917,Z917⟩,(R u121 Z2119 121),Z3355,(R (R Z5678 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6016,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7588 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2451,Z3763⟩,⟨⟨(R u76 Z522 76),Z6432,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u80 Z1649 80),Z7814,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u53 Z2723 53),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z6819 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 Z1860 116),(R u121 Z3059 121),Z5467⟩,⟨⟨Z1023,Z7088,Z1023,Z1023⟩,Z2180,Z3424,(R (R (R (R Z5718 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6100,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z7648 u28 28),Z1388,Z1388⟩,Z2507,Z3830⟩,⟨⟨(R u76 Z587 76),Z6524,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1712,(R Z2850 u56 56),Z5256⟩,⟨⟨(R u80 Z800 80),Z6851,(R u80 Z800 80),(R u80 Z800 80)⟩,(R u7 Z1990 7),(R u126 Z3207 126),(R (R Z5589 u43 43) u107 107)⟩,⟨⟨(R Z1101 u30 30),(R Z7205 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u76 Z2281 76),Z3566,(R (R Z5745 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5759 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1110,Z7258,Z1110,Z1110⟩,(R u76 Z2287 76),Z3575⟩,⟨⟨(R u7 Z335 7),Z6148,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z7692 u28 28),Z1393,Z1393⟩,(R u121 Z2542 121),Z3859⟩,⟨⟨(R u76 Z592 76),(R Z6552 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1746,(R Z2877 u117 117),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u80 Z808 80),Z6859,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u7 Z1997 7),Z3229,(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5802 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z7515,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2347,Z3635⟩,⟨⟨Z387,Z6248,Z387,Z387⟩,⟨(R u29 Z1557 29),(R Z7745 u28 28),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2634 u52 52),Z3882⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z6680,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2953 121),Z5292⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6895,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R Z2055 u56 56),Z3321,(R (R (R (R Z5654 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z7553,Z1182,Z1182⟩,Z2404,Z3715⟩,⟨⟨(R u76 Z470 76),Z6380,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1605 u93 93),Z7777,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u116 Z2694 116),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z705,(R Z6796 u28 28),Z705,Z705⟩,(R u116 Z1847 116),(R u57 Z3019 57),Z5449⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6982 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2143,Z3380,Z5692⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6040,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1341,(R Z7593 u28 28),Z1341,Z1341⟩,(R Z2475 u64 64),Z3783⟩,⟨⟨(R u76 Z576 76),Z6460,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1672 1),Z7829,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2772,(R (R Z5213 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),Z6835,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1893 u5 5) u38 38),(R u116 Z3105 116),(R (R Z5476 u43 43) u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z7098,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2188,Z3441,(R (R Z5725 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1123,(R Z7355 u28 28),Z1123,Z1123⟩,Z2304,Z3596⟩,⟨⟨(R u7 Z341 7),Z6184,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),Z7708,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2581 u52 52) u58 58),Z3864⟩,⟨⟨(R u29 Z609 29),Z6576,(R u29 Z609 29),(R u29 Z609 29)⟩,(R Z1760 u102 102),(R u120 Z2914 120),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6878,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2013 71),(R (R Z3234 u61 61) u64 64),(R (R Z5606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5810 u43 43) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z7524 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u62 Z2358 62),Z3645⟩,⟨⟨(R u65 Z415 65),Z6264,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1584,(R Z7750 u28 28),Z1584,Z1584⟩,(R u116 Z2645 116),Z3886⟩,⟨⟨(R u80 Z681 80),Z6718,(R u80 Z681 80),(R u80 Z681 80)⟩,Z1819,(R u121 Z2957 121),Z5301⟩,⟨⟨Z897,Z6900,Z897,Z897⟩,(R u120 Z2075 120),Z3326,(R (R Z5658 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z5984,Z141,Z141⟩,⟨(R u120 Z1217 120),Z7561,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2435,Z3753⟩,⟨⟨(R Z491 u90 90),Z6404,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z7787,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u116 Z2700 116),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),Z6802,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1851,(R u57 Z3031 57),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u20 Z971 20),Z7031,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2159 u58 58),Z3386,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6060,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1369,Z7608,Z1369,Z1369⟩,Z2485,Z3801⟩,⟨⟨(R u76 Z580 76),Z6484,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u65 Z1695 65),(R u126 (R u120 Z2809 120) 126),Z5239⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z6842 u28 28),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R u126 (R u121 Z3151 121) 126),Z5487⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z7107,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2256,Z3505,(R (R Z5732 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5790 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R Z7491 u28 28),Z1127,Z1127⟩,Z2323,Z3613⟩,⟨⟨(R u71 Z363 71),Z6200,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z7734 u28 28),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,(R u116 Z2589 116),Z3874⟩,⟨⟨Z632,Z6600,Z632,Z632⟩,(R Z1764 u102 102),(R u120 (R u116 Z2923 116) 120),Z5275⟩,⟨⟨(R u65 Z851 65),Z6887,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2021 71),Z3257,(R (R Z5617 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z7528 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2377 126),Z3665⟩,⟨⟨(R u65 Z424 65),Z6284,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1589,(R Z7758 u28 28),Z1589,Z1589⟩,(R u116 Z2649 116),Z4953⟩,⟨⟨Z686,Z6737,Z686,Z686⟩,Z1825,(R u121 Z2961 121),Z5312⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6955,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u57 Z2089 57),Z3351,Z5670⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6004,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1229 u84 84),Z7580,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2448 u107 107),Z3759⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z6416,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u80 Z1640 80),Z7799,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6811,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u116 Z1856 116),(R u121 Z3048 121),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z7083,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,Z2171,Z3413,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6080,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z7633 u28 28),Z1376,Z1376⟩,(R u80 Z2495 80),Z3823⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z6508,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,(R u65 Z1703 65),(R u53 Z2836 53),Z5245⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z6847 u28 28),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,(R u7 Z1984 7),(R u126 Z3197 126),Z5497⟩,⟨⟨Z1082,(R Z7133 u28 28),Z1082,Z1082⟩,(R (R Z2266 u12 12) u43 43),Z3550,(R (R Z5738 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5796 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z7508,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2342,Z3619⟩,⟨⟨(R u71 Z367 71),Z6224,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R Z7741 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2611,Z3878⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6652,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R Z1790 u43 43),(R u57 Z2945 57),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨Z859,(R Z6891 u28 28),Z859,Z859⟩,Z2030,(R Z3261 u128 128),Z5631⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5846,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z7542,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2390 126),Z3696⟩,⟨⟨Z436,Z6360,Z436,Z436⟩,⟨(R Z1601 u93 93),(R Z7765 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2658,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u80 Z693 80),Z6755,(R u80 Z693 80),(R u80 Z693 80)⟩,Z1833,(R u126 (R u121 Z2992 121) 126),Z5438⟩,⟨⟨(R u20 Z926 20),Z6964,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u121 Z2126 121),Z3359,(R (R Z5679 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6020,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z7589 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2452 u107 107),Z3775⟩,⟨⟨(R u76 Z525 76),Z6440,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1654 u128 128),Z7818,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u53 Z2729 53),Z5034⟩,⟨⟨(R u71 Z745 71),(R Z6829 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u116 Z1861 116),Z3071,Z5468⟩,⟨⟨(R u53 Z1030 53),Z7091,(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2183,Z3425,(R (R (R (R Z5719 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6120,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z7649 u28 28),Z1389,Z1389⟩,(R u57 Z2509 57),Z3833⟩,⟨⟨(R u76 Z588 76),Z6532,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1726,(R u120 Z2856 120),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z6852,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,(R u7 Z1992 7),(R u126 Z3208 126),Z5591⟩,⟨⟨Z1103,Z7209,Z1103,Z1103⟩,Z2282,Z3568,(R (R Z5746 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5760 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z7261,Z1113,Z1113⟩,(R u76 Z2288 76),Z3579⟩,⟨⟨(R u7 Z337 7),Z6168,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1426 76),(R Z7693 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2548 121),Z3860⟩,⟨⟨(R u76 Z596 76),(R Z6560 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1752,(R u120 (R u116 Z2905 116) 120),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z811,Z6864,Z811,Z811⟩,(R u71 Z2007 71),Z3231,(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5805 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z7518,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2348,Z3641⟩,⟨⟨(R u1 Z389 1),Z6252,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R Z7747 u28 28),Z1560,Z1560⟩,(R Z2635 u52 52),Z3883⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6688,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2954 121),Z5296⟩,⟨⟨(R u20 Z877 20),Z6896,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u120 Z2062 120),Z3322,(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1193 20),Z7554,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2423 u43 43),Z3725⟩,⟨⟨(R u76 Z479 76),Z6384,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1606,Z7778,Z1606,Z1606⟩,(R u116 Z2695 116),(R (R (R (R Z5003 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6798,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1848,(R u57 Z3020 57),Z5452⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6983,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2145,Z3382,Z5696⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6048,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1358,(R Z7594 u28 28),Z1358,Z1358⟩,(R (R Z2477 u16 16) u64 64),Z3787⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z6468,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u65 Z1689 65),Z7834,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u53 Z2777 53) 62),Z5216⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z6839 u28 28),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,(R (R Z1919 u69 69) u102 102),(R u116 Z3106 116),(R (R Z5479 u43 43) u107 107)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7099,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2242,Z3454,(R (R Z5726 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R Z7358 u28 28),Z1124,Z1124⟩,Z2310,Z3609⟩,⟨⟨(R u7 Z344 7),Z6188,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7714,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2582 u52 52) u58 58),Z3866⟩,⟨⟨(R u29 Z615 29),Z6580,(R u29 Z615 29),(R u29 Z615 29)⟩,(R Z1761 u102 102),(R u120 (R u116 Z2916 116) 120),Z5270⟩,⟨⟨(R u65 Z845 65),Z6880,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2016 71),(R (R Z3235 u61 61) u64 64),(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5816 u43 43) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R Z7525 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u62 Z2360 62),Z3647⟩,⟨⟨(R u65 Z418 65),Z6268,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1585,(R Z7751 u28 28),Z1585,Z1585⟩,(R u116 Z2646 116),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u80 Z682 80),Z6732,(R u80 Z682 80),(R u80 Z682 80)⟩,Z1820,(R u121 Z2958 121),Z5302⟩,⟨⟨Z909,Z6904,Z909,Z909⟩,(R u120 Z2076 120),Z3328,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5988,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u120 Z1223 120),Z7563,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2437,Z3754⟩,⟨⟨Z493,Z6408,Z493,Z493⟩,⟨(R u80 Z1635 80),Z7791,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u7 Z723 7),Z6803,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 Z1852 116),(R u57 Z3033 57),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u20 Z973 20),Z7055,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2161 u58 58),Z3388,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z6064 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,Z7613,Z1372,Z1372⟩,(R u80 Z2487 80),Z3803⟩,⟨⟨(R u76 Z581 76),Z6492,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u65 Z1698 65),(R u126 (R u120 Z2813 120) 126),Z5240⟩,⟨⟨(R u80 Z794 80),(R Z6843 u28 28),(R u80 Z794 80),(R u80 Z794 80)⟩,(R (R Z1923 u69 69) u117 117),(R u126 (R u121 Z3156 121) 126),Z5488⟩,⟨⟨Z1076,(R Z7118 u28 28),Z1076,Z1076⟩,Z2259,Z3512,(R (R Z5733 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5791 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z7494,Z1128,Z1128⟩,Z2325,Z3614⟩,⟨⟨(R u71 Z364 71),Z6208,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z7737 u28 28),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,(R u116 Z2590 116),Z3875⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6632,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1765,(R (R u120 Z2928 120) u128 128),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R u65 Z853 65),Z6888,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2022 71),(R Z3258 u128 128),(R (R Z5618 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z7530 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2380 126),Z3689⟩,⟨⟨(R u65 Z428 65),Z6292,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1597,(R Z7759 u28 28),Z1597,Z1597⟩,Z2651,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z687,(R Z6738 u28 28),Z687,Z687⟩,Z1827,(R u121 Z2962 121),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),Z6960,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2115 121),Z3352,Z5671⟩⟩,⟨⟨⟨Z247,Z6008,Z247,Z247⟩,⟨(R u121 Z1276 121),Z7581,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2449 u107 107),Z3760⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z6424,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1643,Z7808,Z1643,Z1643⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6813,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1857,(R u121 Z3055 121),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z7084,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,Z2173,Z3415,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6084,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,Z7639,Z1384,Z1384⟩,(R u80 Z2498 80),Z3824⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6512,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,(R u65 Z1704 65),(R u53 Z2838 53),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u80 Z798 80),Z6848,(R u80 Z798 80),(R u80 Z798 80)⟩,(R u7 Z1986 7),(R u126 Z3198 126),Z5502⟩,⟨⟨Z1088,Z7138,Z1088,Z1088⟩,(R (R Z2267 u12 12) u43 43),Z3563,(R (R Z5741 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5797 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z7512 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2344,Z3620⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6232,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7742 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2613,Z3879⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6656,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R Z1791 u43 43),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z864,Z6892,Z864,Z864⟩,(R Z2052 u38 38),Z3317,Z5636⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5852,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),Z7547,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2393 126),Z3708⟩,⟨⟨Z440,(R Z6364 u28 28),Z440,Z440⟩,⟨(R Z1602 u93 93),Z7769,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2659,Z4995⟩,⟨⟨Z695,Z6757,Z695,Z695⟩,Z1836,(R u126 (R u121 Z2996 121) 126),Z5442⟩,⟨⟨Z943,Z6970,Z943,Z943⟩,(R u121 Z2128 121),Z3372,Z5680⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z6028,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z7590 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R Z2453 u107 107),Z3776⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6448,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1659,Z7820,Z1659,Z1659⟩,(R u53 Z2731 53),Z5045⟩,⟨⟨(R u71 Z746 71),Z6831,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 Z1863 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5473 u43 43) u107 107)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),Z7094,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2185,Z3427,(R (R (R (R Z5720 u38 38) u43 43) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6124,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R Z7688 u28 28),Z1390,Z1390⟩,(R u57 (R u53 Z2512 53) 57),Z3835⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z6536 u28 28),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,(R Z1734 u38 38),(R u120 Z2859 120),(R (R (R (R Z5259 u38 38) u43 43) u102 102) u107 107)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z6853,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R u7 Z1993 7),(R u126 Z3209 126),Z5596⟩,⟨⟨Z1104,(R Z7217 u28 28),Z1104,Z1104⟩,(R u76 Z2283 76),Z3569,(R (R Z5752 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23550 ok23550)
