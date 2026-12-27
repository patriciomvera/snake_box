import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432870411) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 1053965465221333044) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 7453178234893030866952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1720444884563509310) (lf 7453277330577507614758) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 109960827576452) (lf 9328836692) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460010125) (lf 8634085135074296856634) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 5682263784414951669772) (lf 123709085573325) (lf 123709085573325)) (lf 3522845)) (node (node (lf 1543675923) (lf 128656283090968) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 125358016462924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338129) (lf 6125057704176870785044) (lf 6510338129) (lf 6510338129)) (lf 3359063)) (node (node (lf 18143888236565) (lf 8264961094718503436332) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 1103472078591655956) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906726093) (lf 792718200034033690) (lf 15906726093) (lf 15906726093)) (lf 774704906874748956))) (node (node (node (lf 1597573) (lf 125356808953914) (lf 1597573) (lf 1597573)) (node (lf 3288653833) (lf 918844287360794678) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 7305649318299359805448) (lf 1679437) (lf 1679437)) (node (lf 17249067201) (lf 8191264187117543702566) (lf 17249067201) (lf 17249067201))) (node (node (lf 81000834017446539126980612) (lf 125359359058016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1117004870659440704) (lf 7449468967) (lf 7449468967)) (node (lf 5704818709) (lf 7453160222693544607756) (lf 5704818709) (lf 5704818709)) (lf 3440941)) (node (node (lf 46732801155093) (lf 1026915283509805084) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629418) (lf 15435743316) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140752589619408) (lf 7969786154746709934100) (lf 140752589619408) (lf 140752589619408)) (lf 3539307)) (node (node (lf 846763051944411276) (lf 918828887621337132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 134702523777060) (lf 5033730115) (lf 5033730115)) (node (lf 1144045712696983758) (lf 8781505947684724785178) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 85771235803164))) (node (node (node (lf 1409392645) (lf 1008911878707740736) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 136351656345654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 828755799051681800) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 7453340386469849055280) (lf 3178761) (lf 3178761))) (node (node (lf 253963) (lf 139653412798475) (lf 253963) (lf 253963)) (node (lf 12886352016) (lf 112163608494156) (lf 12886352016) (lf 12886352016)) (node (lf 136354476007624) (lf 7453250294686092181516) (lf 136354476007624) (lf 136354476007624)) (lf 3473723)) (node (node (lf 84023517546408279848181766) (lf 8265006121918684200988) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 139654620758100) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 8781559987581718446100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 85771235328007)) (node (node (lf 12819095703) (lf 1144050656337707052) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 828739306377019400) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859763) (lf 111063023042592) (lf 1859763) (lf 1859763)) (lf 94567060373548))) (node (node (node (lf 73735) (lf 13422911574) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 1008916280176803898) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 909828288926007304) (lf 14027448523) (lf 14027448523)) (node (lf 3326223) (lf 8781560010671462629438) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 13422198808) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 15302459478) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696349) (lf 828744804740546580) (lf 696349) (lf 696349)) (lf 3342661)) (node (node (lf 48930482233353) (lf 136349911515164) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691405495) (lf 136355147202666) (lf 106115691405495) (lf 106115691405495)) (node (lf 1630363545429098570) (lf 7453250300183650320406) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 105562444922904)) (node (node (lf 2885984291) (lf 15302459444) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 675614713043927048) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153058410315284696) (lf 7453250307880231714852) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13422911540)))) (node (node (node (node (lf 548869) (lf 100064886947894) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 128658296356916) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 101164196823048) (lf 1663051) (lf 1663051)) (node (lf 141304358887615) (lf 882806693175001126) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 352267) (lf 15436144724) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 136354878406714) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 6272559594774731063308) (lf 123709085556881) (lf 123709085556881)) (lf 3277089)) (node (node (lf 10403094675) (lf 136353132675096) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 1144026463994544204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 7305649324896429572116) (lf 53332689952801) (lf 53332689952801)) (lf 3277145)) (node (node (lf 1946378253) (lf 1116994973712465964) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389105) (lf 1103496267847827476) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906480301) (lf 7453223280784909303834) (lf 15906480301) (lf 15906480301)) (lf 85771235524636))) (node (node (node (lf 1204363) (lf 136351924568071) (lf 1204363) (lf 1204363)) (node (lf 401445) (lf 125357748830262) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 8781388844198808289288) (lf 42336231399437) (lf 42336231399437)) (node (lf 1157564758855778496) (lf 7305703380186586021930) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 95118293049477) (lf 136354475335776) (lf 95118293049477) (lf 95118293049477)) (node (lf 401455) (lf 1053947873035190336) (lf 401455) (lf 401455)) (node (lf 48934106488855) (lf 7453178237092054122508) (lf 48934106488855) (lf 48934106488855)) (lf 3391797)) (node (node (lf 85771907383428) (lf 125354794975260) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 1053965465221333076) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 909828289731313684) (lf 15369789635) (lf 15369789635)) (lf 3457393)) (node (node (lf 2214846487) (lf 1008900880974118956) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 134702523875376) (lf 14161584323) (lf 14161584323)) (node (lf 663601) (lf 8191264180520473935898) (lf 663601) (lf 663601)) (lf 126454306406411))) (node (node (node (lf 4630683653) (lf 126456723234880) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 8634085132875273601078) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062963875027648652) (lf 8191120055436793167880) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3326217) (lf 7969903263730184568880) (lf 3326217) (lf 3326217))) (node (node (lf 81605370723245044590002182) (lf 139654620831870) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 126457529040972) (lf 3959857203) (lf 3959857203)) (node (lf 14967005387) (lf 7453277316283856453644) (lf 14967005387) (lf 14967005387)) (lf 3277119)) (node (node (lf 100065692762246) (lf 125357748617244) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684992669) (lf 16644882518) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 747680004065984534) (lf 127008828350631) (lf 127008828350631)) (lf 85763786211339)) (node (node (lf 35736342732825) (lf 136351656099892) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 5682263782215928414216) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007269) (lf 936859778536783904) (lf 2007269) (lf 2007269)) (lf 125355869429804))) (node (node (node (lf 1122439) (lf 15436677255) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1144024268998164538) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7305766411889671651336) (lf 13893198023) (lf 13893198023)) (lf 3326229)) (node (node (lf 2214731785) (lf 136351656099864) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 139651399532630) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 7969669061156398088212) (lf 69825364418639) (lf 69825364418639)) (lf 3260743)) (node (node (lf 10404224882845128286218) (lf 8634085118581622439964) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 140200686117047) (lf 1103464381204840456) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407546245323) (lf 909828289865531414) (lf 131407546245323) (lf 131407546245323)) (lf 112159246352408)) (node (node (lf 12013838499) (lf 139651399532596) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 6493929528659879837704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153058410180837560) (lf 7453277329477995986980) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9328820276)))) (node (node (node (node (lf 286739) (lf 136351656796214) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 900822192269770806) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 936823494652723208) (lf 13893214411) (lf 13893214411)) (node (lf 140203773386943) (lf 972878685722574886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1400971) (lf 16643686411) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 109964048367680) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 7231790286609372577804) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309863)) (node (node (lf 12013723795) (lf 16643702808) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1035951073288519756) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179345) (lf 828753600833699860) (lf 123710025179345) (lf 123710025179345)) (lf 3342687)) (node (node (lf 10477894764999764770828) (lf 918844286689706028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 1103473178237517846) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203773485287) (lf 7305676349792728727578) (lf 140203773485287) (lf 140203773485287)) (lf 864776894657298443))) (node (node (node (lf 1597587) (lf 109964048785472) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1144024268729729078) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 7010510420318724866056) (lf 5167947789) (lf 5167947789)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 128658162409578) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 1035951072483213376) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348821) (lf 909804095509102604) (lf 53332287348821) (lf 53332287348821)) (lf 3522869)) (node (node (lf 85771907383428) (lf 900819991501651996) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 128658162139220) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1071957876316946452) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 4228112411) (lf 1144008871808499756) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 134704134553680) (lf 15235342531) (lf 15235342531)) (node (lf 2023669) (lf 909817289648668704) (lf 2023669) (lf 2023669)) (lf 136349911932956))) (node (node (node (lf 11074084997) (lf 112163608428555) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204810) (lf 1144050657008795702) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6376005711) (lf 7305703361494888349704) (lf 6376005711) (lf 6376005711)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685))) (node (node (lf 1695889) (lf 109961631989784) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 13422477396) (lf 12282388627) (lf 12282388627)) (node (lf 14899888330) (lf 8781505939988143390732) (lf 14899888330) (lf 14899888330)) (lf 3408193)) (node (node (lf 13745439023113) (lf 918820091528314908) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 1144039664711090272) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365720846534) (lf 6125057705276382412822) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9060122648)) (node (node (lf 35736342700049) (lf 136351924568116) (lf 35736342700049) (lf 35736342700049)) (node (lf 1026930679425286276) (lf 6272559592575707807752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114800375) (lf 6494001601647080685604) (lf 17114800375) (lf 17114800375)) (lf 136350985707564))) (node (node (node (lf 1122313) (lf 1008918473160097803) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1008908577555513402) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 5436088337) (lf 136351924568088) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 16644866248) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603743) (lf 7453178241490100633620) (lf 17114603743) (lf 17114603743)) (lf 3260747)) (node (node (lf 10671595675) (lf 136354878160924) (lf 10671595675) (lf 10671595675)) (node (lf 140200551833759) (lf 134702523547656) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407411765419) (lf 7453376400973216923670) (lf 131407411765419) (lf 131407411765419)) (lf 9328820248)) (node (node (lf 15235080355) (lf 123151745450036) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 7674521149379438624776) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007277) (lf 1071957877390688292) (lf 2007277) (lf 2007277)) (lf 15301246987)))) (node (node (node (node (lf 1106053) (lf 102263641767994) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 900825490804703286) (lf 126456052375686) (lf 126456052375686)) (node (lf 13893198019) (lf 6272631650169745866760) (lf 13893198019) (lf 13893198019)) (node (lf 1153061708313116862) (lf 7453367402570055188518) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 42333143932933) (lf 123154362794070) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 136352865189952) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7969660049559096819724) (lf 1728707) (lf 1728707)) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 136355146186776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 136354744336460) (lf 16644571321) (lf 16644571321)) (node (lf 1153045214564909264) (lf 8191102047635353419796) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539297)) (node (node (lf 103914386137229) (lf 125357748748332) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119024) (lf 134701180551200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139654017663206) (lf 7453277323980437848090) (lf 139654017663206) (lf 139654017663206)) (lf 85770967351324))) (node (node (node (lf 872488965) (lf 918839882200645643) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1008906378532257846) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 7969741112153366380552) (lf 112713566560397) (lf 112713566560397)) (node (lf 3449251) (lf 7969903260431649685546) (lf 3449251) (lf 3449251))) (node (node (lf 139275) (lf 128658296356875) (lf 139275) (lf 139275)) (node (lf 105564995944592) (lf 136354744238144) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691792317210438565912) (lf 828753600296828940) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3522871)) (node (node (lf 47832446984211) (lf 837755298235498524) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844155546) (lf 16644882516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 130307497435301) (lf 7969885233938512265236) (lf 130307497435301) (lf 130307497435301)) (lf 3383707)) (node (node (lf 6375858207) (lf 9371954890327439704108) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 6051162634893771505672) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2023651) (lf 909818389160312864) (lf 2023651) (lf 2023651)) (lf 94567060111404))) (node (node (node (lf 13221601413) (lf 13422460939) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1116998273186922554) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8191147077034557440008) (lf 7449731147) (lf 7449731147)) (node (lf 3211535) (lf 7453376422963449479230) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 136349911056408) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 128656283091028) (lf 169328347856916) (lf 169328347856916)) (node (lf 794709) (lf 6051207677487115059220) (lf 794709) (lf 794709)) (lf 3547567)) (node (node (lf 48929945346057) (lf 1008892084881096732) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 9371999954911015813216) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720617126) (lf 6494001593950499291158) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 102258473893899)) (node (node (lf 87046201075363972919820304) (lf 136352327270452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1468216364241534982) (lf 7453151213295266594824) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 17114783927) (lf 7674593222366639472676) (lf 17114783927) (lf 17114783927)) (lf 102263909990452))) (node (node (node (lf 900799099506311300) (lf 1053954470104891403) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 136351924781114) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 8191264170624869285896) (lf 6510223439) (lf 6510223439)) (lf 3244315)) (node (node (lf 11879456905) (lf 13422460952) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 136355146956906) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587343) (lf 101165002129428) (lf 17114587343) (lf 17114587343)) (lf 3244369)) (node (node (lf 12550660251) (lf 1008900880973856812) (lf 12550660251) (lf 12550660251)) (node (lf 1144019321196298398) (lf 1103500665089097736) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1071986469458493610) (lf 8781559988681230073878) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 15301017611)) (node (node (lf 1351717) (lf 16643686452) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 6272586614173472079880) (lf 114912455598217) (lf 114912455598217)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087)) (lf 16644104244))))) (node (node (node (node (node (lf 90117) (lf 864791193073483830) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 136354475016244) (lf 125355869642914) (lf 125355869642914)) (node (lf 972888033719779464) (lf 738665108095631368) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1720444884026638398) (lf 7674638259462424887334) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1138699) (lf 123154362794068) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1117015865373229114) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 666609712812425228) (lf 123709085573321) (lf 123709085573321)) (lf 3178785)) (node (node (lf 1812111379) (lf 16644636696) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 126457528090700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338081) (lf 6493992585651732906004) (lf 6510338081) (lf 6510338081)) (lf 3539287)) (node (node (lf 18143888236557) (lf 1116992774689177644) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1103473178103300116) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726061) (lf 101165404782618) (lf 15906726061) (lf 15906726061)) (lf 774704900767711243))) (node (node (node (lf 1138823) (lf 126456319918091) (lf 1138823) (lf 1138823)) (node (lf 401447) (lf 109963377279030) (lf 401447) (lf 401447)) (node (lf 44535388921925) (lf 7453223270889304653832) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018081) (lf 8191327237512327004198) (lf 17249018081) (lf 17249018081))) (node (node (lf 81000834017453136398098442) (lf 126458870685792) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1008911876090396736) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 6125012663782550487052) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3457325)) (node (node (lf 46732801187861) (lf 109961632186396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 16643702868) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 8781442893991406600212) (lf 1859683) (lf 1859683)) (lf 3260783)) (node (node (lf 103364630315148) (lf 8265060173910305767468) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033746499) (lf 1103478676869480486) (lf 5033746499) (lf 5033746499)) (node (lf 909393) (lf 7453376403172240179226) (lf 909393) (lf 909393)) (lf 1008892084880637963))) (node (node (node (lf 2483134469) (lf 125357211607104) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 1144014369366638646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 7010528434717234380808) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211529) (lf 7453367408067613327408) (lf 3211529) (lf 3211529))) (node (node (lf 385031) (lf 139653412905086) (lf 385031) (lf 385031)) (node (lf 105564995944592) (lf 112163608510540) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034163400) (lf 8191120057635816423436) (lf 15034163400) (lf 15034163400)) (lf 3522875)) (node (node (lf 84023517546408279781031942) (lf 918844285615964188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107357) (lf 136354475016278) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820014244) (lf 8191327227616722354196) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 15436144651)) (node (node (lf 14966579351) (lf 109963377033268) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 7010393326728413020168) (lf 125907840311491) (lf 125907840311491)) (node (lf 1728691) (lf 118759604551712) (lf 1728691) (lf 1728691)) (lf 94563637493771))) (node (node (node (lf 188423) (lf 123158725189728) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 125357748863034) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 936849886690279432) (lf 14027448519) (lf 14027448519)) (node (lf 3178773) (lf 7674755370644922777670) (lf 3178773) (lf 3178773))) (node (node (lf 2214731789) (lf 15435464728) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 15436677206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 630813) (lf 7305586274501646270484) (lf 630813) (lf 630813)) (lf 3162439)) (node (node (lf 1269787) (lf 1144000075715477532) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 139654621610110) (lf 106115691405471) (lf 106115691405471)) (node (lf 1630363545429098538) (lf 7453277321781414592534) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 13422878744)) (node (node (lf 2886000675) (lf 15436677172) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 6051207670890045292552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1153058410315284664) (lf 828759099465662500) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 112155286732811)))) (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 16644882484) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 855758700152094728) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141304358756543) (lf 891813892429758502) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 614411) (lf 15435726859) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1117021362931449914) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085524113) (lf 6493920523659648335884) (lf 123709085524113) (lf 123709085524113)) (lf 3326241)) (node (node (lf 12013707411) (lf 15301509144) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 126457528107084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 7453223277486374420500) (lf 6510223393) (lf 6510223393)) (lf 3211615)) (node (node (lf 18143888187405) (lf 864785692092792876) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 1103500665894404116) (lf 141300197744825) (lf 141300197744825)) (node (lf 1957999) (lf 828753601236353050) (lf 1957999) (lf 1957999)) (lf 819740903416971292))) (node (node (node (lf 1335435) (lf 136351924568075) (lf 1335435) (lf 1335435)) (node (lf 303113) (lf 126457260458038) (lf 303113) (lf 303113)) (node (lf 5167996941) (lf 6272640657369000624136) (lf 5167996941) (lf 5167996941)) (node (lf 3162371) (lf 7453277332776530870314) (lf 3162371) (lf 3162371))) (node (node (lf 112710479093893) (lf 136354475368544) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 136352327434304) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 738667307118886924) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 85771907383428) (lf 126454306603036) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559963) (lf 136354475016276) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 936849887495585812) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 4228128799) (lf 125355868979244) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1103496269726875696) (lf 15235326147) (lf 15235326147)) (node (lf 202317522141232) (lf 747687700647411744) (lf 202317522141232) (lf 202317522141232)) (lf 126454307315740))) (node (node (node (lf 4630814725) (lf 136352327852096) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 9371954895824997842998) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695823) (lf 8781415865796572561416) (lf 1695823) (lf 1695823)) (node (lf 3178765) (lf 909831590682116158) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 139654620758027) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1053954476413370444) (lf 3959873587) (lf 3959873587)) (node (lf 14967005339) (lf 8781442889593360089100) (lf 14967005339) (lf 14967005339)) (lf 3309887)) (node (node (lf 100066162565254) (lf 126457260245020) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564735) (lf 126459139850336) (lf 1564735) (lf 1564735)) (node (lf 135805726941383) (lf 101165136347158) (lf 135805726941383) (lf 135805726941383)) (lf 85771235328024)) (node (node (lf 53328528777241) (lf 109963645501492) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 666607513789169672) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523800663) (lf 999910174259494944) (lf 8523800663) (lf 8523800663)) (lf 126455380279307))) (node (node (node (lf 1237127) (lf 15436677259) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 918836584202731578) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 7453340364479616499720) (lf 14966972619) (lf 14966972619)) (lf 3162391)) (node (node (lf 3288473609) (lf 109963645501464) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 125359359590496) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393488019486) (lf 6051225691885624573972) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342663)) (node (node (lf 10404224882845061103626) (lf 1117015863359963164) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 134699301470216) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407546245291) (lf 972878684648833046) (lf 131407546245291) (lf 131407546245291)) (lf 112155286503435)) (node (node (lf 15235063971) (lf 112155823800372) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 828744803935240200) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105589) (lf 7969786163542802956324) (lf 2105589) (lf 2105589)) (lf 9060401204)))) (node (node (node (node (lf 548883) (lf 864793387331960843) (lf 548883) (lf 548883)) (node (lf 100066766635142) (lf 837769591886659638) (lf 100066766635142) (lf 100066766635142)) (node (lf 13758980291) (lf 972852292208558088) (lf 13758980291) (lf 13758980291)) (node (lf 1153061708850118878) (lf 999900283486847014) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1663115) (lf 16644137044) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 109964048384064) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 7305577262904345001996) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3457321)) (node (node (lf 14161207443) (lf 136354475016216) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8634085144969901506636) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345490649) (lf 7010510426915794632724) (lf 141302345490649) (lf 141302345490649)) (lf 3408225)) (node (node (lf 86322065875085) (lf 109962706190380) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 134702523662358) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407411994831) (lf 7453250302382673575962) (lf 131407411994831) (lf 131407411994831)) (lf 864776899690758172))) (node (node (node (lf 1597603) (lf 109964048203787) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 918834385179476022) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 7305658325498614562824) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260675) (lf 7453367404769078444074) (lf 3260675) (lf 3260675))) (node (node (lf 7526974222789667537028) (lf 16644866059) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 532529) (lf 8634085138372831739968) (lf 532529) (lf 532529)) (node (lf 48934106603545) (lf 6493992581253686394892) (lf 48934106603545) (lf 48934106603545)) (lf 3359031)) (node (node (lf 10470203524) (lf 819740899725983772) (lf 10470203524) (lf 10470203524)) (node (lf 102816351084699) (lf 16644866132) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 7453340371076686266388) (lf 15772442819) (lf 15772442819)) (lf 3219847)) (node (node (lf 6375596059) (lf 1026943871886295084) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1103492972131467326) (lf 14161633475) (lf 14161633475)) (node (lf 2007267) (lf 792724797103849504) (lf 2007267) (lf 2007267)) (lf 136349911056395))) (node (node (node (lf 13221568645) (lf 112163608944716) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578863022218) (lf 900825491073138746) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449747535) (lf 7453277314084833198088) (lf 7449747535) (lf 7449747535)) (node (lf 3293453) (lf 999910180299456586) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 918820090991050776) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 123158724870228) (lf 12550824099) (lf 12550824099)) (node (lf 14899888282) (lf 7674755338759085572108) (lf 14899888282) (lf 14899888282)) (lf 3440961)) (node (node (lf 48929945346069) (lf 8265060165114212745244) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956091) (lf 1053968771675144288) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365720846502) (lf 6493992586751244533782) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9328558104)) (node (node (lf 53330676293657) (lf 109964048203828) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026932878448541828) (lf 6493920521460625080328) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712130791) (lf 828753601907441700) (lf 16712130791) (lf 16712130791)) (lf 100064618266676))) (node (node (node (lf 1677860873) (lf 125358016397323) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125925) (lf 125356808503354) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845519) (lf 8781541966586139164680) (lf 16040845519) (lf 16040845519)) (lf 3326231)) (node (node (lf 9731940489) (lf 109964048203800) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 139653279187070) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321375) (lf 738671705165398036) (lf 15101321375) (lf 15101321375)) (lf 3342667)) (node (node (lf 102814874558611) (lf 1117021360918183964) (lf 102814874558611) (lf 102814874558611)) (node (lf 864796144299327646) (lf 1103489669972656136) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 129207851638955) (lf 7674755344256643710998) (lf 129207851638955) (lf 129207851638955)) (lf 123154362794008)) (node (node (lf 12013887651) (lf 15301509172) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 7969669054559328321544) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007229) (lf 7453340379872779288612) (lf 2007229) (lf 2007229)) (lf 15436144692)))) (node (node (node (node (lf 1138821) (lf 102260219002891) (lf 1138821) (lf 1138821)) (node (lf 3288653861) (lf 864791189650931766) (lf 3288653861) (lf 3288653861)) (node (lf 15772278987) (lf 6493992579054663139336) (lf 15772278987) (lf 15772278987)) (node (lf 1148553160883421374) (lf 7453376409769309945894) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 42334217805837) (lf 15301525515) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 1144024269400817728) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 8191020978444014092300) (lf 1728659) (lf 1728659)) (lf 3260715)) (node (node (lf 1220629) (lf 139654620758040) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 136354878554188) (lf 1531963) (lf 1531963)) (node (lf 123709958062288) (lf 7453250299084138692628) (lf 123709958062288) (lf 123709958062288)) (lf 3359083)) (node (node (lf 86321998758028) (lf 126457260376108) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620096901296) (lf 16443179040) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407344877774) (lf 8781442897289941483546) (lf 131407344877774) (lf 131407344877774)) (lf 85767544340491))) (node (node (node (lf 1409359877) (lf 105562176651328) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 125356540067894) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323589) (lf 8191102041038283653128) (lf 130306155323589) (lf 130306155323589)) (node (lf 3482023) (lf 909828291610361904) (lf 3482023) (lf 3482023))) (node (node (lf 253969) (lf 128658296627306) (lf 253969) (lf 253969)) (node (lf 12886352044) (lf 136354878455872) (lf 12886352044) (lf 12886352044)) (node (lf 1549291054346977304) (lf 7453232280287582666764) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3359035)) (node (node (lf 47832447049751) (lf 8264979100320919928860) (lf 47832447049751) (lf 47832447049751)) (node (lf 846779546229620890) (lf 139653412798548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1099008066820260036) (lf 7674755343157132083220) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408255)) (node (node (lf 10671579287) (lf 136354744074284) (lf 10671579287) (lf 10671579287)) (node (lf 1459208065340948484) (lf 6124949611188743929864) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 2023635) (lf 936839987327189024) (lf 2023635) (lf 2023635)) (lf 94561490010123))) (node (node (node (lf 11074183301) (lf 13422477319) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 918844287629230138) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8781442887394336833544) (lf 6375989319) (lf 6375989319)) (node (lf 3244303) (lf 7674755366246876266558) (lf 3244303) (lf 3244303))) (node (node (lf 1695903) (lf 1144000075715018776) (lf 1695903) (lf 1695903)) (node (lf 169328347742228) (lf 16644636756) (lf 169328347742228) (lf 169328347742228)) (node (lf 794701) (lf 6124994653782087483412) (lf 794701) (lf 794701)) (lf 3178821)) (node (node (lf 18143619751945) (lf 125354795237404) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216672815) (lf 16644882660) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 828753600967917590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102263909990424)) (node (node (lf 87046201075363972919787536) (lf 112163608428596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468220762288046086) (lf 7674512142180183867400) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16577781943) (lf 7969741127546529169444) (lf 16577781943) (lf 16577781943)) (lf 105557411659787))) (node (node (node (lf 900799099506311300) (lf 136353132675083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 1144016568389894202) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 8781559980984648679432) (lf 6510223437) (lf 6510223437)) (lf 3277083)) (node (node (lf 14026940553) (lf 13422477336) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1144042961635360874) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587295) (lf 891794094777696276) (lf 17114587295) (lf 17114587295)) (lf 3260753)) (node (node (lf 12550627475) (lf 136350984994860) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1103463281961631756) (lf 1581121) (lf 1581121)) (node (lf 1062978719843958954) (lf 8191291199919214952470) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 15436144664)) (node (node (lf 3557138469) (lf 139646433132596) (lf 3557138469) (lf 3557138469)) (node (lf 119310502109321) (lf 6493947543058389352456) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983)) (lf 16643424267))))) (node (node (node (node (node (lf 155653) (lf 109963377696822) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1144037459110920244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819656) (lf 747672307484590088) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 141304358953183) (lf 7969786164642314584102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 106507) (lf 15301926996) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 9371954898024021098554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 6051198665889813790732) (lf 123709085556937) (lf 123709085556937)) (lf 3211553)) (node (node (lf 1812127763) (lf 139651399532568) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1053954470104957004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 828752501322055700) (lf 53332690018385) (lf 53332690018385)) (lf 3178841)) (node (node (lf 2214830107) (lf 837764094328520748) (lf 2214830107) (lf 2214830107)) (node (lf 106115691421881) (lf 134702523645972) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676941) (lf 909811792090497050) (lf 15906676941) (lf 15906676941)) (lf 85770967089180))) (node (node (node (lf 1204359) (lf 1053944574500093963) (lf 1204359) (lf 1204359)) (node (lf 319497) (lf 109963377295414) (lf 319497) (lf 319497)) (node (lf 5436448843) (lf 7674584199774221926408) (lf 5436448843) (lf 5436448843)) (node (lf 17249018049) (lf 828759099868315690) (lf 17249018049) (lf 17249018049))) (node (node (lf 95118293082253) (lf 126458870366219) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 125357211156544) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 6272586616372495335436) (lf 52232775721031) (lf 52232775721031)) (lf 3522861)) (node (node (lf 83417800140907063963435012) (lf 85767544537116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1414164371814563866) (lf 125359358738516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 882806691967041556) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 1302559) (lf 1035940076024594476) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 134702523793446) (lf 13356277955) (lf 13356277955)) (node (lf 909361) (lf 7674755346455666966554) (lf 909361) (lf 909361)) (lf 1008892087766876188))) (node (node (node (lf 4630618117) (lf 126456723202112) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 1026943872557383734) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 7305676339897124077576) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3227913) (lf 7453376415266868084784) (lf 3227913) (lf 3227913))) (node (node (lf 385055) (lf 136355146186763) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 1008918480139583564) (lf 1466419) (lf 1466419)) (node (lf 16644833497) (lf 8781415867995595816972) (lf 16644833497) (lf 16644833497)) (lf 3211583)) (node (node (lf 819742003734659206) (lf 109961632448540) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 15436906582) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 6272586621870053474326) (lf 131407143526599) (lf 131407143526599)) (lf 16644136967)) (node (node (lf 14966841503) (lf 100061195714612) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 7453115184498247565320) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108019663920054450) (lf 130854232637472) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94567328809004))) (node (node (node (lf 319495) (lf 15302459527) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 126457260490810) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 972878683709308936) (lf 14966989007) (lf 14966989007)) (node (lf 3195157) (lf 8191264204709729747014) (lf 3195157) (lf 3195157))) (node (node (lf 3288473613) (lf 16643424280) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 128656283091030) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 7453160227091591118868) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 1026943870812553244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117051) (lf 1144050660498456682) (lf 140200686117051) (lf 140200686117051)) (node (lf 1630363545428901930) (lf 8191147084731138834454) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 13421969419)) (node (node (lf 11208532131) (lf 128656283090996) (lf 11208532131) (lf 11208532131)) (node (lf 1035937878814244998) (lf 6124994647185017716744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9445854497302812229816) (lf 7010555471708161441828) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9060384820)))) (node (node (node (node (lf 286731) (lf 126456052113462) (lf 286731) (lf 286731)) (node (lf 3691307043) (lf 136355146186804) (lf 3691307043) (lf 3691307043)) (node (lf 99740291179273090748661770) (lf 891787497707929608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140204310388959) (lf 909828290939273254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1155211) (lf 128649974677515) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 1144050657277231162) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 828743704692031500) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227943)) (node (node (lf 14161191059) (lf 15435726872) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 136353132757068) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287299617) (lf 7969732111551181389844) (lf 53332287299617) (lf 53332287299617)) (lf 3277151)) (node (node (lf 2214830101) (lf 8265006130714777223212) (lf 2214830101) (lf 2214830101)) (node (lf 141300197744817) (lf 134700240994326) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523735147) (lf 7453232287984164061210) (lf 8523735147) (lf 8523735147)) (lf 837755296490422283))) (node (node (node (lf 1597579) (lf 136351925231674) (lf 1597579) (lf 1597579)) (node (lf 401417) (lf 1053952276182155318) (lf 401417) (lf 401417)) (node (lf 44535388872717) (lf 6494001586253917896712) (lf 44535388872717) (lf 44535388872717)) (node (lf 3195139) (lf 909828291207708714) (lf 3195139) (lf 3195139))) (node (node (lf 112711552835717) (lf 15436906507) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1144019866924777536) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 792710503452639244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473717)) (node (node (lf 10470203538) (lf 136349911253020) (lf 10470203538) (lf 10470203538)) (node (lf 105015911276715) (lf 1144037459110920276) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 972878684514615316) (lf 15772475619) (lf 15772475619)) (lf 3252619)) (node (node (lf 6375612447) (lf 126455380607020) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1103500667773452336) (lf 13624729795) (lf 13624729795)) (node (lf 974947) (lf 792723697592205344) (lf 974947) (lf 974947)) (lf 1053928081825431563))) (node (node (node (lf 9463472261) (lf 136352327270411) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 136354744156214) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 828759097586614280) (lf 5436465227) (lf 5436465227)) (node (lf 3195149) (lf 999903583229689918) (lf 3195149) (lf 3195149))) (node (node (lf 1187975) (lf 139654620864638) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 136353133690956) (lf 12550856883) (lf 12550856883)) (node (lf 14966939803) (lf 909828289194442764) (lf 14966939803) (lf 14966939803)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 136352864895004) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 1053967672163516512) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 909809593067241494) (lf 135805726941351) (lf 135805726941351)) (lf 94567060045848)) (node (node (lf 53328528777233) (lf 102260219002932) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026932878649893058) (lf 6051198663690790535176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523800631) (lf 1071967769371164704) (lf 8523800631) (lf 8523800631)) (lf 126455381057580))) (node (node (node (lf 1368199) (lf 112155823800331) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 8265060181606887161914) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 8781505937789120135176) (lf 16040714443) (lf 16040714443)) (lf 3211543)) (node (node (lf 5435957257) (lf 1008908577555300376) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 1053965471529648224) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 6125012668180596998164) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162443)) (node (node (lf 87421711769747) (lf 9371954881531346681884) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 1103472077786349576) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407411962059) (lf 1071957876451164182) (lf 131407411962059) (lf 131407411962059)) (lf 9060384792)) (node (node (lf 11476983971) (lf 1008918473160097844) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 7010438362724686807048) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105581) (lf 8781442902787499622436) (lf 2105581) (lf 2105581)) (lf 5771788299)))) (node (node (node (node (lf 548899) (lf 864793392365174842) (lf 548899) (lf 548899)) (node (lf 126455045701766) (lf 8264979114614571089974) (lf 126455045701766) (lf 126455045701766)) (node (lf 129206375243971) (lf 999873890375434248) (lf 129206375243971) (lf 129206375243971)) (node (lf 1153061708850118846) (lf 1071957877524906022) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1155085) (lf 139647037456468) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 125357748912192) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 7453151215494289850380) (lf 1728595) (lf 1728595)) (lf 3162411)) (node (node (lf 12013756563) (lf 15436906520) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1117015866581188684) (lf 16644513974) (lf 16644513974)) (node (lf 141302345490641) (lf 7453232284685629177876) (lf 141302345490641) (lf 141302345490641)) (lf 3490145)) (node (node (lf 103914386186389) (lf 109962706206764) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 1103492969447112726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140203773485263) (lf 7969759136447480545306) (lf 140203773485263) (lf 140203773485263)) (lf 109961632899100))) (node (node (node (lf 7158066364012550996100) (lf 109964048818240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58826892337187) (lf 8265060179407863906358) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323595) (lf 7453232278088559411208) (lf 130306155323595) (lf 130306155323595)) (node (lf 3318163) (lf 7453376411968333201450) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 16644866187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1117015865775882304) (lf 4362477585) (lf 4362477585)) (node (lf 53332287348761) (lf 7453223273088327909388) (lf 53332287348761) (lf 53332287348761)) (lf 3408183)) (node (node (lf 1237015) (lf 8264961085922410414108) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 139653278580820) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772442787) (lf 7969849205141493235732) (lf 15772442787) (lf 15772442787)) (lf 3416479)) (node (node (lf 4228112407) (lf 1035951071141036076) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 2007251) (lf 101166210138144) (lf 2007251) (lf 2007251)) (lf 136349911965724))) (node (node (node (lf 10000375941) (lf 13422460935) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 864793388674187322) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7674638242969750470664) (lf 5302214727) (lf 5302214727)) (node (lf 3326221) (lf 999917876880851032) (lf 3326221) (lf 3326221))) (node (node (lf 1695883) (lf 85767544340504) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 15302459476) (lf 12550824083) (lf 12550824083)) (node (lf 14899822746) (lf 5682272796012252938260) (lf 14899822746) (lf 14899822746)) (lf 3473729)) (node (node (lf 18143619768329) (lf 1026932875696111644) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211743) (lf 136354878718048) (lf 35738356211743) (lf 35738356211743)) (node (lf 1071983720075411622) (lf 828752501456273430) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064618266648)) (node (node (lf 87045020344130017658339344) (lf 105558753935412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026932878649892996) (lf 828743704423596040) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16712130743) (lf 7305658340891777351716) (lf 16712130743) (lf 16712130743)) (lf 102263641554996))) (node (node (node (lf 9739988966106397196292) (lf 126457528025099) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125901) (lf 126456320131130) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (lf 3162395)) (node (node (lf 11879456909) (lf 136352327270424) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 128658297127018) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862863) (lf 747678904554356756) (lf 140202833862863) (lf 140202833862863)) (lf 3178833)) (node (node (lf 10537361555) (lf 109962705928236) (lf 10537361555) (lf 10537361555)) (node (lf 1144019871287689374) (lf 1103492968507588616) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1071986469458690250) (lf 7969903249436533407766) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123154631229464)) (node (node (lf 15235113123) (lf 15435726900) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 8191029983444245594120) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941693) (lf 6494019617145101828134) (lf 1941693) (lf 1941693)) (lf 15435464715)))) (node (node (node (node (lf 1204357) (lf 102263910203450) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 8265006136212335362102) (lf 2617548809) (lf 2617548809)) (node (lf 15772246211) (lf 828752500516749320) (lf 15772246211) (lf 15772246211)) (node (lf 17249067257) (lf 7674755353052736733222) (lf 17249067257) (lf 17249067257))) (node (node (lf 80999653353768227677749252) (lf 15436144726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 918839882737614912) (lf 7449468971) (lf 7449468971)) (node (lf 5973385237) (lf 8781316788803793485836) (lf 5973385237) (lf 5973385237)) (lf 3309867)) (node (node (lf 29139004497941) (lf 774704903452196892) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 1117021364139409484) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668568) (lf 8781415872393642328084) (lf 140752589668568) (lf 140752589668568)) (lf 3391851)) (node (node (lf 103364630364308) (lf 136352865026092) (lf 103364630364308) (lf 103364630364308)) (node (lf 1597507) (lf 134703730999328) (lf 1597507) (lf 1597507)) (node (lf 139654017663182) (lf 909828290133966874) (lf 139654017663182) (lf 139654017663182)) (lf 85771235786780))) (node (node (node (lf 2483101701) (lf 105558753935371) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 126456051695670) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 8781397851398063046664) (lf 114912724033677) (lf 114912724033677)) (node (lf 3547567) (lf 972878686393663536) (lf 3547567) (lf 3547567))) (node (node (lf 385041) (lf 16644882443) (lf 385041) (lf 385041)) (node (lf 11879678096) (lf 1117021363334103104) (lf 11879678096) (lf 11879678096)) (node (lf 1549291054346960920) (lf 6494019602851450667020) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3391803)) (node (node (lf 84022336846697872777953286) (lf 864776895999770652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 136355146186836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099008066820260004) (lf 7969903248337021779988) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3441023)) (node (node (lf 12819095707) (lf 136354878292012) (lf 12819095707) (lf 12819095707)) (node (lf 1459212463387459588) (lf 6272523563778688778248) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2023603) (lf 909820588183601184) (lf 2023603) (lf 2023603)) (lf 837764092583575563))) (node (node (node (lf 13221666949) (lf 13422878806) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 109963645714490) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 882806691161735176) (lf 7449731143) (lf 7449731143)) (node (lf 3260687) (lf 7969903271426765963326) (lf 3260687) (lf 3260687))) (node (node (lf 927828394321723526) (lf 109962705862680) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1499191) (lf 139651399532628) (lf 1499191) (lf 1499191)) (node (lf 794653) (lf 6272568606372032331796) (lf 794653) (lf 794653)) (lf 3195205)) (node (node (lf 48930482233365) (lf 126454306865180) (lf 48930482233365) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 136355147186282) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925227) (lf 7453232285785140805654) (lf 1925227) (lf 1925227)) (lf 105562176487448)) (node (node (lf 1335331) (lf 13422460980) (lf 1335331) (lf 1335331)) (node (lf 1468220762757849094) (lf 7969660047360073564168) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136905775325369) (lf 8781397866791225835556) (lf 136905775325369) (lf 136905775325369)) (lf 105562444922932))) (node (node (node (lf 109960357789828) (lf 136353133191244) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915728511117) (lf 1026943872825819194) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502292496) (lf 8191327221019652587528) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293467)) (node (node (lf 14027202705) (lf 15302459416) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 139654621364350) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621381278) (lf 909808493555613716) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342673)) (node (node (lf 6862900449933387776138) (lf 900819992575393836) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 1103464382010146836) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071985919098699946) (lf 8191327228716233981974) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 16644104216)) (node (node (lf 125905692565667) (lf 125359358738484) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013001) (lf 7010456377123196321800) (lf 119311039013001) (lf 119311039013001)) (node (lf 1720444884563640414) (lf 7010555472807673069606) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 16644137012))))) (node (node (node (node (node (lf 286725) (lf 100064618512438) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 16644866100) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211803272) (lf 792708304429383688) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 141304358887647) (lf 855785095410728998) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 221195) (lf 15301509131) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 136354744188986) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724066449) (lf 6124985642184786214924) (lf 114912724066449) (lf 114912724066449)) (lf 3244321)) (node (node (lf 10134659219) (lf 112155823800344) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 136353132740684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690018337) (lf 7010501419716539875348) (lf 53332690018337) (lf 53332690018337)) (lf 3227993)) (node (node (lf 15944730714125) (lf 8264979109117012951084) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 1103489670777962516) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676909) (lf 6493992588950267789338) (lf 15906676909) (lf 15906676909)) (lf 85765396856843))) (node (node (node (lf 1335431) (lf 1053944576715079738) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 1008916279908368438) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 7969732104954111623176) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248821441) (lf 7010555475006696325162) (lf 17248821441) (lf 17248821441))) (node (node (lf 112710479126669) (lf 126458870718560) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362477615) (lf 126456722784320) (lf 4362477615) (lf 4362477615)) (node (lf 52232775720983) (lf 828747003226963980) (lf 52232775720983) (lf 52232775720983)) (lf 3375413)) (node (node (lf 83418980732527781374738436) (lf 1008892084880834588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1414162721943142426) (lf 126458870366292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 891813891221798932) (lf 15772459235) (lf 15772459235)) (lf 3309935)) (node (node (lf 2214846491) (lf 1117004869317263404) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1103492970520854566) (lf 13624713411) (lf 13624713411)) (node (lf 7449747505) (lf 7969903251635556663322) (lf 7449747505) (lf 7449747505)) (lf 125354794778635))) (node (node (node (lf 2483200005) (lf 126456722620427) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 1035951071812124726) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062962225558880396) (lf 7453250292487068925960) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3260681) (lf 7674755358550294872112) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 136355146457194) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 125358017413196) (lf 3691421747) (lf 3691421747)) (node (lf 16644776136) (lf 7010555458514021908492) (lf 16644776136) (lf 16644776136)) (lf 3244351)) (node (node (lf 86871553228934) (lf 109961632464924) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 16644866134) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 7453178242589612261398) (lf 131407143526567) (lf 131407143526567)) (lf 85770966892568)) (node (node (lf 999903581552459926) (lf 1008906378532012084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 5534689829625983565832) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040053) (lf 909831583300042784) (lf 2040053) (lf 2040053)) (lf 125355869397036))) (node (node (node (lf 581639) (lf 15302459403) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 136352865140794) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 1071957875511640072) (lf 16040730831) (lf 16040730831)) (node (lf 3227925) (lf 8191291228506517274698) (lf 3227925) (lf 3227925))) (node (node (lf 5435957261) (lf 109963377033240) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 16644636758) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 7674521155976508391444) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 1035951070067294236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 1103463281693196296) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630361895557480490) (lf 8781442895090918227990) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 13422911512)) (node (node (lf 11476967587) (lf 16644636724) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278150) (lf 6272568599774962565128) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1121531563521802424) (lf 7305703376888051138596) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 5637570571)))) (node (node (node (node (lf 548875) (lf 126456052146230) (lf 548875) (lf 548875)) (node (lf 10846928735012479320070) (lf 139654620758068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 909801896485847048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140204310388927) (lf 936849888703545382) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269899) (lf 16644104276) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 918844288031883328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 7010429357724455305228) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260711)) (node (node (lf 10403111059) (lf 16643686424) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 1026943874033778764) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738332016672) (lf 6494001592850987663380) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3318163)) (node (node (lf 2214830093) (lf 1116998272247398444) (lf 2214830093) (lf 2214830093)) (node (lf 106115557171377) (lf 1103472078725873686) (lf 106115557171377) (lf 106115557171377)) (node (lf 13503584176538449985582) (lf 6494019610548032061466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 837755301926486044))) (node (node (node (lf 1335443) (lf 1144016568389681163) (lf 1335443) (lf 1335443)) (node (lf 1333091880531165192) (lf 136352865108022) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 5436448781) (lf 828753600028393480) (lf 5436448781) (lf 5436448781)) (node (lf 3219847) (lf 7453340383171314171946) (lf 3219847) (lf 3219847))) (node (node (lf 112711552966797) (lf 15436906635) (lf 112711552966797) (lf 112711552966797)) (node (lf 401453) (lf 1026943873228472384) (lf 401453) (lf 401453)) (node (lf 1777753) (lf 101164465258508) (lf 1777753) (lf 1777753)) (lf 3506485)) (node (node (lf 10000416900) (lf 7084369465202851627036) (lf 10000416900) (lf 10000416900)) (node (lf 105015911276699) (lf 15436906580) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 999900282278887444) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 2080595991) (lf 136350985257004) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1103512762401538096) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 101166075904032) (lf 974899) (lf 974899)) (lf 1053928084040663068))) (node (node (node (lf 10000343173) (lf 136352327884864) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 136354878373942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465223) (lf 7010555456314998652936) (lf 5436465223) (lf 5436465223)) (node (lf 3244301) (lf 909835988728627270) (lf 3244301) (lf 3244301))) (node (node (lf 1302673) (lf 819740897712504856) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1144026468960944204) (lf 12282388643) (lf 12282388643)) (node (lf 14161633435) (lf 7453340366678639755276) (lf 14161633435) (lf 14161633435)) (lf 3375425)) (node (node (lf 18143619768341) (lf 1144024266984898588) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 136354744500320) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143297191) (lf 972859988789952534) (lf 131407143297191) (lf 131407143297191)) (lf 94560952975371)) (node (node (lf 53330676293661) (lf 1008908577555300404) (lf 53330676293661) (lf 53330676293661)) (node (lf 918844288368394372) (lf 6124985639985762959368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986667575) (lf 999917870841004064) (lf 7986667575) (lf 7986667575)) (lf 136350984929291))) (node (node (node (lf 1630343) (lf 112155958018059) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 1117004870256787514) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 7453376393276635529224) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 3288604689) (lf 126456319918104) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 128658162909290) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321423) (lf 828747003763834900) (lf 15101321423) (lf 15101321423)) (lf 3244363)) (node (node (lf 102815008792731) (lf 136354743943196) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551866551) (lf 1103478674856214536) (lf 140200551866551) (lf 140200551866551)) (node (lf 131407411962027) (lf 7453340372176197894166) (lf 131407411962027) (lf 131407411962027)) (lf 5637341195)) (node (node (lf 12013854883) (lf 136353132675124) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 7453160220494521352200) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105533) (lf 909828290805055524) (lf 2105533) (lf 2105533)) (lf 123154362794036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918836583665713163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1116994974383554614) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 6125057697579801018376) (lf 15772262603) (lf 15772262603)) (node (lf 1153061708849987774) (lf 7453340380972290916390) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 42334217707533) (lf 139646433132555) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449485359) (lf 126457260539968) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (lf 3195179)) (node (node (lf 14161240211) (lf 16644866072) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 9371954907919625748556) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345441489) (lf 7969741118750436147220) (lf 141302345441489) (lf 141302345441489)) (lf 3514795)) (node (node (lf 103914386186381) (lf 1008916279237279788) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151792) (lf 1103492969715548186) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140203773452495) (lf 8781415875692177211418) (lf 140203773452495) (lf 140203773452495)) (lf 918820090991050763))) (node (node (node (lf 1089541) (lf 918839882200645639) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1117004869988352054) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 7674593206973476683784) (lf 114912724082829) (lf 114912724082829)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 7527046286980976582794) (lf 139653278687358) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 9371954901322555981888) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332377) (lf 6494001588452941152268) (lf 53332287332377) (lf 53332287332377)) (lf 3424567)) (node (node (lf 47832447000599) (lf 900822190524940316) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844221082) (lf 128658296356948) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8634112179769926238370) (lf 7453367392674450538516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359103)) (node (node (lf 6375596055) (lf 1117015864433705004) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 630578716770140168) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 891803990382395424) (lf 2007219) (lf 2007219)) (lf 1144000075715018763))) (node (node (node (lf 11074117765) (lf 13422878804) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 8265006138411358617658) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7969786148149640167432) (lf 6375989323) (lf 6375989323)) (node (lf 3162383) (lf 7453367415764194721854) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 126454306406424) (lf 1302663) (lf 1302663)) (node (lf 169328347856932) (lf 15436677204) (lf 169328347856932) (lf 169328347856932)) (node (lf 14094516378) (lf 675621310113693716) (lf 14094516378) (lf 14094516378)) (lf 3522881)) (node (node (lf 48930482233367) (lf 1117004868243521564) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823350956087) (lf 1117021365481586784) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108012517094375590) (lf 7453223278585886048278) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 102263641554968)) (node (node (lf 87046200935750735069642768) (lf 1008911876090232884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027664488512300269574) (lf 7010429355525432049672) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17114783975) (lf 7453232293481722200100) (lf 17114783975) (lf 17114783975)) (lf 102258474123275))) (node (node (node (lf 79174032212100) (lf 126457528541260) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 1053944574500307002) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 7969903241739952013320) (lf 53331750412365) (lf 53331750412365)) (lf 3195163)) (node (node (lf 14026940557) (lf 112163608428568) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 139653413404798) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862815) (lf 792714901499150356) (lf 140202833862815) (lf 140202833862815)) (lf 3211601)) (node (node (lf 12550643867) (lf 94563637559340) (lf 12550643867) (lf 12550643867)) (node (lf 1144019871287656606) (lf 1103496267042521096) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1071986469458690218) (lf 8191264178321450680342) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 15301926936)) (node (node (lf 8338730055520019054755) (lf 128649974677556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119311039013061) (lf 6125012661583527231496) (lf 119311039013061) (lf 119311039013061)) (node (lf 140753864851644) (lf 828755801064947750) (lf 140753864851644) (lf 140753864851644)) (lf 128649974415371)))) (node (node (node (node (lf 1335429) (lf 125356808290315) (lf 1335429) (lf 1335429)) (node (lf 319525) (lf 1116998272918487094) (lf 319525) (lf 319525)) (node (lf 8634004080183119200394) (lf 7010501413119470108680) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17249067233) (lf 7969903258232626429990) (lf 17249067233) (lf 17249067233))) (node (node (lf 81000833945388945089052676) (lf 16644104278) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8265060184905422045248) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (lf 3375405)) (node (node (lf 46731190542357) (lf 8264916049926136627228) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 1144050658485190732) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668560) (lf 7453277320681902964756) (lf 140752589668560) (lf 140752589668560)) (lf 3457387)) (node (node (lf 103364630364300) (lf 1144024268058640428) (lf 103364630364300) (lf 103364630364300)) (node (lf 4765294659) (lf 1103478676735262756) (lf 4765294659) (lf 4765294659)) (node (lf 139654017630414) (lf 7453340374375221149722) (lf 139654017630414) (lf 139654017630414)) (lf 85767678558219))) (node (node (node (lf 4630585349) (lf 105562176667712) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1053942375477051446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 6494019600652427411464) (lf 130306155323533) (lf 130306155323533)) (node (lf 3383707) (lf 1071957878195994672) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 16644882571) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 1144050657679884352) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 7305676342096147333132) (lf 136904298930377) (lf 136904298930377)) (lf 3440955)) (node (node (lf 84023517438318590189256710) (lf 864776896133988380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559227) (lf 1144042956669141076) (lf 12953559227) (lf 12953559227)) (node (lf 1099004218327990436) (lf 8191264177221939052564) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539327)) (node (node (lf 14966579355) (lf 1117021361991925804) (lf 14966579355) (lf 14966579355)) (node (lf 1459212463857246212) (lf 6493884492663606050824) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1859795) (lf 909823886718533664) (lf 1859795) (lf 1859795)) (lf 837764098019508268))) (node (node (node (lf 13221798021) (lf 13422477323) (lf 13221798021) (lf 13221798021)) (node (lf 11068262641749675245580) (lf 109963645730874) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 891813890416492552) (lf 7449862223) (lf 7449862223)) (node (lf 3293455) (lf 8191264200311683235902) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 136350984929304) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 123158724870230) (lf 34638307581975) (lf 34638307581975)) (node (lf 696397) (lf 6493929535256949604372) (lf 696397) (lf 696397)) (lf 3227973)) (node (node (lf 48929945329673) (lf 1053928081825890332) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608856825886) (lf 139654621593726) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61030076604459) (lf 8191102048734865047574) (lf 61030076604459) (lf 61030076604459)) (lf 105557411430411)) (node (node (lf 2617548835) (lf 13422477364) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 8191020976244990836744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303956054201) (lf 6494019616045590200356) (lf 141303956054201) (lf 141303956054201)) (lf 13422878772))) (node (node (node (lf 109960827576454) (lf 9060401236) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577741) (lf 1035951072080560186) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 5534689831825006821388) (lf 114912858317001) (lf 114912858317001)) (lf 3326235)) (node (node (lf 1204243) (lf 15436677144) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1008918473160163404) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 972858889278324756) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 1286173) (lf 819749695819005996) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 134700106776596) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906726117) (lf 738675003700281370) (lf 15906726117) (lf 15906726117)) (lf 139647037456408)) (node (node (lf 125905692565637) (lf 126458870366260) (lf 125905692565637) (lf 125905692565637)) (node (lf 972891882211819716) (lf 7305604282303086018568) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1720444884563640382) (lf 7305703377987562766374) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 139647037456436))))))
set_option maxRecDepth 524288 in
private def p25305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9040ee81e104aa3bb46eb46719f9a06c4030831d01120a547a886710cde1c94396869b0d8e09041568f7a87333eec1cc4fc180aa04a21cccfc1053e021c0d88fcf063a078c12186970e661b147bd839906f60c3a7e7cfc91c553f0e7e38fc31f7638046fc8c351b1a32ec14a8089063a03ac01c825904821a743878653013a3f2e0c18db89f873f0c7e3808703623f2c7008df9186a357465d8295063a018412c82410d321cb43378f511f9b05546dc4fcb810e019414f8fcb1c560c740f182430d1b1a3434c43e980de0fa27e5c29f0362021c7e4831d03c6090c34b87330d8a3dec110837d181d3f261108c469f8f385c7208fc5844231aa7e1cd8d1f8330041108d989f7f05ac7dec2431e8f3d1c33d4fbb85be358c1108bee8d971c3c36543999c7608846304393873217bc1c946f38d9a1bca33ac7310ce93ee6012802f04253ede080814f02793ed60f282069e373c6c1214ea780a23a9a32ec65d01913ece02680691dad3dc60328f709f6303f423180dc9f5f03f423280dc9f13009c00f80769e073c0c050408180a6020232dc0610192018432d872d0cde3e227d6c37d03a93eae07b81a29f133e2409e4fa98dc619027d3cee30dc93e967a481da9f470e8c7c54ef181fa1b9e04880dc8caf03d406e43d781923bc409f40758192195c32d87310e5a1904373807500120f5a7d0c06d01b93e7e121801102c93e767ba835e9f3703441604f99889a01841d183d89f2f11b42ce4f9580c2002403a46618cc203227c9c25505793e460308155027d3e3e21083ba9f1b033c15e4f8b8abe103a7c4c2dd04253e1e32286f89f0b195c0644f8380c20f627c0c3f109253dfe1d283ce9efb016c0944f7b863a0d727bcc06100e93dde030803f00e93dd61bd82c08d931c943644f7384aa0ae27b8c105035e022418e82df02ca3d447b7cef30cf13b7600b80c91dba18b27b6c70f0d393dae0838f688d1b1cb4346820e829301ac0a44f6980d6070c0a34f5f8362021c7af46df8e5a1b7a7b3c1e705153d9608382088dd71b343754f6387120b027b0c107025d3d7e1ae81650d961c3c33e4f039e0603227aec1e704013d6e32c80c89dbf0c740648edf02c939f6064847d1cfa195a7acc38906153d5e0f28eea9eab0184070809d00ea3d4e322864e9ea3041409e423d863a08f27a7c08904793d3615683829e970d4c1bf47358e761af639a86bc9e933bcc3434f478e4a1a6a7a2c0cf05813a96034804f1d493d0e07a8f369e831bf4366865487c701bc23183a507c53cfe02d812e9e7b1a7438786529e7703d413c82b89e13023407a82791e113ce61a98f0c9e6f09e415e46938d5a1cac3494f35819e035c77b4f3380d63cc608381489e5f080413c81a29e5b3bcc34c4f2b85660dfa32fc65f01911aee16482d88c7f0dfc31f86ba9e53172c27386009e4f0b2416b4f25837a0de2791c2cb06b20c8a332c6650e66190a790c4730b393c7e23380dc9e0303cc7804ecb819e034c765420980d607041044f1d81b61672786c2c91e193c6e0648edd0d2d1a5639886949e331cb43464f1783823c56176814a9e271a1c322c72d0c89052e035814a9e2305540ea4f0f80c6032477881429e1b0b5c0f883229e171ce435d464d8e661932784c05701613c1e39986969e0b069c0c180c9013e3c0e32b87310c953c06046804d016118de37580c90c6e198277fc65b01913bf606483d90cb63bee39686e69df30e8c25583de9def013c03b4ef58126118406e4eef9dde0322779c72d0cdd3bc6337872d0cb53bbe32e8e9702793bb602b82008cd71cc4335462f80c618ba766c0c91d9a1902775c06d05d6084a774c7250cf53b9e1bd81d49dcb06bc09e4ee38e6619da770c09103ce094a371c7310dc53b7e33b8edd8e66196276dc68303ad3b661bd844b03aa032476686828c5f041406486590c5e19dc0b34ed781e601da347c6710e4a1a3a76ac66b0e621902769c6850d231ccc33242518122094231ac6350d213b4602680768e3b1cd438e420985da0512101c203003e0822767c3fb0e513b3639886569d9701540584ec980da0794109472980d201f231dc63b0e513afe010803304011ae602980788c7b18f435c41f19d7e1aea0f7c1ef03e21712763c6b91d6218f43814ec5814e1122354c7350d513b0e2ea85c70c4a0c342f24e939d2600d231fc63f0d9d3b062e686008d671b3c355c7390d6518e635583810c721b4a39bc7371d7f1ce43534ebd936613644d54ebb826e0b8a75cc5d10c291c0639c87009d6f0cdc19c82d3049d3ad639786aa8a6f00bc01885369d6707d41274eb18b9e12d409b84ac9d5f18742f14ead8b9a0d5c1704eab83d2079c19d4ea9867602440f3824e84df079c137824c9d4f01a4752c0f900ed17a631185e89d470d0419d4ea18c423a7e1a285f69d3b01bc1f14e9b80120014000844f09520f5c09f8e998dd23a5e39286709d2b035406c80349d2707a40f585c49d2301bc23483e29d1f01bc2f085d307d13a3623980dc9d1718942f44e898ba6179a743c03102613a1603480769d0712fc2f44e818b8e17a273fc06901f201ea73ec7310de9145628a85f680f301a407d83f900f139ee23183f307c539e62c485b51cef0d242fb4e75868e17da739c5b51ce316242fb4e6f8906122c06e4e6d8e721cda735c2cb069a0c82734c2b104c1) (q (ReplayFast.packedGroup 6 0x386470d8045085a113c7574e87829e3a1a78ac29101de3ecc65d825903063bdc6eb8051034e022478a8f650e523cd47428d5d01f6018c70e8f55013a001c022823f1c323c1c1f78f5b089e386a7aac105034e193c32586511de619d4344813d02ca075416e831b1e330dec1b94f1581de32ec12c8183034e34540818041013a192c782c67502cd3c0e07b843d01693be62c1828a9def010c0f0809d1e7a08fa776c2ed061d3a1e78a8d5c87570eac1d485c49c8308b461a46098c120dda120c6ab0d4d01de12080771d0e39046cc8e2b19920a6c18e81b103c6090c34d8ee91b7e060c0b44ee5844a314a768c04f1d093ace0c383089d0f088c1204e7f8d323c6410746c5820e051a338c1071ef901de120807705ba3ecc3388e411b3238ac629829b063a078c12186990d363bcc774821d1bd2015c6df8e7f1a3e1a347b08d628d1b055474446719f6609047e482411f6601dc7e281e305260b741108c0f18020df418e8e8b04863c1c3624309820638d2180c3010b7a0c22120c07705ba363470b8df91c020c7414d867119760964120869b0d923a2c1be8db88ce3363470b81b11bf20a6c18e8e0100ee0b740468fb3186a03ac3388d5d00d636e41be835d0d1a1b1468a8f0700aa041c12181dd002200d47af817f1d0d196e036865a8d1b069c346462f836618ba72bc29b1cad3a1e0108e869d5f02147814e9181c63c1271ac29b1c6908f6044823c9d1f03b423e4e8381163e2a39cc08b1f451cce22b8ef88e6302147aa472f8b8e3a3a396c1a91f6d1cae07c8ed08e4f01bc7d8472583523e4238fc44f1f051c6e2e38e8282cb021c0b240a1810a028211fc089047d059e043816682d7021c0b543db80ce0f6a1ecc06707b10276042809c881b022c20643df80ce0f7a1eec06707b905a60438168841f0194107414380c6050a09fc063027d05060318140827b018c09e440b8116102a04fc085013d028e04280a284870224121440f8116103a120c08904811c5e0358ef68d6f1cbc35b46318e5a18c2383c72d0e0d199e39686668ddb1cc47c2462b8e6218aa36cc7310dd91b5e36c86d68d871b6436146b18db21ac2352c6d90d491a0636c86808e2b1c5c38a47118e561c7a387c7390e351b3636687108dfb1b3437e46e18d9a1b82386c70f0e4d1c26392870c8dbb1c9438446898e4a1a22316c7330c5918ce39986dc802f18cc00b46318c62005a316c62d002d18ae31580169d170c740d8829b06b93a2608280631dc939fe0d38eec9cf70244759469d8b8e3aba2f4c5c70bd11a5e2e38e8884df0244137466f8b8e3a2a32cc06f1cf502d604680b48a7b172429e421380da084a20fc093083d085e0368216842b01b410a421980da0862129c09104a50936048824c849f024412745e18b8e17820a6c06b029901fe034807e8167023405940b1811a02c205bc08d016d051e03581468a77172429d45438b92150a29fc5c90a7d15062e4854080f701a403d45e38b8e178a2f3c5c70bcd17962e385e482fb023c0be43e580de0f921f3c06f07cd05161d68e908193014473f40798c3e17da03bc077028a385c7208d9f1c5e0194149808703c6371c0d380ef0cde333c12c8183047e1a5c34e87330e1e196432980c9013a00dc01c804500f231aa337ce410cde3f127ddc5850bed3e7e0b081d6828b01dc0a28d991c0238ac04381b1063a0a7c0f182430d3a1c3c33e8dbf1dda3ccc68f4eed810e040c0c08164828b05147768f7b9f9237e27a8c53300693cc635686a38e561a8a776c14500ee3bb4798822118013cc60358f7b1e623d427bdc29503c6040c71a81810442303a7a8c22117b13bb614a806b186a36346dc80eb03620c741be868d1e623452346c15b030219dc0ea414580ee01ac3468d991c0238ac04381b1063a0a7c0f182430d3a1c3c33e866f19923bb46df81831c6a040c0a28d1e9ddb021c07f810702ca061c68f468d80ee088c34641459e6a051276bc0ff020e38d4738ce710306060464a4e719962061c67e4e5781120c74121869d0e1e194c71a8005013938d604481b1063a3ef40b2468d852a37e46c6808903620c746dc80ef0cde32ec12c818304821a7438786530cfa3d4233bc0890d121a1439287330d3619dc7cf466f809a01ac76b43998c4e01f61a28e7080ef0e6403b8e171c82367c7178d6f00ca0a4c04381af03c6371c0778fb3199e09640c1823f0d2e1a74399870f0cb2194c064809d006e011403cce5700d201f403c83ef1cb6113c72c407780ee36647008e2b1ac6021c0d8831d020a0a7c0f182df04861a6434b869d0e5a1ccc387866f0d8a19f43638f7b02ca07246df4077852a3ecc77680650d1a364c6b08cc101ca086c6f080511b7a0df40c18fbb02ae38e4043806900ee01f407d83fb07ea38dc7198e35085a01142278f049f7706c43638f4903a91a3614a808903c61a346a38ca103620c74072825904861a7438786530cfa35340c18f51813a00140b2468d83c60224032829505be3d4465482590d1a08fa7a8c2df036a078c0448295063a090c34b87330d8a3dec1bd837d061e3702776c2951bf236346ae8cbb011206c418e810504b2090434e870f0cfa3f2c0b246c78362019416f8f5087330e647e3467b810e3efa1cccfc3073238046fc8d8d1aba022418e81b1020a05ac18e8089052a19ec392869b0486) (ReplayFast.packedGroup 6 0x3f45e28c0f18ea060c0d382890f5f2fbc6308f651ee22f6418d81031e8d0a260d3829903c6022403281051e8e0c6c144837306ea0b747448e970cba1a562298fbe85130e2463040a381463d8c630427d84fa0ae2051ccbb012a028c0e08d3705121c5c0cd8695034e370234ac2991dee01a40f1808900ca37bc0288dc10d2a1a0c0ea837b057209547ed823f0f5e3c1c06e844b1eb51a5634a8ed885130a2469bc2090c5f007474240a38532078c032872d01460a2477b8d37038a35a40828def019237043178e511e92394a317c29901120fd47298e4f08b618ba6abc66b1db534de03281e305321cb405182891dee01a469b8d69003600ac14c81e3020a3d1c18d8def1b82080412a823f0d321a6c77986891e3134de396829903c6022403280dd08961bb47ad86831e0e090c11f831b04aa355c15c8ee71a9911de293853a8513060c6e040a3812a02241c48ed1057239c412a823f0d363c1c7b686891eb6194c144809d0146075c020804508ee34dc35c8d3a99770a640f18cbb1c3232c40d387171ce232540818f47063633347b8c1c107120bb41b94cbb8532078c3968fb3194233341c482b904aa08fc7688e7119753b667c9823e9aaf0a64044806501ba112c77f8ef31d120b746e080dd1db20dca65dc69b1dd22dd608281668e5b069c0d78d4c8cef0dd41bb83431fc509f612a823e839f08cc14c81e30112019403b81cf01f203d407e8c0118d6303c5e28fe118ea0c740c186771e8e090c7f281d7000a3c1c3258f5b08ee027a0e7c233053201dc0e78d9f1802361470c8ca904fa351c5ba818b0e2e33c213ec2df1c3232a413e829903c6096c73f823e824b0a640f180650e5a011c080866d0d223c1c09281fb047d2dd677b827d9d4e36220e7c2330532078c03b81cf1fc209f45ba8c6b181e0c7471a8fe50cee00143258fd496eb0a6477b8b751d4e37ca5bac2991dee078c7598f7116ea1c5c7538d0a96eb3a9c6ab427d812a0a640f181831ce2303c6e3831d04861a6477986c70e2e35320e7c2330532078c0e78fe104fa31ac18e82430d363ba40b4427d8466078c7ef827c91db0e3c161427d999e38d47b8810319421c5c64a41cf80ee08cc14c81e3011201947f08fcb16ea31ac5e28c0f063a023465d824304fa09fc34c869b1e0e0ce477986c91eb61b1c2258bef00d603740e18c7908be31ec7bd85f70bf2187c1af81cf11d93f2e14c81e31f663f2c6674fe787e601ea7f0c1b1034e371a7e5ce71063a1c5c1218ca10d323bcc3634cbb82fe3c040588c0f00aa06045ec42339b1a37e47f08c351fce32ec01c80e11f9636e40d38feb1ef21cc432082330cea05a27f5c0771b1a3f8461a8fe7197636e40d38fcb01c200e403080871fd603f470e8f790c82190c32386ed0c9a1a2404f847703ad3fae03b8feb1fc230d47f38cbb01c200e46fc8d8d1c2e3fb46c68fe71f9632ea7f3c07701ea3f9c7f5cf631c193f9e7f58df91b1a385c7f38d8d1bf236e470b8feb1fc230d40748fed9fca19047bc4feb80ee03d47068f6300ee03d40bf8d8d1b72060468a8055016209547f08c3501d23c246eb803d1bf2078470b829b047a3f5c34c4fe9807a3de27f3c005000e38d27f2c31d053619d434a8fe50022090a7f2c31d036205927f0cd8d00ee3f7c6dc8fe11c193f8e166833a9fc332ec071818301f237e47f08f631c2d3f8614d8ef71d4e375a7efce1900ed3f761b180dc9fb709ec2bd81eb0a4e081a7ecc1c51f5d3f360e28e8c9ef7167c2ce8f558a5a15ea78cc1d51e323a2279ac50d08f938ee1cf83de9c3301a4395407780ee386471d4ee5838201ac78f4e9b828e00c474e4e4983ae027c723c64d0d090c7e239831e9c8b11bc1f34e438a4e15ea700c6670c9d36fe0e086c49b333c4c0eb4d63874a11bc74e431f8c22167a03bc0771ef638647008e2b1dca332470082991b3236fc0c180e31dee37a4043806500a20c7c7b28d631d0a1ca407d8e471d36055c72483fb07ea390c72280451f993a6e0288e8501f6391c3948f3501c6060c0d38f551fb2011472183fb07de392474d8e449fb3027412a82011a3f00bc097431f9992380414c8d991b7e060c0718ef71bd2014404380651a3e010418f815d1d0a1ca472480fb07f60fd47238e431c8a3f36216844f1d210c7e7008299034e078c0818f47063e0d2c7828fcc9def096c77b4fd78c8a3de270cc2231c313f5604f84db03ad3f4e16483209fa310b404f4e199b1a38646fc4f7b9f663dec7728e009f9f118c74e4fcd8cc61a0c09281d51f930b5c35486d106fd3ef628681d69ef73ecc7de8f7a85030a0c14085f687170e2c2fb4fbd9f923ecc1108fbd18013d2628384a703ae3d2409f4fc99c3236327e3c4ab02853f163768eda9f87127c0934eab9d5608027b7c13f1ede059a7dfc45118f6184463c4f1985ba3c627dec2231c313ede01382009f630c6c1b94fa38bee16141014f4782ca3d1c1214dcd9b92114c2288dcd0c22372a7c8c0511d093e2e1cf83d89f0b118c1f44f83887e02d27b0c583050d0a266588e71051233f27afc47101b90a26020809c850b0a242fa82849e2b16042fb4e418c220dda70cc0771b7238647204e878382052a70cce0d01de069c1488fb3197609640c18ef71bae014478a87291d0a033c07d8e1d1d0e34547b28d5d00c6055c70f83fb07ea))) (q (q (ReplayFast.packedGroup 6 0x3f8403b80a3024a19c413e86570d2a070c6678ccd02aa070c0b08d750a2235a40f182991e920c74121869b1dd2070c06b80d3071e0ce433d816901fe05fc0c181cb19422a0402a8ecb04fe15ec396c5351ea11a563628fe10532078c667831d04861a6c77486c9199a05840aa8d750d2a17e41af81c902d11a56288846509f909f614c81e300ca02245d3872d019e06940e081c5172a05546b4869504f92e560448cb11b8209f632f838904f91cb65d38657172a1b1414c81e300ca02243968c0102aa35a434a8bd898030a640f18065011232c46004bd98cbe0e2478c4b958cae3dac5d386570532078c03280890e5a2e5432f8f6d047e0954672815517b235a2672c1e3053202240328c018cbe3db411f82551b822f661c482ba972b112c5ec81551ad235cc5ca8c010712113c30886771ae233940964bd98e5a35346e681051b820e241ba831b0cf52e9e32b829903c601940448fe117b2033c5d381070386308c72d8e5f08a2197c7b68ed898473efc6114cfd99fa114422d8e6299fb399c2278e64974f195c5ec80db1fc20a640f18065199e0c7411982430d363ba466681551ae62e54600844f1ae233945d3816899cb00c4085810d07d232a62a2854b0b892f6636281e30532333c18e82431eda194c7f080650466112c5ec837b199a05540e48d731c6a113c0028d71195203d4650842f013d32a603780dd011a32a46504ccd83c60a6418e8ccd1a99333e6e381551add2f6614c81e3063a090c34d8ee90d923a2c16f8d4d02d605a407f8ba782fe060c09580551941195e14c81e300ca2f647a4806503c60a645ec8d41199e3bb46678fe11a2a08cc32b81c3174e056c658cdc908a2372a32bc44b199e01ac672815b1d6632c4046865699cb112c667806b174e33947b44bd99a82333c1bd83891fc2345469f831d046633f412181c30d363ba4364835f1a6617e422580fd1fc22f642ce81691ef6160c2c0817f016e39c26a0cd2902b6370269fcccf1fc2345418e823319fa070c5d38d33820619ea5d3cba71a753456699815b1b8d33f61bd806b063a08cc121844b0d361b2474582dd029a339601486571dad333e6678d4d02b63392667c15102aa33f2654cf731cad308e14c81e3063a39fc121427d9eda09f2600cd7308a635e25eccd331a8234fc0d8845f04652e9e2288d3e8d2b35cc2288d768ce3049414c81e3014601dc3388c01181e0c246308c010d2a03f45d38f6318d52e9e34a80fd05322f640d381e300ca0c7411987af04862fbc34d86c9174e2f140c18f931cad2e9e14c806b089603f4046869901ba070c63c845f18f63dec2fc8f9c8d2b318463a8ba718d60a640d381e300ca02241c48f6517de04147b180cf01ea2f140c18f4706360dcc1ba82dd0d2a197c31a820e97b3015402d8bc5199e308a5d3c1a703c60194119845118f21ebc7b58bee8f5f078c14c831d04861a6c364810505be38d40e48e8a8613303c0d38bd91ee2053c3d783088ce3049414c80770ce23a94654467181f23b44753829903c619c45d348ed9a5237040ae8e508ce33a9c07c80690e5639c43388f6311d9333e0c18ef699533a9c6c28cf11b123864654818b1ded2e9e7d98e71174d3336082867a974f333477b8dee91db333c77b8df28ce338d447681031dee3252092c0a300ee2e9c6c68125186a01846dc80e902b605840aa8e0d1a2a387c6ae81071eca3da470b8e210ce2112c228845b1c3a386c1f881491d3a36c617482f51a6f0ec45cec3af0b8919c66dc81a7046600440f0863d1bae05fc78486708c7b022414d8ede824b01dc75281248467022414d831d1e35049603b80a31d4e375c0f080f91b1a34540818db9029e06047068d5d1c6a34dc70b40a3814604941198c4701d236f2119c125014601dc6de80e31c323302092c0a3024a03840748cb101460494074823300ee08745ce8db10c7a370278bcdc119a70e247a44c7787560f3a092c0a300ee0494363cc011c3232a40718d84824b028c11980770d8e04947e58e1918c20e2460780f11e9231d234cc27f1f0504960928f2d073918c631880e301e2334a318ccb101ce37221cecccd01c63702092cfb317b23dc463080bd017602e460780f118ea040c0f18f47063601941c48f171e762fbc6118125008e0b741b980db038a31e434c8ef30c6204fc1ce84a7095631dc63783f11d391a6605e80df0d3209f2796c0df1ec51b1e05180771e5a1b1c7e5cea5178a038c60746c79e5a08cc05180bd00ee386460780f118ea078c635831d04861a6c36486c7020e3efc745837b1e913efe16e81489e5b08cc0f180a300ee3cb41848e191f450b0e7848279033a0d1c1614fa39f46040c71a8ccf01c6371a7d1ccfd01c63252184cc6b06122f62796ce711c323dc2363c1e318d62fbc18e86c71e5a090a7b8cbd90302303a051c233044a028a31ec0f50c793d4e1fa807a814701dc0518c470466087c7538de09e9303f41604f199eda08fc773c25505753b6e22886ec9d1300e47bc4e53871e17da727c2dd0295342e01c842d1ef232ee7a9809e8ce339c43388ca103063532051c0a3044a08ca338c17f0ce232d40c18db091db32d47598d0a8c7b09e402b80b50c7a23b47d1463d87220b0a144c63d05c5073e2c0857a814708cc03b81cf0146300407c82c107123672051c29903c6028c06780f901ea) (ReplayFast.packedGroup 6 0x185211ec1ef0425059618e8259047a059400280111a8108f633e8ee91eda194411e80070139395e1a185f69a830a446a04e51819a032c1d3805d0069392e14c820e9c8f01741e94e4382260532099c193026538de079807a9c6b11b42b683b5083d38c60a3830a8feb0cfc3fa4e2f8e8e1db409187509c5b34343c281210f31343608f811d0fc934266848d0d09523362710c33f0bed387e2eb86129c3b189c74f440788063e142034e1b809e1ca26e3c5d906d2371a70bc417088d37e6292853a9be70d242c480af05150f261e083c9006937be04980911ea937862e988ab8c4a178a449c8ab09b2224a3bac093011e13523b8c77109b21dd26ebc02b042533be242852099bb13643ce4cd599f233bc0c18c8c9103172440ec5870bed2026046809105160a142c38da88fd30b1c16c47a1811a023c0d0478b99e6060c642474b8126023c27884d4892b1254380c347011a00a400d808f025e068224ac4ad092a1e2c2708808895b12b4380875302461dc2380c11f023a1fa2256c74b0f1204843ce44958126023c40e84e10f1e1d2c3c482cb05b2135c26a86a7092a1e8427287010b9e04dc25984ac903b00a400d81291b9202440478771103a1fa416582d90d4e1aac44085cf026e0b8c66e831d19a937362e78eba8dff1ed427088928d631ac437f4dcb811a00a400d808f025e066a6e4c0d3005205326e3c6210c2d37061a2808d003602440158ea11b7f194c1464db98e221b026d8c0cb058136a600d802b040d369e046808f1b06329c0c58cee9b4b124c2224da381960af26cfc1ed042936767bb8d8d9daa04f26c4c059016907d60f981f50b89361604482910cbd35e60f282149aef333c1a480b29aeb03f42484d73820a0f5a5dbc0e501de2eda6b8c0551adf03d413580b49ad306f4198817c9ac309a46aec1e704993536213842319210c2618483de9a8f00e4213809e9a83096404e8f3d1e9d34fe7748651013d34ce0248fc29a2b127c25c4665893e19947bc4cfd8202041464046658cca049a1ebc06307ad33c602f803499cb187c3094cd38bb617125e2c45d07b122f60dd810f029922b60de833106e521d6198824c908f03d405a46d39d6a1b4a411c2370b1a38c23fac361059a0cd23e5c0af03451ea631285f6826704240be412d8266007409647438b1a17fa1eac7a9117a1fd42e3874307aa17da3a1c085011222b42c387430f961c843528bc48feb021c04483430fea208c16483270d821a8c42343d58c4621d21e6c3cd00420f52667c0f70169222e2f085b90a791ea63d484e1111523061a98324917302140448bee8e871d0c460808b011215fc45c4ccd8c4e1462658c2c706ae0b8a1d4c5bf0a7a14ec02f83a9079d328635f8eb50d7531ee1248ea2917322e463cc58d0ac931d629385749847105c2684c0f82ee134a5cbc52b006923b62e48fba914b14ac29480348e871d0c30f8875972e22923a1cb97114a13c44768b97114a13c43a1808310e92f16157826297670d042fb487597662f1443a4847810a02241a38349108e1f2c5f7c2b104c52ece20b84d517661342476c8ed17de30062dd84d097df2e5c4528bd98c26166c233851e91db2f64476861297b3174445e4bc589be222a5d9c5bb0c2e06f4309859501ba2e9e244851e973b09242bb4b9789b2222a5cac2c9064d23b6236859a8f5f0cc4792472b8116116437646cb803a0802364c3a507da3a72363c05901651a5602d82068cf71934372467180c612ac3998e990285195e0c5809c8ca7172410346318a5a15d21aec29506fa197c365835c873b00fc1afc3d906133ea47bc42e9809a02ca119c4670b350826068859f03a314b42ce4125813a391c0eb40a38afe390a03bc17d022e1342039c077014601cc0928df882d301540974125824a089462341259b2636f47168ea71bc203e4034808700ca3a943958d1b1d0a01fc660815d029e011c00e80531c7235841048f691c660ff41fa8e2f19fa38dc14f842d1d2101ce051816900e605a403b86c702d20494051807704660ba40e88c6102d2037c76841d18176037c14c81e31d4a303c07181d1178a015434c830917de3d940838c6b063a090c34d86c91d160d7c16e85f9029a036c0e18c790bf63dec63d43099d4a1ebc6698c6a85d30a640f1830905d20e741fe88ec873b037c03d804d07390ba603480df0e5639c47b18fa284fb0ff403f423382d201dc11980f10c62386463a423382d201dc6078e190c6105a6092829903c6019404480a300ee19c40b48b971b0a056c0b081551b3a33c46d38d47020e3d947b48d9f1b5206ac1198da504fa368c22d869484fb0fc40a48db11f9d08ce6ce815b19e205546a38f651b3e06ac0838f691b520a640f180650112114432f8f6d047e09547c686c482d319c409280a300ee195c13e81691b7e3c5c0aa8cd31ad105a603b80a3024a19c413e86570532078c03280891fc205a411980db038e041c32981610cf639747258e5f05d21a5632f8f6d047e09542a2c0fd05790ba65d9845f08b6398472c83f102920f9c7e782f505d215145ce467b84fa195c11981c7020e308a329c0fd0532078c6e3831d04861a6c3648fbf1eea3a2a119c6c51fc203f414c81e300ca333c18e82330486112c7b68653199a05840aa8d751aee116c6b8872707e202342478ca1084200e40c1809e82d3)) (q (ReplayFast.packedGroup 6 0x2f1c111821f1c5a2fa45f182b904ee3cec0d141d381ae01f43b6806f00da01a43b982dd026e20fc44c870303a630143e582df1d161fbc605477381ae01f43b680d900d21dcc60a87cb09fa01a4037806d019a01ac3f585570ab2170430882c106161f5460347eb804a0064444812f0fe6048461b477380fa03343b6806d00d2009400c814f025e2f3c11182c117a51c561a1871480fb01f43b6c77309b21db22f2c03f1ef20eec31986428bbf19ec04f407d804a0064097807d0bbe01b403585e519b6056c6a445e582aa054461b45df80da01a40128019025e01ac5e78be5029e301203ec47500fa18942f285dd0b8e0894111821f004a00640978069004e1fac2ef8bd3179a0e241038bd71cfe0b7c40645df8fd6036406b80690032009c0a7881d0bbe306c27e8201040e161c750481d81b2035c0348019004e305460184fd1d9e08023f5c025003204bc0358069004e2f1c5f48be31c5a0e3c79745e58bc6174c74544758baa0c344554401903a081a03ec07d08ea01bc03580690fd610043128ec3080a17843b188050f96217409b8d7c880310043f5830f0bc910063f5807d08ea01bc03485d5080a1784200861d1016373a2f2c5e51ca91fae03e847500de01a420287ea90c70b1c7e448418d521b4441dc2b3070520662548d50873b0e7c1ce48039baa089c6ff47d58566200a301c21b043a315a03ec6030f9601f43ea880b81b2035c27e47ef9c8215623f5c76310ba12d443147cb81b2035c3e5460380fa01b430187e50fd6089471147eb80fa180c03587eb1af61fbc3f2806b00da357c1108f491ac91fbe03e86030c4a1fbc403c5d30bc11fbe3bd84b511451fae03e86030fca05643b984b10ed91f96037806b00d231f45fa84a918e1074e03481d31829180e3f2806f01b201b4301889c8fcb174403e87d58c3a17822f2c0d901ae179430e84fc8bcb036406b85e50f97174427e479998ca055c5f5477f829e2faa347c68f02aa056c670468f99f205446a54143841e1a3c0a14769804a006409745df80d2088c62c407d80fa035c06c84fd0bbe1da4034806b0efe08945fa477f80fa035c06c84fd0bbe1dfc06b80d909fa01a40128019182a053c0978bde8eff08943b4c06d00d601a401280191876357c0a8812f1a311d7626c88948c07174c0e8c55703a215622efc07d01b2035c3b9877f0bbe180c3aa875d0c4a22ac2dd84fd0ed20de426e8c0f0e8d1da672683590eae0cfc1ca475d8eaa01f43bf80d901ae1d741bb835709fa3932301c0d700da01ac18085d5060e22ac16683748bbf01f43bf87730bba177c30187d50eba0c341c787550ea2173416387990ed217f23ccc06f00da1e623b4c73b0d520b6416b811b03f6136c26e874d0ed21f2c3a347d586f60a223e9c3571d821f061bf86d78dae1cfa301c7510c061d741868755058e17343e08ec10e761cf435486b705ae087c17047c186960d6435787568c0701b4035837b061e180c1a5835306160b343ab460380de01b4159837f0d9e39b430187998b1615643bd471986921f2a38ac17703391c4e35482d88e0722640e9883e80fb01f42e880d9019a124c00c8027184a081c73f8868880320c43b181d310c501f634e84af08020fdc03e450f980a088c6034289819a0b020e5c225045a36ca03ec4010c3a1744389830d00fa072c381850e83970a2430e81cb0e070d94357c33f072d0a260128019025e01ac03488991106202c3f78773024204dc66f822d178d072e30e86af004a006409781f90e06072c41d87508397072c14481210f811c0e0fc806d043e2102144c7d30fd61f943ea8785026e0b2c2e78497068e3ac41cb870306960a22357c61d0e2a0e5c1a586af0fa61d443f587e50faa04dc16585cf092e3b1c17146af89b21aba38ac025003204bc0348027068a0d1c1008bdb1c5a38ba357c61d0eda21fc40388190396173c09b82cb1e4e1e6435383470d560b8c1a5807d072d143e0128019025e30dc38c8ce70fca220c3e08f270d5e1c5428747c183f207ec3e08e9f11092f6e681822d17991f1e0fd87c6908334041148d0e907707ec3a68e9f0eed1c4e0128019025e0c3c5ed8c11186e1c64389884109b220ea38cc8190faa04843ab4713804a00640978c3719ce1f94441850f0e261c6435486d71e4e08a41c14ce799ce13643b94ce7824213643f74c3780da01a467a8225179530460128019025e03340368069186e136442087ef0ee6048416082b317e32f4c1128d0e97b701b4035836f059a0c2a200c06f00d2009400c840117e20c340978c1117b630de3b6888303a620ea5edc06b00d213643f787730242339c0aa8bda982301b40348c11044a36ea5f8cc25186e14e42e88e7f00d601a46ba8bf1113a1dec09b880c9aeb171c066806d045a089470182c11d420af261bcd75184b01b40348c371bb208946124c3780da01a410f822b186d1a762e8869c9d9f09ec7504ecb844208746f14eb391323a9626c887e9d3f161c2a14e8b914613644444e7f80de01b4738c5250aad35d600c8027040d01f631285c701b2033415e807d1ae9399e75c85d107121a726dfc5f31b7d399600f82129cc7191c3748f9507bd39862b885730aa107de2df85c303ed397e129824f059a39761a083369cb706ec0a34e37809a38da72cc0531d9d1bbe36f86ee9a8314b42be467d8bb2) (ReplayFast.packedGroup 6 0x40361168c2e901711b42cf467d8692149c2c182490aee202c0bb867d067218440e286769017149c2c182490aee15ec04985c9201e40341a481770cfa0ce4750880b1f99403e2c18e1ca01b0d2405282b70515402e24c841e9d8f10147638e84a01305dc26b5007819e0dda802c5db0aa5303e2788c0ea00717341ab858d05621f02800c5d319df188c25f85e08913188c25f8cee8903122424080dc98b314bc62c4fff969e13645994ffd9e8211f27fdc6d90c952fd61488bf49ff3218c16b834b0d5a0ce43518ff784620982792c3570b1a3c927fac65d0e1213aa7f9c30f0d392cbe26c8b2e967f136459f4ff182c606724fdc4d913f53fbe6c787378e6e3bda7f6c4d913e50b6636982d893ef13644fb4f6582ee0d0c243c48705aa3f92243c3431ec911fe23f84869ebf01bc7af4feb9a6e0fa27f2c19d1fc705a40cf4fe18a76017c10045238a4a148a7cfc11302911a4634886e49d03130c7404f659f3e3d9268fc01f1a3d3f7e02c81a09fb716347454fd5912a0bac19a4f9f803e00bc7cf4b17965a137c58b4fd193de137c4fc49eb89b227aa58ac0d109f927ae26d89ea93db27c426f89ec960f2c5426c84db160d2c5659584df16293f2e235841e9f9317b42a14fc38a4a14fa7dfc01f00660f3a669c5c90a4a334a569cac109b62b4a7dbc2af04c13e7e0978f9e9b4b023404980cb01aa36927d4c08f00463e727d1cf9506693e7e1a1819c9f3b0cdc19c80911f2b0b4c16a80349f270ac41bf4f8d824e3b4c0eb4f858c420d9430b47c18f8217fa718c361059a38c27c1c1fb05ad3dce2ab85531ee311c474e4e678b0a399a7b6c5c90b0a395a5a6ce8b06ae1f02598cb31169939a673486a30daa0dfa78bc2cd06de0cda598c4d9166125a60fd8ef692bf25a426c84dd12bd25a659484e112d1357e30e8f168acb0cfc6af86210ac93d96127833a9eab170419a47e982361fa27a8c5c7059a17542e24f478b7a155a79ec2cd06793cee1ab88629e5f084c2ab4f2d8b6216cc2a8456586ca159249ac4d912692e5e2a1853d07962e5a792c7c11d153c6e26785c49e3304844684f178ba2184a77bc2c705ad1a961a186a49ddb16d42fb4edf867e0b341b0833692b316ec269495192a62bfc4a884db12b12bfe26e84e315fd254e26f84d909c2254a76cc96109c62c1a28cc4610a313b5e230841e9dab0dbc2ec86169d9f0eb4234841e9d8f0ffc02984048acb159430b4eb98ba6156a758c3450f5138be30e8e2e972b058c5ca4ea9806200840974487890e0372748c5c70c4617da745c5cd06ae17fa741c11b02c6068273fc16f033d39ee310861283e307c47e94e67878a37e26afc3651abd398e29285d30aa1395601082069ca716c42fb4e4d856e0a3a6afc6211abd1ea62e387a89c972e540f88f269c930d4c54346b18d620b6a720c1ed04a5357e30c86170bae357a717c5d10c2d04c608481309c5b1cd42ff4165852a0592092c0e3024918f60d8863c858703d41614c3781d230da43fc0e310fd36fe2f88dbe9c4703b47314e0381d23e7a338c1b70ce135ee2e08d7a98e302346384e01836605aa6ffc0e71fa1195e02086569a17039c6854dd988b23a0a39cc4550e711cce03387328e6300e43984c57889a315a441c041110537560878e5a976f03ac5db4d8f86ae3b026bbc1c51c8131d607b8d768d3303dc34c471b8c461c6a433c57f18e9207630e881c8fef187475c47f182ee1352352c1770cfb134c2e1833a8ad7021c0448b948acf11bc36445658b7a0cd2291c5e30bc2154c2a882eb08de1b24764853e84c712fc43341ef8a46098c0f745238fc6137c3f342638b120abc3dd41ef83de098c3fb41ef8ff617b41ea85d31baa1eec0f785e284c715fc3f841ef8ff6095404280890ad60c340f787210d4a098a0f7c55d0be217b4043808b0112159463c85670b160f5440085230ba6387c7338553112a084c0f784cb1b1d15ae2f6808b010a02243ed830f04c615ac34f86a30e1e1b5463c837f10020d2c33e456b81160214044858b1baa1eec131869f0e1e15943fb856b0ad20aec7154dd58b0e1fc26c2c02f003a081a03ac0750006003c1844d7b866e0cf41a08e7a9aeb079410b4d738b82155a6b2c5270afe14f21edc39f07b5357e23685710b35355e0f18e4a9aa3187c30b4d198b962d8a673caf70b1a2bd2670c5db0a4a154263ec33b04d23aa2638c06901e63a32632c3fd1c6d0ba607982e898b314c401a4c578742108c2054c3b86f20ddc19f833a912b07b412748039006088444a4c37835e05546ab868c9253012c1dd4921924207ec4944c25896612d45954c1580fe1ca406880211d3921fe020887e982306340eb426f865209ba605c4930a2f145c2fb4bf59e9e3db46c24bdf8866123a5edc1b7095604fa44cc433079d225610e8de6910b00647db48838316038c04f487f83163922381c04101c61c0a144c289107f0e44729481d8ba21782406c177059a0cda3f9c5250a7915660438e908aab15642dc85548e07062c38147ef882e15d23f5c589015e11223eac34306e91f2e0d78d728ee7060c5e44703813e380409341d38c721aea03ec1d30eda01f40a88155004a00640978c3683a701f43b6806d00d6074c1128d4883a701b403580250032056c097822519b501f603e80cd0eda01b40358069004a00640e98be5025e)))) (q (q (ReplayFast.packedGroup 6 0x13644b550e389ba13644ad50e1882213bc26850df84920b540bd8ea2a1bb024404980a29e0309ac78050db9d4e0e6a86cc1fb13651c163718704a1af05dc76f50a7886e03dc85350d584921fd2869c6e30db5434621e86c68bbf039c67d84270bbd433e0768f76925b2584090892ca19b176c1854327859208dc19350cb8b0643262968576840b092412582048ab7424c2ad50c7848a3a8a862c5910aa1430e2c3853c8a4718743fb85231abd430620b87f0931b06fc4c640eb80c203ac148865ca17f17d40cf4fa3806600ac013801f06863e8a7c6c1e50d291bbe08081a91f1910361d0840d0dde0eea830c04d20c142f602b8cce9e370d6416583209b073c6c19d4ca7a17a360c653410d8212043426950bd8316329a651c18b0302328a716c5bb1c5942ee2548724a17306ac0788660a16f16642cd84730c2d0f9e23183e6a16b39ac1a6863ea16742cc114821f1bf542ce6f182231ba533d6310906f0c2d32be6578c8699db3f3c010807a995f33b40c18cf4994f32bc0c08ca69b07061c6c150b183f6281a6b5cdd701b91e663cc816102aa35aa857c039013942b61a3819ea15707d412650a9837a0cc403b50a788c2123a1f1c3eb07c542961d1845507b1428e06780db091d0c8e1658322a143070c0a5505d896a41745e94ca58112021c6524fa58352427c7d2813ca13f053c646509d8d72148213ec0fb04f9426e0288207040242662c3853aa12f0d242c18e90a12b188c2904fbd81e23ef2849c1ed04254246027812ea11f11a41d683e8a11b10bc133508b84562f3a844cfc709ae134c29f83a71f9501f62bf807c8b1f117c2c75087882e135a818c4f109a51c4e09087128a3313bc28c84d0934b269c818899119de174c4d2505b84220802818c9a309b226827e3c5bf09a6135c1da8fca8e1713ac0b38ee30e153ade2c087a89d6701c480842418b9a0902752c343066e16dc19c80911cae16042c48eb69b9f0e8c22a8067011606bc33086f30815005e1d0804b002d36de01d8103030203a40b3905b1ef124a621189289afb06dc2538d189a93116c71d4cfb88aa0e8c1ef4cdf87d6358a606c103034e059a464c507035a380a332c03b0cc922860db8fc68fff127c1dc47e587fa03ec28890308edb15c42ce44b582b6055466f407d8a4e15da037ceb300de1394464406f80fa2284281807d0eda01bc034802500321f9403e84b500d601a41128be08fcb12ac6068151025e33ea25ac06f00da01ac6a484ab1b6d01f603e877d114201ac25a87ff0fca35f40aa8dce8fff01f4262475d8a5a2e7206cc8a11d4a228406c87f90ffe139c03e40d981b222843ae807ca10b0b7418a48c980fa2322841c17706860cda2b2c5bb0aca1342840c2c906451d76273875ca0ff03a40ea907d9e263de2464c88f09b2228206cc8a11192036406b84fd113e41f4447802500321df409784c50242350a464c8c909ce227a66dc0d7004a38842fb834702f922a635e83209147336c0358069044a2f1a184c4ab0611228645488a31142407e292806f00da407a5cec583173941f644784b1115141ee2a782148e4b053c39250558c4e147a57fc4e115fd31c60e28c709c2f160470b465781c6195a7ebc58720a93bbe0a98fd69c47018c777435d83560d72291c5d30a451c960d48d18861305547118e970e4a004c00283089d2701447495079856e0372836c61f20d931de02e8c76a0ef013c03d50758c3e1472839c2330c3141c609186baa0df0dac06e506d89e2147a16cc2d9208d41ae129828c9c9b0294726506986a61f02833c08d0126111a832c08f0126135a177c2ef0b89418e2dd85bd02313ea61a1808f0122034c33b8fa8a0c303cc05a505f86a6272a82ec15b029e2fa282dcee30c8541662a685c495a70d1c0d14ac595a6136426f8ac4a0af176c2ab50558a5607f429e50538346067c0848f3e94a3294455f4f9d806a05cc7ce477f846e0982347c68f18121dfc5ea504583f64112828c08f01220cea827c35320892c5e2f781a296132c2458b4ce9812633a24c6c1c5066d262e4c584d91319413606582b8a02b05d480a504b89fa1352815c5270a7a40ac824c05f0a7537fe0228dfe9fc317040f48fe08d9700bc3654ce9874e00d25f9cbf319fe2f740aa8ce89a9f002c3764d19820204fa5f9cc1317e6056c6a74c13829e0544609423f8abe08fa31cc63905ad2d2668c8b4882db05b40ce5033a0662702658c5cd19611f2e25587ca94a32a341a68a50a08f0d4c1c050459f261b4c7935043893605d48218fcb09ad410e26884d3083e05d474a42419dee0904658504182e2134a81fc237203540f62dd8f72a05f176c16785c4a047408c817503b86a62842765c03b1ef131366268c1d1d96374a81cc1fb1e4d40de183903582261712819cb65046e2a32815c5270af63d7429e42cf859e40ca781c0591e0531368158c4ca0670b4401a503188ca1232817ca5906b2287a816c17509ad2c2626c84db161140ae113821b185d40a605784449c5b170c181432586a638b4192502786a60c82626cdfb1d96313203ac06700e9409602e812ea0470d5c1a98a168e7b1adc39e5021861e178a80fc5d30aad40761688302a02340446fd82251899406e793835303e11cde39b8e8a9017202c2bd501985661f4a80bc0a5033d405624d84d2a0270d3443150118446) (q (ReplayFast.packedGroup 6 0x8c2ea82570196006c048802b011e17bc2f1823504ee0ae4100825b1b0e377c175831d1bc909de2ea85ef0bc608b4112808d0052006c047834902520d3c13b849506a21d4c3c481c919ee32b40c38d8086a308b423d801b005204a41a881c9023a33da24ac01b005204a4046808f0fba1e4c3b0811d195e33dc17884b4869f006c014812904560234047834f0fba1e4c3b0811d0f1633aa1a7c01b005204a4115808d011e0d3c3a98789039232ac6bf818719e50d3e115834f08f71e546778cdd0f490d3e00d802902520d3c1a8c76719de1dc21a7c1c9023a33ca11ac5f5045608b4014801b046a08bc1a488150fb21d6c094878f0392047467b827719e508d6115822d00c2032c049808d0106006c048802b011e0ae4100825b1b0e379c6598ddf1bd2085417882eb08aa0e8c07080391bde354c79e8de5104e06bc08287bf053608d476e40238046095c187425b8196006c01582b9069d008e01180d301aa032c6b582570196096a12bc475092a008c06980d5019611d46b5801b012200ac047877506ca30ec2de88ab0712095c1a7c20105db0894116822b1ba1095e046801b012200ac1428257040d074637f8701012e074401180d301aa032c17641d1909e1bfc04d88c7012e08b403080cb012602340418091011e074479e882d08f60ae43e882371c5638a465e8e2708aa0e8c0708351069e3bf223dc0cb05820d242be41d18dfe026c4638097045a0894069808d012200ac047867703a220b423d83491b620a1414587a10b0e1a522bec08d01220a2c256c587116911ee065809105721f4411b8df505d63892176cd6b0622096e1608eb282cb1724072c5871c39026e86e88b4812f03940b28097013622fc2ea825b19de21aa12dc2ed08ea096c11dc5850475096e06a80cb092221244538877056611ec62a423b9b4a0f148334239859a41420b2c0e502ca025a117c091011e0b34751416581960b0423a88be81cb025c04d80cb011e149467090570416039415282bd0582161c23a8edf0fe61ff441681f9045e1a4c79340e585da437406a859d02ca006c01582010fe603942c287c509be26920b2c08d005202440478587050a0a2c6e0834904721a741758f7d116212b45eb8bd3176a2f445e58165179108e6046808f109e1ed4159823a812f026c5fb80971b46025c048808f047212545db8ea3071216f445588be847336c404b40998ee62f2a04bc2ed013602644578257012e0d9411c4257811a02442c38be68473006c015820101ca3fcc3e840978472026c86e80d5011a023c2d08b97012e372c11187ab04772efc5fd8183180d08e604c809b0056084c0698091011e39c43e685d7187503960468091177a03945dc8257177d039612c825b1835026604d90dd012602340418091011e3064176880f0e8a2044463884f117e15f46e4882d17fe0d345fe8c43178631ac6278bed047208ec0728455074606bc0828dcf0cba3b74774809902cd15f686e8091011e0ce42be85f5183d203e04d8c19101e212401585250ba63cba407c09b0056203c2e888bb0a4a3cba45dc7f721ba03542cd480f81360bb486e8c2b01aa1684461880f117616341ab8c6c9857437406a859d1cc52ffe048808f188a31a45ff4c1f9d921fca60cc77509292fde065802301a603546b590dd0a4a15542ab85d70b392f9e1a0828a915f034c24a83728f9b16f46b9457d8122023c19e8d7b1e8d026e04d82ed8196006c74241d18122023c1b78f3c81370744457409781aa167c0158217012630d422a808d1776023c5fb80911856019c06982ed117615e42be85830b0217043e6887718762f9c04d80970c7a30c25f3c08f17ee034c0148105029a2f92176cc2b0abe30f20e8c2ed03a2024c04784d70b7616fc2e185510aae43a406a809301223dec2f685e3116922de0c181d690433bec1ec41d185da22d441085d301aa375c0e8484381aa034c27e4821811e024479e847517ce22dc410835310852f9e00d802b040e307c06582290582313a3bac091011e1f22176c2ed0eea22d25dbc091011e0d0419c47758122023c34e8775061a12543e4c33f06711dd634e8c730ee905960d8818302c91dd6065801b012200ac047820705820c3c79e87c9183208a461f42ed98e60bb434e88c7012602446208c610eea157c63347758c221dd2176cc6f116a0bb4186836509291cce3998fa71c0122c604688b1176e2efa458c0e501c6301a176c09118a622c40478bf9061e0b7417582ed0aaa2f9c30881050ce23122458c61d18e6032c00d802b1dd6155430882c1061e3b5410387c9811a024414288b10f9208dc4104eeb80563baa629c02b1dd6024c0658c3504463d8c6294bbd977a306412e8c3e98e7175c29690c498df439c8268c5f0eea31bc8324c69863a31a2637c0d30122023c2dd85bf0b8631bc2ab8c730c224392639c08f17fe02446228c69067a31ca874c0d30122023c872c2eb187531ce18e882c98df0244622809318de31cc2a8855f0a5a231a826c08d0196006c048802b21ca11d41038c21209a0b04142504da09a08a462850e58056084c619801b21c9439e00d802b042a30cc872c21f040e30825cbd0dd012231140498c6f18e6157c4638e63117525ae2c28b969277161429d455b8a4a156a49cc96b1276136449c496b89ba1384538493d9546137449e496192c2) (ReplayFast.packedGroup 6 0xbfc7d28c7e8d9b0a8464e846d192a11c464983a308e6326c14c8c89053e323c06380ff06360cc46408e01104219e2062c2a1193a11cc64d80251046325c14c8c89053e323c06380c501fe00bc2fc859504a60c6c1988c811c0219fc36684ed0a12320a411c2a1193a01d42338822977b183c2b785c49777114c22e8459192e324c64a80930e4d1bfe0da8063117605545de8bbf0c821914371866b027a002c0098bbb193a1bfc38f8c92977f22ec7bc4bbd836a018c45d80030012001401e813d190a19cc7798d790dd61c7c649854f193a2eee22982a31dfd2ee603a8146976f11c45cbc075004621aa57fc0f91ec529461118c8a934b03a40b08f78847f0a7411f4953844a2ed2495c3f50289235e0ab8c98917703c4641407580ea321c46b88ba9253088464348d780ea231e1128c8683eb07d4129413581de320a03ac07518fe033c09a8bb51d0a007c3e28212826b01d44618c7e80eb231c09a8bb5034a01d2463c0cf0426007c0f28e8507fe2ed209ac8c7042204d401b8c8b0452321402882070a4a426c35c87aa918f033c7c4821480eb2ed41158c85191a3b2417882eb18fe01d464148bb976a033c742805111750db61f88144834b0554641400f801e0f7a03acbb501d2323c0d280d701a62dec1b68c9d0456321464681e51d9235e446382f305ce0b742a38c930b8a01d464d81bf19fa3674648849b075523365da83ad845a322a1b6cbb501d20eb464081bf1936117c1b68c8f034a035c069806116f608ac6428c8d03ca3b2403a8d7905ba0bcc1738c930a92171408b83ab19223ddc6ce8d4f0c81231e2a78d7880eb03a40d280cf0956116c03a82950536322c644826984d20af21d6c36d176a0eb4649845d119a231a1d6cbb5075a23360f283fe875b04141b68bb5118e114c22c8c97192a0ffc1d681a501b62ed476482dd1b3a32441f58e9c918f041404381a50cb50db65da829d05460a5c6448c8f19160db41ff482785ba084a1b6cec906da3582275cc9701fa089c645414d838205321ffc22b19090bf60f690930f8a00da0a0c2950546322c64e80fd08ce3e8201bc0f9042a3a142ed8c7f19060bf4010803700a632341758c8f0282324464b8c8301e2018c07c807f07fe0fd4649844f073e0f6437286e91df618cc384882707763224210875b1cc23f2c64d8509095613aa1ffcc9707fe153c3e6414180a6324464180f905ba09f464c815700fe0fcc64984a902823a641ed48c38456321464682f11d9122fe2d28c8a8f4b16943d28c8a9177087c6424143874224a2006c00b001a050a17ec1a9035631fc17e8c8e9163044481a48a7992a423c6494893871235da43ec22d176921de2b884d68fa303ec64b80f90fa121ae03480f901b9213e13482ba90930c6c0bf817c905b06ac14a86ec904f022414d8efe90470a4c14c8c8b1de2322232cc3ad0cb10eae1d58cf0902b32341788c7e90233dd40ed480f8b4e322a404c38919191ff62298c9c8fbb32141148c8a8fb33a74068807a8fa316a464547cd8b4632723e2c2f119191efe1758c8c8f6b0fbc04047ab8b52325a3d2c21f1d4e32123d0cca121011e7613c8f028f2b0d2405281a28f273e4c3698f828f1f329c66a478b9c922ae23c4cdc3181205646a54773a04629423b8c15902be058466b476181d23c423adc75b1a7610a464b475b885a108c64a4753873e2f1237fc4710dfd1d162e48fb48dff41ec2a7803307d105060d484a902811a5602f83d28d2717ec56745a18b8e0c645c2457d88e20fa2287c5c706322dc225ac01307bd12b62568225043e3072256cdd3045630ba24ac8d712ba0484495447b88f62efc1118bba88f708941168cb68397072c287435184fa08d21a7c21f044a30a2176c2ed1b56089460142ed8456087c60242d98312037204dc09b17e1095e08a817c8137026c1118bce846b095c176823504ae0bb460d427781f641da12dc3572075095e114822b043e30b211ac223182d08be164871283a303e403f4073856242d2011c02300e6224a0c4c0d501a6024c047904a813708941168d0e8047035401680231d3a008c039808d0052006c047812f033603540698093011a023c26a84fd103a0fc4364844315fe254c3ce40738046035401680731d3a40041f4407381361f4403983450122189c046801b005612b414686530bed026e048825700e61fd4416874b0312026c4634189919a1c043da80d5011a00a400d8091011e157411b858d0b3a365c662818702563472039c257046a008c06a80d301960234048808f109e01cc46381d10e9623342ce83750cee163411787b50fa20afc1588ccb0312366a0e8c023046a095c039884f0122023c79e882d0e96074211cc5891ced074646380d5011a024404788cd0b3a16341a98cd1104636843e881890f6a0d240cf4073909e034c0658093011a0244047855d1bde07442fa85830b02153c2c882390fa20afc43e8073119a0dd441682b106a610ac6634257813608d406a802b0e9641942ce85bb0b7e084c2a942358046035401683e883a3024c0488d40812f16f42e0855081070b2416c4023812e032c0e88257046a008c16088088047008c12b80cb057208ac116806101260234041801b012200ac047820104b6378c6f48d871bce32cc6ef82f105d611541d180e11aa637941ec81af053618da11ac22b045a))) (q (q (ReplayFast.packedGroup 6 0xdc64682dd012e323c00a8c8100c6031403a8f5b1e0e08341118c8b071222b41b98c8906363b9c7a7409780ca31fc0148c8705be00de0148c87027a324c0328c7f00c6031409a81cc805300a40328c7f012e046464e8037034a2ed208cc0151902045c08a802f16f60c2204bc029001a326c00780151902045c08a806518fe031407f802f16f604645da8c83035200dc64e82ff012e085c16e8e22806f01940178213006e203a08cc06518fe003464d800f018a03fc01781350cb606d4647802f023104d60068c9b002a32040458113899a3252014c00d1936003c00a8c8100ca31fc06280ff004a00a40178075192e119464180dd035203ec5da8155099a3254045865a801f0094014807501be22ec06e8465192d003609e8c9301fe019463f800d114219cc37581b7095603140d8800f1e1d00360068113190d00360328c7f001a0b7c09a8c8e801b04f4649806518fe06dc25580c501fe06c40068f0e826b088c645813509ca01d416e8c8d07120ddc6af8316826b025c09a8c82812f0054640802f0112022c6448097192904d61118c8b03c6019463f81b7027a324c25580c501fe0f5c7878155213e0b7c5da8aff191d025e2b8817b04a5005604b8c8714a2005464e8097190e019463f81af010e04f464980c501fe0094014807503c604d406e886b01fa2ed46418c9702aa113c64687cb1c46326c16e82df1126323a09ac015193a019463f81af010e04f46498063018a112c23684730cc2325464d86eb074612ac1ef4015827a324c04b8c8700ca31fc07f8025005201d4102801501be22ec09a81b101ba325c64582df08ca11846478c8d193632541c48fb10e65005604b8c8714a2019463f8097190e005464682df191e04f4649845d035e031404380631eb63b8c10280ff00ea0e241b9831b02d5005609e8c9308ba019463f81af018a021c03186610dd6197c31a8097002a321a102c13d1926117404b8c8700ca31fc0d7808700c6031416e81b1039b197c33086350dd60056107801507b106c609e8c9300ca31fc07f8025005201d406f88bb01ba325c2328461193619c464a4097812e15ba08cc7bf0425025e032813d02c6025c2a38031003a0094014802f16f6126c8178212812f418c04b85510b7e046209ec13d190e06c44a9413d822604f20d8c1cd03620094014807507c21f4406e41cd806200743ec41b180620fa409e82dd00ca31fc06280ff006200bc225846f08d2118c10b8c9b192a325c64381b7011622ec0d883d707ca31fc0e689528363118c64b88bb00ca31fc031844b08de326c0db80c508d2325404586ed0c8204f40188137094e0f9464c83ed07ea32447bb8bb4827b04f42318c9708e21f3209ec0311d3a08145da8243190e0eb40178075036204f2121c953040b0fcc64b85a9191604f45db87fc839b0fd446b8c82827b019463f80c501fe0094014807501ba21ac06f8bb5190605540d4813d1c463a5c00186471ef106c65dd907b1939044e017882680cb00a4032833d017f0814643406581a20194647833d190e088c64588090581019619e8c8700ca043c64080870222031407f802f069606c405f81e302263ba4121844b08e211cc23686611926326c64a86f31c020e8c18e81cd081d090e19e8c870052081603a8223044a322c4358bb4822702fc0f1810f190206c419e8c8700ca021c0898111018a2dec32e8205089e11346498c951952423a102c0bf021e32040d88087018a0cf4643806503c61974014802500ea112c06e82051936325c7d780fb191608845da420588a215f20f1c025005201d406f88bb03bf03742338c96817f043c64081b10696044406280ff004a00a40178075193a077c06f88bb01ba325c231846508c2324c64d8c950bf602fc39186f10b1e1ce40e6c55d0d9a322205fc8bb192e119464d80bf1dd21c240b384ed039a320a0efcc9d03c6043c6408087018a06c419e8c8700ca090c32f870d0c6a077c64d85fb06960cf46438111021e031401780750b1e15743668c891c9e355a0efc243191a428419e8c8700ca043c6408087018a06c432f86350696044c088801d005e2dec16e82f51aae083c2e28c8903be088c72f8c851916149c1028d608487117422c88a683c701d40f185db0295078e64e810f190206c41a5833d190e019404381130222031407f802f16f6171429686cd1912078c18e869b0486157c64a847f0f8a197223fc031004a00a403a844b08a6117420f8c97192611fc7e7469b81fe1a6c3e2cee902d51b361298e5d049d0cf63e28fb8818b00bc062833d042515f664b80fd01f6233219ec33d193a03145bd82d10afa126c17f457d818a15be0178214867b031401782130546323c3df80c4865319c463f4309842a0bfe2a39058818f397444a833c818b00c400e8025005201d4643829f05260a646478c8b191203144358bb5018e3e54198832905fe31f410e8c8485ff321c14c8c89053e323c06383310542327424d8876818f321c1498c8b00ea00a4062886b176a0a7c6478025190603744118c97053232241508c9d018e02f4018802f16f6094c12682b706e60dd41688611177a164464d81130afa31fc1848c92818b00946438823192e0a64644829319160a7c64782a1193a02f407f802f00ea2dec2398c9b018a1b341bc837504a60b741688c8306f60e242b78509206e) (ReplayFast.packedGroup 6 0x250214fc27d08910a6e14f829b1bed1db60fc8f388ec338d426846cd8b7a16dc2e181f4829b04440a64677834e19da2bec57d0cbd157e0d3855e88bb00fc22e40eb811203aa017c02f0d991ace2df86b2892703f4249475b8c4e147239cc44f1c7504f6049813c857303f415c473381c23a22394c46d0ed9054e0a98d7c8e4712946a4470d83023032349c5f9169100b6016869289eb187c27a427787fa09da23bc57f08ed16760428ca488e311c42ce470981ee4342382c0691d251bfe1a18f9c8de3174c2a9435d81de0d72366c01d20851ace24c903c8d37054c609469380363ea2346c627174d19de07188b68ce30964857466588c22f7a330c1bd0dcd0e1e1c3838d0bed197e7b2865d8b12395a32dc5d3183e39c231bc63713ee280231bca0d141240044f246358b960d4c7a586d70c01165608d8ff089f737146b6815518cd104e2c284130786111a249c467092513e627c80dd09f633d227cc4f90b2a39ea30dc5c70c4a3882309cdb51ab6055461745fb8d660b822bec5811cad15be26e891c812f15fc04b433d82d616fc84342f780ce0cf2104c3531e5106c60d885f10c3615bc0e286110afa17ec1a381a3021211cc2668f7b025e3cfc00f8e4d10e906c60e286110afa184c30d856f038a18442be85fb068e023c23984cb0362189c18f85f70bb608242e282f705ca0e6c79080f920f215fc10184ac8c3717ec1a387690345184e0bb83788bf70714308857d02ee0dd22c7c1a903ad15f60cf90ad0fa915be30881c508e63f34373808f215a19da2b1c15d1a65157e0ad8db689eb175c27a85970c2515566908bdd0442345a2a8c17d037e13422a6cd371d39125624a854d023e048c471454d921a04744fa45358c4e3882297c45b0a0e12941ef8705097113b62eb861689d70dcc30b447f869a0d6454d445d91923c4c4d2445982ba3ef47698d3288a7040c332440f88ae102a1ffc19f00aa06721f2c05b00ae06821ebc5631b720c821d8c4f320810eb62c087ee873316c41cc43ab806609321bbc53502d50d3e1a78377180e08746d94377844e086c602434f9b5a300c1108daa867b1d4c22e8636865301140718183063b34fc0b3431780a21ca2184c34f187a08ac6ee43058692067217fc06300ce338a17dcc2505f62d0a17ec48508910bee61284b716450bd6489890f09622442179c627068e0e52173c5d505bf375418242938b12123a144c06d0079090e3cc8788841f097c79882d6841b161c2a042059aca42220f1c1051edd077e11b8f1a836f0d5c7c941b5946a137c51c41b1838a13f20d2c583049215ea0b5c417039d05064b084e109ba2caa08cc5892051044e07781b6818b0d1c1cb40bf809e3d4a03ac0f11db5019602c8ce8806f202c2cc401581ea09ac15e400f8b0218c2006cd690f2a21d2002c00d02d62ed40028c8705260a7c14c821d1916323c6448c85191a0e2442740059906003400280cb02d62ed403a8037191e050464b80c5001d0036006800501a2032c05f800502d62ed40328c8509d60054649845108a6326c64e854f023100560b5844f08b6325c00a8c9a80cb07940b58bb5042a0eb4002807501fa2eec64b8c9d089e153c649400d801a06c464380378f7e003a006c16b176a231c006800f82d62ed476483fe801b323c0d88c87001a002c00182dd006e31fc0da800501be05ac5da8c8302aa36347bc400d85ba00dc63f81b5000a037c0b58bb500c21bb477f86831de6003c01b8c7f036a001406f816b176a01840068075192e03f46418c8b0d1a0df41ae8c8110921d8201ec1e50755003e0b5800f17690016002816b10f900160028c8a801f0314641400582d62ed4007802302d62ed4006807516f60014112822b007a321c6428c8d1f423b240f282f31eae112c1738065075632440d28c93073a044c64141a59922323c64e846f08d2118c1f08c9b0c36110c3ad8692800b008c03a80dd000a00f60b58bb5044a08ac6438d791909001603a80230052325c0b58bb508da32542388c931f321bac3248473193622ec0d88c870a9a00144618f79034a31fa002c16b176a00345bd8005007e00f46488c851d9207941d582dd05f60ca20d8c95302d71f440b581b1191505ae3e8816b193a008c03480750b52077a0d8c1b1192605ac64e8023190601a403a8029027a325c06e8c951176113c23983a319360f642848efb0df211f46a681cd80a63a120d8c16b193a2edc64581b101f61eaa0d8c16b193a11c4011806900ea03720b5c16b0f4a321a0b5c16b1b3e35e40d8416b82d6162c0118069001a15540e6805103ca00d429785510bb63b220e6c58b02d615540d882fd117d06de14b8efe8363168c64b86b9190a05ac649845d19220e7c1ec86e51e0e03ec011807519121f740f08fa108c2325415e8255047d05ae0b584630b46325a0b5c02300d200345cb8c8b044608a46438c8500a2079401a83a50762426a09ec46d10d504d62278f8a823311bc1f480330429044e0aa8814818b323416e82f105d631fc37f8c8e812f149c2a0406581d2320a01bc00d177100a607e8f1e802b2ed400a800f801e322c0368c87191a03345bd821d190a0af413d8288802b008c03a8faf1199003e0368928801b04f464980151902003422d84550226326a006c00d1936003c0328c7f005206a46414029826a019463f8029190e)) (q (ReplayFast.packedGroup 6 0x2bc0cf488f94c2136c52d47c58c4e03123bdc77b15a911fe52e84e1126d096e12d8a1904b611fc529425b8f8a0d3412d8a30911308dc31b4885a16e1852432c1fb13c10da61b488af0f8d217618a80988adb105c2b6428d86920a3242bc51f1f560372407c11f1e3101be278806e803300644074549803215222a3c0190a8d0bbe00c82ee8cc3006433044f9803213e2425c01918b120c600c8ef480cb00640324029803200a2402c019205d1fe600c88a485b3006416c47df803241e23e3c01920dd1bfe00c86fe8f7f006467447b980323f72240c01909010b3e00c82ce8f6300647ca4785803225aa1e4c01907911b9e00c86e68f0300647e6477d80323f6206ec01901b91d3600c8e6e806b006401a422f845e2b5208fc123023e2382117c74d045e1dee2708948845f187c11784df158e13c460790c11cf23d923a3c4f12062402c26a434f89c20d3a396cc01019908be1178ad483a7072408e81d2845f1d1c578822f0e9a1d2c396422f845e1d323bbc41709a908be578874714c617442788d51069618742e38a9511fa13844a4823913320ac41bf86d1045e27823b4c07709a91d8e2c48ea08eaf13844a6475586fe08c41528df28ea300642eb84f519e91d3626c8aea8e8f2b5426f8ac68e5b00642788e2f06d6120482a471b8d6a3732304c3471d6d15ce2c48eb08adb16043df428d8b1202bc146456581ee123a1a7c4df12850cc61a08608863f09247aa81a4860f15cc19d4207840e0cc484342078b02105c0b585790a5a0c7a072cc23218216fc072412988e613f2072c41702d642a426a40d989e216fc2dc84d10ada033206bc0190e5903362788ce480df15947c2406d8b22387a035c4f120e901a62c185f6804f084480240259162051a00cc027003201bc3b190010ef500660358769004e18942f085d3111222740358025003212cc097806880d703643b48027061a01b403580250032212c3b188570fbe2174402812f024204dc451406980d601a45f940998c4e0d1c1cd402780de1da431384ff019a01b403580690032009c3be809901ae039415e820102521d343a88747055e07ec0628d5318360d3c1a58361186e3c343ab41298132039409487f90242223a094c0270032080406682bd004a04a409787b900da01a43b4834f068e189c066801915a620c40ce871b016a1f1c2c28cda8253009c00c8201004a1e04094878503f620c2072c0d70ed20394313806d00d601a410383071c3a16dc2d8830b071208d238dc06d00d601a482e8401172208845b4440182aa053c5b343078ed202640128019060e09fc3d8812f15a50c1e3b48627040e01b40348234840f1da41a28019004e194c20040e581ae1da4313806d00d200640138207060e0d142fb858701ca1c6a183c0cd00da01a400c8027057a0804626420780da01ac2db85b1060d0396036806904f612b206bc77d062a21943aa4099840e0c54442889f0eee221410380e5003200940bf812900d601a4686809919b22f340aa8cf2813300643b4802502fe04a4066806d00d2026405985891c3a2d9c10e8b8281331da4012817f01ae01b403488b7013205f43fa826d0469026600c802502fe04a4002806d00d2026245bc769068a01b40358e1d051e16dc2d88f58913f05943b44099995e087404c4207913e039644280270032194c3b480e5040d227e034806d095922160368069019a0af44428234906301b40348d01179a088468147b9819a0af4036806b00d20064013875104021ee482e834e8f730abc3dc477da10a01b403580690efa227c09b8d5b044a2faa23dc21d1ab1072e0e5818b08f51da60368069019a0b0445b883100d60acc0e5876920b922de3bb88b7203e1dea406c343101922ee22783de916f0c6406c48ad833a31d40cd48a7869202bc2c4828e91430d242c38e9090d306b40eb40d981b21df4432c06b00d2009400c812f0d1d212e25f806e81b30364432901f10d11c6e1038c4c81b31c6c34e80d8908b12fc40e4831908a20c4425900100dd224e1d685bf184521f61138c3890eb092c19d486b80ba3f7a304c583049231ec19c85b70b820b340e285f70c122e72433c5c5066642aa427c5c10b7a170c11e8556909316442914827828a219a1e2c3c51275208e7e485e10b7214fa295c52b03ca14f21e8d0d913f90f3e1e883cf06f316143f9437386e639ec1bc482189be2b3201ec03d062d04d62168045073e04d486983ba81431134213847d1e82028217dc089010a022c66042f585f60bd23a2c49f0a5d0ef624f8049077915262e285478936126401a403d9af200f40f285490a8e426a2a4c54910423b222a4cd79007a07942a4909a85fb162417e403d80a235e40f2882700a235e403481e500463b2441185db0e8a00f424d85c4904f1494103435d81160d72411c2d1104520860f2882119c20852411c3c9040d20860288fb4902b015c103480f81223a32197c1bd065e095a405c36510130cfc19a47fd89c6137c4a247ef80a60f4a3eec4e3120d1f6676c84e109be255a177c2cf05dd1f5604482911dfd1f460448085197d1f362de85c10aa51f2e2ec84f11aa117ee20b800e870317ec1c047c584b629a23dfc5910c611eae0ab8bc68f4b1e94496811f023a27e23d2c90f11b2048c4724323869a0c8a3ccc96309ba2cb23cac4d9124d1e2649e84e109b2) (ReplayFast.packedGroup 6 0x2f92113cc2109522f8a110c803044e088440c469b97e61dc43d5869b02ba2f823d5c7710f562f2a23dcb110952354c23d8be88b27153446b859296270ab47344b11955e379a587ce0b08b6384a2c9c46f0a3d01f62c9807c960b166c6af4b038b0e025c8354ab59fae00d40ff87849567137c59c482190422b6a558c5c70c3a08e2554c41713fd2a962708b32915322a42ff43c38afe24f21d6c52707590b7e16682df066d0b3e1e183cb059d28161a08f1682472ce4091897093532cf426c8b5683eb0a040fa491f954e1364558456f8ade26a4270891e9407162c2fd4537804a14dc0a342e7859a0d841738ede93f717b42fa839a878f0f1c0558e169373280c26c89f893632aac26c8ab48b2b17ec31b456f89b215ba2bac9b909b226c2224c9fb1409111655484d915650bf62c68636815b02b41e382fc85831cec0e7c6a90d7a1652053c581088a15d40e780a70031091e05783490b020a344538719033e091c7a4810905821114728844882532a941a18aff0b7e04a2552c58106862a947768afe954b05dc55244198b761062580ce9d1f9e11bc82a41199e3a00a47cb8118918f07140de88c695ff105c8044129882e0eb4860895502512a7e20b817109a923560198e548b2b1aec2ca908085030a04829431f9d162a7c6c740e5882e069418f85bf01c9234e2c590ca8fbb234c3ee88d4872f189c49b420781960e5a072c20701c90ca60d383289303260476b495992b239ea54ec70108322a723d7c7af217d2ade1b08ab70fe92bce157826692531efc4944a358c3e2f62050c0e70141268651a8520912b0b3419f83610fea22541d54301a03a3da4180497992f2268227bc4f701b92bb631385f6866b093c1c48334843b344c5eb821d1a0d1fe63fc8548853f396414f4a5394a6386a14fc5f51f660a7a145cfb31d4e0a2a566c4c51d8d2b0623384650c312ade13687c4955f200c619821b18a12ab61598aac934326a426d89a0908f015c423488587122212556c2af131d2a9620b908709aa16fc30383ac94fb16fc2ba4a5394a63a12522c36b02f925ce59e84e112e5258600f80b0896f2ccc25b8b4e8757291419b40d781ae0eac01a479992c21e62191c323154639aa52bc4d914f9295652b84d914a929c626f8a70954708c40b1833c953f13942c58892953b0ec406e4a9b961a137c5914a6b8a2e144421a84d094c324642c6891a94a7122c29045339676163459b44158a660eae1d5841494a3116c4834415882a073a0fac285051e160c0fa4a498a42147407e8465091d236e1ac88da8397072c04d44fb99ce13ea3e3c7c720e529166ea830090fb00dc2bb460390fa180c61382211bd521f6702887d1bb50a6614c82a1189528fe69b8e950a9928ee01d8039000928e607481da946b119428e45d986e217641b784f1019a1da4236841f0e8e2606018817c86df0dbc3e5418f9e9a0ab40fd818e92ff25fc26c8980901f203c26f84d9162528ce71b8c2e939f273c54e84db1545273e26c84df153d25ae30f896a93470d34795497989b2137c4d1497792ee13644bc49cd89b629aa1aacfed13f90b8e4e684d9139d04ee1aa813b05c528c61598f4a943b08c478d4a1b943a136450d4a279c6e386c0d1480f960a136c594411f823e203c49148d389c2234a0b6c14902da052a1b4c36506d128061a290168ce30384338494381e228023c2c5290f0914c63138520804f14c4013431f86820c7a017c031005d1b361178af286e3187c1b845298a52250a17cc32d0d99053617c814c85cf0c341734a0d8c464082385c1b30e15282601d8eee88a7057c229482d81de20b203ac1ad00e928062278f34802f022c00b49ff8afe40aa4facb3f16b127c659a84d916a127b651d84d9148926361118e3c890f05dc243473d8e7a1d0a4b3c9ff09b227d2423c279108d2576743839491a7137c46946218c420d94276495b92b61364270896692b72c9c26e895c8f9b11942338372847b170c2de823d0f9925560bc895509aa170c4c6495582f2135a427c5b7109d249e55784d9154924764aa8926916f22dc48e8b0e924f249c4ad49eb93d627b20dac9f1036927de52484d9147d27c626d84d9146524d655b84d9155924ce49a8a3909ba24ca4aac4e109be2552458d0e311622c923b0c5b90ec1279618a82f2915322a439d496d8b92161403c496b82e213c4275496589c2248a4b1c12d0009258627084d912d924d627089349097212c2a947618b7e13c43b080cc92af0d244404953821242fa4a1c3c312750e5e3ef8345072d250602b805b034524962928e71074a3dca3cac795124a13744f849318b0a24c249ec6271ce924a62a384d0871724a458884df164d0e161c2838a926f13cc28f492d8b8224b2498c0230a860f0c3c2492d9fc214f21b8c5d906e213dc30b492989b2136c581492789c62c0248ec4df1649244e754812d005e05c47f1490d819e2c52483c0e9073920561d28f7089fb13f40df84d6850f0a1c40a828a91af118c2a6479589c21e52466c1c501b9231e80a8fe4918711cc06e46d39e4e1b4c7a5441989de134487090550832106c76b48bf8696203245bc4db09b22c021b3c36701b922c687184e112c91ff651384d91445063e0c78266869f0d3c3fe8ac0915f2bb426d8aca8ddf053c37748a583f21cda451c93109c2288a44fc349113b))))) (q (q (q (ReplayFast.packedGroup 6 0x15242938fc6840b171c2ea824508263f5c2a3820488270d2400f80a910d62c0a122c34902ee0b3433e833b005e3f1c12287f903fe21ac10643cb879629c453643cb89b227321d6d019139d046608c88a71dc237ca1adc9b509b226b2055c0ab0796111a11dc98509b2261a0a0c1411161077e2e683590bfe1cec35e8f1b15463c8a0a0c23b12660d6c3cc85cd12a217242c28413028215cc312856f1c4224e41ac83ad0bfe1cec35e8f1b1e46077c1188163067a257a1d6c41312a216142e481410c4a388449c87a90b2e15cc2b7835b0f3208ec499858b075a257c0ef86bf1d6a25a2209c4130f1114ae1588f3a882708ec499879506b61e644a885850c06082a1adc795116225442e485850a5617dc1ad8789068a0cfc2b789390372256c4af859107590d6e2e489510b0a08ec499852b0bee0acc0a085d10c6224e41a0856f0aaa02544ad84130fe61494733835a8c6325442c2823b1266404c301c1f90fe6256a295c61d028108ee0a088b112a208ec4ad82cf8b0a17542e38df91cce14941e582cf0b8a152429586b28b2f0d1c3ca454d93aa13644eb411f823e23e44a2811d13b908f6184823d0469116e2708ad68757138456d43318e320d2444e8109011e1e1438c8349113a0424047852912a90bfe380852906922ad438c81091139020e04183aa85cf0cc4352408388b60bfc1a5808315120b9c55d9083101a170c5278c0f06ae2d8a17fc2e71576020c5448597137a0ac41bf86cf1cda0bfc5b18ab31636029c5b086930e850bfe2a6861f01060bfc544459795662c6c0418a8902d70d0c0bb889c81070b9c55d8a0b02d6020c527834d0b2e0eaa041c3ab01060d2c0b58a0b05ce2aec2cbc54d030b1c6408d86bb0d4e1aa478586d10eaa3f4a041c083030a2d8a0b5cb5b0a9a0b9c55d89bd0562020c5b1816b06960d345278185967213643e58b5482d7282c1738abb06fe1b4435e8fd3046208dc5b081238a4e05aa041ca0b05ce2aec09182a5030a406c1188ab31636020c6f98596830b048c1738abb010606142cbc2b11379061609181f9054a229c2a6412385ce2aec1a9837f0da61b4435e8fd32102058c11881f90106153414689bd046e0cf45b0408385ce2aec1a98a0b12e2048c35d80830d4e3c2c0c290808ac30d4c05785610da21aa435e86bb1d0642022b0cf4b054a227445381630ed915564b481fb0d5a1a8c579454d9672137c58d43c38b920f0a22dc45b16a90b9e59c82e70c4e13645aa42e796720eac1a384df05ce2c6a22dc4d916710eae4b884e116710d761a98b1285ff3db45ad42e791da2d6a16fc2810405086e10d8602849712fc83a421589e2187c2da85b109a6185c0de848120d9080623288cc82f731c40d84179805211cc28f405b82f20b9c02d85c916b5016e19f87f5049605e410a90d505ce05ec16f8535107e016c5ad8d651282080202dcb5b1aca080402d8051098a0bd43d2855485bf05e4173857f16b505ee1b0833f059a0eaa0bcc52d0bb60b3486a8edf05ce435c0bc84cf0a9905e62ed8edf02f605e42b08e3121ae132c2da852d06c20cfc173831b05ba04b401282df0b2e17b431383910c62131417a854f0f4a350c69e8cff1a6a348417f8d3908b60d722cbcf150fb115862ed82cd0a5a435c86a82e70a9b334c2e28203025a1e9429dcb810a0742c44dd4501838a1b9a0f8c1f10d75139e2738026884b174c2f143cf8a4a174c1adcec91ee50c36673830884cf37e42b3865a847b3e6c2cd4211855a271a013cae315c2009c11e41b9855e271a013c0270bb614942e488610a5224ec1e58f73100a08442a3418f8bb61494294893b07963dcc82d83ce804f009c2c5885f10b628941868995055e277c0fd89690d5a1a9c351863b1cda099c0c78ae90b9a17fc2fe85ab06b606e4228842f0a02039c73e418f861a2654573818f1526277c0fd8a2512d21ab43518fb70462174c31285e1055e149401385970b222b944e38a5f1016213c7b886c91d7e14fa0c7c995055e289401389df03f625a479d90130d5a1aa45748a5f0d461b442c88f65031e251a1c0c5ab084a1582186c5870a4a14ec7eb8ae70ba6084c492402795ce009c4138ae0847b2b0c26f8ad084170acc79d4027804e2a4c57289df15ce2b842e38de1061a174c2928523144a154c57482c70416424c170834b06b2297c11e880885c3173439e82e0804f2b944ef82b314762ba457385d315c214942a9820b0702009c52f847b138e07e486189948703277c1bd8a25141a0b1c2e683570fa62b7c2818380804f2b9451d8ae90b1a0acc5738ae11cc6174c29285530b8e0dec0138f51059a15347cd8e3f05d60bc447d8c15018e359c62d811702a208ac51f8d2300b637b251dc22f0a462b9a4e3c1fb0eff1dfc7989038904f209c73149c585121fca4d5d05f13a525560ff81fd0069235e18785d50631206651d8f789007271c26c89c48f571eac11682251bf91eae627822318611c6e033808b08aa3bfa389c7130e351dc60d1819f0212424225ac9ab03f627ca23dc2b30da5082639f8208814f0d0c2c0841715fe43044aa85b50b7e145405340a39aba028a141c62711d9015e02b8c75217a0a0c28a4227889a108c74742218cd61b8c255845b096a2f6a0a5c03f1ef2433c0748dba803b05240a5801d019e3a1210dc47b0442089c10d8aaf0952) (q (ReplayFast.packedGroup 6 0x383c22780df036a02ac34386f9036e11f433b8427048b362c105c4cd1c1906de0c4850b1c1d04e61a5837d105a0e4c41940ab9b6a06dc61740758312383c03a8ba501a20b8c2b38e090312383c216820b1bf603e46da8c2f0156168c70a81391fd618342cf41399c120624707842d012a0b8c06f80cf174a32a42a584c91c1a110c226847d09fe243434e861109960c0c6c58b0d1c8628dc19481391ab502ae6da86f90dee1914326824501550b8e0c48e0f1c260b8c2848db485c7384c14f8cb91b6a0b8c617826781f2099a171c1891c1e114406f81b50df210bc23e41b580e2033c32281b485a332e414fc0f504cf082c6fd42479b321cca122c071019e1ccc36286128423062470780df08fa109c03accb901ea16a46fd400380c21be437a864500ea000c7bc420b831208162d48e0e80c7018c6ad41ed9c1a07ae0c181df899a362a0dbc61302b63dac68841b58e6605ae309815b02d5062607e8dfb01f640320b5c6c51a2105066c580d79baa356a055c8831a2101760a0805d04aa02ac7b280d705c601740f582c71f0606d40b5858503d60174185814104aa02ac7b280d714aa0ac416e824704161a9c3548e6d0da23f6c1bf829f069638bc40e826705cd05ae02e814104aa02ac7b282d101af02ac1aa80d700ba07ac1a6904481af0e2c0f580ab00ba0ac444490b4815706d4055856d03d6017406b820503d9035e0da80ab0ada0b9a055c1b500ba09540a08119036a16040f5805d04aa050420b816b031206dc0ef89f10156035c49841df882e16041ac81df0b16224c2bc84e504623b0439a8f1a836f07ac0da830b00ba295414f81b70dae0c7a102c2b1069a18fc19141eb83d6200c0f58141036a017412a8119040a0dd4822821106a627dc122856d06b50dd60f5830b14350d6e0f58a3d09b2291a0f6c30b123d07ae0f681ea86ab0dd41ad838a83d707ac1aa40a3814635921aac05d028206d412a81190312091c16882cf05cd07ae1bb81eb06f2017415681b504aa2aa41d689f10da60d521bcc05d13ea0d4c17fd0450c6d07ae02e82ad028206d412a811900ba08dc2ae82ff0b1a0d4c0f585af0f810dde02e837706ea06e41c5437780ba0c2c0da82551552249a1bac30b08890bfe185805d13ea24d42248211053f2a1426c8a7a847707ec82741ed86ea020c0a081b500ba095408c83750796008c18585c70c3a207415d84c305ce0d6c17f84151552105c78a83c7040608ec14f837703da08d21bac3cb004606d4185805d0ada0de416789b107920dd21bcc3790797008c0da830b00ba09540a089b90b8e18742be82bb05c60e2c15883cb0c6e094411b8967059e0eb41018dde879706d402e825515520d521e4c21113510b9e0a081b500ba095408c82e686f306d4185805d04aa05044938379023215b4168821116610e2e185854c836b2c1c02e81b503f627aa0dac05d0616273c12a8141036a3d9440783cb042227aa0dac9eb00ba0c2c4e782ad02820f240da83d107961b4c8228b0906961fdc2c8838a87a30d0c1668177101a0cec1a5823116250f2602e830b139e0ab40a089692026218c35683cb06961a8c1a181771fee0ce21d6c05d04aa0f4426c84b48147105c0514379965e2d2a190c23703d50c2e18589b9061627ac0a083470f5216141aa830b82820d1c02e82550616172419083750c4a1ea47dd857f1eca0f2a1bac05d04aa05045838119048d0c860a0830b00ba095418d8321160e0d6c4d4841702d6028c498435b83720172190c1410b920d1c02e86250f523eec2bf81b9101d0c2e1858ffe83d7163419083d70d8616b40f5430b828222dc3048b3100ba095408c81b905a10bfe5a984d9166d0b9e53a84d914fd082e0a0805d04aa3d9453b84d91501081650984d9142907ae39f874280bb01740a0820503d60bfc1058ffe85a3295c53941eb841607aa06bc0d703ce0dda105c20b040a017431285c702820d1c7dd8ebc841708142b9805c840b01744bc8141068e2c1c312820480bb0174168820a834306841188b94849305dc12482e685a3050458383311ffd091e53c84d9150508ee2a3902d0069082e02e81eb935e13644db405d80ba05044bc81190476262c0f5897f069a3cac1ad86d10d5225dc77b8ebd03f20de20f5c05d131625dc4bc81eb03f23af42c287f306b507ae2ea82b3028225e408c823b1e4e11ec35686a90aea18ec368861d10763cac1a586150b1616ac285802313660b3c1ad416b82ea126c843411982523d9202ec14100ba05ac0a0805d156206241988349048e23546c282d1028201741988ab10312091c10585c703ce07ac0f281e91be60ddc7a2837502321bc44f685d50a6e0c2a123c0af0b120d24123420b8282017455880af0b120d240b5820b048f091c38c8d1f20d5082e0a0818906620d2446a8d8504160b464a08034841705040b582d103f2082c19881e71be60a94493901313f9082e1718a5504162a12168c4d902820cc41a4892713e229cc2b089f2848b290c26c8a4a80bb05041a4805d0c3a081644088b680bb22dc2c3805d1bf20e2a02ec05d036a22dc7eb8b09031208140a0901509ca0eb202ec8b70282062402e85c105a242640c48fd7040b0f24562405d8b8e17541228fd712ae0d24102817508261fe40548b0300ba2c5a209c1fd03fe1fe2102c5d50692171c10281fd07ca) (ReplayFast.packedGroup 6 0x6546da8045185e001c704805d174a041470883f70a2e10ec1e685390959041604780e102fe13fc01c80010e66190c323864d0d12075c46481ab1c26381c23286610efa37dc3388dfa817f36d40228c2f00ba13fc01c81050ced01166da80bf1c1e01740038e09008a00040888e1102fe13fc01c851b0216382c227813782561c5c6ad412b8352163c254812b0d05042e1f78d62817f001c35c8e08808b039c35c8e0e800f001c0718db4800f05fc02e84ff00020114708810b1ab604dc13b80bf1c1e382c2278006826f05fc27f8039185e36d4082858e821701740bf84ff007200040838f691c261c5c6178db5035a091a082c6870c8a1cca022c001020a356c022810b1b16017427f80390e66191c34486771b6901160828d5b02fe00040dd8045085a10a470788311c1901160228039000204c4085c717185d0416022817f00ba13fc01c810b094e384c0828db50b1e1a14326809f0852082a082cd8b020a06bc022817f08620c72085c04502fe00e409b86e90ca20f6c6ff809f1c16383c21084291c1a042c6c581af03c5042e231817f000213347098db508ba042c247413782fe017427f80390d12163c6da41318e66038465d412b8dc619ac1ef8013027d049607880390e66190c323864d0d12351c33b8244800706b407880390df21bec00186450d121ccc7f48a3919720a9c6e98f091bf5002661780391df619147bc80090e3d04567a184ac82170fcc6174039807236d2079c3e31c15037e7b880ab8b463852050c2550141010e00082bc8073000401c8c2f0086356c0a78ed11a21018e0008e848087375401c8c2f0002010c688815d00c6384203fc00100c718bc72c8e091b1634440c08f691c26018c1fe83f51c1e2c3c0788509000e3ecc65c4063800201fa021c039185e000438b403980e202ac0ad8d110c2600e409681c1020e05247169040807301c40b54025857a37ea000c00105c5001e2168ffd1bfd000601c81891c1e36d40da80011c120094617824d029600fc32086430cea193406f8d8b000e37fc83f80431971001e0318cb91b6a037c6c581811a2200e408580071f81037e0008e09031200941268c2f0296190436c8e0f099a0a7a031c0011c120624012824d185e052c32086d91b6a383c0f5829e804b001c6da803901e632e401281830316362c6888115025500960008e090312383c0798cb9000e00e46da81b51bfe192c33a8025029a0cbc6ad8b751b1500960c48e0f01e632e40008e091bfe194434480f91bf6001c01c8db5036a17042de80df019e2e94703839306fa24fc0ea80250602356c09b892e800f000470480391b6a06d40c48e0f01be05fc0038d8b00c603e40798dfb197242fc022842d1bfe3b1432886890b4e38540bd8e0707260df414a883703b22a3c2ac850d089e38441fa8e0a80c7001c6c5817f0002382401c8db5036a06247078c2f049a052c01f8d0b0c8241fc65c8675008703d46fd837d1c0e05340b3800d820a356a003c17f0002382401c8db5036a17042de85c30312383c06f8ba5000e30bc12680610296342c3228cb901ea02946fd8867099a37dc706844d0fa9001e0bf80011c1200e46da81b50b8216f40c48e0f01be033c5d280f901e637ec65c8045085a37fc13386510d12169c70a817b1c0e0df414a81d908f200940318eae800300e46da81b50312383c06f800d185e03e407980531bf632e404280011c22159c1fd8e0b00ce113c0038043022234440cd804104ce027432581390dda381c14b81b11c2904461fd8e1a808736d40068c2f00a603cc65c80011c22001c1fd8567007217042de85571295001e0bf81830316362c0988d108003003461780f3197203e46fd80391b6a06d40c48e0f01be033c286804302fe060c0f58d8b1c1a099c12b844d01420c6c1998001000e2fd46fb40438222003461780f3197200e46da81b50312383c7de868b0dfa049402183a5074e382c7068427128504960c48e0f022236d401c81b51f7a1a14326850d001a30bc0798cb901f237ec06f8125013e07a421383a71c1906d60d581a91c0e05346ad404381e632e401c85bd0b86032c5d280430082374c688810b0e0904466da80390b8216f40678ba502ae00946ad400d9b6a06247078071049a04446ad81a9001a384428681ed0c8e192434486fd1c0606d470681eb036d06d60c48e0f089a0842089c55f1b1500366da81111ab606a4038824d00c200e40c48e0f01be159c705844f036a03d46fd82e70c8a1f546fb81f3001a022c0438e0d1b160454032400d807201c46da85671c1606d407a8dfb00c204446ad81a90312383c22780df049a0b9c32287d51bee07cc2e180cf05a2381c0898e1505f20cb443b811502660032173c07103d90b460388db50ace382c0da80f51bf60624707844f049a0184416864103d9044601c81111ed1093601c85c10b7a033c5d280250c2507a601c80cb04aa097412c8dd31bee07a402f87b10499099e01c85c10b7a170c5d2825504b2099a14fcc571c19099e4338df683db30bc39981b7997203d4808403980720b4203ac44d1c1900e66da8267185e00e403a8e1105c60624707850d134a058432186470c92193434486fd0cee362c0db8427041506de0c48e0f01be027c23e844d03d901d613380748257013c095407585c60a7c03a8e0b1b6a06d665c8c2f0312))) (q (q (ReplayFast.packedGroup 6 0x1a1c779870702a6356c0dd80710126000406e4025814232e420480bf1c1e0094708850508a2001c688817f05d2108421c8e090092127c06b847d0df21b7c1df40d7817e383c0788db4804b30bc0768024817f028465c8409086e133470980bf02fe0ba4617802501d236d205fc4cf014232e42668e13086e384409b904105d21c246da8c2f08ba3822050cdb50142384c0ef8db50142384c0038d110316004c7088115038604da050c4090142001c6888e110072038c0d6818b0a0e004c0eb81250d0e382477d87230221028661780e1004b009470640718a0a38340038d11007211a470584a5093a12e2012ce11004a383c2828c2f0072001c688803b1ef2191c36e8071028a382c25284ba80e330bc7088e0f000e344401c803b1ef2190433581531ab6027c0388404813f001c68881bb022636d2012cc2f000211840128491000e344401d8039084210dc65c813100f7062c6da40259c22001c6888039004a12142198e0900a7127c47c40439f3e134a012cc2f000200943329011095a0fac4238e0b1972037c06b8d8a804b13fc70880071a2200ec01c8e09093e3de432386dd0979004e0098c2f000e344402181031b16383c02080390262109c70684cd1c2602fc6da40138282004c02f80071a22010c0808d5b0206362c0dd8e0f0082000403d83fb1b6a384428685a30b5238546fd813d1c1a028415e40138002374c009825504ba0092009ce0f01ce001c6888041013a193c77d8141013e014c0218013000201ec1f78e0b089e0f6204fc127185e00e439840438072050404f8c2f0e620954093805f008637ec12c8f5d1bed049e12a8001057a313204fc14100021ed4707818302820e9c04f84210fde168c2d48e151bf611b420f8ea71ac9027e7078e0b089e05ec70880e7000e34440208039013e193c32a8efb0cce1bf4093847d09620f720c1c17b1c1e039c0038d11008200e47068427013e193c3338127028200e40038d110082383c7088e0d084e04c461780e7013e195437e844d000211f425885df0f6a382a0bdce0f000e3444020803902f630bc0c18e0d084e04c20c1c17b185e383c0738007012a00e440c86410cea36d470780071a2202fc70984cd0e1a362a0bdce590283383c0038d11008200e47048dff0c9e199c0a084a1024d05060038d110202040c0a0416b87da05120a6c14d1b69059e219813f1b6902fe0038d110316142405f414b800e3444392866d0c9a10ac4414139884210cc21b81391c1232e43278ef302ce362c32c814a82cf001c68881030651052e2668e0b000e344401c80011c2606b402b8d1902cd04fe2308001027e30bc1fe848e827f04fc70580390002052c32084cd1c2608840b3cd5b037620c20a6c03909fe14440eb81ad1c25052e07480071a2200ec0a4c0391ef104fe09f8c2f000e044c688413f9b161184003800107fa1f942468e1301ae32e402688ad016504e60038d11084210dc4418cb8826f00044184125874e014c1fc8898822b069c0038d110206356c08a8c2f01d2282433c8166822b001c6ad8d11020600e435c8e091a66198c33590bb02231964705410581de3eb206fc4ff1b6a001c6888039000206b4071818b03ae1a1c4188ef30376356c2558d1881af001c68884ff0072040c0d981871b6a19dc3428ee302cd01d639186911a65015e25580d68097000402587b500960e9470780df1c1e30bc07680071a2200ec01c83ed1ef2191c344805700e3008c00085a31ebe385202bc4ff0a3601560038d110072070c0df8d5b1b6a362c0c0858e8097015470785a9009637ea02ace09000e34442508e0f1b6a01540038d111c1213fc01c80571c2606b40388c2f07ea0514706842310fe38dc65c407189fe00e403a405780aa382427f8e0f007211bc02b8d5b00e230bc03ac0631c1a051425f890e80e30fd474d4063a19e3e1c113405788de383c6da80f1000e3444704804900021bbc0c08da701b901567048e11000e344424f80390bd2243a01fc03f1349012e1cb8f44801b0fbc08a9010800f04b402e84ff007205fc0038cb900aa064c6da8d8b034e01c4704800d1c1e03c40eb86870c8a433c0318c2e801b01c47048007197236d40c98d8b034e01740bf84ff00720034617803f01d241f40eb400d800e32e402a80011fce001c65c8193033201745d28e0b001a10dc21f851509a900360388e09073e09dc7088067000e32e46da81931b16069c043819900aa05fc02e8001174a02d402b869904f235bc28a8dd31bee384c02581e10e461b9431687170019015e27f8039174a37ec07781d70d0e3bec3918e1300ae42ca038c007197236d40c98d8b034e05fc02e807107c601d4075c6b9185d01d627f803901d2075c34386890c8a01d47f48dd280eb3c0c21e8ba50f3a09c402b8dfb1bee2c3c0754071800e32e46da81931b16069c043817f00ba13fc01c8e0f01e2075c343868b0c8a1bf40388e0b00ce113c7e28075185e3fa402282a91ba6211c6fd40759c1e01c4705844f1b6a017427f803902fe03c40008111026e3842038c00100e21ed46174071800e32e46da81931b16069c02e84ff007205fc70780f103ae1a2c37e86870c8a01c47f48dd3008a211c8084045884210e403a847c800f01740bf84ff008a30bc6da80071c1e02fe07080390e6604943238e130d1221a2003c0bf1b16) (ReplayFast.packedGroup 6 0x382c70880071a22337c1f98e09093e2152026ce13004a38440038d11007203c407180ef1c1e32e46fd808d009a00a434c81bf05861ae42a18e09093e242a032ce1300223854239804b1c0e06ac0128e110006383404580071a2200047ad86ed0c9a1a0c0208cb9011a01940c0807180e2362a032c1ab0006383404586ed0d063bfc36f80391f8a04147de84ff1bf6383c24983f900ca3822020c1ab000e344401c818b0026195c08281d504aa37ec1bd82b88023012c70381ab004a38440018e0d0116001c68882a30022382404e8cb90082038c00980eb01570184055409d8096381c15181ab004a38440018e0d0116001c688809d185e018401d80e901573b344d2409d802238240258e07054600947088e1300022e940858e0b00ce027470784651e061c2421e83f906920a4c28a848c813b06ac0018e0d011600e400080f10a1a42e47e286fd008b05fc02286c68023012c70382a30356009470880031c1a022c0038d11093e00fc617801100ce382c04084231c1e0fcc42a4081800638341d080071a2201241dc86db0db2102a008c0031c1a022c0128e110096381c0d582a3007e30bc0038d11093e0edc00880f101c603bc7078cb91bf6013434c80650db61b8c3a98e0b07e603242a18ad480cb000c70683a1000e0ef468840118006383404581ab054600fc61783a1000e344424f804900723bfc7ad872b0cce1b7c7838683077210842148cb9009a0ba4830817f04aa04146998dfb002235bc11f8df6807f01840748ecd007d012e0128e111c26000c70680071a2200040e2804b08ca1b9c6fb80651c12012424f83a1010230bc01f86410c861b6431983b9085232e404687811bb23852040c0071a22009470880651c12127c70980031c1a00e400080811c2a31c43c08cb9011e10a438181031b1502060038d1100ca38240248e13038a000402584650dce37dc0018e0d053a02043be808f011a362c0cd878f19721d042148558810316946fd4065809603ac07480071a2200ec70981c50002012c23286e71bee009470889a50c8619340328cb90316027433882550a8a37ea032c001011a0802025ce0f0002384c0098cb9011a1e0405540259c26009470580031c1a11541d18039000e34440258c2f007603a41af404b80ca012c00080808027001c688818b0025028607180e9146632e2032c0031c1a00947058455074638241ec804b000638340128e0b074611543728efb0df2019427f85111c1e03c4211847c80cb18cc0038d110092000c706800100ca383c2328f8f0919019631984230775012e02580031c1a009470583a308aa001c688803907ee0fec7078c2f01e200ec1af404b800638340128e0b08aa00e4704804b07fa241c617404b804a38247078e0b0096362c0df80230002168c4618e148097008c0018e0d1c1e108c07880071a2201241d1845500ce022c00081030302004c65c85a90b46012c6fd8e151ba61e040a18e070db6103431e862b0aba37dc0ee826b049d012e00085a91e6e37ea012c0031c1a00e400085671c120e840128e0f01e2108c02583f50bca30ba025c001004a012c2378e9d075e391400184c109fa1874212402588de14447c04003800e34440128db5000632e40c5801306da000c65c8db5000e34440c5801300ca38240248025007204fc2108139026230ba001cdb50176384c0d680a1086e383c05d80b302fe028421b8e0f1b6a02ec709850908a202dc70580f1084200940a2847d07ea000c61740bb816e382c6da8025000e34440a284cd07ea362c2af8c2e816736d407880391c2602cc28481d6816f36d405084371c1e001c6888039017e362c04381a70302035c06f80bb016e024c00080dd038a381c151829b052a38546fd857104d6258412740df800e34446da80bf1b1606040d38087017602dc05084371c1e0194049803900021fac0ce834301ae03740e28e0705460a6c70a857104a1035e227806701e2142c7e240bf816e000404980710177028421b8e0f00ca38242278db501e210840038d110072384c05981ad0a12075c23e81810df2362c77d80570e7102de20880a19b6a019470480390142383c07880b7089611a42358e0b1c2602cc0d6850903ae05fc174839d185d02de05d8c2f20c20ba405b8007099a0c1205dc0a11c1e36d428580390142383c0328e09219e191c34480b71b6a03c4049800100aa037205bcdb50142383c07880071a2200e470981ad0a123044059c0651c12009401c86870c8a433c61780b31256382a059c6830072019470486870c8a433c6178efb1c2636d401280070e72015c110807f80fe356a050cdb5004a0db409f407b97b612ac33986eb1c7501960038d1100ca32e4050807b00250286012816b02cd01961d3843900b20f4c00084391b123f5c0328059016605d406b4025816e028465c80071a22384421c8e09093e012421080251b16040c01c80bb1a6619a437083be8177001c68881811b6902de0038d11004a362c08180a11972384401c8001017e382406f80b720c205fc6178d3308a6198c05d8f0481bf001c68880251b16028465c80df009a30bc2af8db481bf00940508cb9000202cc06bc007060902fe01280a11972001c0008d89060a1b1a012c09300020094709846b00e306fc06e4025817e383c7088409000e344401c8505004a36d40d680f103ae)) (q (ReplayFast.packedGroup 6 0x1d41a2861f00de371c04088570fbe04cc80a85b5201e0a040978285003e094a040c4190f9901fe10a876280f713c430f806f00e201dc268841f006205f406783970ea21f1a03bc5bb0936291430b4071868a13c430f903109aa25642da84991ce611b4038841e80eb187c3e28ac10fbd01c61a2806880cf239402e88e12002238a032c4bf00b9018e800805c80c3260403b4057a09214f202ac23706b9014e1b186ae809b3ccc0b6404b8f4a258a01fc19f07fe03dc01f404986e601162dd8a9c8087149c0d281fd03fe437c20e803480831b2432d403b869202bc0d0828c8073161c6fc87f30cb6017c7bf402586a616342e587c080470ab400bc3570f81004e45e90a10085004627f805c801b2ab4101850305760c646f14009895a0c2411e859907222212003c2bd13f5000e1178904800336d400b80131972002400080611465000600880171c1e142407880031c1a115c0d6808b000e344401c8001031a3f12000c00d1c1200240118d5b0002009440a8e15052e00ec6fd40259c16000c70683a30c8a3bec00b8e0f01e2001c6888039117601047658c2e8003005c0098cb9001a382402c808d0022383c28480f1035a139400180071a2200e4000868703ae076c0bf8181055602c46c58dfb04d609e4087892903ee1342011c0170022383c28480f1035a00e400080231bf600ec70a80251de61a1c4084025800e3444080800d1c1200240088039004900ee00b801319720034704805900022e94151829d1c0e37dc6b7826b08820e1c15f402597b620547054023802e0812006c009002e004c65c80111c1e14240018e0d0072018c51940098022005c707850901e2000c7068457000e344401c80091c16003470480490742108c031847d185e1be41fa86df0ffe3842006c0091c16005c009800d1971002600b801319720044707850901e206b40018e0d007200041d180231c12002470884a511761ba477d86890df201147de4023800638341d18011002e383c28480f108ae00e4211806308fa30bc37c80411df622ea004c017002632e40088e0f0a1203c40d6803900020fec00486870df201140eb4017802206b40018e0d000e344401c80251c12012400b802300760ff41f88c2f1c1603a47bc86450e3500ee01d8023002e000c70680251c12001c68880490022115c0d68039009a32e40258e0b01421c6c77d86451ef233ec0208c2e8097000c0008ba5009501361d0842911063fec205404b9f9e0ebc010803108c600fc60585ef032e15445d980b0807f10fc1498cce8077000c70680251c120e8400880071a22362c386867f0de6103c2148cb90abe28ca011ce11002200ec01180268077000c706808b004a38240088457035a005c01f8c2f000e344424f83a100720fcc2978e0a8047139400184a51c163f3c1d784d0802f00440008017004630bc01d804119da382a020c011000e129402b84ab00fe384201dc3f307fa382c2528e10804702f40128e09000638340088457007200ec0208023073a382a011c0071a2200041f884631c22054c0118d5b013e0372020c025009602f40038d111c12012401c8f790c8e1a24261814d02fe047a00bc0bd002e30bc0208026809738240038d110072014c7084041800e34440128e090092000c706801108ae00e47bc86410c8e1b8c36e8e3b1c160fc470885071a29005e0018e0d004a38241d08011000e344401c801707e60ff470587451c21005e0208d5b000e344400b80ff0206396c6c540178082356c0258dfb0192374c06180bd004a382400881ad000638340038d11007200040268df705360a740f08e071c2a005c77284930d12023c04684ff1946075a026c0411ab6012c6fd80251c1200440018e0d000e344401c8091009a38541518e0703821c9c705805500ea38446328cb90852220c33d875280ab001c688817f03163c0465c404d800638340088457000e34440148493037613fc6c581810e15012e000829505220a5c7038df71c2a02447724041800638340128e09000e34440088725007630bc0a58cb91c6e001c68881010006383422b803907e601ec705403b9d2e191c05e80071a2200947048049029100960128d8b011e01040dd80eb000638340038d110072000401d80e91ef2190437180dd08c6429470540418022001c68880391ab61ae4617803b01d23de4320822101e500960038d110abe03aa00cc03b134a3c4c701401180063834709801108aa11347058e0f0032337c70440199c2600940018e0d002238440038d11003230bc01d89a50c8618cc2258001093e0e841dc84291972157c04680708033384c01280031c1a004422a8e0b089a383c70880071a220fcc6b18e09093e391434b8ada8023004470a804b1c0e06ac0128e111c26000c706808b000e3444000804d185e00ec07489a50156190c3238295053619343448dfb0032010402a81bf197214346c5826b1c1e06042298f031c1101360088e150096381c0128e111c26000c70680071a220004026806700ca0a6c00c81bf1b16040c0c080810d7238241d08563077a1b843344081800e344470980111c2a00040258e07009a019c032829b003206fc6c581810206070c6ad81ab004a384401c8e0f0a1a11640958e090216382a033c0251c22384c0018e0d000e34440338e0b013a383c0858e09093e108c040409d80ce) (ReplayFast.packedGroup 6 0x137c590407f9d52101c723902512a614f203ec28f0f5e0a1203ac8d50d2a101a021cd851e7d0106166807f0131008e4788003200223ba00bc8f10006018c47740039206005c001847511cd000e16e801700ce18940018901012e23740fd8969055e23fc35685d30d46098411880090afe37e403e80410bc1005e479806700460b1c021890506ae0acc3c988dd000624042c183570b9a005c1bf88ff0b161b44296875d0aee1af450e88ea8087000c02189008047000c4808023008708bc42488fe80470284011806700ea23ac1a180428143008c47385d500ce028403a88eb059a002447f8003120215fc29385c70fe6015c4ff8f5d1b0501d603a89048143171c0018901045e18742bf85f68047008c058822e8087234427088f88047019c4798009120a000c4808767004607e423d804311d5008e00189010b061fcc47f4003920602ac46e8003015e239c05088f300463fcc48240a1801202bc47380030156237415789030b8e189403381fb138e25a447586ad1c421a8c31d85850b56423447b40038b1a028400140af801223fc05588f9031e137c47b40ab9206025e0558475012d0286481858b0b1a028448240978012240c47f8039012d02ae47f800911e6240c055830f015e2414058c61d11f213844ab88d0815f019c481809703f2161c29280571fae0acc3b386d311d6151c7a840ab9206174c2f185e70c46130a050c52311fd027e009805c813b16e41e240238b9a008a04cc05b112901de3138076812f1494861408f814e04a2040c04f14a501fe1c7833480f7173c09d4077819e081a01cc3cf0a5200e475f407591ba08ec479406b95320ac44ce401180220022012ce9100b900465178011004a01ac2c285c91c42284445183310c1225f40dc8a2c80d7009418784251455009631187fc8023288426f8a228013009454a8009145211d4578400980122b544f082c711fa1c4c013400995aa004427282dd004a2a54366834b06b2298c270894900d62bac3e280090a8a4152035c4e70d9900463bd801115d6009454a82dd13c21b34035834b06b2298c004899900db155404a8177215900260128a9515e218942e382f3068e0b7c29a87c503a21b34807865d04fe09b45778a4915a620247d1858d0bba3aa410980091602213a035c025152a0d1c4f086cd1d821cec35481cf14c61fa438a402595e21dec012805d0c46171c56a834309be2b1c78a865e804b298c3bd8af1004a2bbc366805d212e2664432847b13c10096366802705660092034c5d3124a14fa014c3590641004e014806b098e004c242906c80932a944b74013805213c430f801309da01ac03684f50e961d1c0de808120d900a600984f509e2187c03680290e9641b424087470ec201ac25f85c709da175c022869d009205dc4b582e505d6164c2ab404980261a74014874b20da1204278861f00da01142ec830e8053004c03584bf019e187c49b84f109da06f426a8665214610d46fc822e802713c40098e2f00d612fc3a585d10b8e0124836807b008a187c582807500ee00a403f808f00d217d419584eb05ca0bac2e284cf0af609bc1a84069802601ac04784bf09e2011483680690e9601ec5828e2f00ee012430f8e9110ae15a43b4836f061d023e34e801280ff012400984f120da01ec58284d50ad21d2c03584bf1c5e01dc8188481075208ba03bc1bd0eee428a03ad06d00f616e406c8076802741b4035874b00260dc40404013843201141898001009241b403d806900d613c403f80cf098e0fdc1fe83f10b36004c23b868f011e183c0de80970f4a0c1403a40979a5e2f546928d2714a233e2047c1c702e21e941128bd480ff0124836874b005201fa040c74d098d01fe022831320da01ac26383fd20210126278804880f713c423084670e5901a6034812c80ef166c066406980d641b4278861f00ee16ec2d885d109a240c4230819514d6394c0348ea9083d01a6022861f0afe01a40064077a0da13c43a580cd00ee134481883b1032a1d3451a856900f23a442e48af080ef41b4278861f0c2e1d2c2da8077032a06f42fb874d146a15fc11740778b8616d483684f1021a135451a841700ee122c63b8f3f012e08ba03bd06d09e2135441885bf0c3e185c08690251e7e05a446390bf0692150403ac0cd008a41b423384f1146a2a7c247824b001901c635884a280df2b2c52d89910372276a030c75715b501266af8082808b0124278861f00d641b40228d5f0c320da424584c6808b0114836804900de13c430f8071019e1a3403a806d00c21d1a03ac4f1008a01bc03880cf0ed20124836859b0ad2122c34680fb00d6371c009812d098e171c71783850d1e1f72038c4f100920da471780710726371c18a4071a0da01c42a24045a0da13c403a87c51aa203f40224075a0da01241b4806b0e960d1c30f84f106d6215c07e90151b8e04bc79f801f04260d42024c4f11b8e01bc30f80d101b641b42308ac108ce01243b4407189e201bc30f807100ea01dc268807b08c241b203dc4f10c3e01bc038807500ee13443a5807f068a01ec03485b1019a13e42b882b720da03dc77c407580e213c46e3806f0e9641540b8807501021f7c04c808f0ba20c52047c4f1011e1d2c82a807102e201d41a2861f00de371c04088570fbe026409983150c3e171c0fa408f8e9613c482a807102e2)))) (q (q (ReplayFast.packedGroup 6 0x7ec12f86a11d6a0b6c09087488047002c040879100320ab43c140198032002c011809f0f6d008e04f801909c2225a00cc0190102009400580588033009426e80250032002c01180e500e9008e00580250f1a008c3cf86c3041100be0058081005d00960058081004a00be3c884e11079009600c8583005e002c012834101ca3a4443884e30f45009600580250f1a138440d40258032009402e808701120f54017800b200201fc3cf85cb064a162c41387a680ff0d4c0e984e10edd0096043808907aa006400587ed0f0e172c271832514061f8a00cc025003201fa011c00b0102021c044878d11821e4200cc08b011231e439086c30016021c00c88c100461e3200cc0810031008e045808918f21c843618681010e0214460805d0fae008c0e4809680ff002c3d684e111190096005802500fe01d404c87ad09c621e204cc341005e002c045808918f21c84340809909c61e8c31188810f4d02661a0802f0016021c042879710e23a443b581c903de025e08e819080ff009404088390102002c271879080b313743c84025805e0d042c48024805f0164005c07f0d3e1c3c78580810016213402e80870116022400988cb118220ac63c88c5014e00bc43d407f801601fc3e780811172213203fc00b00fe21ec19888b280ff002c017c4df1121002e005805c8033204c2b587da8017171c0bf80b900160304043808b011213fc311807f069208e4748809904ea00bc6c981931a3636f404d80971c7214840ae801903ae311c34383f90cce158c719402fa12e171c31182391d9e0d2474882751142021c044802f013a133427981471a8a364404480870026028480084bf0b3236546cb84a90a66137c43740a1810e022471b8bf90eca05641318d94813b188c28e851f097e429a04cc5c70c46425c11c88a1010a022404c859d05f63b3c3e884cd1986375464f84ab11350266042808b01320d247488273196a09b41148cc881330d2404c819e8137188c04d409982ee133c84b85c70c4608e400987291c82026428c809b897e02ba04ccecf083e0ed475c83d480ff020403f40978c4642544d0856480ff025c1a1807f013a1f9a03fc07f0fb61eec3eb8087010a02245f7869f1e162304009880080ff022c04280890136048403f87bd1026004c04c882f17de137c34f88170e1e028c63c882481370214044875f0e9e1d642b586c10d462fba04bc6231d2207bc04b809d09be02843b588ed01350286090807f102e23b404c409d810e02243e1881b03f6392a04dc7790133048403f881e812f3a4431185c7012e02740bb8fe5110e15fc01740978636137c04c80970afe21ca04ccf15090d020602e86270102005c25f809b014202bc3e187bb0e9e048403f84df013102be2e3823910b2137c42840a180ba0204050809b016215cc26f80ae816313843c140af89c21e5a050c05d0102026c3e1879b09c615cc436409b802e12fc04d8858813b23b4443409b8b8e138404d81ef127a1e1a04dc4e10c4e026c3a4834709be1dac47687788137138412a812100fe137c04c878d0f4e1e5c19f828281330d1c7488099103e21cc2c0848681330d1c31383c311da025e24388168103224404084e10f650206459808100ba189c4ab4081812e1f3c04088c50ff6021404481fb01321a7c1324099810e022c0448f0b0e1e0c9c63c882b06ca232a040c08100b9025e3fd805d012e05944594097812e20ac02e87c5054a021404487cf03f6083c1629082812f15ac36087110112017404f88cb011631e44628081878622ca03fcca10ad501d626e84db0f2d01663d984e1112101362cc84fb000500fe7b3828e806700d43d890c6802f017400b8003006618944d08ec3012e02741a38017144e14c404d85c7009a3aa449e8a49160200fc0848f3f025e399410d40338136005c1a740318f720cda00bd0010136005c03f807500fe005c01980312002101c3128ec3012e027404d83d31c8e007c02c8ad3042e028203fc0170c4a026c7d9808115a6247200bc6250a42122c00b909d1f22208a00bc62502ca2114019852109163b0c337809d2002026c2e384071b1201fc3658f3f1aea14e434d8ad30c360e1441f80170f56072c04c407f81361894290848b02ca00cc80084071b1217842dc8ec3013a02bc03f812c815f026c34d8ad30fb900ce01886250a42122c0108e8500660f0420140338c4a1484245866f00423a1476190010066085c0188097013a171c46a821b107e1a647548ad301431254684821f211500c631285211d8619bc04e900109fe171c1bd80a104320fcc0188021025e1a6c05788d5046a0bb41c4883f0d322b4c24a8005043a038c0d581db0d0e191440c8bcf043e2f32057c6250a420f8c05081651d7e208a050d0010c4a02bc1f484831999026e312805d01360e642f0409b80ba122405980b10142017404d8ec30c4a025c04e812d016e047c68440b79242138425a40b380ba18942908625100e0f9a058c62500ba026c30484890a620d1c51388071d86086440e82330619028602e809b0b0a1894445409b840619bc24483170b0a18944038ec31aea171c050893d107e047c04d40af88de1cba055c12d1f661dc2050c12d1e7e08e4365409da1421472026cec3068e01345698fb30d35025e04b8625100d025e04b80270c4a2d1404e85e08133236c46740979616) (q (ReplayFast.packedGroup 6 0x54025822b16d5012e025822b16d1012e2e380190b6a055c0aa8b790762131201bc5c90b8e2ccc00c8a07024217cc5bf8b7d02ae10045c58e191d0a073413e8771098a012c0568b87171210b401b40578b6a06ec0e184d2804f171c00885c901ba2d6c00885eb0b8e0f84796846702f22b32008c5c70b92033c06880f900ae0adc01380190a062e645b6801102b61b145c0405781f2033c2e380190b8e0c645cd850f02b6002436285a080ab155c5ad40418b92171c4b740378b92171c58c40278b9236a43ef8202802b172400a8b6916d62db47c68400802b17240088b8d173205447c68b7e802317240ad815516fa010c5c7400997262dc40aa8b9a800b171c5ad4003802a017400885c7000a24f40028015000600dc004811f0d76010401382c90d4e1aac02a8475114501562e583591d75002602e8015000a00442e3853508fe017400a80050c4600442e38e74800b000c013806100b600142598497006e048402a801100ae01c41db8df90011001602e8011002a25140028a5c80c301540308041006e015c23d4061906a015400a80611522137c54782cf00110186001803705920c6c02085f904b6286401387131521016e02d801509c2018a02dc03700aa000c08e81c900ae210416d4057802207e43f9800880ab010454b805506a6299456b80150022017400284e11295015654b8ad7006e017400880150006048422d894b000a29943d081f102c608c400a801100ba001453284df1592061419e899b046e2bd2020c05d0082004c57b4041804e002400a805d000600dc31180110fe637e440381f9076e12bc0098add0242125c038403780ba00dc00989e8806f277401b89d3002a017400885c709c224f44914037856627744b2801500ba277401385cb06f6278c2fc85d30fc200442e38005139626ac31a87c109ca162c7489015069225d401b87f30a4a37e402b892d0512212a01bc9e310ca137c01b859513b5002e1ab86b50da21cec7568dcd00f60dfc6c78e8b054203bc274800a80730ac48344011801216140088060806f272c02a89e8802300242c2803900222a3c26f8052802317d400485ed1102004426f89930bea002400884df006e16142f688810afe07ec0204011806e17e42fa85ed0012220400a85850afe2b2c4c8885305623c94008806f159201942124037806e016c2fa80090b0a17b4440857f069e004c4578f650372223a02dc037001216142fa85ed1102264426d8013132d00de2fa80090bda22044cf81fb00b617d400485ed1102267c1588585159e15fc57d877f09c629a44a78177006d016e2fa80090bda22044cf8585159e15fc00881fb00b6138c1e8894e808300e400a8993069e018c56c82ad207e3cec52e83d1144500e601c80410b0a0022020cac909be2b5a01cc041002a00242c28525007201a41098fbf1f8501864ed84df13b9016e57d89e914d206e44cf404188ea005200fc3c300b900564f3882100120eac4a6801f14ce010457e801515320cc4035808f004e2be42e58f250b1a01645174041868608bc198896d0231007e00f809f15f9007e1d5894d002a2a641a98185208a267200ac06100ba00541e18008802b279c00a8a670c4e2be40dc801e804b17341ac8024802b189c00a801f933a255c0044015802a28bc1a389e70aaa02540bb819e802b189c1a3805b0fea0d8476f87c502e600540d1812f003e01044ab8af080ef0b4c43a407589ea0d94310877500ee13da008c0111385019e35486d11345018e55380631521019629285db00ca415c238855280cb14947a882cd0b92176c17580c71faa045c2fa89c51bf1014e5488aab00ba4004553400b80163f12027c00b1fe901360dc8a6e806f0b1c1588ff880434324041401d80ca005a002c3431d21000600e8345000a436c753803d0c4e000426282f5131900167d9801d068a013415b8037039a3a1400f8021009e014c2c4858303461e940258d25000a3b5c58c84291a51014e7d9804d056e3a140278037003a019c13e807500a600745c28d2d1c3a12da03ac01d0031019e7d9804d056e3a14027801f039a00740028067003100166828d25000a34ac10f8001026a349c83d85a31a61019e7d9804d006e0074029ca0702422cca026c34513f60a3a01bc2b71d4e073474f401d868a18944558de108ea16e41cd8219056e000401b801d1d4e3a14861804f043e24546d78d55029e341201bc3450c4a0e6c15b8de108ea086445585b9002e1a744ae8037097e12b4134827b10fa013201bc00b0d3a378423a88ab0b720d14312839b056e257410c8001002e12b4112826904f609e46048bc117d600dc14c81a901c6319c74085a318c60fc41fb8c5f05ee3172017c34706c605bc029819d033e3a946b887c880472d7c0098b4e8033017400c8917004623d401783470505008e011809f123500ee08d803a8047245c017802311e2019c00cc0191211019e2fc8331011e237c48c8a610562244479285cb11d2016645f87c0805f2364270890e804b0b043a1402386a6019c164879311be0064484818511b23cac36886a920e2243a00cc4df121d002e01780230016006427087c28047002c042808905622fbc35186d507060724012802300cd00960fd806680470ac4042808917de1a8c36a83830d423ad40c682da80170064005808501121e0c3cd87870046) (ReplayFast.packedGroup 6 0x137c4d3801b00e600e40008029046215fc002402f80761dcc007802f138201cc118903302460002017c2b30079003e50f8abf131e1734190802909be2a8400780828033027c3b9800b002600ec00c8a1f157e00bc01fc4df154100be2e6802f0e761d0c041800f0051006604f87730016004c00c84df030a28da00cc0150242006200ac0670d75002e0098a79013e296450b8829007605fc3b98a8d09b2137c5378793131200f415282ab056a229c0fc82d70c723fbc12087370d5206a40058014807b3c945a680291406020a009c01313a200440108fd0801f160420b852d001e15ec2c582311151004e4ec89f91392017426f801313de015c507805912f6173401c403580120122019c4df163d00c60198000804f269c02689ee8013002400080110afe3d92003c009000e269c00880218bda009a003c009000e0aec018831102ee0d0c010803505a6084c85940358676424c8594031859a0024003898f056601740068013138200c401480338afe0042018c34300a200b61a58177066d00ae26f89ae800f001c02e401182ee004401580cb01a60354016804305b100ae1a1802b002200cc021803d00ee00c401f849b07fe00d201fc34300b600c403b800909a6135c2898417033e06741ff9061016a1bfc01a9007020e00fc121801880b716fc2e0830709ad00f60048f64806700440048f650066106c3f884d708e629f2019c0091eca00c41a1807707fe1bfc3d880350676405448685008063126420e84d680230d0c01e40098002017c004802d068605dc02d88810c5213cc277819f014a0372004c05f068600240bb805b1dbe2204421801108d6135c2e1849909360cdc4aa8033071a02a403e401180b600240bb8a0110860d0c06e80310f7200442e185c105aa0b4c19c83ff04e2135c3df820c807b00f402e405f8cfa0cc41a18177140a220402d860b0c0e181419c83370b86135c767855b0105016e0bb83430fe2405426980930b7e0ecc2c3803312aa21ac2a04007800e3b7c0bb8048800f012419f8177033e0d1c3138315000d013e4fc81fb135d001e1cd802b01ea09fc00340238046013a02cc58b004617ec0414031867e00c202bc0011fa20cc4024404f941e00a44e889f9009e276426f800113de161402ac04900860172027c03906a616bc190404980021f6404180459cce000a01dc2c9058e285a01bcb1f09be2d02017c6a90d7a00ea014c973005e26fc0148abd013e2d947b28a8b06a600a417f8abc805f2cf40178637013e2d940148abd15160d4c0c284df163900be0bb8b3d09be227c58e4029800201744b98627068e23b458e84df1679009e7b6800080470bf4507402186860f94755401780ba00260b28003000212fc00b40018092000404f8b5e800300040278ab880033ffc00089bb068e0dec27f80270c4e008c5268a0700120b1c0208b5d005201b454340019ffe00843138001006e00bc5ae805516be16341bd802713ca293450382c706960b8442e8627116a1f7c1c4827b02f2087c6f840279572009c55c8627068e435c004804116ba2a1c4dd81b9140d009e0138001950e00040228b5e804f189c55b8036800300845ae8347140e0094526858d116a000427284ef09e62d1c3ef85cb0f8a17f41a582c080030d1c00080270042415402b80590f8a1f7c13f891315a501661b3848b15e1015e82a875b0906131a02ac075010501462c6837f0f821b4436a85ad0e3a18ec1c0404f809e0dec00682b300920dec1248b4716ba172c792858d00b22932027c37b0f16013c1bd878b1e55013e3678e6d009e2d745a385cb0c0217fc272858b11260022027c6cf1cda1d0c2e58b46809712fc001403b9e4e1aec0fc803a800300045764043800224f2020c0011e2900fe00082ee807b000403c403780022eca015c0010bed009e000862704710086000900e80370b2c014401588be013a008c3431cfd00162c58020800300142e485f30be2000402882030ca6079c14540018002046c00885c70f4a00142e38fb315a60c62000c0050be602ac2f880010be6005414785c90b8e14ea00acfb3000900460008ba9002216a45d84011800a17242d985b10b8e00441f98055000a00045d4803d04522e82002c0050002006c0138ba2800b17242e38b5b0002006c0028bab0006168c5d7854f080a00542e385c900020c5418c84c505d61f14015401b845a00142d48b76800b006c0028001045a08ac5cf401b80022dbc002822916d9001600d800480572ccc2708040804f0004112822316dd001600a85c90b6616c40138043006e00142ab8f8d00562df201bc015004e010c2e485b30b6200fc01b8b66808700042e485b30b6217ac2e38b5b0f4a155c7ab80c5063100162e48004807f171c00c815102aa2dfc2e485b30b6200de2e38f8d0aae020a013c027000600041f88b79045a2eb2013c5c90b8e00dc5b9802716ce127c59940378b92010c01b816102be2dfa01bc5c7003100ae00085c90be617c40f282f121260a1c10140278b92010a00dc05f000217242f985f10406235432983d3087a00fa00acb71000208b45d440118b92171c57840018006000400d8091005602346df8da280132c6426f8b328003009c7a285c7003200442f985eb057a005400083950382002200ac5c90b8e00645ad8f450b6e17cc18a838900ae433401b80ab025a))) (q (q (ReplayFast.packedGroup 3 0x2c00282b1001a004411d800e80230d0c01882cd00522a6c2c685cb005a1f02007ca7909be29ba006cfd10017002c04180450019002e1988000800b00140088021013e00c40148007001600cc0088021006200a4003800f2006137c51b400f8022008401f400b9682014c8018a40800b004c0bf803b0016027c0078b4100a6290402e84ff00320d2400a801b054a0ad40178231000a0094014402fa04e406c35f86bd008e1adc3688cb10dde411a002c5831ec20014452401b9e4a42d45a680290462234c0414019935e013c295400f802600ec005809f0ee60064007801b0f26260a00dc03b0ee6003c01780330b9a) (ReplayFast.packedGroup 2 0x600480070052001400581b9135e000426f80550b0a009a005c005001e01542c28a86800f001400f8000800b0124005809f006e0014008802b000a001c005800f001a0d4c02b80130da228c2009c349039d00460068005000e002c4f78a6f134e0d4c1a481cf0da23caa002c005001b014c005803e800b)) (q (ReplayFast.packedGroup 1 0x2004c5e90001001e0258000800b000c00e800180920004003897b013e00d401189f9000a0d1c02e84df0c4e01044f7400180920004003c0170009) (ReplayFast.packedGroup 0 0x2e8007000a0004001400780ba001c004805c800b001446b400199de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25305 : (runProg 6 (evenMask 217) (s25305,get4 s25305 0) p25305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h87 h90 h106 h107 h109 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4311 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5399 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u116 116),Z6773,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7582,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4556 u106 106) u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1119,Z5568,Z1119,Z1119⟩,⟨Z2058,Z6885,Z2058,Z2058⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R (R Z4845 u36 36) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R Z5711 u50 50) u106 106),Z1388,Z1388⟩,⟨(R u46 Z2456 46),Z7082,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3716⟩,⟨⟨Z653,Z5215,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6114,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2806 126),(R Z7296 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4400 u50 50),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z976 20),(R Z5443 u36 36),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,Z6799,Z1924,Z1924⟩,⟨(R u126 Z3294 126),Z7620,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z270,(R Z4650 u50 50),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5606 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2154 46),Z6911,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3530⟩,⟨⟨Z456,(R Z4931 u50 50),Z456,Z456⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5756 u51 51) u106 106) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2506 u80 80) u110 110),Z7124,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3809⟩,⟨⟨(R Z703 u110 110),(R Z5258 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1666 1),(R Z6362 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2877 u87 87),Z7369,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4442,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,(R (R Z5471 u60 60) u106 106),Z1047,Z1047⟩,⟨Z1969,(R Z6819 u28 28),Z1969,Z1969⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z308 7),(R Z4707 u51 51),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5653 u36 36) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6976,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3594⟩,⟨⟨Z518,Z4984,Z518,Z518⟩,⟨(R u126 Z1535 126),(R (R Z5788 u60 60) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,Z7162,Z2611,Z2611⟩,Z3898⟩,⟨⟨(R u71 Z748 71),(R Z5312 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z6721 u28 28),Z1741,Z1741⟩,⟨(R u121 Z2962 121),(R (R Z7447 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4480 u36 36) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5525 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6842 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3390,Z7786,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4787 u36 36) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5674 u36 36) u50 50) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7043 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3641⟩,⟨⟨Z564,(R (R Z5019 u60 60) u106 106),Z564,Z564⟩,⟨Z1580,(R (R Z5864 u51 51) u60 60),Z1580,Z1580⟩,⟨(R (R Z2740 u54 54) u61 61),Z7232,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5357 u36 36) u50 50) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z6749 u80 80),Z1797,Z1797⟩,⟨(R Z3118 u116 116),Z7506,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4268 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4332 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5408 u51 51) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R (R Z6783 u28 28) u80 80),Z1871,Z1871⟩,⟨Z3246,(R Z7589 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4570 u51 51) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R Z5579 u51 51) u60 60),Z1125,Z1125⟩,⟨Z2071,Z6889,Z2071,Z2071⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R (R Z4857 u60 60) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R Z5716 u106 106),Z1392,Z1392⟩,⟨Z2463,Z7088,Z2463,Z2463⟩,Z3729⟩,⟨⟨(R u46 Z661 46),(R Z5233 u60 60),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1637,Z6150,Z1637,Z1637⟩,⟨(R u126 Z2818 126),Z7314,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4413 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z5448 u36 36) u50 50),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1931,Z6805,Z1931,Z1931⟩,⟨(R Z3315 u120 120),Z7636,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z290,(R Z4666 u60 60),Z290,Z290⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5613 u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2198,Z6926,Z2198,Z2198⟩,Z3564⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4946 u50 50) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1475,(R Z5770 u106 106),Z1475,Z1475⟩,⟨(R u121 Z2541 121),(R Z7131 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5270 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z6494 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7385,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,(R Z4103 u51 51)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4452 u51 51),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5490,Z1058,Z1058⟩,⟨(R Z1976 u110 110),Z6826,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3359,Z7719,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z317 7),(R Z4730 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5658 u36 36) u51 51),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2332 109),Z6986,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3610⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4996 u36 36) u50 50),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R (R (R Z5809 u51 51) u60 60) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,(R Z7189 u80 80),Z2655,Z2655⟩,(R Z3975 u76 76)⟩,⟨⟨Z770,(R (R Z5325 u60 60) u90 90),Z770,Z770⟩,⟨Z1754,Z6732,Z1754,Z1754⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7474 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4232 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4494 u36 36) u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5531 u36 36),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6849,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3420⟩,⟨⟨(R u7 Z339 7),(R (R Z4811 u60 60) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,(R (R Z5679 u36 36) u107 107),Z1370,Z1370⟩,⟨Z2418,Z7049,Z2418,Z2418⟩,Z3647⟩,⟨⟨(R Z623 u45 45),Z5038,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1586,Z5962,Z1586,Z1586⟩,⟨Z2748,(R Z7251 u28 28),Z2748,Z2748⟩,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5362 u36 36) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),Z6753,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z3123 u116 116),Z7516,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4364 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5419 u36 36),Z958,Z958⟩,⟨(R u109 Z1899 109),(R Z6788 u80 80),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z3257,(R Z7593 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4583 u60 60) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5588 u36 36) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),Z6893,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5733 u51 51),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2485,(R Z7097 u28 28),Z2485,Z2485⟩,Z3757⟩,⟨⟨(R Z673 u30 30),(R Z5247 u36 36),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1650,Z6182,Z1650,Z1650⟩,⟨Z2862,Z7336,Z2862,Z2862⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4422 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5453 u36 36),Z1023,Z1023⟩,⟨(R u46 Z1942 46),Z6809,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨Z294,(R Z4680 u50 50),Z294,Z294⟩,⟨(R u56 Z1197 56),(R Z5633 u51 51),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2243,(R Z6940 u80 80),Z2243,Z2243⟩,Z3570⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4954 u36 36),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1487,(R (R Z5775 u50 50) u106 106),Z1487,Z1487⟩,⟨(R u121 Z2548 121),(R Z7136 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨(R u7 Z719 7),(R Z5276 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z6550 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2949 121),(R Z7405 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4471 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u87 87),(R Z5508 u60 60),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u7 Z1986 7),Z6832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4739 u36 36) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7008,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨Z548,(R Z5002 u106 106),Z548,Z548⟩,⟨Z1556,(R Z5842 u50 50),Z1556,Z1556⟩,⟨(R Z2660 u116 116),Z7202,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z775,(R (R Z5338 u60 60) u90 90),Z775,Z775⟩,⟨(R Z1762 u106 106),Z6736,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z3045 121),Z7490,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨Z141,Z4527,Z141,Z141⟩,⟨Z1108,(R Z5544 u106 106),Z1108,Z1108⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨(R u7 Z343 7),(R (R Z4824 u60 60) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,(R (R (R Z5696 u36 36) u50 50) u60 60),Z1375,Z1375⟩,⟨(R u109 Z2430 109),Z7062,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3666⟩,⟨⟨(R u109 Z629 109),(R (R Z5049 u51 51) u60 60),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1598,(R Z5990 u28 28),Z1598,Z1598⟩,⟨Z2761,Z7272,Z2761,Z2761⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u65 Z853 65),(R (R Z5375 u90 90) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z6759,Z1849,Z1849⟩,⟨(R u126 Z3204 126),(R Z7530 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4291 u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4382 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5431 u36 36),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u109 Z1908 109),Z6794,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z3261 u125 125),Z7606,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z265,(R Z4594 u107 107),Z265,Z265⟩,⟨(R u7 Z1141 7),(R (R Z5596 u36 36) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6897,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3521⟩,⟨⟨Z436,(R (R Z4899 u60 60) u76 76),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5741 u50 50) u60 60),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u110 110),Z7104,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3764⟩,⟨⟨Z695,(R (R Z5252 u36 36) u50 50),Z695,Z695⟩,⟨(R Z1657 u80 80),(R Z6294 u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2873 u87 87) u120 120),Z7347,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5466 u106 106),Z1038,Z1038⟩,⟨Z1957,Z6814,Z1957,Z1957⟩,⟨Z3333,Z7674,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z302 7),(R Z4695 u51 51),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5641 u50 50) u60 60),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2264 u36 36),(R Z6961 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3579⟩,⟨⟨Z509,(R Z4969 u106 106),Z509,Z509⟩,⟨(R Z1497 u125 125),(R (R (R Z5781 u51 51) u60 60) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2605,Z7154,Z2605,Z2605⟩,Z3881⟩,⟨⟨(R u7 Z725 7),Z5297,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z6717,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2955 121),(R Z7417 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4475 u36 36) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5519 u60 60),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6836,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3384,Z7776,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4749 u60 60) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5668 u36 36) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7039,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3620⟩,⟨⟨Z555,(R Z5014 u106 106),Z555,Z555⟩,⟨Z1566,Z5849,Z1566,Z1566⟩,⟨(R Z2664 u116 116),Z7216,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z3995 u76 76)⟩,⟨⟨Z782,(R (R Z5350 u60 60) u90 90),Z782,Z782⟩,⟨(R (R Z1788 u36 36) u51 51),Z6742,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u121 Z3057 121),Z7496,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4539,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R (R Z5549 u60 60) u106 106),Z1114,Z1114⟩,⟨(R u56 Z2038 56),Z6871,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3445⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4839 u36 36) u76 76) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R (R Z5703 u36 36) u60 60),Z1379,Z1379⟩,⟨(R u109 Z2441 109),(R (R Z7072 u28 28) u80 80),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3691⟩,⟨⟨(R u109 Z641 109),(R Z5201 u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1605 u87 87),Z6014,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R Z2769 u125 125),Z7282,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4027 u50 50) u76 76)⟩,⟨⟨Z864,(R (R (R Z5380 u60 60) u90 90) u106 106),Z864,Z864⟩,⟨Z1857,Z6767,Z1857,Z1857⟩,⟨Z3211,Z7572,Z3211,Z3211⟩,(R (R Z4306 u60 60) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5401 u60 60) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z6779 u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7583,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z194,(R Z4562 u106 106),Z194,Z194⟩,⟨Z1121,(R Z5570 u60 60),Z1121,Z1121⟩,⟨Z2061,(R Z6886 u80 80),Z2061,Z2061⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4847 u36 36) u60 60) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z5712 u51 51) u106 106),Z1389,Z1389⟩,⟨(R u46 Z2458 46),Z7084,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3724⟩,⟨⟨Z654,(R Z5220 u60 60),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2807 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4403 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R (R Z5444 u36 36) u106 106),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1925,Z6800,Z1925,Z1925⟩,⟨(R u126 Z3302 126),Z7627,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z271,(R Z4654 u51 51),Z271,Z271⟩,⟨(R u7 Z1149 7),(R Z5610 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),Z6919,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3531⟩,⟨⟨Z459,(R (R Z4940 u36 36) u90 90),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5759 u60 60) u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z7127,Z2507,Z2507⟩,Z3822⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5261,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),Z6406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u52 Z2884 52) 56),Z7377,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4448 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5472 u106 106),Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z6820,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z312 7),(R Z4708 u51 51),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5654 u36 36) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6979,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3596⟩,⟨⟨Z519,(R Z4991 u36 36),Z519,Z519⟩,⟨(R u126 Z1536 126),(R (R Z5800 u60 60) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2612 u116 116),Z7167,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z3955 u51 51)⟩,⟨⟨(R u71 Z749 71),(R (R Z5315 u36 36) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z6722,Z1744,Z1744⟩,⟨(R u121 Z2963 121),(R (R Z7449 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4486 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5526 u36 36) u50 50),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6843 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3412,Z7818,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4794 u51 51) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5675 u36 36) u51 51) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7046,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3642⟩,⟨⟨Z599,(R Z5020 u106 106),Z599,Z599⟩,⟨Z1582,(R (R Z5868 u51 51) u60 60),Z1582,Z1582⟩,⟨(R (R Z2741 u54 54) u61 61),Z7242,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4002 u36 36) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z6750,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z3119 u116 116),(R Z7512 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5410 u51 51) u60 60) u90 90),Z917,Z917⟩,⟨(R Z1893 u45 45),(R Z6784 u80 80),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z3247,(R Z7590 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4571 u51 51) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5582 u60 60),Z1126,Z1126⟩,⟨Z2074,Z6890,Z2074,Z2074⟩,Z3475⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5720 u51 51) u107 107),Z1393,Z1393⟩,⟨(R u46 Z2469 46),Z7089,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3752⟩,⟨⟨Z663,(R Z5237 u106 106),Z663,Z663⟩,⟨Z1639,Z6154,Z1639,Z1639⟩,⟨Z2825,(R Z7322 u28 28),Z2825,Z2825⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4415 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5449 u36 36) u51 51),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u46 Z1933 46),Z6806,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3317,Z7637,Z3317,Z3317⟩⟩,⟨⟨Z291,(R Z4668 u60 60),Z291,Z291⟩,⟨(R u56 Z1191 56),(R (R Z5615 u60 60) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2207,(R Z6932 u80 80),Z2207,Z2207⟩,Z3566⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4947 u51 51) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1476,(R (R Z5772 u60 60) u106 106),Z1476,Z1476⟩,⟨(R u121 Z2542 121),(R Z7132 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R Z5271 u50 50) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z6514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7398 u80 80),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4104 u51 51)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4462 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5493,Z1067,Z1067⟩,⟨Z1977,Z6828,Z1977,Z1977⟩,⟨Z3372,(R Z7735 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),(R Z4731 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5659 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2334 109),Z6991,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3611⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4997 u36 36) u51 51),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5838 u50 50) u51 51),Z1553,Z1553⟩,⟨Z2656,(R (R Z7192 u28 28) u80 80),Z2656,Z2656⟩,(R Z3976 u76 76)⟩,⟨⟨Z771,(R (R Z5328 u36 36) u90 90),Z771,Z771⟩,⟨Z1757,(R Z6733 u80 80),Z1757,Z1757⟩,⟨(R u57 Z3030 57),(R Z7476 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4235 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4496 u36 36) u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5532 u106 106),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6850,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R Z4814 u36 36) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R (R Z5687 u36 36) u50 50),Z1372,Z1372⟩,⟨(R Z2423 u45 45),Z7054,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3651⟩,⟨⟨(R Z625 u45 45),(R Z5040 u60 60),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1589,(R Z5970 u80 80),Z1589,Z1589⟩,⟨Z2749,(R Z7253 u28 28),Z2749,Z2749⟩,(R Z4007 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5363 u90 90) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,(R Z6754 u28 28),Z1845,Z1845⟩,⟨(R u126 Z3200 126),Z7518,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4371,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5421 u106 106),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u109 Z1902 109),(R Z6789 u80 80),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z3258 u125 125),(R Z7594 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4584 u60 60) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5589 u36 36) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),Z6894,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3512⟩,⟨⟨(R u65 Z428 65),(R (R Z4887 u60 60) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5734,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2486,Z7098,Z2486,Z2486⟩,Z3759⟩,⟨⟨Z683,(R (R Z5248 u36 36) u106 106),Z683,Z683⟩,⟨(R Z1653 u80 80),(R Z6194 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2863,Z7337,Z2863,Z2863⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4423 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R Z5454 u106 106),Z1025,Z1025⟩,⟨Z1951,Z6811,Z1951,Z1951⟩,⟨Z3323,Z7661,Z3323,Z3323⟩⟩,⟨⟨Z295,(R (R Z4687 u50 50) u60 60),Z295,Z295⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5634,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2246,Z6948,Z2246,Z2246⟩,Z3572⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4956 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1490,(R (R (R Z5777 u50 50) u60 60) u106 106),Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z7139,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3868⟩,⟨⟨(R u7 Z720 7),(R Z5292 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z6578,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2951 121),(R Z7412 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4472 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u87 87),(R Z5509 u36 36),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1987 7),Z6833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3378,(R Z7756 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R Z4740 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5665 u36 36) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7022,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z550,Z5005,Z550,Z550⟩,⟨Z1557,(R Z5843 u51 51),Z1557,Z1557⟩,⟨(R Z2661 u116 116),Z7204,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z777,(R (R Z5340 u36 36) u90 90),Z777,Z777⟩,⟨(R Z1763 u106 106),Z6737,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z3046 121),(R Z7491 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4531 u50 50),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1109,(R (R Z5545 u50 50) u106 106),Z1109,Z1109⟩,⟨(R u71 Z2023 71),Z6868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R (R Z4826 u36 36) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R (R Z5697 u36 36) u50 50),Z1376,Z1376⟩,⟨(R u109 Z2431 109),(R Z7068 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3670⟩,⟨⟨Z631,(R Z5052 u60 60),Z631,Z631⟩,⟨(R Z1600 u87 87),Z5998,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2764,Z7278,Z2764,Z2764⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,Z6760,Z1851,Z1851⟩,⟨(R u126 Z3206 126),Z7533,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4294 u51 51) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4383 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z971 20),(R Z5433 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u109 Z1911 109),Z6795,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z3263 u125 125),Z7612,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z267,(R (R Z4599 u50 50) u107 107),Z267,Z267⟩,⟨(R u7 Z1143 7),(R Z5597 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6898,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3522⟩,⟨⟨Z440,(R (R Z4903 u60 60) u76 76),Z440,Z440⟩,⟨Z1447,(R (R Z5745 u51 51) u60 60),Z1447,Z1447⟩,⟨(R (R Z2502 u80 80) u110 110),Z7112,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3801⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5253 u36 36) u51 51),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1658 u80 80),(R (R Z6310 u28 28) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2874 u87 87) u120 120),Z7352,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4430 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R (R Z5467 u50 50) u106 106),Z1041,Z1041⟩,⟨Z1962,Z6815,Z1962,Z1962⟩,⟨Z3335,(R Z7691 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z304 7),(R Z4696 u51 51),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5645 u51 51) u60 60),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6965,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3589⟩,⟨⟨Z512,Z4972,Z512,Z512⟩,⟨(R Z1498 u125 125),(R (R Z5782 u51 51) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2607 u116 116),Z7158,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3882⟩,⟨⟨(R u71 Z742 71),(R (R Z5301 u50 50) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6718,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u121 Z2956 121),(R Z7418 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4477 u36 36) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z5521 u36 36),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3385,Z7782,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z331 71),(R Z4750 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5670 u36 36) u60 60) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7040,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3632⟩,⟨⟨Z557,(R (R Z5015 u50 50) u106 106),Z557,Z557⟩,⟨Z1571,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1571,Z1571⟩,⟨Z2665,(R Z7217 u28 28),Z2665,Z2665⟩,(R Z3996 u76 76)⟩,⟨⟨Z783,(R (R Z5352 u36 36) u90 90),Z783,Z783⟩,⟨(R (R Z1789 u36 36) u51 51),Z6743,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u121 Z3059 121),Z7497,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4547 u60 60),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1115,(R Z5550 u106 106),Z1115,Z1115⟩,⟨(R u56 Z2044 56),Z6873,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3446⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4840 u36 36) u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z5704 u36 36),Z1381,Z1381⟩,⟨(R u109 Z2443 109),(R Z7075 u80 80),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3692⟩,⟨⟨(R u109 Z644 109),(R (R Z5206 u60 60) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R Z2770 u125 125),Z7284,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4030 u51 51) u76 76)⟩,⟨⟨(R u20 Z875 20),(R (R Z5381 u90 90) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1859,Z6768,Z1859,Z1859⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩,(R (R Z4307 u60 60) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4322 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5402 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u116 116),(R Z6780 u80 80),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3243,Z7584,Z3243,Z3243⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4566 u50 50) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5571,Z1123,Z1123⟩,⟨Z2067,Z6887,Z2067,Z2067⟩,Z3470⟩,⟨⟨(R u1 Z398 1),(R (R Z4848 u36 36) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5713 u106 106),Z1390,Z1390⟩,⟨Z2459,(R Z7085 u28 28),Z2459,Z2459⟩,Z3725⟩,⟨⟨(R u46 Z656 46),(R Z5225 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1633,(R Z6130 u28 28),Z1633,Z1633⟩,⟨(R u126 Z2815 126),(R Z7301 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4407,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R (R Z5445 u36 36) u107 107),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u46 Z1926 46),Z6801,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3303 126),(R Z7633 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z287,(R Z4655 u51 51),Z287,Z287⟩,⟨Z1182,(R (R Z5611 u50 50) u106 106),Z1182,Z1182⟩,⟨Z2194,Z6920,Z2194,Z2194⟩,Z3534⟩,⟨⟨Z461,(R (R Z4942 u90 90) u106 106),Z461,Z461⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5768 u50 50) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R Z7129 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3823⟩,⟨⟨Z705,(R Z5263 u51 51),Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z6410 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7383,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4450 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R Z5488 u50 50),Z1054,Z1054⟩,⟨(R Z1974 u110 110),Z6822,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3353,Z7712,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z314 7),(R Z4715 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z5656 u36 36),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6981,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3608⟩,⟨⟨(R Z540 u76 76),(R (R Z4992 u36 36) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5802 u50 50) u51 51) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,Z7176,Z2651,Z2651⟩,(R Z3966 u60 60)⟩,⟨⟨(R u71 Z751 71),(R (R Z5317 u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7452 u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4490 u36 36) u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5527 u36 36) u51 51),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6844 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3413,Z7820,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4797 u60 60) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R (R Z5676 u36 36) u107 107),Z1368,Z1368⟩,⟨Z2401,Z7047,Z2401,Z2401⟩,Z3644⟩,⟨⟨Z620,(R Z5036 u50 50),Z620,Z620⟩,⟨Z1583,(R Z5871 u60 60),Z1583,Z1583⟩,⟨(R (R Z2743 u54 54) u61 61),Z7245,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4003 u36 36) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5359 u36 36) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),Z6751,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3120,Z7513,Z3120,Z3120⟩,(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4350 u51 51),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R (R Z5413 u60 60) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1894,(R Z6786 u80 80),Z1894,Z1894⟩,⟨Z3254,(R Z7591 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4575 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5586 u60 60),Z1127,Z1127⟩,⟨Z2078,(R Z6891 u28 28),Z2078,Z2078⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4863 u51 51) u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R (R Z5723 u60 60) u107 107),Z1427,Z1427⟩,⟨Z2472,Z7091,Z2472,Z2472⟩,Z3754⟩,⟨⟨(R u46 Z665 46),Z5240,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1641,(R Z6174 u80 80),Z1641,Z1641⟩,⟨(R u56 Z2827 56),Z7326,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z5450 u36 36),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1937,Z6807,Z1937,Z1937⟩,⟨Z3319,(R Z7646 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z292,(R (R Z4675 u50 50) u51 51),Z292,Z292⟩,⟨(R u20 Z1193 20),(R Z5616 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2212,(R Z6935 u80 80),Z2212,Z2212⟩,Z3568⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4950 u60 60) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1484,(R Z5773 u106 106),Z1484,Z1484⟩,⟨(R u121 Z2544 121),(R Z7133 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R (R Z5272 u51 51) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z6518,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2939 57),(R Z7400 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4463 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u87 87),(R (R Z5497 u50 50) u60 60),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1981 7),(R Z6829 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3373,(R Z7738 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z319 71),(R Z4732 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R (R Z5661 u36 36) u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u109 Z2336 109),(R Z6995 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3613⟩,⟨⟨(R Z545 u107 107),(R (R Z5000 u36 36) u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1554,(R Z5839 u50 50),Z1554,Z1554⟩,⟨Z2657,(R Z7196 u80 80),Z2657,Z2657⟩,(R Z3982 u76 76)⟩,⟨⟨Z773,(R (R Z5330 u90 90) u106 106),Z773,Z773⟩,⟨(R Z1759 u106 106),Z6734,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z3031 57),(R Z7478 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4236 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4515 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5535,Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z6855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3424⟩,⟨⟨(R u7 Z341 7),(R Z4819 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,(R Z5689 u36 36),Z1373,Z1373⟩,⟨(R Z2425 u45 45),Z7055,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3661⟩,⟨⟨Z626,Z5041,Z626,Z626⟩,⟨Z1591,Z5974,Z1591,Z1591⟩,⟨Z2757,(R Z7256 u28 28),Z2757,Z2757⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z5366 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,Z6755,Z1846,Z1846⟩,⟨(R u126 Z3201 126),Z7521,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5424,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1903,(R Z6790 u80 80),Z1903,Z1903⟩,⟨(R Z3259 u125 125),(R Z7596 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z247,(R Z4586 u106 106),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5592 u36 36) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,Z3517⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4889 u50 50) u51 51) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5736 u60 60),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2488,Z7101,Z2488,Z2488⟩,Z3762⟩,⟨⟨Z684,(R (R Z5249 u36 36) u107 107),Z684,Z684⟩,⟨(R Z1655 u80 80),Z6210,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2865,Z7339,Z2865,Z2865⟩,(R Z4076 u36 36)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4424 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,Z5457,Z1030,Z1030⟩,⟨Z1953,Z6812,Z1953,Z1953⟩,⟨Z3326,Z7667,Z3326,Z3326⟩⟩,⟨⟨Z296,(R (R Z4688 u50 50) u60 60),Z296,Z296⟩,⟨(R u56 Z1202 56),(R Z5636 u60 60),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2249,Z6953,Z2249,Z2249⟩,Z3574⟩,⟨⟨Z493,Z4959,Z493,Z493⟩,⟨(R Z1495 u125 125),(R (R Z5778 u50 50) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2551 121),Z7141,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R Z5293 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2952 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4473 u36 36) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5511 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6834,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3380,(R Z7763 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4741 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5666 u36 36) u50 50) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7037,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3617⟩,⟨⟨Z551,(R Z5006 u50 50),Z551,Z551⟩,⟨Z1559,(R (R Z5845 u51 51) u60 60),Z1559,Z1559⟩,⟨(R Z2662 u116 116),(R Z7205 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3990 u76 76)⟩,⟨⟨Z779,(R (R Z5342 u90 90) u106 106),Z779,Z779⟩,⟨(R Z1764 u106 106),(R Z6738 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z3048 121),Z7494,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4535 u51 51),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1112,(R (R Z5546 u51 51) u106 106),Z1112,Z1112⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,Z3441⟩,⟨⟨(R u71 Z363 71),(R (R Z4836 u60 60) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,(R (R Z5698 u36 36) u51 51),Z1377,Z1377⟩,⟨Z2435,(R Z7069 u80 80),Z2435,Z2435⟩,Z3689⟩,⟨⟨(R u109 Z632 109),(R (R Z5196 u36 36) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1603 u87 87),Z6006,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2766 u125 125),Z7279,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5377 u51 51) u90 90) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,Z6761,Z1853,Z1853⟩,⟨(R u126 Z3208 126),Z7567,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4295 u51 51) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4384 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z973 20),Z5436,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u109 Z1914 109),(R Z6796 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z3291 126),Z7618,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z268,(R (R Z4602 u51 51) u107 107),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5598 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2149 46),Z6900,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3524⟩,⟨⟨Z452,(R Z4927 u106 106),Z452,Z452⟩,⟨Z1461,(R Z5748 u60 60),Z1461,Z1461⟩,⟨(R (R Z2503 u80 80) u110 110),Z7117,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3803⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5256 u36 36) u60 60),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1659,(R Z6326 u80 80),Z1659,Z1659⟩,⟨(R (R Z2875 u87 87) u120 120),(R Z7356 u28 28),(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4431 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5468 u51 51) u106 106),Z1044,Z1044⟩,⟨Z1963,Z6817,Z1963,Z1963⟩,⟨Z3339,(R Z7693 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4703 u51 51) u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5648 u60 60),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6971,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3591⟩,⟨⟨Z514,(R Z4981 u106 106),Z514,Z514⟩,⟨(R Z1499 u125 125),(R (R Z5784 u60 60) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2608 u116 116),Z7159,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3883⟩,⟨⟨(R u71 Z745 71),(R (R Z5305 u51 51) u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6719,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u121 Z2957 121),(R Z7428 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4478 u36 36) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5522 u36 36) u106 106),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z6840 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3386,Z7783,Z3386,Z3386⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4772 u36 36) u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1341,(R (R Z5671 u36 36) u106 106),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7041,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3633⟩,⟨⟨Z559,(R (R Z5016 u51 51) u106 106),Z559,Z559⟩,⟨Z1574,(R (R Z5858 u50 50) u60 60),Z1574,Z1574⟩,⟨Z2719,Z7221,Z2719,Z2719⟩,(R Z3998 u76 76)⟩,⟨⟨Z811,(R (R (R Z5353 u36 36) u90 90) u106 106),Z811,Z811⟩,⟨(R (R Z1790 u36 36) u51 51),Z6744,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨Z3107,Z7500,Z3107,Z3107⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4548 u60 60),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1116,(R Z5566 u50 50),Z1116,Z1116⟩,⟨(R Z2052 u36 36),Z6878,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3447⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4843 u36 36) u50 50) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R (R Z5707 u36 36) u60 60),Z1384,Z1384⟩,⟨(R Z2452 u107 107),(R Z7076 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3696⟩,⟨⟨Z646,(R Z5210 u36 36),Z646,Z646⟩,⟨Z1614,Z6102,Z1614,Z1614⟩,⟨(R Z2771 u125 125),Z7287,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z897,(R (R Z5397 u50 50) u90 90),Z897,Z897⟩,⟨Z1862,Z6770,Z1862,Z1862⟩,⟨(R (R Z3232 u61 61) u64 64),Z7579,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4308 u60 60) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4330 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5406 u50 50) u60 60) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u116 116),(R Z6782 u80 80),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3245,(R Z7588 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4567 u50 50) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R (R Z5575 u50 50) u60 60),Z1124,Z1124⟩,⟨Z2069,Z6888,Z2069,Z2069⟩,Z3471⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u76 76) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5715 u60 60) u106 106),Z1391,Z1391⟩,⟨Z2461,Z7086,Z2461,Z2461⟩,Z3727⟩,⟨⟨Z657,Z5228,Z657,Z657⟩,⟨Z1634,Z6138,Z1634,Z1634⟩,⟨(R u126 Z2816 126),Z7309,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z982 20),(R Z5447 u36 36),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,Z6802,Z1928,Z1928⟩,⟨(R u126 Z3306 126),Z7634,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z288,(R Z4656 u51 51),Z288,Z288⟩,⟨(R u20 Z1187 20),(R (R Z5612 u51 51) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2196,(R Z6922 u28 28),Z2196,Z2196⟩,Z3563⟩,⟨⟨Z462,(R Z4945 u90 90),Z462,Z462⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5769 u51 51) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),(R Z7130 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3824⟩,⟨⟨(R u7 Z707 7),(R Z5266 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z6426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2888 56),Z7384,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4451 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R Z5489 u51 51),Z1056,Z1056⟩,⟨(R Z1975 u110 110),Z6823,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3355,Z7718,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),(R Z4716 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R (R Z5657 u36 36) u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6983,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3609⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4993 u36 36) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,Z7182,Z2652,Z2652⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z754 u80 80),(R Z5320 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1751,Z6731,Z1751,Z1751⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7455 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4230 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4491 u36 36) u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5530 u36 36) u60 60),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z6847 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4801 u36 36) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R (R (R Z5678 u36 36) u60 60) u107 107),Z1369,Z1369⟩,⟨Z2407,Z7048,Z2407,Z2407⟩,Z3645⟩,⟨⟨(R Z621 u45 45),(R Z5037 u51 51),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1585,Z5958,Z1585,Z1585⟩,⟨(R (R Z2744 u54 54) u61 61),Z7247,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4004 u36 36) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5361 u36 36) u60 60) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),Z6752,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z3121 u116 116),Z7515,(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4352 u51 51),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z943 u51 51),(R (R Z5417 u60 60) u90 90),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1897 u45 45),(R Z6787 u80 80),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3255,(R Z7592 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4582 u60 60) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5587 u36 36),Z1128,Z1128⟩,⟨(R Z2079 u120 120),Z6892,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3503⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4866 u60 60) u76 76) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5732 u50 50),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2479 u64 64),Z7096,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3756⟩,⟨⟨(R u46 Z667 46),(R Z5245 u60 60),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1643,Z6178,Z1643,Z1643⟩,⟨(R Z2851 u51 51),Z7332,(R Z2851 u51 51),(R Z2851 u51 51)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4419,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R (R Z5452 u36 36) u60 60),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u46 Z1939 46),(R Z6808 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3320,Z7654,Z3320,Z3320⟩⟩,⟨⟨Z293,(R (R Z4676 u50 50) u51 51),Z293,Z293⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5632 u50 50),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2242,(R (R Z6936 u28 28) u80 80),Z2242,Z2242⟩,Z3569⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4953,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1485,(R (R (R Z5774 u50 50) u51 51) u106 106),Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R Z7134 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R (R Z5275 u60 60) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4464 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),(R (R Z5501 u51 51) u60 60),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u7 Z1984 7),Z6830,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3375,(R Z7748 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z320 71),(R Z4736 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5662 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2339 109),Z7003,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3614⟩,⟨⟨Z547,(R Z5001 u36 36),Z547,Z547⟩,⟨Z1555,(R (R Z5841 u50 50) u60 60),Z1555,Z1555⟩,⟨Z2658,(R Z7198 u80 80),Z2658,Z2658⟩,(R Z3983 u76 76)⟩,⟨⟨Z774,(R Z5333 u90 90),Z774,Z774⟩,⟨(R Z1760 u106 106),Z6735,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z3034 57),(R Z7483 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R Z5540 u60 60),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z6863,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u7 Z342 7),(R (R Z4821 u51 51) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R (R Z5694 u36 36) u50 50),Z1374,Z1374⟩,⟨(R u109 Z2429 109),(R Z7058 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3665⟩,⟨⟨Z628,(R (R Z5045 u50 50) u60 60),Z628,Z628⟩,⟨Z1592,Z5986,Z1592,Z1592⟩,⟨Z2758,Z7259,Z2758,Z2758⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u65 Z851 65),(R (R Z5371 u60 60) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,Z6758,Z1848,Z1848⟩,⟨(R u126 Z3203 126),(R Z7525 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4379,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5429 u60 60),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1905 109),Z6793,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z3260 u125 125),Z7599,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z263,(R Z4587 u106 106),Z263,Z263⟩,⟨(R u7 Z1139 7),(R (R Z5593 u36 36) u51 51),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z6896,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5737,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2497,Z7103,Z2497,Z2497⟩,Z3763⟩,⟨⟨Z686,(R Z5251 u36 36),Z686,Z686⟩,⟨(R Z1656 u80 80),Z6270,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2868,Z7342,Z2868,Z2868⟩,Z4079⟩⟩,⟨⟨⟨Z35,Z4425,Z35,Z35⟩,⟨Z1032,(R Z5462 u60 60),Z1032,Z1032⟩,⟨Z1954,Z6813,Z1954,Z1954⟩,⟨Z3328,Z7673,Z3328,Z3328⟩⟩,⟨⟨Z297,(R Z4692 u50 50),Z297,Z297⟩,⟨Z1222,Z5637,Z1222,Z1222⟩,⟨Z2255,Z6960,Z2255,Z2255⟩,Z3575⟩,⟨⟨Z503,(R Z4967 u36 36),Z503,Z503⟩,⟨(R Z1496 u125 125),(R (R Z5779 u51 51) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2556,Z7146,Z2556,Z2556⟩,Z3880⟩,⟨⟨(R u7 Z723 7),(R Z5296 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z6716 u80 80),Z1712,Z1712⟩,⟨(R u121 Z2953 121),(R Z7416 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4474 u36 36) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5514,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3382,Z7770,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4746 u51 51) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5667 u36 36) u51 51) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7038 u80 80),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z553,(R Z5010 u60 60),Z553,Z553⟩,⟨Z1560,(R Z5848 u60 60),Z1560,Z1560⟩,⟨(R Z2663 u116 116),Z7209,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3994 u76 76)⟩,⟨⟨Z780,(R Z5345 u90 90),Z780,Z780⟩,⟨(R Z1787 u36 36),Z6739,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z3055 121),Z7495,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4536 u51 51),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1113,(R Z5547 u106 106),Z1113,Z1113⟩,⟨Z2032,Z6870,Z2032,Z2032⟩,Z3443⟩,⟨⟨(R u71 Z364 71),(R (R Z4838 u36 36) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R (R Z5701 u36 36) u51 51),Z1378,Z1378⟩,⟨Z2437,(R Z7071 u80 80),Z2437,Z2437⟩,Z3690⟩,⟨⟨(R u109 Z635 109),(R (R Z5198 u90 90) u106 106),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1604 u87 87),Z6010,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2767 u125 125),Z7280,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z859,(R (R Z5378 u90 90) u106 106),Z859,Z859⟩,⟨Z1855,Z6766,Z1855,Z1855⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7568 u28 28),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4399 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5441 u60 60),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1920,Z6797,Z1920,Z1920⟩,⟨(R u126 Z3293 126),Z7619,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z269,(R (R Z4614 u60 60) u107 107),Z269,Z269⟩,⟨(R u7 Z1146 7),Z5601,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,Z3527⟩,⟨⟨Z453,Z4930,Z453,Z453⟩,⟨Z1464,(R Z5752 u60 60),Z1464,Z1464⟩,⟨(R (R Z2504 u80 80) u110 110),Z7122,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3806⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5257 u36 36),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),Z6358,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2876 u87 87) u120 120),Z7364,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5469 u106 106),Z1046,Z1046⟩,⟨Z1966,Z6818,Z1966,Z1966⟩,⟨Z3341,(R Z7696 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4704 u51 51) u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5652 u60 60),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2285,Z6975,Z2285,Z2285⟩,Z3593⟩,⟨⟨Z515,(R Z4982 u107 107),Z515,Z515⟩,⟨(R u126 Z1530 126),(R Z5785 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2610 u116 116),Z7160,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3886⟩,⟨⟨(R u71 Z746 71),(R Z5308 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1738 u36 36) u50 50),Z6720,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R u121 Z2961 121),(R Z7438 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4479 u36 36) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1097 u30 30),(R (R Z5523 u36 36) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6841 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3388,Z7784,Z3388,Z3388⟩⟩,⟨⟨Z334,(R (R Z4782 u60 60) u76 76),Z334,Z334⟩,⟨Z1358,(R (R Z5673 u36 36) u107 107),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7042,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3635⟩,⟨⟨Z561,(R Z5017 u106 106),Z561,Z561⟩,⟨Z1577,(R (R Z5862 u50 50) u60 60),Z1577,Z1577⟩,⟨Z2735,Z7224,Z2735,Z2735⟩,(R Z3999 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u51 51),Z6745,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z3116,Z7501,Z3116,Z3116⟩,(R (R Z4266 u36 36) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4554 u106 106) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R Z5567 u51 51),Z1118,Z1118⟩,⟨Z2057,Z6884,Z2057,Z2057⟩,Z3449⟩,⟨⟨Z387,(R (R (R Z4844 u36 36) u51 51) u76 76),Z387,Z387⟩,⟨Z1386,(R Z5710 u106 106),Z1386,Z1386⟩,⟨Z2454,(R Z7078 u80 80),Z2454,Z2454⟩,Z3715⟩,⟨⟨Z652,(R Z5212 u106 106),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6110 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2803 126),(R Z7293 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4046 u76 76)⟩,⟨⟨Z909,(R (R Z5398 u51 51) u90 90),Z909,Z909⟩,⟨(R Z1865 u116 116),Z6772,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7581,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4310 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25305 ok25305)
