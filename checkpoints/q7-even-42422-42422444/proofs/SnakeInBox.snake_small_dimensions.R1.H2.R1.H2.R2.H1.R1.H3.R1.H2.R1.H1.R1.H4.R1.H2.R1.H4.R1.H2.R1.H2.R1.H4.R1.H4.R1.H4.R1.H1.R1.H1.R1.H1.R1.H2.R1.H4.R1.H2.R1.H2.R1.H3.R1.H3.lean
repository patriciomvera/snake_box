import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s34999 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064618266664) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 9371846803936382615596) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 9371999954911015813216) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 747672308155727880) (lf 2056371) (lf 2056371))) (node (node (lf 83572078723204) (lf 1026920777309929483) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 1103473178103300116) (lf 53332287332377) (lf 53332287332377)) (node (lf 3318163) (lf 101164465389580) (lf 3318163) (lf 3318163))) (node (node (lf 14295441557) (lf 100065759117336) (lf 14295441557) (lf 14295441557)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 137999716040740) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 999900282413105174) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 918839882200645672) (lf 4228112411) (lf 4228112411)) (node (lf 1477229061188665412) (lf 8486511190180933402696) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 13208400238163494748198) (lf 1130525565012131902) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 855785095679164458) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1204359) (lf 1008900880973791243) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438154) (lf 8634058105779951190060) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6107603027) (lf 1103472077786349576) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 972852292208689160) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797105876965343236) (lf 1008916276754251848) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802505322647) (lf 136354072559706) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272217) (lf 1130493676490096662) (lf 15101272217) (lf 15101272217)) (node (lf 3260685) (lf 7305586274501646270484) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 8265006119719660945432) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 8043699256020504772672) (lf 13624729795) (lf 13624729795)) (node (lf 17114587343) (lf 1130522264866586662) (lf 17114587343) (lf 17114587343)) (node (lf 3178821) (lf 7969885237237047148570) (lf 3178821) (lf 3178821))) (node (node (lf 1581215) (lf 1144030862041055272) (lf 1581215) (lf 1581215)) (node (lf 1777865) (lf 8486457149184428113996) (lf 1777865) (lf 1777865)) (node (lf 1925227) (lf 1103500669518282826) (lf 1925227) (lf 1925227)) (node (lf 3375481) (lf 972885277557686320) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 13422362635) (lf 2483134469) (lf 2483134469)) (node (lf 95119165653132) (lf 109963377180726) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 1103492968507588616) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130777) (lf 6124985642184786214924) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 139654620758136) (lf 136352328261784) (lf 136352328261784)) (node (lf 12765570287955625001034) (lf 1130493676758532122) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326231) (lf 972858889278455828) (lf 3326231) (lf 3326231))) (node (node (lf 101715094446217) (lf 9371900836136794882072) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 9371927879724791709760) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 16443179056) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 855785095276511268) (lf 3391821) (lf 3391821))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 9371981929517390020684) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693645) (lf 7969624018563054534664) (lf 7315693645) (lf 7315693645)) (node (lf 3359103) (lf 999917876880851032) (lf 3359103) (lf 3359103)))) (node (node (node (lf 73735) (lf 15436177510) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 126456722931776) (lf 12819226795) (lf 12819226795)) (node (lf 14967054547) (lf 134702523580428) (lf 14967054547) (lf 14967054547)) (node (lf 1720444884563640414) (lf 7231817308207136849932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 8523341879) (lf 9150485880549023481910) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 1103475378200330276) (lf 6241869909) (lf 6241869909)) (node (lf 3522857) (lf 828752501456273430) (lf 3522857) (lf 3522857))) (node (node (lf 1548443) (lf 1116987273641295912) (lf 1548443) (lf 1548443)) (node (lf 56630151028807) (lf 8633995070778330677320) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426180) (lf 134702926594110) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342687) (lf 882806693175001126) (lf 3342687) (lf 3342687))) (node (node (lf 125355869642884) (lf 7379562415175108132908) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832738507) (lf 9371981933915436531796) (lf 14832738507) (lf 14832738507)) (node (lf 974899) (lf 7969669054559328321544) (lf 974899) (lf 974899)) (lf 954846693215076376)))) (node (node (node (node (lf 155659) (lf 123154362794024) (lf 155659) (lf 155659)) (node (lf 1333091880732508196) (lf 8412634126500250615852) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972619) (lf 9371999957110039068772) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 7305658325498614562824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 109961364447366) (lf 1144014369970962486) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638307581975) (lf 139651667968076) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 137998641790996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 12953575613) (lf 9371972910223507357750) (lf 12953575613) (lf 12953575613)) (node (lf 105785658228184424664121374) (lf 137999849750566) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506491) (lf 7969885235038023893014) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 918844280247222312) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1130514570298343492) (lf 15503777959) (lf 15503777959)) (node (lf 3441003) (lf 7969849217236121141290) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 1053936880133685292) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1103475376321282056) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 891813890416492552) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758734477) (lf 1117002667811340360) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 128657893703776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 134702523662358) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 747678905225494548) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262868) (lf 7822320290746845429784) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15235375299) (lf 8633995066380284166208) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051161) (lf 134701583302698) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162439) (lf 7305658340891777351716) (lf 3162439) (lf 3162439))) (node (node (lf 1843353) (lf 1144034160575987752) (lf 1843353) (lf 1843353)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 138002266177610) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473785) (lf 909831590682116158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 1130525561388253192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 7969660049559096819724) (lf 2056427) (lf 2056427))) (node (node (lf 1433759) (lf 1144030862645379156) (lf 1433759) (lf 1433759)) (node (lf 172627486720042) (lf 8043645207327418089526) (lf 172627486720042) (lf 172627486720042)) (node (lf 122610379350219) (lf 138001058578458) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 909828289731313684) (lf 3195163) (lf 3195163))) (node (node (lf 14563877001) (lf 9371981900930087698456) (lf 14563877001) (lf 14563877001)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 134703328297008) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 101166076510244) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 128654404042796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058123378647646346) (lf 8265123246295321624660) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833871) (lf 666607514862911496) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473791) (lf 7969885257028256448574) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1122439) (lf 16643981323) (lf 1122439) (lf 1122439)) (node (lf 35737416622121) (lf 112163608428616) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564253847) (lf 1103490769752735756) (lf 14564253847) (lf 14564253847)) (node (lf 140204310257855) (lf 693631315811188748) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013756563) (lf 864774695634141208) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 8412634131997808754742) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 137999715532836) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715))) (node (node (lf 12684845197) (lf 13422362664) (lf 12684845197) (lf 12684845197)) (node (lf 12027736546106405347334) (lf 8265096218100487585864) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418382180388) (lf 138002266783818) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490145) (lf 999900283486847014) (lf 3490145) (lf 3490145))) (node (node (lf 56628540203047) (lf 8265006130714777223212) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832738501) (lf 8412724223781565628506) (lf 14832738501) (lf 14832738501)) (node (lf 13651122103079349665842) (lf 828747002958528520) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008889888743620632)))) (node (node (node (node (lf 548883) (lf 136348770959400) (lf 548883) (lf 548883)) (node (lf 7181017131) (lf 8043735273822407524396) (lf 7181017131) (lf 7181017131)) (node (lf 1695945) (lf 16845283438) (lf 1695945) (lf 1695945)) (node (lf 2040053) (lf 828755799051681800) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 954868683447631936) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 126458065109076) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210304249880) (lf 1130507970007253012) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923078) (lf 126454038577176) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 1103486373450989606) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 738675004505620506) (lf 3277119) (lf 3277119))) (node (node (lf 1826975) (lf 954875276826345512) (lf 1826975) (lf 1826975)) (node (lf 13490512009) (lf 9150620998433449492552) (lf 13490512009) (lf 13490512009)) (node (lf 15504023753) (lf 1130525565414785092) (lf 15504023753) (lf 15504023753)) (node (lf 3309935) (lf 104465953177648) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 1144008871808172043) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 9150611975841031946284) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 101164197462024) (lf 2023655) (lf 2023655))) (node (node (lf 253963) (lf 1008918476045942860) (lf 253963) (lf 253963)) (node (lf 136902151184567) (lf 128658162139236) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026649) (lf 1130511268676403222) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178773) (lf 7453232284685629177876) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 8633977029991542095896) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 8412670166292385923136) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818520) (lf 1103489672254357546) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293511) (lf 7010528450110397169700) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 1117015860944044072) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 138003608354910) (lf 129207851638955) (lf 129207851638955)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 1103472078054785036) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 828744804203675660) (lf 2056413) (lf 2056413))) (node (node (lf 1140957193) (lf 1144034160575987719) (lf 1140957193) (lf 1140957193)) (node (lf 12953559213) (lf 9150449851752004452406) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1130512368456482842) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7453367392674450538516) (lf 3162407) (lf 3162407))) (node (node (lf 6107160603) (lf 864785690750451752) (lf 6107160603) (lf 6107160603)) (node (lf 125908377182341) (lf 8634112159970596012096) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 134703730999344) (lf 15772475619) (lf 15772475619)) (node (lf 3359067) (lf 7969885242734605287460) (lf 3359067) (lf 3359067))) (node (node (lf 88255274378863047984037892) (lf 7379517379178834346028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 9371927890719907987540) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438291503) (lf 7969660047360073564168) (lf 69826438291503) (lf 69826438291503)) (node (lf 10201653272) (lf 8191327255104513048646) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1122313) (lf 17046683659) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 125357748158536) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917878626533526) (lf 1103500665357533196) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 140204511576254) (lf 7969732107153134878732) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1243006692703223812) (lf 7379472332187444281368) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 140200551833775) (lf 8412670160794827784246) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810651) (lf 1130507971080994852) (lf 1810651) (lf 1810651)) (node (lf 3211569) (lf 828755799991205910) (lf 3211569) (lf 3211569))) (node (node (lf 1810581) (lf 15033172008) (lf 1810581) (lf 1810581)) (node (lf 15503777987) (lf 9150539933640156676168) (lf 15503777987) (lf 15503777987)) (node (lf 15369543845) (lf 138003608961118) (lf 15369543845) (lf 15369543845)) (node (lf 3391845) (lf 7305793449980110340134) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120685952352403462) (lf 9150449846254446313516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 9371981937213971415130) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 6272631650169745866760) (lf 2007251) (lf 2007251)) (lf 1143997877296545816)))) (node (node (node (node (lf 1138821) (lf 900814492534374444) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 9150539918246993887276) (lf 129204361732267) (lf 129204361732267)) (node (lf 1843405) (lf 1130484879457419272) (lf 1843405) (lf 1843405)) (node (lf 8523817079) (lf 101164196954120) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 1144019867529101376) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 1130514567077117972) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 6051207677487115059220) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 7084369463003828371480) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 1130512369261789222) (lf 17114587355) (lf 17114587355)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 1026937269984591912) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 9372062992111659581512) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 1103500669249847366) (lf 1876169) (lf 1876169)) (node (lf 3424627) (lf 118759604551728) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 9150638997438796218412) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 1103489669972656136) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 7305793433487435923464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647199) (lf 981901276059746388) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 136354877866086) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189259) (lf 1103500666028621846) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211543) (lf 7969759133148945661972) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 8265096191712208519192) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926090784102505085681668) (lf 9371900858127027437632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1103500667370799146) (lf 1843423) (lf 1843423)) (node (lf 3162443) (lf 855774093315014692) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 105564659515436) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 9371954907919625748556) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126029114627145898) (lf 6272523563778688778248) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3441021) (lf 107764488454212) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 15301640203) (lf 11074183301) (lf 11074183301)) (node (lf 4228243495) (lf 116561118134336) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1130496974353940492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1810621) (lf 6125012663782550487052) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 8043681236124437119030) (lf 4362592311) (lf 4362592311)) (node (lf 9224362949183415074970) (lf 1130525562596212762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 972858890755178516) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 1008900880973791272) (lf 14698111123) (lf 14698111123)) (node (lf 8412670170696942895236) (lf 7822338331533634011208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442787) (lf 134705073340464) (lf 15772442787) (lf 15772442787)) (node (lf 3490139) (lf 101166210220070) (lf 3490139) (lf 3490139))) (node (node (lf 125355869642914) (lf 8264961094718503436332) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153092) (lf 8634103163766457532500) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958547) (lf 675614714117668872) (lf 958547) (lf 958547)) (lf 900803497418096664))) (node (node (node (lf 79790579942186610048679940) (lf 954863185621057590) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681310224) (lf 139651399532616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568218308758) (lf 1130485979774369812) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847))) (node (node (lf 10268876947) (lf 8412490000317058220056) (lf 10268876947) (lf 10268876947)) (node (lf 1144019871287656606) (lf 9371900852629469298742) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 1130514568150859812) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 882806692101259286) (lf 3408183) (lf 3408183))) (node (node (lf 14832279693) (lf 16643981352) (lf 14832279693) (lf 14832279693)) (node (lf 48933166964805) (lf 8634058121173113978952) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780391) (lf 1130512370872401982) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539301) (lf 101166478655530) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 8043681230626878980140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7231862342004387381256) (lf 2023635) (lf 2023635)) (lf 94567328481320))))) (node (node (node (node (node (lf 286725) (lf 109960223064104) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 7822338316140471222316) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695943) (lf 9372063005305799114848) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 900803497552822404) (lf 1026920779927552054) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 100067571941522) (lf 126457528238156) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 1130494775867523092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 855760899175481356) (lf 3416479) (lf 3416479))) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701915) (lf 1103475378334548006) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 101165136986134) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 954868679756480552) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061188648968) (lf 8634085142770878251080) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15504007367) (lf 138001460871230) (lf 15504007367) (lf 15504007367)) (node (lf 3539303) (lf 882806693443436586) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335431) (lf 1026915282369413164) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 9371927868729675431980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745107) (lf 1130493675550572552) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 74774173057032) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017446539126980612) (lf 1008916274136809483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 139652607492186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 828752501322055700) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 8412580072309605793816) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161600707) (lf 8265060184905422045248) (lf 14161600707) (lf 14161600707)) (node (lf 17114587295) (lf 1130525563401519142) (lf 17114587295) (lf 17114587295)) (node (lf 3195205) (lf 6272640672762163413028) (lf 3195205) (lf 3195205))) (node (node (lf 1843359) (lf 1008926169741606952) (lf 1843359) (lf 1843359)) (node (lf 14564270217) (lf 8634031101774372962380) (lf 14564270217) (lf 14564270217)) (node (lf 61030211084331) (lf 1130522267282505802) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408249) (lf 972886377069330480) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 13691314252) (lf 4630618117) (lf 4630618117)) (node (lf 103365704237196) (lf 112162400469046) (lf 103365704237196) (lf 103365704237196)) (node (lf 102762974726248130400632900) (lf 1130514566271811592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711884985) (lf 828743704692031500) (lf 16711884985) (lf 16711884985))) (node (node (lf 1302663) (lf 1053958870366240852) (lf 1302663) (lf 1302663)) (node (lf 4228276251) (lf 7379562420672666271798) (lf 4228276251) (lf 4228276251)) (node (lf 12765570287955625000986) (lf 1130494776270176282) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3424537) (lf 855785094202769428) (lf 3424537) (lf 3424537))) (node (node (lf 119307280490633) (lf 8412724187497681911832) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 16845832240) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 882806693040783396) (lf 3457357) (lf 3457357))) (node (node (lf 15235080355) (lf 123156845821996) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 9150639015030982262860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 5534689829625983565832) (lf 7315693613) (lf 7315693613)) (node (lf 3383707) (lf 118759604731992) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 15704580202) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (node (lf 14967054535) (lf 138001058463756) (lf 14967054535) (lf 14967054535)) (node (lf 1720444884563640382) (lf 7305604284502109274124) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 1130496975964553252) (lf 6241869901) (lf 6241869901)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411))) (node (node (lf 1810587) (lf 1144008871808172072) (lf 1810587) (lf 1810587)) (node (lf 12027628456416746422278) (lf 9150503904843137646664) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426148) (lf 138001461477438) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375457) (lf 891813892429758502) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 9150639019429028773972) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 6051225685288554807304) (lf 811091) (lf 811091)) (lf 981868290710913048)))) (node (node (node (node (lf 286731) (lf 126452897726504) (lf 286731) (lf 286731)) (node (lf 1333088032240467976) (lf 8633995055385167888428) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972615) (lf 9150639029324633423974) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 7969741112153366380552) (lf 991349) (lf 991349))) (node (node (lf 1138699) (lf 1144014369366392843) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 119860995244116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575609) (lf 9371981917422762115126) (lf 12953575609) (lf 12953575609)) (node (lf 12913288357932668928030) (lf 101166210785318) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522875) (lf 8191327228716233981974) (lf 3522875) (lf 3522875))) (node (node (lf 1302683) (lf 954873077803057192) (lf 1302683) (lf 1302683)) (node (lf 110514274869385) (lf 8634103157169387765832) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 1103500669115629636) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7305793452179133595690) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 1116987274648551468) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1130496974085505032) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 909828288926007304) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891447050372) (lf 1144024265575612488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 136354475212896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 138001058545686) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275853246472) (lf 8043681219631762702360) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8338874188302428700867) (lf 9371864829330008408128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348696) (lf 138000118186026) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591))) (node (node (lf 1843393) (lf 1026943867054456872) (lf 1843393) (lf 1843393)) (node (lf 58829979623499) (lf 8412697194487219961932) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535279146) (lf 1103503968992739416) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506553) (lf 972881985465417790) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 134699302109192) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 6051207673089068548108) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 1144030862041055243) (lf 1695903) (lf 1695903)) (node (lf 172627486720026) (lf 8412580088802280210486) (lf 172627486720026) (lf 172627486720026)) (node (lf 122610245066955) (lf 1130507970409906202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 972878684514615316) (lf 3244315) (lf 3244315))) (node (node (lf 14564139161) (lf 9371999915328597213208) (lf 14564139161) (lf 14564139161)) (node (lf 117111478853765) (lf 9371954901322555981888) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 138001863180336) (lf 15772459235) (lf 15772459235)) (node (lf 3473749) (lf 7969849213937586257956) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 8412697198885266473044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 828743704423596040) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539327) (lf 8191246189211708604484) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 16644137080) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 116561655005256) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 1130512367516958732) (lf 14967005383) (lf 14967005383)) (node (lf 140204511772894) (lf 828752500785184780) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14161240211) (lf 900803493189976088) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117047) (lf 8633995060882726027318) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (node (lf 3391789) (lf 7305658333195195957270) (lf 3391789) (lf 3391789))) (node (node (lf 14832328845) (lf 13690830888) (lf 14832328845) (lf 14832328845)) (node (lf 12027736546106338197510) (lf 8412670170690432434248) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789637) (lf 134704671424600) (lf 15369789637) (lf 15369789637)) (node (lf 3514795) (lf 101166210727974) (lf 3514795) (lf 3514795))) (node (node (lf 88858040197222780681601030) (lf 8412580083304722071596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931085) (lf 9150593986731289870426) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 7305604282303086018568) (lf 2023669) (lf 2023669)) (lf 1026904286984699928)))) (node (node (node (node (lf 548899) (lf 139646432772107) (lf 548899) (lf 548899)) (node (lf 7181033515) (lf 8265096202707324796972) (lf 7181033515) (lf 7181033515)) (node (lf 1843407) (lf 1103458883646619656) (lf 1843407) (lf 1843407)) (node (lf 2007269) (lf 7231889363602151653384) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 1008911878976176192) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 128657088397396) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 1103489670777962516) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227913) (lf 7453376395475658784780) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856606773254) (lf 128653061865496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 7822320312737077985344) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 1130507971215212582) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 14564270279) (lf 9371981927318366765128) (lf 14564270279) (lf 14564270279)) (node (lf 2040039) (lf 134703328641092) (lf 2040039) (lf 2040039)) (node (lf 3482023) (lf 107764488110128) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 12214919222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 9371972904725949218860) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 647179) (lf 1026932874555457612) (lf 647179) (lf 647179)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930329) (lf 1130512368188047382) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195157) (lf 747678909386244116) (lf 3195157) (lf 3195157))) (node (node (lf 10268893321) (lf 9150485864056349065240) (lf 10268893321) (lf 10268893321)) (node (lf 55530505183301) (lf 8486457142587358347328) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556802136) (lf 1130511270018580522) (lf 193520556802136) (lf 193520556802136)) (node (lf 3342663) (lf 7305676355290286866468) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 1144037459110920232) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8412724216084984234060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 137454725906634) (lf 5460866824533992112136) (lf 137454725906634) (lf 137454725906634)) (node (lf 3375485) (lf 909834889216999492) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1130493675819008012) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056381) (lf 7305586270103599759372) (lf 2056381) (lf 2056381))) (node (node (lf 3288473613) (lf 1144034161180262490) (lf 3288473613) (lf 3288473613)) (node (lf 1581245) (lf 9371810780636921724982) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029675210) (lf 1103492969715548186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 882786898207604756) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 918828887084204072) (lf 6107127827) (lf 6107127827)) (node (lf 8412670172896167502018) (lf 9371981922920320254016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007363) (lf 138002265882672) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 828755801064947750) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 8412724220483030745172) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 666607519023661064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10201686040))) (node (node (node (lf 40133852274697) (lf 17046790270) (lf 40133852274697) (lf 40133852274697)) (node (lf 91880723694654925561987088) (lf 126457259802696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1108007568621060246) (lf 1103503963892465676) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 10182981044251920580612) (lf 7527046284777389129752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833759) (lf 8486457137089800208438) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 101165136478230) (lf 3244337) (lf 3244337))) (node (node (lf 1548429) (lf 15301640232) (lf 1548429) (lf 1548429)) (node (lf 15503843527) (lf 9371900862525073948744) (lf 15503843527) (lf 15503843527)) (node (lf 1099004218327990436) (lf 16443179118) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424613) (lf 7969876236634862157862) (lf 3424613) (lf 3424613))) (node (node (lf 100617059360931) (lf 9371810775139363586092) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695823) (lf 9371999951612480929882) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 738665108900970504) (lf 2007219) (lf 2007219)) (lf 94560953106439)))) (node (node (node (node (lf 1204357) (lf 900814488306286603) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 9371900847131911159852) (lf 129204227498147) (lf 129204227498147)) (node (lf 1843401) (lf 1103464381204840456) (lf 1843401) (lf 1843401)) (node (lf 8121147495) (lf 855758700152225800) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 918844284475113544) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 125358956118106) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1103500665894404116) (lf 14564368537) (lf 14564368537)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765))) (node (node (lf 12282224791) (lf 9371765728147973521432) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 1103492970520854566) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 909828290133966874) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 1035944469373550632) (lf 14966579351) (lf 14966579351)) (node (lf 14564270277) (lf 8043735291414593568844) (lf 14564270277) (lf 14564270277)) (node (lf 16711983305) (lf 1103503967784779846) (lf 16711983305) (lf 16711983305)) (node (lf 3473779) (lf 12348932144) (lf 3473779) (lf 3473779)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 9371999926323713490988) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1130511267736879112) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161204) (lf 7969876220142187741192) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1116998273120780440) (lf 139653412798566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 51133398212635) (lf 1103503964563554326) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227927) (lf 101165002260500) (lf 3227927) (lf 3227927))) (node (node (lf 10268876937) (lf 8412670144302153367576) (lf 10268876937) (lf 10268876937)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 1130525563669954602) (lf 15101305049) (lf 15101305049)) (node (lf 3195211) (lf 882795691481890852) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 109962706092076) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 8634103159368411021388) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742821) (lf 630578717843881992) (lf 7315742821) (lf 7315742821)) (node (lf 3473789) (lf 909835988728627270) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 119859653066816) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 76973666074636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329837244) (lf 6272586616372495335436) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 1812111379) (lf 1812111379)) (node (lf 4362592287) (lf 8265042165009354391606) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956382669815962) (lf 137999044952090) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408169) (lf 6125057705276382412822) (lf 3408169) (lf 3408169))) (node (node (lf 981871590588432522) (lf 1026915279751708712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 8043699260418551283784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 138003608223792) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277151) (lf 891803990382477350) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 8633895976193365557292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 9150611997831264501844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958515) (lf 828744803935240200) (lf 958515) (lf 958515)) (lf 900803497686532120))) (node (node (node (lf 79791760533807327459983364) (lf 954863185889493046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7010528436916257636364) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235091) (lf 8486276976612030644248) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287591070) (lf 9371927874227233570870) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1810645) (lf 1103500666968145956) (lf 1810645) (lf 1810645)) (node (lf 3424567) (lf 891813891356016662) (lf 3424567) (lf 3424567))) (node (node (lf 990895282450497676) (lf 17046683688) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 855777391849898026) (lf 3359079) (lf 3359079))) (node (node (lf 1035927981061849222) (lf 8265042159511796252716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603)) (lf 1105960))))) (node (node (node (node (node (lf 548869) (lf 116557292929064) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 8043699245025388494892) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827023) (lf 9371981942711529554020) (lf 1827023) (lf 1827023)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 109960357789828) (lf 1053942377691824182) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 128656551526476) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 1130496974890811412) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 891789696731316236) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 109961363914776) (lf 14295408773) (lf 14295408773)) (node (lf 21475369022) (lf 8486529194683838267446) (lf 21475369022) (lf 21475369022)) (node (lf 69825364451359) (lf 1130496976098770982) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 7305793441184017317910) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 1008911876090232872) (lf 4228112407) (lf 4228112407)) (node (lf 13490512069) (lf 9150593976835685220424) (lf 13490512069) (lf 13490512069)) (node (lf 15504007335) (lf 1103490773510832196) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 909828291207708714) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 1035922481624170540) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 8412724198492798189612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 855785093397463048) (lf 17114800375) (lf 17114800375))) (node (node (lf 9887797121270329483274) (lf 1008916277022687304) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653869361651925158) (lf 125359358771296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 1130496975025029142) (lf 14564270233) (lf 14564270233)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 8633941001194523066392) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 8412634137495366893632) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 134701315375142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 15101075615) (lf 1035947767908483112) (lf 15101075615) (lf 15101075615)) (node (lf 1646729) (lf 9150539935839179931724) (lf 1646729) (lf 1646729)) (node (lf 61030076604459) (lf 1130525565817438282) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 882809992917844030) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 13690830859) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 1103500665089097736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521802424) (lf 7231790286609372577804) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 1433735) (lf 1433735)) (node (lf 4228210715) (lf 7527136373262611120182) (lf 4228210715) (lf 4228210715)) (node (lf 12765570287955624935450) (lf 1130496975293464602) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490073) (lf 882806691967041556) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007061) (lf 9150593950447406153752) (lf 119309428007061) (lf 119309428007061)) (node (lf 117111747322053) (lf 8486511185782886891584) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 134702925594672) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 891813892295540772) (lf 3490125) (lf 3490125))) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 8634004080183119200394) (lf 9371999943915899535436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315497005) (lf 6051198663690790535176) (lf 7315497005) (lf 7315497005)) (node (lf 3408255) (lf 7305793463174249873470) (lf 3408255) (lf 3408255)))) (node (node (node (lf 319495) (lf 15704612970) (lf 319495) (lf 319495)) (node (lf 104465350082726) (lf 136352327729216) (lf 104465350082726) (lf 104465350082726)) (node (lf 16577716441) (lf 1130507969470382092) (lf 16577716441) (lf 16577716441)) (node (lf 1720444884563509310) (lf 7453178237092054122508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 1144050653854679160) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608588390430) (lf 7822338321638029361206) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321749) (lf 90167805607972) (lf 6510321749) (lf 6510321749)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179))) (node (node (lf 10403094669) (lf 12214255656) (lf 10403094669) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 9371864833728054919240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604253569890156580) (lf 134703329247300) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225))) (node (node (lf 56628540153895) (lf 7822284272944942678060) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 9371999948313946046548) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 6125012661583527231496) (lf 811059) (lf 811059)) (lf 981868290979348504)))) (node (node (node (node (lf 548875) (lf 126450682626059) (lf 548875) (lf 548875)) (node (lf 1333091880732491784) (lf 9150503889449974857772) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1695949) (lf 9372063010803357253738) (lf 1695949) (lf 1695949)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 106507) (lf 900825487650652224) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 138001058529300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 891813890684928012) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 123155503644696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559225) (lf 9371999931821271629878) (lf 12953559225) (lf 12953559225)) (node (lf 12913288357382577569822) (lf 134702523793446) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162431) (lf 972859990266806294) (lf 3162431) (lf 3162431))) (node (node (lf 1302679) (lf 1026930672914726952) (lf 1302679) (lf 1302679)) (node (lf 14564270279) (lf 9150611991234194735176) (lf 14564270279) (lf 14564270279)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581)) (node (lf 3162479) (lf 7969876238833885413418) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 9371954890327439704108) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 134699301601288) (lf 1728707) (lf 1728707)) (node (lf 2089207) (lf 972878683709308936) (lf 2089207) (lf 2089207))) (node (node (lf 253969) (lf 1144024264971190283) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 1130507970141470742) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293455) (lf 7231871355800711905300) (lf 3293455) (lf 3293455))) (node (node (lf 10268893333) (lf 8265042148516679974936) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 8043735284817523802176) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 138001058709546) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 765702099828031524) (lf 3227975) (lf 3227975))) (node (node (lf 123158188507288) (lf 1035951066443415592) (lf 123158188507288) (lf 123158188507288)) (node (lf 58829979639883) (lf 8634058123372137234508) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355929156955920744490) (lf 134704670818392) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3539321) (lf 999903583229689918) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 14630838362) (lf 10000343173) (lf 10000343173)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 137997836992520) (lf 119311307530389) (lf 119311307530389)) (node (lf 893021) (lf 6272568601973985820684) (lf 893021) (lf 893021))) (node (node (lf 1695919) (lf 1008926172627337306) (lf 1695919) (lf 1695919)) (node (lf 172627486654490) (lf 8486367065097252634678) (lf 172627486654490) (lf 172627486654490)) (node (lf 122610245066907) (lf 1103489671180615706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 999900282278887444) (lf 3326235) (lf 3326235))) (node (node (lf 7969822186296669536392) (lf 9372062965723380514840) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 8634103152771341254720) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 134703462531120) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 7305793448880598712356) (lf 3490133) (lf 3490133))) (node (node (lf 55528088969251) (lf 139649520484396) (lf 55528088969251) (lf 55528088969251)) (node (lf 1679437) (lf 8486484175180238897236) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 7305577260705321746440) (lf 69826438324303) (lf 69826438324303)) (node (lf 83571943735320) (lf 8191327254005001420868) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (node (lf 26941055115281) (lf 119860189937736) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966907031) (lf 1103492968776024076) (lf 14966907031) (lf 14966907031)) (node (lf 140204511772862) (lf 7010501415318493364236) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117039) (lf 9371864823832450269238) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853205) (lf 138001058660388) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 7969741119849947774998) (lf 3522861) (lf 3522861))) (node (node (lf 1220749) (lf 14227767336) (lf 1220749) (lf 1220749)) (node (lf 13893181639) (lf 8486457146985404858440) (lf 13893181639) (lf 13893181639)) (node (lf 15369789605) (lf 138003206307928) (lf 15369789605) (lf 15369789605)) (node (lf 3539297) (lf 7231979452087373643814) (lf 3539297) (lf 3539297))) (node (node (lf 88859811084653856798556166) (lf 8486367059599694495788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738445) (lf 9371954915616207143002) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 7969687068957837836296) (lf 2056437) (lf 2056437)) (lf 1035911486239457304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181000739) (lf 8412670155297269645356) (lf 7181000739) (lf 7181000739)) (node (lf 15101173961) (lf 1130480481410842632) (lf 15101173961) (lf 15101173961)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 1116998269764829248) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 136353669906516) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1103490770289606676) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 7969885229540465754124) (lf 3260681) (lf 3260681))) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (node (lf 5033730115) (lf 8043681241621995257920) (lf 5033730115) (lf 5033730115)) (node (lf 17114603743) (lf 1103489671985922086) (lf 17114603743) (lf 17114603743)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 981901273039798312) (lf 12819095707) (lf 12819095707)) (node (lf 14564270277) (lf 9150639012831959007304) (lf 14564270277) (lf 14564270277)) (node (lf 1892553) (lf 138001863524420) (lf 1892553) (lf 1892553)) (node (lf 3359091) (lf 108863999754288) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 9150620983040286703660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 1103486371437723656) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 7305766411889671651336) (lf 2023607) (lf 2023607))) (node (node (lf 253959) (lf 1053954472319729740) (lf 253959) (lf 253959)) (node (lf 136902151184537) (lf 139653278580836) (lf 136902151184537) (lf 136902151184537)) (node (lf 9150593986187708924056) (lf 1103492969447112726) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3227925) (lf 828755799856988180) (lf 3227925) (lf 3227925))) (node (node (lf 12416393367) (lf 9371846792941266337816) (lf 12416393367) (lf 12416393367)) (node (lf 55531042054213) (lf 8634031095177303195712) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 1130512369530224682) (lf 15101321433) (lf 15101321433)) (node (lf 3457353) (lf 7969759141945038684196) (lf 3457353) (lf 3457353))) (node (node (lf 2886000675) (lf 1144042956669141032) (lf 2886000675) (lf 2886000675)) (node (lf 129206509478091) (lf 8634085144969901506636) (lf 129206509478091) (lf 129206509478091)) (node (lf 137454725906602) (lf 6051162634893771505672) (lf 137454725906602) (lf 137454725906602)) (node (lf 3391869) (lf 972885284000301124) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 15033524320) (lf 11074117765) (lf 11074117765)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 7969669056758351577100) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 1026943869671735392) (lf 3288473609) (lf 3288473609)) (node (lf 1548461) (lf 7527172402059630149686) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029675162) (lf 1130514567479771162) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943))) (node (node (lf 10404368998033136959498) (lf 954857684640038952) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7822338331541218279556) (lf 9371999937318829768768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 134704670638128) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 7231889380094826070054) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 7822239236948668891180) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 9150593983432754987092) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 6051207670890045292552) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 819738704125280280))) (node (node (node (lf 40134926016521) (lf 864791193073483830) (lf 40134926016521) (lf 40134926016521)) (node (lf 11215841098488869093392) (lf 128656283091016) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004269683425430) (lf 1130525561656688652) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 1243039678052057092) (lf 7822194189957278826520) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 864796144030826654) (lf 8634031089679745056822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 972859988790083606) (lf 3309873) (lf 3309873))) (node (node (lf 1810573) (lf 15435874344) (lf 1810573) (lf 1810573)) (node (lf 8486430125394151096454) (lf 8265123239698251857992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 16845832302) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 7969885243834116915238) (lf 3457381) (lf 3457381))) (node (node (lf 127005875298467) (lf 7527172396562072010796) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 9372063002007264231514) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 828752500516749320) (lf 2056439) (lf 2056439)) (lf 94567060045864)))) (node (node (node (node (lf 1335429) (lf 918828891312324652) (lf 1335429) (lf 1335429)) (node (lf 783720904639398026) (lf 8265123224305089069100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159128408264) (lf 1130485978969063432) (lf 123159128408264) (lf 123159128408264)) (node (lf 8121147447) (lf 882780298319101960) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 954873077803057163) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 126458467762266) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 137998642298900) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 828744804740546580) (lf 3195149) (lf 3195149))) (node (node (lf 6715326495144419672198) (lf 7379562404179991855128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161584323) (lf 9371846814931498893376) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 1130514568285077542) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522881) (lf 972878684917268506) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 1053958868151468072) (lf 14966841503) (lf 14966841503)) (node (lf 119310502109321) (lf 8265096220299510841420) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040009) (lf 1130525565549002822) (lf 2040009) (lf 2040009)) (node (lf 3506547) (lf 972881979022753840) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 9372062976718496792620) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133264076869) (lf 1103490769484300296) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583256) (lf 7969885227341442498568) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 1008922873824018516) (lf 1302667) (lf 1302667)) (node (lf 136351858475160) (lf 136355146301546) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 1130525562327777302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 882786895388868628) (lf 3277079) (lf 3277079))) (node (node (lf 12416393365) (lf 8634031073187070640152) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 8634058116775067467840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843421) (lf 134701583810602) (lf 1843421) (lf 1843421)) (node (lf 3244363) (lf 891802890870849572) (lf 3244363) (lf 3244363))) (node (node (lf 15235063971) (lf 112161729380396) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 9150611993433217990732) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742797) (lf 828739306377019400) (lf 7315742797) (lf 7315742797)) (node (lf 3506557) (lf 972886383511928902) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 134699570036748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 828747003226963980) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 1144037459715145824) (lf 1812127763) (lf 1812127763)) (node (lf 8523358271) (lf 8412616117599299239990) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1103473179177041956) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 6272631657866327261206) (lf 3424553) (lf 3424553))) (node (node (lf 1269909) (lf 1035922479140667432) (lf 1269909) (lf 1269909)) (node (lf 8412670172896167501956) (lf 8265060189303468556360) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876069) (lf 16442572848) (lf 1876069) (lf 1876069)) (node (lf 3293535) (lf 972868784883105830) (lf 3293535) (lf 3293535))) (node (node (lf 125355399856260) (lf 9150404810258172526636) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601103884) (lf 9371972926716181774420) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947)) (lf 918817895927611416))) (node (node (node (lf 79791760605864921497911300) (lf 981884783385329718) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 450611) (lf 119860458373196) (lf 450611) (lf 450611)) (node (lf 53332287332425) (lf 1103472078591655956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 9150359763266782461976) (lf 14295408787) (lf 14295408787)) (node (lf 9371810785588483047582) (lf 8412724203990356328502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810637) (lf 1103503965503078436) (lf 1810637) (lf 1810637)) (node (lf 3473719) (lf 909828289865531414) (lf 3473719) (lf 3473719))) (node (node (lf 1302559) (lf 864791188308672552) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 9371927884122838220872) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 1103500668712976446) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408231) (lf 909820588183650346) (lf 3408231) (lf 3408231))) (node (node (lf 1035927981531652230) (lf 8633977040986658373676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 7969732104954111623176) (lf 2056419) (lf 2056419)) (lf 327691))))) (node (node (node (node (node (lf 286727) (lf 119855827861544) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 8265060173910305767468) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 9150639028225121796196) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7231871349203642138632) (lf 1728691) (lf 1728691))) (node (node (lf 900803497552822404) (lf 1116992772475125814) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638307680295) (lf 136353133035596) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 134700106907668) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 972854491231944716) (lf 3482023) (lf 3482023))) (node (node (lf 954846693886673028) (lf 112160387203096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475369008) (lf 8634103147273783115830) (lf 21475369008) (lf 21475369008)) (node (lf 12913153249393756454942) (lf 134701314867238) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 7969876227838769135638) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 1026926274868150312) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 1103492972534120516) (lf 16577781959) (lf 16577781959)) (node (lf 3391851) (lf 972878685991010346) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 1053936879865249836) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1130494775062216712) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 882806691161735176) (lf 2040055) (lf 2040055))) (node (node (lf 11610988677) (lf 1035937874518523976) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 137998776008726) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 6272640663966070390804) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 9371810764144247308312) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 8486421113790339317824) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 137999850258470) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 7010510435711887654948) (lf 3342661) (lf 3342661))) (node (node (lf 1581209) (lf 1053962166686400552) (lf 1581209) (lf 1581209)) (node (lf 14564270217) (lf 9371900864724097204300) (lf 14564270217) (lf 14564270217)) (node (lf 13355938164705535475786) (lf 134703731294282) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 4630683653) (lf 4630683653)) (node (lf 103365704188044) (lf 119858981978166) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726246480931749908) (lf 1130522262853320712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 7305577262904345001996) (lf 2089211) (lf 2089211))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 1695879) (lf 1695879)) (node (lf 3422904347) (lf 7822284278442500816950) (lf 3422904347) (lf 3422904347)) (node (lf 12765561280206010400794) (lf 137999044444186) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162395) (lf 891813891221798932) (lf 3162395) (lf 3162395))) (node (node (lf 12416393353) (lf 9371972893730832941080) (lf 12416393353) (lf 12416393353)) (node (lf 125907840344261) (lf 8634085138372831739968) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 138001460478000) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 972878685588357156) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478226456714) (lf 9372062994310682837068) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 6124985639985762959368) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441023) (lf 7969876249829001691198) (lf 3441023) (lf 3441023)))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (node (lf 35737416622125) (lf 139650862661696) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054487) (lf 1103489670241091596) (lf 14967054487) (lf 14967054487)) (node (lf 1720444884026638398) (lf 8191048000041778364428) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403111059) (lf 10200875032) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372719) (lf 8265060179407863906358) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 134701180649508) (lf 6510321741) (lf 6510321741)) (node (lf 3244331) (lf 747680004737122326) (lf 3244331) (lf 3244331))) (node (node (lf 12684845205) (lf 12885426216) (lf 12684845205) (lf 12684845205)) (node (lf 12027736542807803314182) (lf 8043735289215570313288) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076771388835266596) (lf 134703463465030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440993) (lf 972878685722574886) (lf 3440993) (lf 3440993))) (node (node (lf 56628540137507) (lf 8043645201829859950636) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 9372062998708729348180) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 693629112627183624) (lf 679987) (lf 679987)) (lf 1008889888475185176)))) (node (node (node (node (lf 286739) (lf 136348502523944) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 138003608412254) (lf 15101190345) (lf 15101190345)) (node (lf 958549) (lf 765686706665242632) (lf 958549) (lf 958549))) (node (node (lf 221195) (lf 954868683179196480) (lf 221195) (lf 221195)) (node (lf 105015777091763) (lf 125358553464916) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426767385) (lf 1103486372243030036) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 7305766414088694906892) (lf 3178761) (lf 3178761))) (node (node (lf 10256632912558071889926) (lf 125354526933016) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115624304824) (lf 9372062982216054931510) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321435) (lf 138001058676774) (lf 15101321435) (lf 15101321435)) (node (lf 3244351) (lf 6272631660065350516762) (lf 3244351) (lf 3244351))) (node (node (lf 1564831) (lf 1053952271081603112) (lf 1564831) (lf 1564831)) (node (lf 1646791) (lf 8634112164368642523208) (lf 1646791) (lf 1646791)) (node (lf 16711999717) (lf 1103503967650562116) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 7969885246033140170794) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 1144008872412823596) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8634103141776224976940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 137997836484616) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 999900281473581064) (lf 17114783927) (lf 17114783927))) (node (node (lf 647185) (lf 981896878281670732) (lf 647185) (lf 647185)) (node (lf 106115288719513) (lf 126459138850916) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307448473) (lf 1103489670912180246) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326223) (lf 7305658332095684329492) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 8412616101106624823320) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042021443) (lf 8265096213702441074752) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818524) (lf 1130507971483648042) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260743) (lf 828755800930730020) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 1053965465221333032) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 138003205701720) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3187075) (lf 104465953570878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 11074084997) (lf 11074084997)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130485979237498892) (lf 121510599237829) (lf 121510599237829)) (node (lf 208914994790492) (lf 675616913140924428) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 927837191354269830) (lf 1026940571136852058) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 172626681348122) (lf 8633941017687197483062) (lf 172626681348122) (lf 172626681348122)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 101165002768404) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 11543085096) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 9371972915721065496640) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 138001997414448) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 7969876235535350530084) (lf 3277145) (lf 3277145))) (node (node (lf 55528357437477) (lf 7084369473998944649260) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132458688581) (lf 9150566961834990714964) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438291535) (lf 7453151213295266594824) (lf 69826438291535) (lf 69826438291535)) (node (lf 774702701744422923) (lf 972885279034245188) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (node (lf 35737416605713) (lf 123158724870216) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568621060294) (lf 1130514566540247052) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1148555360443547838) (lf 7305649320498383061004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1220629) (lf 7084324427007554584600) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 8265096208204882935862) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 1103486373316771876) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 765694403246637078) (lf 3178801) (lf 3178801))) (node (node (lf 1548437) (lf 14630469672) (lf 1548437) (lf 1548437)) (node (lf 15503794375) (lf 8634031099575349706824) (lf 15503794375) (lf 15503794375)) (node (lf 125909316706469) (lf 134705074077790) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 7969849215037097885734) (lf 3375461) (lf 3375461))) (node (node (lf 88859811120685952419553286) (lf 8633941012189639344172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 8634112174264247173210) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267)) (lf 1116976279532273688)))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 8634031084182186917932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679561) (lf 1103463281693196296) (lf 1679561) (lf 1679561)) (node (lf 2023543) (lf 7969759126551875895304) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1130512368053829652) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 909804097925365772) (lf 3293449) (lf 3293449))) (node (node (lf 12282175639) (lf 139648178307096) (lf 12282175639) (lf 12282175639)) (node (lf 5033746499) (lf 8265042170506912530496) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 1130511269750145062) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 882806692369694746) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 1008922871206674472) (lf 14966579355) (lf 14966579355)) (node (lf 1646789) (lf 9371999941716876279880) (lf 1646789) (lf 1646789)) (node (lf 2040037) (lf 1130514570432561222) (lf 2040037) (lf 2040037)) (node (lf 3391859) (lf 111063023042608) (lf 3391859) (lf 3391859)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 9371981911925203976236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972369429) (lf 1130507969201946632) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 1117004867103031372) (lf 385055) (lf 385055)) (node (lf 105565532897432) (lf 128658296356966) (lf 105565532897432) (lf 105565532897432)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7231889370199221420052) (lf 3162391) (lf 3162391))) (node (node (lf 14563877015) (lf 8412634115505134338072) (lf 14563877015) (lf 14563877015)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321433) (lf 1130514568553513002) (lf 15101321433) (lf 15101321433)) (node (lf 3490121) (lf 101166076002340) (lf 3490121) (lf 3490121))) (node (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 137454725709994) (lf 6124949611188743929864) (lf 137454725709994) (lf 137454725709994)) (node (lf 3416479) (lf 999906881764573252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 112163071557696) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 1103475376589717516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 6051225687487578062860) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1053965467436007520) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130522264061280282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 7969903248337021779988) (lf 3260711) (lf 3260711))) (node (node (lf 14698143899) (lf 981879282806915112) (lf 14698143899) (lf 14698143899)) (node (lf 8412634141899923931268) (lf 9372062987713613070400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442819) (lf 138003205521456) (lf 15772442819) (lf 15772442819)) (node (lf 3473755) (lf 7969759143044550311974) (lf 3473755) (lf 3473755))) (node (node (lf 94569074278532) (lf 8043600165833586163756) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551661581) (lf 9371954912317672259668) (lf 59928551661581) (lf 59928551661581)) (node (lf 974965) (lf 6124994647185017716744) (lf 974965) (lf 974965)) (lf 864774700399067160))) (node (node (node (lf 40134926082057) (lf 900819990092513334) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568620961942) (lf 137998105427980) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 1243039678253408260) (lf 8264916047727113371672) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1144019871287656622) (lf 9150539923744552026166) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843421) (lf 1103492970386636836) (lf 1843421) (lf 1843421)) (node (lf 3359031) (lf 855785094336987158) (lf 3359031) (lf 3359031))) (node (node (lf 12684796045) (lf 15704342568) (lf 12684796045) (lf 12684796045)) (node (lf 1646665) (lf 8412697192288196706376) (lf 1646665) (lf 1646665)) (node (lf 61029808365607) (lf 1130511271360757822) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506533) (lf 972868786359828518) (lf 3506533) (lf 3506533))) (node (node (lf 819750800901554310) (lf 7822320301741961707564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8634103170363527299168) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 7010501413119470108680) (lf 2023651) (lf 2023651)) (lf 94560953106443)))) (node (node (node (node (lf 1597573) (lf 954857684640038923) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 8486484153190006341676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 891787497708060680) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 954873081494143048) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1130488178931875862) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 7822338327135587500096) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 1103500667102363686) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 7305793443383040573466) (lf 3547567) (lf 3547567))) (node (node (lf 1302681) (lf 1117009263874179112) (lf 1302681) (lf 1302681)) (node (lf 13490495625) (lf 8412670172889455689804) (lf 13490495625) (lf 13490495625)) (node (lf 136354878750920) (lf 138001997742150) (lf 136354878750920) (lf 136354878750920)) (node (lf 3252619) (lf 891820483057057840) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 1409392645) (lf 1409392645)) (node (lf 103365704237220) (lf 105565330604086) (lf 103365704237220) (lf 103365704237220)) (node (lf 51133264076821) (lf 1130512367248523272) (lf 51133264076821) (lf 51133264076821)) (node (lf 206716307144792) (lf 972852293685411848) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 1433739) (lf 1433739)) (node (lf 1116998273120780440) (lf 139653681234026) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 50033349713947) (lf 137998776516630) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 891794094777827348) (lf 3293463) (lf 3293463))) (node (node (lf 14563877013) (lf 9150539907251877609496) (lf 14563877013) (lf 14563877013)) (node (lf 117111478853827) (lf 9150566950839874437184) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843417) (lf 138000118693930) (lf 1843417) (lf 1843417)) (node (lf 3293515) (lf 972867685371478052) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 116559775957036) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 9371972922318135263308) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 7305541231908302716936) (lf 7315742765) (lf 7315742765)) (node (lf 3539325) (lf 108864000081990) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 15435874315) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 125357211287616) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 137998104920076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 7010456379322219577356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 1144039658134208523) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 8633977046484216512566) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 1130494776941264932) (lf 6510321755) (lf 6510321755)) (node (lf 3457321) (lf 738672805482364950) (lf 3457321) (lf 3457321))) (node (node (lf 1269901) (lf 1053936877918584872) (lf 1269901) (lf 1269901)) (node (lf 1630279) (lf 8412634141893413404744) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 16845226032) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 9371765739143089799212) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980293) (lf 9150621005030519259220) (lf 13758980293) (lf 13758980293)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931)) (lf 954846692946640920))) (node (node (node (lf 79791760605869320014209030) (lf 1008906381418037302) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1130493676355878932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 7969759128750899150860) (lf 3285391) (lf 3285391))) (node (node (lf 10268876933) (lf 9371720692151699734552) (lf 10268876933) (lf 10268876933)) (node (lf 1144019320927797406) (lf 8486511180285328752694) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 1130525563267301412) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 1144014369366392872) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 8412724213885960978504) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012121219110) (lf 1130522266477199422) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424615) (lf 972870983906361386) (lf 3424615) (lf 3424615))) (node (node (lf 8486322024707295297670) (lf 9150485875051465343020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 9150639026026098540640) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 8191093033839028895752) (lf 2056403) (lf 2056403)) (lf 1138728))))))
set_option maxRecDepth 524288 in
private def p34999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81433f80390da219d434780791aea048414b8cbea197431402a90231ae94116139904503d543263d786d0a18f01a404050c5a18202d2861c4bd02a943063298649217f090c123809904c242ea85ec247217706e411250b98f5e1ca205acd75016a42de323818f06160bea85ac0dd216702ec858c6a90cfa1aec08650af832a422a05ac647016a03d2817c0df023902d63398d3f016a357c1148d01045631dc1318d2701920a1414b8cbf00aa075c016908b02da336c06e817f00ca32748118c4d024200e410280d50ff3042c03c86b70feb1ebc347457d8f621aca05acd751abe063c05a857d0c8e076468082011a4e1fd414a82fe8feb02d42be82631a4e357c10081d91a011fce3e187948ce71924197c099065d0eb61f183c6842b026c81741e18d021b6205ac64b0c9217fc2fa895703c202d40ce81951b62336c25e8da90427412423c40b583c219244af87f90ce634fc10982150afa27142dd85450fe61fd43fb864b12ae191c4b180b50c0217d416b882f05ee0bec14282631a4e0aa46af81eb0daa19f435483ad0176034c06a8c77189a42b60a390ab809602021d6d09d075a199c2d390a98f8a1e1e3db8786a14f1b6405d86810d59428e32590a28ce71924197c26104410be68038db0816b02d466d817f197e07860e68d7483b3076400e81e0839b191c14b80f586160bda05ac17d016a02c4056857d138a192c04b815b02ba057c00d802d01ae039c64e8c77197e00fc04f869b0d3a1a7c33a86790cfa19cc37886b505f2076c68081cd01e203d400a812302420cbc6d78c4d203e365217cc17d016e02b432382f905f60c041398d5ea14b025c851467f836a07aa17cc17d016e02d43258647017e03341318261214a349c69f8db1036a14940d582f7050a07ac36b867f0d7a0be466d815b01ae039c0708cbf193a043c09185371b5d0be60bf82f9197d42963258187030632fc66d90a381ce056a850c273213f02ec37787af0d494276325864907f60fdc6cf90491b51426e323818f05fd42660db81f68afb15f484bc64705ee20be1858d74810f01a4043468588a6041a2bec6850afa190c6ba468780da098c0db81f88d0b16643438647147a192451c857d05ae20bc62689610b1a28d42a3861f212e1dfc34287c70cc5425e84b857e905f20ac41790988d0f15f423d864705ae3044343861b0b1a28da84cc149010d20be2fe85ed009e01442b9468785ae15f423d8c110c8e16645008649147620bc31c87a10f521a34343877b0e6a16344b18a370a8e15fc84b8c4d0bfa17b41c1832d010a013c2b95097840a357a608c61920f6198a2becc110c92165c2be8a38a12b007c849c03103ad15f660885991b5e191c4ff8a3d0b1a28d430f854721261f1c342877f0afa0df41bc8c4d1b2a40260289008a127191c51e82d70cc5424630f908f8cc642363e0868d0f671ecc3274c1185f23042845c64b2113025c0ad4c1185ae304432486470bfe17d47f18a3b211228042c88a370a8e186c31d87a10d1a1dec2be835f08e942263238daf091e120c47f906314353f8e30c8fe2a10f17fc2fa8375081611ca17cc2971ae90bde17c80c905ed421606582fa8dff18541a284f908ad1a2e34586fea107185424c8644a10307040e186088c7b11143a6863d0d131a243d5507b8f821a3483d46838c9e1a0c3da507f8c3618e283ec6190cc9415e82b8700a0f71e8431c507984fe00ca832c64f0a5e41943da50778c52184415886448d071a0c83ac7650a591c6e29687690d121c6c1825073837600ca838c68d0e2941be3108664a0db1a3438a8304a0d70c1414690698e2a1bde3e186f6a0cf14ac3a490658f6e1d92831c6150846126c27d810108b141863428718a0bf13ec32d505d86e20caa82dc4ef0cb51e663cc85e8a0b3191c312866c8d8b1a2436247098eb21dac38447478e8e1d463e18750a0af1f0c3d04ff78bfa17bc7fb505585a6196a829c26104394146295904f8f4a1e9c3b3504d8c420b7c145504b803600bc1aa4239837208e410e501586424052824c09b080e0c841e5504784ea411636887af0ddd1c363d7870ca087191c820c2d10cb540fe037863106e940f6034813b010540ee39790398f1e1af22c3c06f080e160e1ba85830b0e182281bc0c1018e00ca81ac60d0ad240ce32787730f4e1ee20ddc1bb037a1822238c63108e201bc2038374a063026c3248c49205f10241e5502d8c8640ae0a584b4a05301a40a483a30105409e2fb860308e54096281852ea04701a4810c1470101407e0348149073a020a80ec4b70c8e401c808501b827e12d280cc069074a021280bc6110c4a191280ac09b080e0f0a23bc4770bf211c2809c53d0cb5404662184bd1891403e23984710c624032801c09b0636400a806c403201701bc1c2831906e9402603483990109401e0c88539200b1014292500387be10041e150018c9e0c0c3da87b70e2d3ffe30e848d0c793ff627e8ffb85aa196a7fcc5ff0be23fde1698ff589fa196a7f9c4e3075616f47f8c4c10c9e1d447f7c7c30f653fb60df821c9fd7182c31d85631fd31e8c3b8c7b70ee13f9e27a865a9fcb138c1d584c6881f103c0674fe38c76198c7f0c7a11fbf1f0c3e04fdd8c16122431f4fdb8c16187431e4fd9884e10a40194fd784fa0b641644fd5837e097c0ff4fd383ca082231cc60b0c71) (ReplayFast.packedGroup 6 0x1736041901d016a09340f180650c9617f42fa8649219a257c3fb858b0b9a412484f8147228103d6323828501e9407632389cc98a744f46298c58967b01a41d280888cfb067406746758c96192469b90491a6902be032825101761aa433e86d50d4a19d437780ae8107022c04180b48167026413086490442089411381af218902be323867f050a0bdc1808278810744cc0e682510c96192432390b7061602fc066826105ee0a140578083218202a40af83c70166449c06a8c2b183e40742d28b3d04e2269a893d0cb224d02ce8658cd5196e310c06e80d521b902be3258647015e02cc1fc83ff07fa350c890912b0cea1a6c63590d9a00e3692635c64b0c920f1c63583cd006e0282041c64706160bdc14290b704c2033405f806504a2192c3248083075241241e5912d005e42bc86580bb0d5219f436a81ef040a30ac8908679836a15ec0f841ef80ca19fc0f7857b1a69020e323830b05ee0a1485b826100ca09440418c431a6e035410280910176436433f426d8f3e1b52041c64706160bdc14290b704c207340328251012619e40af80830b4a09b4893d143040a307460f86e581ba4372136c64b0c92035460f901d134e09b45104083994a32ac04191268cf3024c0328251228a02ec35386a90cf219f437286bb0daa452c6528cab224e05748a4514b8126019412881b50cfe16941028217045630528a4cca5190a30ac8a3c1210215451606a80d31829450e865806501761aa433e86d50cfe329465591271a6d450606a80830b4a310a89fc201040a308a89ec22f0456338a899c069031e0204884801b21151a4e3cf8692a257019412886490c8e1a9436880bb07f20ff4890820521ee17242e789b4a243192c3248c43209230fa87ac065040a4482045c1cd18c6022c899864b0c8e328c8958187200e348a045c6490116023c0488cc31a0a065487a513381aa309c0349132a257318c651912b016a44dc128864706160bdc89dc28521b944e6031810ca26f192c32483f907fa44d668e90491a31437603190dca26703540698c27215a3152895c0d701ba44aa898c7c30e0144be29f81aca25b035406983ad182944ae8578cc2a253032c17f4c6b8c96192404d9049078e0f8c63551278126436c86e40838ce603540698c2b18b2063c1858069028e012c0418095015610540d651258ce6065484580e1190a09440af8c59007e027c378c6f10d39448e37286f18de209d2629c22918a540f6026903ca24300e403c511f8c8e18042fa818f216e0aa417f4d979a3a15ec6cb511d8f621a7284fd09f04e9446e3258649198633542bd904919a13fbe2f4864f1fde1e52846d08d0cc91a3634687c10cc91fce2f487f30edd442e0cc846d1a7612f40c1809300ca428c88c80bb01aa30ac1c8910aa233024c03286a70d5219e433e86c90daa07b40078154a22f024403281b521ee085c369c6d30f621b9286cd0d90da9445603290f6a227347462190f701aa411a888c0bb0142443e35287af0d354436069822f04e9442e03591090266020a884c6530ca2012c026817a875b10041d6468187f20ff46cb40058da21b6433a86810d1e1cc400251078cfa441635480baa20702ec35286a90cea19f4347872d000b001403e51018f3e1cb287fc6d90ebe1cc287ec06500ce346287dc1af044943e60e68d70a1ef06d40f643ad812a192c32483aca1eb422c13090f3805a0892878c261044943be0d58524a1cb354c8248d4ea147025c851509ba0923672631d09b218219cc8728c631a59350e325864707fe401c69d4cab81ae03748578cc498c7350c05a909b21ca43041318647031e0bec17f8285053e32ac63150ed80f2000408550d1809e4062655ccab0456095c048806d21a205fc06e806301a608ac12b809121da033c1f990dca1db192404d88290b4a35a2868c30100da3324845801b005a069c04081d719da034c02090d1013e09cc875c69d0de31ec43784d43a1ca350a874c09b21cf100406750e584c642da84dc18f2135438e3cf86baa1c31aec86cc79f0d51426e131909b036e0254036864705fe033c14f81f90b12436286ec0bb0d5219f435d8112a1b317fc2fa840508f1434e05d86ad04ee1bd634086f48dc705fc0c18cbc800b00141b2400784a2192c324827321421bbc003806300ce19d46528cb30dc6412410b85a5196d432e04780911989426e1318095219601b405a86530c8e18042ff823f2136063c17d82ff06020a5414f80cf02be434c0b680ed21b234b46558d431992095c0bf90dca1bf171c4e350dd811e0fcc04a85ff0bfa018c85080d51866012c2008403015640dc1f5832aa1b733140bf8ca4a1b3350c67682291a5943563d786b6a1a7191c13182ff052a435402590d2a1af012c2ca8084a16b018c85a509b803a426c0c790d584c601b432382fb05fe0a540d3808121a733b4868cd43040e30ca84dc65304c60254865823f016a426c14a81f5219a433c1088d2ca19f19244bb50cd8c92191c4af89630b8e257284dc2632135432e32481bf044935d62ba836a905f0a141809044816b20bc05a8653047e098485b8d74a18b093403286470176428435483010cfa0bdc36a828503d520be0c7882e8feb1fd436850978c96191c850909d05f120be84b8285218a02d46af90cb189a0354030823b1a7e092c323882f05f6098c0b68d27193a)) (q (ReplayFast.packedGroup 6 0x1afe36c875f0d7e044a4bfd11f1b01140610981090c0217d416b8289055a14040c8917d12fd463e0dc8246a24f449c36c497f8c8e0b744bf517d840a356a8afc2c51a751fde0c88cd88a030a2412c818b0a021fdc445c65f19b51fde323888b09fe04240c5817d00c2192c2fa86490bfe11e48248cd507ee1fdc05d90dd0d52003c3cf86d522be07aa3fbc18b01aa331a280c10909fe45f40be85f50c8e17fc04780dd05ba067c0d1891b1606140486e847308f201cc1c68ae2842704240c580c90c9618042fa86490bfe330c88f8191055a344c69187f704262d0616c917c8fef064469187f70192042488f8d130316330c047817d017a0184324918f1a0a08841138d0901aa093c8694ac98c96191c56482e11681463e0648109223e344c0c582c51985084e25e82131a3946360308203007601e28c5c6930de544ce06480bd0c9206bc0da9132a2bf062c8af51898c9617d432485ff0122024c8c3c2131a6d461612a824b1a8d460e01b803918aa059464147f78c9619243fb518184ba34fa671d1432132338a6bac0cb0192030c05e864b0c9235ec82483cb1af200c41888d7503fd426606480c3213145fe2ba81f8a1db02a412247f980c243b43af86d903d6003c00187f8a1db018434b86bf21d942761ff909ca2fb192c32382dd15f545ee32f82e4a2f302ec17286ab0f1e1c428bbc0bb0d4a1ebc3778278a2eb192c32483f707f632dc8248cb2a2e7351c1448ca6a177438c3654ce98c9233a46958099217545c666d82c51a7d1c963cf8724a2df07640ee916d8372090a8b5c0df01e91cce3898732a21f443c05d516580aa08ec8b0c1b903ad457635380baa2a334ac8a5c2c51a8d450e04c8c7aa25704f416050cf80c2034404f807b21471a4c34f4c7f8c7a450c63f9031012e194c30085f502be43041568c7b04854186305914a98ff18f481890a320c2328486690cf2286057c0ae8c7f024233b48a881a722ba33c48958c5319d1457614a8ce9040a337a8a8c6491225418631e914320c2075c81886010bea00b40db90af055943be1358306a0c3025c325801b0316056a36ed0610db9428e8678207039618f40af90c5219a43bc8518d2aa1df18f40e5815f218a19244e450c58ca6091a63dc64922c9252e3e287038f6e1c0a31ed16b218a31ec8a8916b198e450c867864b0bea191c2ff82051992330c8b082991996327c31e8cd708e611d40928191081643bc8ae463da19e450c6638cc922c2332c1028cc30532327c0c2824f218a31ec1038cc100b201848b582850c8e192432182c1060218f4172894b0e1e01dc3cf8b970d76125c08980d7020d18f63248abd0c96192430c8913153e01dc31e8a75092e2a4a8b5d0c518f604f466451678c860b028aec6470c92459a893c75f0d4543168a18285219e03bc8ae811f19920abc09a81470296327c60f8cd700c600e48b08ccb224e061486286b70f5e1a3c66380d500f60df41bf8cd1199e16248065161852a45828b4c7a50e31459e4a582dd1249458e8848080a2bb450c86786491992458c60f891322ba33040348cc70402330c14c8c9f0246335c1d38088a2bb458c60f915d199145960df825f044945768ae9022a2c7450c66490cf0c92244c0908c9f05324586661915f840a331a8aec0ef0ca619448adc05502f545661bd8ccea2af18ec8aac64f0f461edc3da46df8f261b7a8a9c5f50bfe04d40a58472a287192452791430c8e19241708abea2a3307c8a7c069009a020231ec60b0842121c270863c8d131a243a6514d840e33028a1c6492286293a8a5c6190c75022e0458d088ea71edc3a95143a296453c3248abd2286453437c514384fa18841468109228641bc8a687c4a287192c3248a9f0bea17fc27f850322862aa28a7c6210c1618ec3d1914d8f6e1c0c4a7514b8c92191c55f5143893e11ca8a0c4ff08e541b687186e68e0341b438047a58f4e1e9289ec6ad017544d6665903119591d263db8748a26708946974b0d86022c32895c6470c9228ec16e89eea1f70194324867f03d643ec6625127999618042fa82ad161b191c3248b0d05b20b845aa4b0d8c8e192458682dd159d41c618190710e01433604b8649219944960ca82fea19b088c110802d0192422a851c20f02be314c62f822d19d140c60c990a2929f09f417082ca8f831f0c3e0907c8d671acc3d886908107020c4a7501d998a169466a408398c6020c6878201040a33b48688c32a02304cc0404505a022307a0a8c1510a0a3362655c0631a7632ac0c381128fef0fec1fb91348dd3191c0cc829705fd07361038cde8107020c04540f580d606640e64083810605f407a80690dd2422c00d90208dd3442481141cd852e047207ac083016205f412680650ce6192c323864901ea28844af8a3b040a44fc0a885051856307c0da908b042e00b400d802f01ae038437381db206230643cf8571188619ec61d8315008e005207ac083016202b405a8673039a42dc05f80cd01ea436c6158205224903d612681e300ca192c2fe85f50c92169407a8205219a15d42e6c58b2092444a07ac17d0c96192460e8c4302fe0f2c60f802f2115020e05a824d00ca19cc0e68083023e407407a85cd040a051c09e8c1d1856306404881b501b2042c35e878f0dd21fdc10b912d2281431608580dd01b231ea3fbc0650d561b5c05d85cf03e1) (ReplayFast.packedGroup 6 0x7c188831b014a450c84c8d331a5600f41bd80d5226602ec04e86a504861ebc34d872101460cec629855d03b502960a9809b0c96192437280cd079600c4124897f04460294635c3ad18bd029611386490c96054c824809b07960c6c84e8183011e018405d86a50f5e1a3c8ba865f075a023c03080bb0d4a1ebc34d86490136192c1e383cd014a31ac62a857b0d5945d60308d271b3e357c6ca8205007a0dec03e497f92fe034489946e582a6026c84e8183011e0184325864921ce45d4036914321322c3405d9003080234cc37283caa1cf026c003864901a244cc112802321cd45d6324864b02a6026c4bf9103844a00c46d4c4010795362601b80a292ff4274047818305ae328403080bb0d4a1ebc34d86490c96054c04d9133080200dc80e80a082a712f484e8183011e36a44bf81531a6e36246bd826322fe45e26c4c4bd22b2054e84e808f030625fc1248061097a354c06a80bb0d4e1ec433b86a50f5e1a3c05f8c7b1a3a08146d482611af6197c06680c502a61ab42ba8d97201a36241c7803d06ea01f4188837f002a368c0f3846921ba440a356c0bb0d5a1d7c3c885d4a2b30b1469b497f897a36a44bf8d3704ae42740c1808f00c245648bf80baa2b312f46d4897f22ea34da4bfc4bd1b5242740c1808f22fe45644bf517f81aa354a8bccd1d1aa645de10280aea2eb1aa43cf86d522ea0b146318d7aa2eb095c00386471a3a0b146bd82ff050a45d24bfc0610c92026463d82251a3a008c01881af0372096c67c80bb040600ec352888b0f5e15d44bf8d96a2eb018433f82051aa5456606380c1097a36a484e8183011e001c03086470c9231ec1128d1d005a06bc0dc825b19f202ec101803b0d4a1aa43d7879f0d1e1b5403c81eb023e0a1408e82ff22060a246bd46e78d261b9a62fc0d501a2317a6a5c0610e5a1b541b2837b1a2e352c0da820503d9084e25e8183011e01848998d2b0cea341469980d1006e0fec102837b042602ea8a9c37b05c945463248099044a008c04c80cea29b08a404142138d521a4c03e40078316001c06a8cc7031e084c00380d52277450c8a84c75875a31d2853cd8118ca12f485351339a76316425e83ad1a6d1abe35780baa20732f425e8cb6a187192c3248d791b02412425e8d7aa13319d425e8d3a8a1b197c286501d879a0f1a6a1c1210219338e63f8cb1a03a336a656c5a507652c3612a91808fef0d7c388c5f50bfe11e2372c6a90f3e1cb4188803100c20dec8bf8364800f084c00386e518c6351a372c2132286001c695818b058a331a172c0612205001e0c582132286432c0be806118c6426c6568b0d000e0fe46a140078322084c8a18b0d0316001c32f915f0fed001e0c58213228606340038ca5058a327a003c18b0426450c8658c63213605f403080bb0d561e3c38886e505ca0a1435287af0dde1a3c0c68b0d000e338c84c803b040e09cc03c8c53024205b464240078316084c8a190cb02fa0b1463f8211213245340034b0d8316084c8a191708dcb084c8a18c632136062c0308cb122e201840c5821318c6450c84d8cb1219605f406580bd0c9619243728b0d0b4a350c05d86a90f3e1cb41628cd520920f2c6688d7586220c6c8ac83629a87192c32483ff1ae92c36865817d0c9617d432485ff198a350c0c68191017634ec355878f0eb61c3c8c346e5a19605f431e8b0d050a0b146a1818d0dca32926bac3fd032231e2658d143219605f4656c191199636040c68cb1195a02ec06e86a70f621b24861817d196202ec354879f0e5a44ec6ba46818d02367c1fa8da8a1f71a9405d50a7875a35ea84dd185049e34ba109c18d0425425e8658cc5036a222a658c64b0c920fdc1fd8d7b209235e2650cca104b609746894ca19a4e09646c14c79a1363692627c22704e925fe34791928e1f197c25e850c8d7f192c3238d2f1a6e197c25e8bf08a03023c68b8c55007a02821c9c5a50e1d084e0c88213031605f406480bd00c2192464f8ca3197a023c28091750d7e32941128031037232841018cbf04b60e4c44580d5194d0e4e06580c30bea17fc2ba857b19660dd41c984729117429c0f646bf842632fc1098ca304a6064465e91750316327c064864b0c8e192435f8cb7097a16945f9865f223e32b2387c3b30022055235fc5010316327c047817d019602f4030864b0c9241241e58cb306220c6c2bd8cb1007a0dec1b2872b0e5a1ec43cf86770d52005405d80db01a231e40b68c4e8a03032405e8649035e06d41128ca48427084c280897f11160a248a9870f01ba09640be8061226606c435f488b842614044bf828922a61c3c03080d5111606446d8808f04b2457c0be80cb019202f43258649044a08840188227079642841fc8da49117018412c828922a60354387808f031605f406480bd1116197c1ff91789117192484b9171044e0882387c259031605f406480bd0fee43ec36a879f0e1e222c1725153831608146638203040a44ce06482c519d125fe109919112fe08146a3497f831646446658213021203240c8897f0a0244cc6c1818b1996023c084817d07fe45cc12d806101aa45da280c1910212140430085f523220ab48a9519386ea0ddc03e51539ac60c0408485f50bfe11cc8a9864305751e5e3db87970bd144ce89980dd02fa01848c986bf8d7e07aa8c9c24d1a8d464608480c9223d))) (q (q (ReplayFast.packedGroup 6 0x84e0f78c63195602d408880a5011e053c00380610c9617f42fa86470c92084c6748d05040a26a44d385c7134a162c1af86752216436c88c80ba842707bc6318cab016a023c0308405042602ec0c182308427001c32381ef019a0bfc14282fb06020444201840518c632ac354879f0dca0e4c1098d18872701841028c7483df0444052808f00c2192c3248d1703de450c84d80bb0d4e1ec4364873b097e140416286e91af241241c98d7a8a0312fc68b808f00c204440f79143213602ec35387b10e761a943d7869b014a192c324888b0dd2303c6bd809b075a10042808c6491170b1425fc1ef228634bc69f8d17011e0184088909b01761aac3c7875b014a192c32390070a1a457a0f7cd170222029404780610c96192465080bb0d4e1aa43d8879f0e761b540f784bf058a35e468986e9209208146bd90f7195a15d418a900d1aed12fe0f78d17011e018465080bb0d561e3c3ad86a70f621cec35287af0d1e0444052864b0c9212fc6bc8c6b1a2634bc82482051af6222c8068d77007a0c5403e83af06ee0dfc1e68d7f083a118c29385071b01222e04c86490aea222a25fc1ef1a2e023c0308ca101761aac3c7875b0d521e7c35d80a51a66349c25f8bf09a67345c0478061194202ec35287af0dde0444052864b0c8e08144d482dd04f107be68b808f00c2328405d86a90f3e1b5408881ef058a344c37482050af643da0f7cca11a2e044404780610c9207bc6898d2f0dd2081404c857b1117222c139c1af0446089c84f41ef814a345c0478061194202ec355878f0eb61aa43cf872d022207bc6938d05042609cc5f8c50d1a45084e066840104260c5c68e41ef814a17d42fe835f0b16345c0478061194202ec354879f0daa1a943d786ef0222192410281ef0132427c13c82271682088c14281af03d507be1af864b0c8e34fc0f7857b05c22fc268bc1511369044605280070c9619240888d5f17de353c67f840319d234ac2d28a9e99d309848a84bef98c634246af86530c9617f42fa864906be15ec2c58bef134a080c674820f0b4a08446a98a1f075a090a674cd2b04c233a2088c08f00c2351c0c08d5f04ba02ec35486ab0f3e1e3c35d875b1a2e353c08891431a430b1469541119a8e357c0c080a51a1204442868d5a9a2f351c0c0808f00c2357c12e80bb0d521e7c39680a52276357c66f840504e533fe325864921c9022e102808a822311b4231811099bf0d7c2fa85fd0b16192c3238d471a12357c6ad865f0af62fc2655cca1195602d263ac0cd018219241128221035e089c822472980fa1a3c3d7872906c531ae2018d78989f02ec37186a6981f0c5c65649b58302060c6c04231846234ea33fc2530cfd25fe39586e38f621cea1e3c09b078d15de03080bb0d4a1ebc347807d0006222a139c3fd06be192c32380070a4a01841398311062e1b446cb857706d11b4632586490d0b026c1e5427387fa192c32380070a4a01841b1836b06fa15ec139457986fa0dec6c6457786fa14d46d144bf80c234642368ca301ba118c08681251a410b966278222822301848b98d57194e04940884287840a09d2139c5351a41084e04c86a70f6219dc35287af0d1e023c0308649044a007401681af0372337c01d8207002a01e403e80db023e0df41bd8c831a421a1468b4153862e018405d86a90f3e1cb410940a5814a05463258647200d02be12782591a1102963258649014a02bc8248d9d02a609cc1628d8102a243e437141519b62054412b83fd011e01840da857b22fa222a139c0d118e9054e0528db10c92192c05790491b3a0ff404d808f1a7631ec691825b0af6054c1188d81030209ca0a9c0a502a509ce04d8c7b1a4609cc324864b209236748be82e484e7192432590491b3a0dec8018d90815f0294057815381aa356a057c0a51b6236941fc81531b0208c469d85a5015e05466318d22815f02946d882311a76023c0a786470c92356c10289b502a202ba118c00700c2191c324809918f609843398d23044a0bfc17d822704b606bc0dc8285060233fc10181eb0da21ebc37782731ab5054e05281532286457a0a9c0a522be02946918db107f2023c0c08061097612fc6ad820502a5084e2bd836a82a7026412e80bb0d521e7c36a8c0f0c92427c1138223035e06e444581eb19fe15e42bb828704623fba052c0a504260b140a980d118c6429a0a9c0a502a6084c16286e904ae026c84e8183011e0184325864901761a943d7869b18c6351c4bf90a68a0308ac280497f84561004280d01d1b11084e0a98c6b014a084c37482570c92192c0a99049013642740c1808f00c202ec35286a90f5e1e7c34d897f075a400c20083c707960f341888d4b0af61402045c08b1a1d25fe3748d791a3245dc6a74213858a0296324864b02a6412400385f50c8e17fc0528213228634bc13182ff053e11e2109c0a50dd2054c04d909d0306023c3258649042625fc066824904c20f2c8618d131a8e0c6c2bd80d5040a454c6bb497f842625fc0a94cab84a2096c684497f8c96192404d91028dd302d46c14213814a054c84e8183011e018469f8d051a5e096c10990e7220e1b92109cd3f1a0a096c0a9809b0c96192406683cb0636084a372c6bb000e191c17f8285195632943748d2c814b054c04d909d0306023c03086530c96192437280cd04920f1c1e583cd0062) (ReplayFast.packedGroup 6 0x31fc280815f2182020c0eb8c5281af02cc05680b7014a01d400380610c8e19246618cc7040a1fdc04c867304c2089411382fb05fe06bc41740b3814a044463180d70136001c32586490166056c01783cb019a0432059c0d70c92192c82480a500ea01842fe85f5198633446638205049a02d42c583fd0af6425c40680b281af029463180d702232b2406a8075198d035e05280d704920444818911e822301d4661824d198d035e05280070c96192406b809702b600b48788111014a01d463f806100e202d428083fd07f244dc2e48675040a0844889411181ae02940868261022202440498d36822301d463f80a501ae04341308501016a018405d86a50f5e1a3c39d85a522ee3472086d031223e029206bc0a505ae01d46638cd51986035c1fc86e881af081403a8cd50126029405987f6814b01d4003864b0c920294665809702b600bc06b8da91af5035e03a80a518fe035c68991431a5e169437440d780ea029489a80d7030e084a06bc0a51a8e01d489a8ccb0c96025c003815b01c232440908ac921ea1a3c3d786b701ae018408640a580ea001c3258647014a04448a189a702a6022c20485390a49054e324864b2092026c03a80070bea17fc0a981cd19a1054e324864b2092026c00385f50bfe0a1c0a9807500c209ca143c07500c240c4139ccc72196336c06a83fd01761aa43cf872d080235d436841118c92192c052904900ea018408880ad0172022c20486d116820c4418d903108ce333c6638cd1198615e401e82050e51044605786490c960294824809b075201d4003811119fe334468c80d52062056c10280e10ff1044605286490c96412404d80070bea17fc08881cda062054e0ad802f0796102423c4111815e0ea403a806119b6331c661911b07fa035410284010da20c6c667837b0aee001400581ec814b01d463f80a522861fdc81886e5014a450c3fb864b012e001c0ad80e101ae2b248188b0d00c2191c0888cb7193234dc090809102a602ec84e90d882a701848584111814a450c3fb864b012e001c0ad80e101ae2b248188b0d00c2191c049811101760fdc1fc82f8822301d463f91430d920184354879f0d7604442d28bf082231aa43cf86bb00c23192052c0750c96191c5f78153194209cc3258097000e056c0708ac9206202945be8cfe814b32840a98273012e40c4564864b000e056c01680d701c2029417281cd07ee0fe408841cda19a089c049864b012e001c0ad80e101ae2b24818806101761a9435487af0f3e1a6c34786bb06be0a1c8c18ca31906027c0908c5500f208ec0e642878126018405d86a50f5e1bbc113828686bf01846538c890b9a3422172c64b012e001c0ad80e101ae00bc0109031134a1af425f427380ea336c3fb8cc719aa3344661809307f209cc0c2808b08da327a139c20501aa026403a80610c9202ec35286a90d561ebc3cf878f0d1e1bbc36a875b05ca327c144827303d50b9610280d5013201d4324846d19b2197c1af802d05c90d7e037809900ea01841af918d00f2330401a803d037200cc18c8cce86bf01d4003846d19b201bc030811f023a0a1423481eb0a16335c001848b00f9054e03a8c7f02a6450c3fb903115921b9458687f70c96025c003815b01c2035c818835f0d0201d463f80611116024c05d86a90f3e1aec3648c5f0b4a31966a18c9c98bf01845f8cd4319091b263648cbe9117018469b8cb71932024409090b28a03354c69585a51abd054e1af80751942054c8188501011610145a045019942054c3258097000e056c07080d7005a17d48188ac906be191c2ff80a5111632842808152814b192406682250149054e1af868100ea192c3238cdb19aa330c0a98befa00e022a0a9c09300ea331c06a81528ff332cc3fc8c9696fb347465b8c99040a1fe614481210ff12d0603a80070c9617d432385ff0116222e44585249593057c62f473b8c96025c003815b01c240c46958c85194a1cec68249a7a30a426c695473b824243d235ec061197e327469f8d271b3e06141448039024206d4231873b1b5e1adc35e87af0f1e1ac436b80f303e211042ba8d9507120dd24d2c64b012e001c0ad80e101ae40c403a8c7f00c2024c1fc85a51a0a321465281210512042c35e878f0d5602ec068815f18b112fe03a808b0c96025c003815b01c2035c81880611a7e36c439d8091213a1af43c786ab097e02ea445c53708e912fe06884be8fef01d467140a587e601d463f8061014a024405d86a90f3e1aec39d85a51a3a32dc2e68c988e77018465f8c9d0b9a349a052c3f3019a03040308071014a34146528093051202ec87091488dcb061465f8cb70d93169465245cd8512451a280d0310fed12fe0af8c76846334fc2bd8d0482a342e434740a580ea001c325864919aa34dc879815a811706140c48cbd2062336203ac0070c961924052808b01aa054462f83ad22fe02d45f78d4f080633a469585a500ea269a0a8c08b01aa452c0a8407580ea0e3c5bc4151814a022c06a864b0c8e317c0a88d471abe34ac04a8d5b18f6197c66f8d4f1352022c052864b0c8e01d41c78b7c842705446c041ef96822b22045c08b0c96191c84e811107fa0fe4803864b0c9231e2088c64b0c8e0be2045c0a5022207bc05a8c631956084c045806100e2192c2fe85f50c8e19244d489a70b8e08442d285cd1349)) (q (ReplayFast.packedGroup 6 0x158a059c06b01650a1e09a82868eff1e9c3cc477b8f4e1dfa37dc7a70df51b0e3d386c28ee71e9c3b947298f6e1ca23a0c7b70e811bae3db86ea802b1e7c00a46cf8f3e1b3a35ac79f0d691dae3d790fa8e731ebc3c6471f8f5e1ce238ec71f0e391c2e38f870a8ddb1c7c37646e18e3e1b823b4c76b0ed11d663b587588e9b1dac3a647458ed61d1239bc76b0e6d1dd63c9878a8ec31e4c3c047438f261d0a39ac7930e691d7e3c987748cf71f0c33d475d8f861e12393c7c30ef51c4e38987268eb71d7c3c8474f8f1e1d6a39dc78f0e9d19de3d886768e471ec4391464f8f7e193a396c7bd0c9d1ca63da864e8e1f1eec32746ef8f72193a2f4c79d0bd11b963cd85e88cf71e542f440158cf6005233bc677002919fe032867e8db3012c86346d58c4e420a366c09920a508e604c82388787026c1e140ab812a02aa0fbc06d03ed0f1604d83c48793026c1e445b58c9216d20ffc06d03fd07ee03681fa83f301b40fc41fd80da07f2112c0990449087604c821c843f026410f422181320882364c0991fd9088e04c82228ce3191c338466d8c8e19b2335c6470cd519be323866e88b3185422c44d58c96135226bc64b09ad136632584d889a7192c269437580de0dd208ec06b0239022603480888ae7184c2b9445f8c2a117a22dc61508b5115e30a845688bb185422e45b78c9216da2dcc6490b7116ce32485b2810b01a404246458c22191226dc64b09b5022e0c0808a8d8f001c89046bf826245aa35ec051203d1aee0368fd48d6f001c62646ab800e3122354c007188d1a9e0038c428d4b001c61f469d800e30ea340c007185d19d60038c2a8c7b001c61345cd800e308a2bcc007183915de0038c188a1b001c60a4509800e307a283c007186d1416035804b20211406035818d026a047225fc18d00d604b481743cb8aae00ca1afc0d521e908c6168823e842701ac0c681330239056e292842b09b102ce02680b281771ebc3634075846235a403a82311ac501d603a85f5206202ec32580970316056c00d86470bfe401c10942f9811a034c1178041013d08c603a8097000e192c0c5815b0042006c8108c43186e02ee049815d02be40c4003864b0c8e30bc60e9145182a30641278063030a00fc118809f0d3a1ec435380bb07ee401c6244231800e089c11590cd185504be0038c32821b167415c407580ea450c08682311ac608c403a8007186e01b4097428780da063414c811c84630b1403a914300da34b4003812f185507be0c680ce822306dc0ee40b786de11d2057c0bb0d561e3c3ad850680eb01d40868cc9000e020460f40758c96191c03a8d7b200e344c6c084bd1ac6351c0038c3704e633c410080811a8e33c4329864b1a5e08fc1148956814b01a4027808480eb192c3239007000e01d46219159010235a203ac0b7000e0be40888075014a31246b8808180d20264324814704e60a1c04040a587f202bc0c0864b0c0217d432384bd0cbe08c40f788d3055a063409a80a5011e001c1af81ad02da149c60c850901b61d840aa87130d990d7e325864711a2451405d81ad0d56149c3c7875b0a1101d68af80b70c0217d425e82c5046207bc6828075031a0ab2088cd5b1a4212f4088823085f302bc0c080070c0217d46268d5f1a4e36c4032909d097a08c40f7814704e60a141568d01031a06c410081ad03d6149c36c875f0eba141a05bc0af0302023c003865306020c3c05b8c431a3a354c6d2806904e6019484e8cf9040212fc8568c6e816f194c18780070c96191c05b835f05f2309c6918069097a197c46890ad07950be61af811100ca0f2c17c80070a0a312432f864b0c8e26a48b2913e87970fe40888099015e060404786530c920e4c06283cb028e09cc1238223003a020225fc22f01a642821e5c0070a0a31248a280bb0d561e3c3ad850c86bf044418080af0302023c0038c4d1b6201a40a38273213a0d7c8558c7686bf3404069822f0795044604c80070c9230bc0a3827302220a1e00e804b218a088a088c007218e30ba05bc653061e06841438075a2e20fe430085f500ea02dc15682f9022102de1fc8075012a099403580cf058a100c05b407580ca34840578181011e0d7c1628c5901a601d405d43cb9a4e3404032820121410e4e04c86530c9242f4110435f858a194c12186010bea0ab4003864b185634ac6828d3b194a12f4144823113ae09cc62942f98096408a172c6ab01750a1e1628d0484e7013c81142318ca618042fa82a5061e07ba109d02908e50446003864b0c8e309c60e8c4d0a0a31241448110816f02dc69d41cd880a033a0a9d10f014504be0a391628223197c57d410d996218f206bc007058a30da052d109202101d669b8d3f07f2341403286a90d561e7c3c7872d0eb601d40528d3a80eb34dc69f83f900ea331205bcd3f0bfa17d469a858b04621afa059c12f010102962368d35062e08c41b540758e1e34ba003c00718c60292003c0a5000e192c32480d7013601d4818815b005e0f2c066911e80eb035c04d80b3015a02dc0528075000e192c32386491986331c0868cc504c20bec17f822506020a1401883930795043603a8cc719860814324864b01ae41241d480a518fe17f42fa80b50b16446c108895d075a430206bc0a5000e192c32480d7012e056c01690f10c96035c04b800702b6006c01680a500ea) (q (ReplayFast.packedGroup 6 0xa40ee4897812a02641214893916a309c45944db8136025c215851909b5224640b85bf10c9221e04d80990b6d0a3630e828d0c72221634587ac905f026c04c85bf0b8620bc44248838136025c280c42b09b106f601380bd023a042409b8135037a140401380bd023a02fc0d382f4905f309c4414501834e1404831882f07aa224423f81a9112520be831887b08fe06a443f45018132025c78e8f87058a3eaa1eac61d04fa0b6483541bd804e02f408e8135026e02fc1ea82d505a60bd404d80950032026485e8887112e20b416c8f811d12084411688e3037a3d021eac027017a047409b9063017e026c04a8097034e12fc28082f502f6137427e90bd116e221c46388970c1e0b647448fa9060a0f5441750bd8c4e191285dcd81088542ce3058cc8a163189c2538644a15b097c0df81f89323015c055498b93322644199898aa12316fc2e39090a15716fc10887b322620b220e2c1c5038e1822853c1b703f1427616a80aa87670fd418b836b12fe0eca84dc3f9062e15ec1b550998af60da284bc5a1043d421e30f8662a10706e410e404f809e021a3e0c7c10f41414e7f4863aa03f01ac80f50458a8a159a817c2bf0c4e063c8174ed99d72169476c502f835a127c81050238242049c77a5021856e191280fc06f08ed407625e83aea02301640834fef84c60bd27f6d11d01413f863b4872c97df011c5f74fd5813209840674fa184c607da359c37f088201ec35980f29f3f03a4844479f8f3e1a4274bc06321653a4e02e857103b936362038d8c9b630654139c26105e908f611f824304e605d40af823d0a12035c33a4daf85c23f6c7f086649b5307947af4da58a86158a6d1c7270edd367e279865a9b3b13cc22b4d97884a115a6cac6110cb5364615a86449b1b0c841ba4d898ee61e221aec0a9048d0d4e1a9801f06b9360e02b83e706360d526c0c74d0e5935fe2818d7b89be14b26bcc4ed084a11626bbc7a31a25332e2dd8cca9aeb1d243b885610bc6110a6b8c4e9066e0f6a6b4c423092a11626afc42508b9356e16e82cc9aaf192432d4d53822e353e31a84789a9718d41534d478846116a6a1c70f0eea16b269fc42308b134d61a685729a671d54697c7a50c7534b627f84d49a57152c2d94d2789de0eec2694d238c6a045c24d84729a4313ec22b4d1d8a061312660ccc10ecd34663a687ab0c71345e2df85ac9a27186431c4d0984c20bea3b2c7a30c7111163b287670e921e9422285df0c713416082845c9a03153c2a6803299ff11fc2994cf9884a134a678c42b09a9131e27084c699d318e4671d1690609068e0d180ce99bf1e947ed4cd98202116266bc2d70609333e13082389997024c0488cbe9993455431c4cc78eaa33063d28638997f15142d644c78842131a398c26122490786032873122020784882800b03d932f600d81d6996f13bc26c4cb380b20772658d11d0e550d961b2815100f907360c881cc995b184c0ee4cab8aa216ca653c0d307a6010c0514ca399423e8c1bf8f9e99430dec1be8fa0993f3a5c2bd8e92993b145c64cc42b09a5325e316866c992304c408e4c89830a0a2408546e781aa081412981b50dcd321621584eb0a1e134a3ddc2290f75320e1d1808898ff00ec03e43cb8ab20f2a63dc1730cb51d3e317866a86470c9419186088a171d3c28547b58f6a0d5263cc40306e931de21184568eff1dfc3aa84c083d706c48c687f503d531d630981d898d714e40d64c658c5a14543374c5f80f6315685180a098a705bc32d4c4d83360472624d0690605311e26f86ee83df01ac0f74c43819a107261fc19d05e930ee27c865a986f052c29f8643096930ce2a885b88dff125c21186fe985f0c4c1b14c2b85aa0912150c7b506b10a76150829d0c11309e2a585b8984702ec0aa439d873a021a60fd0d51115307601881dc9833100c20e4c1582f205dc32d423d847a196a607c59703b12fc6018835697df11040794b7da27242ec0aa47af8f5e1ac25a0c02303ad2c360b98afb82ea196a564c28505e91b9e11580370dcd26a61638fee934f06ec0ef49a586320dd24aec04f218d255e316866a91a70664468c0df0239222e0bf80dd227120be38e864e837b075c0de85b8901b0c641c483588ff340cc2b347f78ae20d623e1c75109811efe1f580aa8f7b0c641ac46e7842e1b9c03c47bb849606cc89182168f73193c3dbc71d06091ed618f831d0c111ec631685150cd51ebe86a9138827704ec8a747a78ed214aa3cfd11d013d1bc606986f1013d1b5e36b903902251e7631a82ac85470a8c2fd82aa8f3743fc1b24799806e027a0a9c08d02a5160e0378582800b019c002447188e211ca2c3c3210b0d1e5627f91888f27024c65647918126303a33cc0670cf11e3e04690ce8f1b01bc843478b80d2435a3c2c08d1b111e06129911680fb018403e407980c201e203dc06100f501fe030807e8acb18342b245678c1a159a0f5c06503d5028e04680a2842f024410b4155811e05521b3c06706cd0d960338364813f023404f43b181260ec21b1c06706c50dae033836a86d3019c1b441f180ca07c20f6c06503d9044e0318112821f018c087410b80c6042a1d7c093075d028604680a08893183c22444478c1e111a222c60f08890ece04983b28c77182c31d463f8c1618fa221c60f088515a630685688ac318342b045638c1a) (ReplayFast.packedGroup 6 0x3b141ef8ec91d9e0fd418b825b0af61cfc2d085a5044a3ad2629cc53027e4562629c377230a031c037919f1ad63ef41bd841d1f6a0fa4629519fa342467c0f4848908fa0404462519f86ee46140f487ef0912467a8d0c377230a047c2459159233f35ac7fa515986ee46140f484b50c2a3fd23fbc025002e1fda0f0d14f22b100360f0800d06d5452e037806d22963d8a8a3c571228d3a5632d81731d294676309865aa33713bc8c84e9581423a528ccc6190cc1465e1dd85b2a32b052c0d64c4f989e0eba83ec2dd20f9464e18b83aea16b05fc85a51918186008484451898c5a45e28c2c0c7018601a4323864b0a4a1aaa8c1c06900d6376c0bf81611bd10d9612d8e308027030c08f81ac8007004c0018364867700f403d833b0e461a42461c5c31185460626f908ca2e31a3c85c8362996332c40505153a2a63cac1038f5ca2a7080c7bbc2051e7d38fe1598644901701bc03680691c120aae79482071eb507a615581e91016189c8bc884890af01bc03584749017167441f847d10a507a68a991710566047c155859d03d1200610082031c4107a60368069002e008c2cb81dd03d2382c795803b10ae3d747bb820701aa09448c3807883d3005c01186270b2e07742c981e91002080c8c1480180d237f4102918083d301bc400880b03d238fc8c291891f4538fe03780691c7e15ec71e5189802e008c0ee806f01aa46147a88857231a461e8c58274a30b200c012801706f615ec7e7917906b1460e03680691c16005c01185971c4207741008dfca303005c011859703ba3cfa8b8d17122a137166e281231ba945fe6ec81231b913a6e036806b00d245fc6eb81271d3545fe0368069024a048c6e34edb80da01ac0348def024a3b6a8bcc06f00d6108c23a51718556031c037806b0b3a10743138ff908e9454e85e82aba2a60aac08f917122ea45e236bc6d703e145f60108017020d45e606380c30a4a45de325861122bd45d6061917385a606b28b8c0690d56128c155811f0c223fd606181ad05a63c060638ecd9fea10723e6ce2f1e02048476642ab894645c4320864322a611ec036806b004a005c25384990fce1fc43ec87df0c3e139429587631fbe199416b82ab0faa165c3e687eb06b2079419a8f60a2e3129c2c987eca2d70c0c3e5c71d0f95458e27e8354a2bf13c432d51538946129c312861120b219ac230915305d645428acc06d00d2380c7ac82071e49454e063841d0046191c010915305063fdc3045153818a030c17a5151818606b28a7c20504063cda8a5c06f00d238a48a4c2051f29451e00b802303b944ee036806b05d60a8a0f0c24d03c1001600281eca26f0c4c1bc8362a26b06c4899c25b03d934866908106a24b012c043439d80a20e72891d03706e944861f3911b86360f0a88cc0db02a9445e317866c8eb709440699104899b1334844473f8762174c3ad873ea22710b41948608a21f338c31f440f893a407c20747098aa217842ef8cab0b6a0ea410784c10e120b22885c70f0eea169a883c14f0595215e42b81cf0ff5440e03681f90052033a87fc7a30ee2158287dc62b0cd543e62e283d8a1ef108c87ac6350c11436e2e090daa1e7013404350f1866a439e2a28560a1cb18bc175866ea1c310ac2698d8d08f1436e1998560a1b3109429c853f09aa05746bc4567831e3f5221dc5e30876159a86bc3bb07e1433e2a185c10ac20f643a28776a19b152c865c2190b690f76387874307b9430e31a846ea157137c28184c09fff0b5405482429867026c04c8c329f7f3ee4718837b1f7d3ea67018f6106f63d8a7c2c7790dc208227c0cf531eca16947b542c59e4e06f60d582c5037a21aa73cc62b0cd9235e272860f04fa0b8485548bf8ee61c1243fc22f1cf106f60de80c10daa42f445f887f0839230e0e78568917f128c85e48bb89e2135a43fc4fd0742026c04a802b0032165c1ac83f08fc313f420e45e9893e42f2162c1bd0fc2205c162882f034e06ac45f887f04fa1874305809b01321fa424388bb09ba13f427888b1119a10842f488d704220eac7c245e98136026461385b911aa150419b85e911831d3422148bb85a6220e04a80270032025c083817a858b205c3f082c5105f13ec1698f80858b0b1426e84e509be220c45d42c58a4e069c162847f105d0b1604d8099058a16fc2e188c3184e2302417c82f1f0f1da4299423d8b8a08f2417c60b0f561cb47ed882e9f03185432d4823813602644114445888a14b2411c5c10b7a208c6138828848b025400c8099005207741224f7d8952115a793c2d1112d3a0e30e863a9cdb18c405b4d6989e635a20dec1bd1e39395e30582e11fc5224e11682291d0521ee736822b1e7120de2a285628fc302fc05e809b0c8e0bfc03a42c58c161f8443d88bf22aa3ffa11ec09b013216fc2e18892837b06f405f809b012a006404c80290c220ad486381f705a60c2c03a88370ffe08f40eb8817058a073c42d8c2710ca084432d84fd09e2211c42883ab1cfa08bc7be42c581320b1211ec30b05a6026411e42c59cae3e041628f271bee081479c4f819e623b741448f228b5708442d54f118136025c2768f809e1f139c3774e57812a026404b8e571e1e08ac7884f81884a136278ec1a70579238e04a80990489231e00c802903ad22de01b80788e0f1dd438348b58e1e1d7c2b048b38032))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc4058b4184063cf2470c01716811b2e0378069001a1b2c71448bd812206d433b46cb80de01a43658e3d187a1a941bb80c7029622f4462d1751d9922f603780690d9638f40a586430dcf06ac16046cb86ee1b2c21a8025002e01bc03484411c720d541e6806b1bbe048c06c84fd0dce36fc01f88bd1bd605fc89c86b9223a02840698e1e917b01a40378c3d0d4a1d6e0b0865a8dcf0ddc012801707d60d52365c0ef0d9601a4037806b1bbe048c373875b1b7d1ebe27d8d3e8eb701a40378c3d0d4a2c32373c06900de01ac6ef80d9232237ac0bf87af01e51b2e23d806f00d635e423b84ff0a1e07a435ac8bd09122312079c03f01e5113635a86ca82a7009400b84f31dad0516301845c801b23848d28153028a00341bb86e709fe1132388c4f90d5f108c22e400d801a054c470806f00da01ac034805f025e30c46e58e291c06376c71383fb030e0c4c7df8e190af60dac39986af182a36f2357c08d049a034c35746e789fe01bc0358710801b469429f800702a6469447084ff06ee0034226c0c7083a030c0a581ad205a11347fc84ad89fa1172006c00d000e46941bb806f1d8e359c09f8ff488a308bc051425b8f5218fa006c00d028b14fc8d2400d801a047c1bd800702a6469423d88e109fe0ddc0a2844d0dcd051608f800706ee35947fa400d84b60dec47083fb02a646941bb806f00da01a402f84ad030e05147b08fbf1f2615ec06a8205001a00020a2c377234a0dec23d8451028a1284373445191c20ddc8d2837b04b613fc20c847b0dce001c226ced900de01ac32184b5089a114423c90550c6a0aea373c0071d5112b6003806b1df23a7c0a2864300d632bc20c84b508a2392212dc37b02a646941bb80c704b612b4250841c84b7001c23d8ec50dce14fc12d44ada34a0ddc0638ed30839054e8d28377004a005c25683550936005c1bb8025095a46940a9864306aa112c47084ff00de01ac23c8635057912b60a991a50042005c76784ac8aef1c7418144ada34a14fc034857711c212b40a983771f7a0cb48d2847b04b61d6a404c57103b51d6e03483fb00d6370c40483df07d6061c6e78db300d201b46e3805f1ba6372484d91010eb5314e16a919c901302340498db307ce373a403c2111fad14ee344863e895b054c8d28377100e14ec03780690d4a3ef432d8025002e10641aa84ad0956314a403c37700de054c7de91a511c2031c035841d07d20f7c7648ea11daa061c1fb8807093601bc03486a51d61201e03780c7083a3b241f58e470c8601a40378dcd011a01ac750806d1d5e017c25a811f00023afa0a9c3771f7a23840378069004a005c097916323560d541ef81531d8e201c0b3865a900f01bc8a58fbb09fe3c6426b84bd100d054e03491a51da2054c1bb8025002e46ac1ac832d234a11ec3fb8e430b2e0784402880f101218fc2728eac9c8712848be415386ee009400b91ab06aa0fac1e688e100da01ac02f8e9d1d56390c0c3803701a21fdc751820302a63aea8d5c069025e0ddc7de91a50a7e126c7fa4ed19da2372a8b1c377004a005c8d2844f22c546a630385fb08f1469e1be83791c4d469647091a389fe407a000c0d5040a09343b58e970d1e000403c50b7818e031401286d1216e01d28d0cd9906fe3612794cfbd1b1539d68cf80d500de01b47948e75007608bc3c290a300f1467e102880aa32b083c7eb51858f82418276bc4f506a923864708ed722b314e480f436186f2387a0a9c24d036208bc0a980a306c21a7c13681eca29b108c6ce4fbd804a005c30a861306b13ed68a686749db3008400b8615020d3b5e29f88e09da712548be4ed1827e114c8be4ec988a63b22767c453028a041a764c14522f93b0627c8c7691c323844294ead8f461d242244dd18cf61e82470c0690a4e23840f491851d823ab46e58dd102960ddc063841d00d2305c25a84f91d613ab62938eac9d83149c0f480c7018601bc035847b091211f44628477231214947568d789d6b15142dd85629d5b23840f48eb500d214c43b387a50d8604ac756813d027e38b2756cfdd0fdd3a9e30185f708e9392632d8c5385a60b02470cead11c20ddc0f48c53028a12d42288615230a3ac2470cea706fa39244704ebd8a861582470cea706fa0dec7568c5303d201b40118ec911c23af47e78ec10ae232ca764c06d004616346598ec1a2a6203a75ec37d06f60ddc8c280c700da15ec68f8f73083a0fa432d813d22e93a9e75681e91d6a07a4037806d1eea3a9c7d14eb98c6245e275bd17507d2196a75ac48908fa122c46281010fdd3ac68ba865a9d5b0ddc0f480c71d5a1074758847b091211f44628eb389f234fa758c06d00de3abc75f8ea7840a3a9a756cc5306ee46141bd837d1d531b9c12d4ea7901e392631f8e458f561da4298482781864652373c025002e185430983591925096e063841d0dce01b47568ed30af6096c1fe83cd018a008c4138ed1062e1cfc2d085a5044a3ada413c06d1d5a3af410280d51da6096c1e680c500460f841f1865b1c8a0b5410e8eb70456445489387848dcf0f7c1f583e90cb6209c3738ed71c83052c8ba46e7818a008c16a821d22ea047c0a58ec11c923b643738eb8904f01b47548e4105aa01b47598eb1018a008c10e85b71d4e08ac2d2882698a70ddc06380c500de01b40118c531d8e3aac20e837b079a) (ReplayFast.packedGroup 6 0xbec3a782f48edb102426785248eb7039c07a47398aae0ee42d946cf89ee3fea35ac01f06363482149c0df052632421cfc051073e021a2bcc5c10ac1087e30d854321fe18ea0f5c54303c3374431d41538fce01bc035847f0fde11dc27f81e8814715ec899400d818e01b4035806906ee00340f581530af2028c0f0837d00720dec7768f071b8e395477a80d1040a087c20e83cd1e1a15ec8a38ee508a2449c89a421f80d6028c0a981eb001a07841be91a30a723c2a0f0c06b00d203bc6f083791bba45640f040a380d601a40a98579014607ac1bb853f0d6a087c60d88c4843f0ddc063841d06ee0dec27e821f00d601a42bc865a8d6b14fc72080a2843f01ac7de8cae83a31a7c36781d082a71ad410f8153001a028c29f80ef06ee190c35784b48d9713ec22e46b5814642dc0a98377104e028a2eac4e10842110a2e9c7a303cf138421081e68a6341ec33043ed9fc214ca186c0d91fda0c321d7c5f10bd611e21b2c1d70ae50d7e27e83f0861b1ae489c421f82a6052c05141e78e92110a0a9d159234607ac0f3821f02a60df405181e90a621db438e830d06ee0df41bd8f29000e3c02186c30d112a0b5441590ef101d087e46c91a303d1079e429800d02a604840f5837b06fa036403681e719423dcc7e7835f049a0ff42bd868f21aa1ce461b8c89230a17520f3c1eb02a60df431f87ab0ed20ddc063841d001a03bc1f48d3f00da1fdc8a9880509ca14ca0f0c377018e030c037806b004a005c23b81e106aa35e48c4852482a700340a980ef22b20ddc063841d03c301bc03584771d6613fc0f486b508fa120c46c415386ee031c006815322b210741e6806901b213f40f08dc1007e079c35c911d0142034c71041e780d23114354913902fe1d6c6f641e180d231143548c7a82a701a462286a901460ddc061811f02a645640d64153861a06ac78040b98bf202c630382ac8147003403480a3016202e409081231c5902e605881eb00d601a46ed837d1dfd02c6051811f00d204bc0f5837700d602e46ed8ca906f602c477c40b9801a028c09080691862028c08f812f06ee14fc7fa40b1818e14fc75b841c814701a405881eb0172469c7168377018e14fc20e81eb00d201bc05c80b11f7e0ff470c806d1c060d940068e27008e30c4097805f079a054c6de808d0146034c1f0865b230644420a9c3ed18f5028e0f58069016238ac1fa8093079a003405c8e27008e0c4c0358ddb01b201b47018c31025e017c04e80a307e219641b28dbf1c3237a4069817f22b902e6006806900d602c46ed80d9186204bc0f58377017236f401f8153079a0f7c1f48e2b07ea0c5c05186b903c205fc3ad8de8814701b40348e03018a017c01186e3223a22f41d88e110b42087c11380a301a638620f0c0b100d200340358dc91bb5054e00680ef06ee031c0128017101502e6063801707d6107484e81530cb502c605880d501a207ac1bd8069025e0ddc7c98dc71d0102c600680b103d60dec03680b91ec20d7c7c940b9801a00e40588079228e0782058c6cb0d2244743478739001a00e40f5837d00d204bc1bb80c7018a01b403580231b8e02c47748eff1ca214fc20e83cd07be3c0c0518efd1de60ff42bd82510ba6169411385a1043e3bc2058c3771f7a1a3c86a800d007207ac034812f018e03643f0853f083a0f7c1f4865b2272043c05880b902fe079c0b08f1a83cf0f34347871f21721a44036805f062e0ebc1b58677096e079c8c88f128fc301a4097800d01de0ddc03587e09b93036489c4c37830e44e2365c1eb06f601b47b086970dea1a3c39c90c9018a01bc03480231f7e3e4c1fe857b04a2081413a91150ba6089c84b8f8283d700341bb80c700de01b403580690d4a1b2c01c81eb1ace3d8c77d8121186e14fc20e83cd1f2a03541af8691223a13f432d80a102e63a3261bc00d00d601bc0f58d6700d21a9407783770fc305348ac8ff483d71b2c00680ef06ee031c0358025002e1f8461b81eb2046202c03780690d4a371c74280d100da3d6c1e68dc90d2246348a38f3c9b93034401c8fec83d730dc1bb87e1001a1b2c03780690d4a371c0f54ac987be400c404cd7906a907ae404837701de031c012801703d6202e20e8d6906a907ae0f59147101507ae1e680d90242035401c806f018a030c03c868f0d22435488e91471cea093464480a11d1e39bc1858ac903d5202606a803900de01a4352837700da01ac00b80231dd63c24102812700f21a4434b911d0dea371c7298dc9079a028c113822f10123b8a6e4c06b00de01b4775824d004a005c1ab857104ea08bc7714dc79f7a005c0ba865b07d6427261bc37700de01a435287e1104f3ef446247e18d961f8400646af89f61aba3f0c06f186e209c18687e0918b031c0a5853f118930de1bb8615186e46823f0c06f00d21a941bb80c70cb6404c3f04827807201bc03486a506ee01b40358827194603548d08dc91e123dd409080d906be1a3c34890d5223a3734809853902c23f446e38f209b9b01bc03486a5018e10741e684fd1d29372606a803900de01a43528377018e01b4035812706fe3c147b880d906be1a3c34890d5223a372420e83cd09fa196c05081731d213726037806b1e0a01a435290130a7205847e58f1f1b8f060c89c48278a7e209a6e1c2dd230936fe8cd865a9b670fb432d480ba33e)) (q (ReplayFast.packedGroup 6 0x2aa7cacf9507e147b62718a06a3d71ecc3a88fe4a3d30d348f3c31b078928ee51d85bd0b7e283a51dca3b0b8a2f128f2c48d0912418c49a51e389160fb25e1cbc30b7a16fc5064bc3947217145e151e189f60404257845ea3bf28842e28baca2d745ac33151d189f6457621191d08973418474a87a11fbe12e48ae51dd8376075a8edc31b0791476630d90b2a3af170439651d58c3217043a251d38b86087a5d5c4e709be2eaa8e8c49908ad473e8e784e309be2eda8e7cbeb09ce2eba8e6c6330aaa18228e5ca7f09c62a62095c077025547263058e52a38f471c59184e31675471e26f84e7164147165d984e317d1470e7f48638a383073c4b551bf89da109422b8d790636016c1ab49eb8b7627aa8dec4af08b146ee16f8f1b0a520c143e5906ea3732fec2738bbea36f13b421291b580ba016422e51b385be46128d8c26b20012f365e684e3174142a62e3907b2152421a8d7cbd109c62e9a8d6c5bd0b762e7a8d5c401078d469e50884df1425469630d9156a347414468951a1865a414e2dd905321cd467e2e187289ceb0cd473a519b866a3784460c8c10eed464681990e6a31b13842748a7ca30707dc2c5517d88fa0cd42214bb189c213a45d851758ee61c628b1c05d06b134be697907aa2bb171c30f8660a2b3108485d5155866e35d28a9c1cf1fd539d673a874b0885452e0e58feaa28f13842728a989753138427484e517512fb627084e517d944ce23f8afc93d716fc4f5512789d20f6a88fc62905620a9288ac5430c363faa888c5bb0b7e2712885cc1b12f143fe23f8aa6a1ef1c7487750bb8c1e42ea878c42b21bf18d408b8472a1b32b042e38ab8a1af18c41b7846ea04b409453350cfa1be2732864caad0b8e2a9a85bc3651fe939d63af90e6904f186c31d47458c16455a1edc3370b7a183c39686ef1cea1d143b983db045a209a84dc70f0eea41ea84cc14f09a9425e2c9859d171128262dd8a0886cb00c400f8364a0f7151c2e385a6977716fc2de89bc945f1bbc3b98578941728bc2e185c1141528be51785c5177528262df85bd14110d96194831b06c941162b9859906a940be0068876a04b171c53050238b7a16ec5d94d779aea35da7fdd03707893fd620083c49b03170410f4d438b7a350a224cd8108913bae7758abe9fdb0c8420383c49fc725d44bd89770b8e421a7f0c5bb0e51078621081e09fa340cc2b14e638a8a16ec8854e59811a023c7348e630b1e023c046885f215a15ec72c45498a923f2e31886089f7f13e41ef840108ae109c21286849b7f36fc23b4f838c8e3e0a7dec09b1fb2115c22c831b01fa00ca7ddc92f16fe123c4a1492f891212344974f95881a1a12660ccc10a593e0e31686089efb00bc3424d0589f20d3c6824f5b85a236523c4c7890ee6439a794c60b0c1a2aca790c2d91d5122ae00688aa915300344544f1f801a223278dc2df1d513c66065811c9e1b00b40178225019a1a12776c0c901963bb2785c6ab0d6e197c2834f09805e007c0834f078d5240b40974f05a02242240bd4cbf8b7632fa67fc47f19fe18fa781c62105be198a780c19f019d3bf63098ffc99ff1eac3b48cfe9df718c42374ef58c62162a0f0c5470c360782779c74d0eed3bc6315858a9ddb089401886849d433a843e34eeb85be293a697c6191a5e1e22772c7a30c7d3b8e31384a308dd350e2a38d429db3047423c4d3394b6296452e8a6514ce108485586191a653b5e21786089dab18943354ed388f211bc08a84b48e8f1084263874708853b4621781191a9d3b3e6ba87a29d9b046421780ec9d9301740ee47638ea21d8a763c01f03b93afe2f5865a9d770dbc44a4eb7804603141124eb1819206b23e0c7c10c7116be2a385c70b5d3abe06280329d5b34642214ea999c63f6a750c7a520c13a7e305860f15293a5639487a320c120fe006883e9d2311f423f8b8c9d1f18647f54e8d837e097c1124e858c4a19ba73ac5bb0a8a350a72ac6191991394e8aa863e9ca3407c0674e498c3218745294e47857235aa721c47d08fe29da720c47f090224526f6c63103891cfe1fc873e9b5f123488748938c4236ba43dc89310f537ae19990ce904f16ec41340f381b603ca228c04108a137862dd90f09bbf13bc86b4ddd89e643626e9c61521ed34761fe90988f2b137c68e479382121e523c8c3f90f2519e61fa879084af095c33c478f806e1e3a6e0c60b1fc5336e26f9024852313cc7be41c183820a4266ac14919051db60cb876c99a316ec8224cc585be41ba3c2c0d10f09330e04786490c96024c66a904919a2024466291431986336c2fe85f51b81009632480c500d6009432580c70d0a01b488f8074899b065c26648238b8a208a6e8c04b0109373e15a90b08d93097c3644dcd892e31da6e3c031078937062bd858b10bd36fe86184be994312a46504d21839e1ff2650c4251b39324617591169913129423b4c1b839e170c6d24b41839e170c1058da513131dc436d48d9805a006c0ee4291852207ea462c1b703f5000e06a80028feb1fd403c48bd8c0e0aa21b3c30b205d001618983668007000c00248958c5a10ac28c846e905714646784827866e4112405c4f308b1201619b833513111e7e01b879e899b03ac26647f7884a13523f3c555006514c630c85308f3f03443cf807889a303ac268908885570aac1028b408fc3) (q (ReplayFast.packedGroup 6 0x4b861408032a59b101420e52af801a200a5c2c4051709490e9218929091a2da2921c48708fe24b2000c065000147a6273852a96ab2d549578b5687bb30341ee8be68fb302a43ec92431b060c6c27d91e907921024212815f09a9490e16a8dd10c264b3492192dfa0264b76160812ea5b7186431c87a11fbe41f296cc4e70a65490e92192cd0c263ac416a84fb0152196c20e8075019610143f052d785c22b424a6c48b1299490e96687d900ae02a416a861306aa00c411f9243044a404c1308074a487015c054835500620b5411f8eb104492e16861811d08ed24ce5c2893324862f52966c2d5047e1f6402b80a9259a0334112803120c60d5296ad0251d4229925aacb5716562d2c5aa860b09ce16f466452cda0c64b32969c5bd16454b3e09b856705454b363ec805701520b5430983550062089413080752026107290fc531230a0b84890cacf0b8e2b32812d02514c50f762de860f07b9433627284e7174d22862de921e8fb30b5430986491a5643348098d830fb2418c95c488d840e080470147d99b06025489092cd11564b3c00688a9114222343ec92d185ba36ba967d0631b054b3621284fb11cb033c0ab819109a9237646488e508fe2372965c635085e0a0430452c989f63f6401980fd08b1482e0bd819f21112e1e9648b87241548ce08b90df08ee10b41ba520595562a8428192329aa72a2454b833114f1174e31f8aa30ba62a5a580cd5309692bde5808af69637481458d8b3708fa2d22902d205090611fc58b52c997322f9c23e8c02970f120c23f8b86a58f2d5c58e848316714b1616e82c8a5873d648a78e18a583016c08352bf85c22b1a95ec11b1a9d2cfe59f850316914aee07180e50c114ae606581aca56f063c17d52b589e2134a959c42d06553eb61708faca09b09f40f2904ca4674acc95a8ea114ee2a54543923315414ad653c8aa3151248cc54b52b3955614c455652b194ba295452d8a5714b2140c91952af8c362d4a956c06b01860bec1515209886613528d7c63b20c248228ccc2e1147d3a86750919897632ec48d752ab8c321834829843d1d29492e83188fe927b29d4247924a91e324f4241848711e124f64fb848f11e924c649e8483090e24c249ecb6f091e24f2954c3352321313623a8c4d08dd4a9e52a92a58a8a436a94aca9f252a2a12951ca8909c62a8a40cc00d10314a7e107929ea54308bc3cf529f875216b294ec2c105454a6e16082a88b4f15142d352998be6196a2bbc26b0aed4a5e2ca8a82a52b138c6645293865a087a946c33725194a4628a90faa51f073c81a525589ee365211bd255046d36463e58662979f12cc6c84baf975e13842718ba4975f2f3c2748baea51b0cd45b1528b8666230a944c337066a2d6a346c4ff0d194a1e27d8458a50b182c74a52838a0614b2940c5470b5149fe2df8e94a0bb0d0482e4f19a46e3c628f5c4e323d51f9e31886090aa7154c3f3527d8c3a454a93ac60d24e949ee48990631525454e2a285bb22a549e64df906311d91f0630c87c0a4ef096c2b152758b8639524cac4e5132949962dd9264a4e711ec69f5271892e34fa937c6eb0e2d28e62e185bb147149b6246863ea4d73bcc2ea52698e3e1a6a12dc75f04b5499e290866a8f131e2492b4837906e18fa50bc5c30b76285a932c639106f3fa441b5263866e0cd45ae47c38f861dba5f6c0ef24c12f5e5f68bd697a3139426f8bd08ecf1dcc3b35261893234fa92fc26b04650f6e1d583daa4bb13948d3525b820212c422c52598b8e27b292bc5450b5149563768778a4a7139426f8bcaa4a3139426f8a8aa49f073c473524d83ca15fa925d063122539d619a8a68941711f473a4a099412282a924c3370baa3bcc2b4524788e611d42058524a48b014c083524389162dc2920c0cb083948fe2428a6ea47b0b5c82c523b885a3e0a91cc60b1ca943de87b864ea46f10241e344b9897234ba91ac57d0e5541d623e9074a4670cc423e90670ba948c602b817aa45f13fc76a522d866242ea849c05d21260d52915c4fd1b2948a627384e514f5489e39487c50cc1489639487c50ccd488e20483c4a443139c74a521b8f521d842bf51dfa3be395290bca291d292ea65d49216a0eb1084198921b0baa0eac3a491fd20e9487e21083ab243b11f490dc33108860f643a1874a95d713fc87d49db95d617142de89da95d72bac2df89d29a3334642ea5219866217528fbd1f70b8a16f450b51f7974616fc5014bbb977647dc4e4479d822e1e727f2c4211fc9485e90b84e709be2e6a90bcb9d09c62f220f3c1e723bd48562ef90baa3bf477c2de85bf140928a651485bd0b7e281a514cbb50b8a28a2909c50313cd2e165c28932a42311fc241848712593ab62f385e11d59483e30e861b15e54836824846e970b12042428b84a4172f5c2448b7296032c0423e8ae0a01f12fc8074beb89ca13845f55205a40a2cba904c61b1575481e13583029c87390c53b8aab08fa2a52721d2071c861224535520794de120c546520589122c4a59dcaef09062b6a4a2c4e5127f138459d4933928a24cc23e893ea1932aa45568aab219214c2901c00d0fb11d1e2708746a403137c5e751ff891224128fecabf0a062a7a8fdc48f14dd47e62048ed4a3ef171454251f589ce137c53e51f3817a06b28f8c097012a05ea78cd049078e3c6423c51ef803a) (ReplayFast.packedGroup 6 0x13ec27b83eca1a708441644e578c162e1c97a921699cb4be420e4c5b80a202122edc30320021c5c2ed8ce518b61c0c11682c8959f2b3c72b82dd24fd3c167c88e89045e3d0211dc26b0419022e0d582d30602035c309823b09f6196c324864b1e0a089c12390c1048607540e9807522860894786808507524124776840121fa092435b90890d02141c363852507fa330c8a2808b21a53c1630982d309f6196c3258649034e02242868681010601d42008e5186ca1a12041c673010608ac33a423b85a6035c309823b1ca2196c324864b2586430412180751dda3c340d38f04a58719240d384b512ba1aa4340850d258608ac33a91df8372088a728c23b05a6035c27884fd034e068425a83ed03a6090c62182251e4e086497c85251ca10fb627e84f109ba4bec7218e9f25be477c5e183ed1555477e68987ab0ed2477a97dcd2b01da4be62008d2a81cf064c073811c832b06548444cbd805a32f211dc2d301ae184c123823b0cb6069c25a80890d5214342e692c3045e1a0290fc31b0065477e2998a29247141d618d87b788020f0a11dc1a709fa13c426e80d705a6091c74f921f1a5608ec123921f1a563a7c3db8247243e34ac74f92f920ea344c3d5876923be14b297cca2924722aaa97bc3c3081211da96fce9f0f6d49fe74f927f1d3e4b7c83acbc320e94bd623f91f71d291ede51d8e530f6d41d654a8a87154241d453b52dfa30a477e28191dea5af00740189044a4ff4484555521fa3560d942a59037208a0f0c00e9213819a087281bc54b0b6903b61b283c281af03b430982d3206e13ec32d864b0c9217f406b8d35235601d46e8830b025d40de07680d702ea40da8fec261044908ee5c392c3047624ca890ca291ca942be97489caa06f0b4c6e886130cb617f409785731b0640927dac649065e3ed206bc0ed1ba205d406b4d538e92354c97740d7a2ca015416986130cb61924325812f0cea035c0eb80a923564096185807481af3fec284830b01ad3fee018802d0c96422485780cb1fc71b4403a4fc3864e0f0a3dfc60b1b8247f48e58aa914fe16f472a40ed8f7e03b427d842302da1172232c46509a92cee59d848917e53f0640c92af240e3c7a510ce2d1f3208147b340ed81da184c6e881a902e64b7a50fca210b8e287a7d7d0610f421eb47ef871d1da3481c7f14eb788160dd2076c0ed0c2613f41f18eb71c8637440c78173035a3b4432d4ed3a3fa2aaa768c12f02961aa275bc07518f5303616c8b0e81db303402a80ed01552b3e5c38ace9caf2ea49584c63a42627a2606c7bf0ae605d42fe861318f52b3e5e88a3b23922b02352d0610b571eb438e92f08a2f272c9038978865725ec13589cc84af13c4830921f0f4613fc38192b509aa0ea40a78257129e448212bd0610f461e1c72b89db159e16ac4e7423ba4fe24c2076c7bf0b1a3744309822705aa02a419580ed202619242fe864b0ae60f2411d86a700ea19d434086b705ee318c1258c790b4a0a1431e86a5036a095c369821681db03b42a5854f0656029c05480950a2e0f747fd4bf585722fd228bc0ed0ada0cac076854b0a9e17dc30182d50b1a08fc0538095044a3adc06480cd006614941ba8ed287bb13c41ee40ed9c861efc2b9823b0b6a074c19582d50b1a184c28b85d318f203b25facfab1f82197c7e145d38c96457a1eec43302b23ebc91184d881db029c05482d5175202541ee92b101da10bc7fd40ed812a174c454803301da4b3476840ed85ee0ae416e80ed1f55174e0ba80951b8613fc32d85f5004a2fd21eecba9013a0f7228bc7bf0ae608ec2da81d30656029c054858d013a145c7f6837508164b8c2e945178a2e30327d7c4f1256a13541e28159206d145e2788601012a3ebc28b851b078a056c0ac8ffb907e00ca7d7c5fb0c0e4b8c7698ffa981b02745d483dd256217ec3038095181a22a401992cd1da530362fd86071b8613fc41f8bf59da600ca195c2d51ba2184c1959013025e06a4160432b9c8602a460c86130f7e16342a68573047616d40ba82d50656192c32d48e585ee231413288e482af055c26a47b794f22fd45448be718062284606432b885a02740548ba907ba4ac419583c7019a032c17d92d705720b743db8fae8a63409429852f38e2e4bc616e8304a5af36341e384091601174e5d483dd2562174c3dbd2d720c2370c3d6865f0f6d4b5e86c8abca3fb47f428192058b8e2a722e9cdc124090f765448d530ba60f72664c00d111a200a5f9cad715b611fc5704b019602430a5ebc633255a182208ac2dd25ad03e601c807a81db12d408a80f902be03b22eccb8717a22f5c2ec85df17e62f9c2108bf497e718fc66487a30b7e1d245f285d517e54bbe54b85d51545478e27391e2a5db1c748a7c2dd240d25f617082dd12f922364468df5229e3c92975c42525692f5e5e88bd7181a4bac5f34bd78c1618fc97687a297a32f445eb52ed8e92110c39485bf17c9424616e9090a5d716fc85d52e984222af2973cea11b864092864c60b0c7e1e8c86490cd0e51119623084650375078630581e0a5c327ec23f89f6a4b34964298521f9b86487a956c27f25c11f6603680c525591efe3ec87bea0f33b4483c8dd28f7f015c3df4dc185ba370292ccdc324b227ba972ca2d147a28dc51d90cd23b14b8e21592b4a58723c4499488d911a4b0a3ecc5710fb1)))) (q (q (ReplayFast.packedGroup 6 0xcae12b8239065642dc64240838d02020c286432b8116095c1958e9f175e2f0c532864f0e3a2b3a195c257047242dc64286190c162eec72a9295231a2f3425c8a8a84af08e420c825715820cec04592fb04ae152c1958a670c7e1eb438e8f111156184c1a18351139a25ec90382d91d0e294a19dc2390832095c56089cd1d3e2a242e28e5309d22a5a12bc2390832095a195cbf50ae5095e12b82391bba4bea12bc54b04720cac2b9841904720fb404580ed04ae1764543833b1529176683087ad0e3a17642ed82dd240e25b44b4833112d5176e52c8a57066229522ecc9bf137a0cc44dd42579d3e095c74f89cb14ca2a54543897905ba171427491b0865708e420c832a86cb17544f3432b865a08e41f6808b01ae424c97d8e9f04ae272c5328a95150e25e416e85c509d209ac2ed42579a261eb438e825706560d9416e920712da13a44b5446584520c0a1b2cd130f5a1c7472a85c5229e25aa195c32b14b213a452b432b967e395212bcd130f461d2438189b9137e26f42748ead0886107c699850f213108e62c6808b04ae22ac11c83ed01ae1764195871507e2026c1b284011f2a109422e8d0501fa119238acac11476182c5448e5309ce2ab22ecc2390a960cac2b98ce50472152c667832b84ae08e4196834d15820cac5448aad0c1617142738e52865728f44b18a010c7e1ea439a838300ee492a12bc58d04720fb404580d70656095c1a683f101360d942008f95084a117468280fd020202141608465004601b40eb8cc888cb184c019854f0ae63a1c8ef88e484af0cac045825714ca0b7456787151fbe2ae455e90d9210d095e1958a1f04ae0b747d7425787da119411c808b06562544212845d020a03f4788864b1a261eb438e85d9146a0d947f692230066095c2a79078946b4bac27f92d4943f0fb4232823901160cac4a8842508ba041407e8f111a261eb438e85d90c26496427f92eb06ca00cc2a78e8704ae0b74867495192a239ec30591c71469254650f8c6324b1119619582390116035c23289cb14ca175c331c56b0ae23c441a883430c263b5a2ebcbc3239e0b7456787170e2a1ca47ef85d70cc63b4c332446584720cb4195808b08ca254497584ff25cd25464a88a1f1cf7344c3d6871d0f423f7c608c2dd1da1287e305925905ba304450f850323da44824a8cd130f521cd430591c712a228d672a85178b8a16fc59444658116344c3d6871d04720cb41d492f10f521cd43d18a3512a10cae11c854b1cf6152c11c8ccf08ca08e40458d2b115229941a88343065a152c30983a9013641d41958aab05ba2a1c28b84e70e2e1d0487c4ed791520b748318e8705820bdc782432b8c92258493f832a88cb152c11c84651cf734d4672c5b522c2108c68244658a9608e42328ccf8ae603b45fad1b721f903b6695903701da06e490944658116035c1f6823908ca2fd468987ad0e3a0b74903897112d6182c2e2922097eb0cb406b808b07da08e42328d130f4628d41d48d2a967f171452b4a3594ba1d0452b84e721f11196689854b0c92184c59f8573137228d497d8425236e117422b81d702ce119251ac5b5041e45840828a34967f344c3d48735065a254416e89c3086a36bc93c4a358f461c0c0bd814f1ab525464f08951070601dc83188ee93bb18c476b432b946a277482686f90e063f5c10785b484730cac560832b0472022c2c689cb1d3e2a545328aab09ca2ae48488abc95a3139454a433b866229da11cc32b158216342a586490656022c1f686130aba33941e68d2b1b1a0eec1da8e7b0ae2196c86885b5215a08e466780c90a4a06b44e5833b24662fd23cec79d1f8d0cee08f88a9205a4b3c43d8ad105ba3e447d38e2504de0c4c1bd833a95a32cfc7d68ad09cf733942a583df0ae521fe7bc887f1e5d2b3e16e851690f73e947db865f1f71176678f82dd1f8114c643d8f7b1cf608bc79845018136487a195c32b07da184c31f87a30e922b3c29885d90c963cd432d81610a013cd6195858d0c7e1e8c29887870752345a4d0c4e513413a1e325927e9ce339c47bf8e87045a3cfa73fc4ff0a5917661f680d71cfe0fc419685d9219939fe1f680d706ca3e5419692ee97eb0bdc5fa4e719ce208a41178e7e9ce339c41158f349a670b7416545318d4a2b3c045858d06560fb406b8d331f6a4b8c27f85309f6b022c195858d0a6213fc2c68d8d01ae022c1f68acf1a6618fc3d1842b19e2053c58090449a6718fc3d187491a660ea41f8832d14b2175452d4b558d0201d47da85cc959f022c2c6832b159e2d548418a3b25864322841cb5501160cac56792df011616345aa832b159e4b0c96a4b5581160cac567863f0b1a0d948a28b5525ca1eb438e87ab0ed243bc84189b2a28b488c7e69144a19f30447d790cf13913f362d5863e865734ac045863f0f5a1c747e6832aa19b286c2ea8a229f9b3f3404583bb075218fc3d6871d25e234ca7e6cfcd06ca34aa841d0cd0a650cae533832b060d3f367e6841ca08b1c0c4a78a3e9f9f06e42da4fcd819a152c2da9083208a007410e4d1795762afc4e685470422345a3cecfcd0cbe3f3a152c2a50f3a0b0297ac2d914a54b7e6e192c389fe4b8a93fd2ad21e948260ac9208a1eb10ac87a521782b6135a1e2c365078945168a2842b256a3fb458051458856095a567cba9159d43f68b085b487db) (ReplayFast.packedGroup 6 0x223e06a807c90eb1da473f47d78b8242ca3eac62710a621d4433848d08fe32743eb862d0fa91f5e44790630fad1f56429887510ce123423f847b0c6a407c27f8899236621e483187d49133237483187f08f9733143e592f090eb21d4313886690ef01bc035887719121f5243ac875193a226441f4ce984fa441a44cc4ff018601bc0358c8903592226273872890eb327431a862d111221d44498898911318d4316861719d20b6416e88889b470ff40d880a29b3b0ea42d94cd989f633626cbc2110b59354e27d810123791fae6c087ea9a9709f41454d33829e253a672c4fb20a9333e244905120fd3326272847f19813276063862d0186332480f8c9d0a49332631686310c6a189c06280c300da20cc437885d107e129417f82e10ff60af46d44c9d85a617ac012915e98c718b4037806b0856318a63bc49722f1318e28c84789823380c2bd8e28981b368c2c04bf5873611725e6c4a3203d2f0e13e82d905152ebe2dd87710f0e36945cccb3b03962e16107823e96af05142b9435f81520d7a2d3c5bb0b4d2cfe27d925a967716ec92b4b018c8e467257bc5bb21cd114606984508cc713ac3314acf89e248223cdc4ed1b2d191631482b30c891ad619386b483d718340f540a38af61e6c0514a3b811e42d251ac60d233d11263078448943f1834394496389c61bba4a8cd6b0cb519162598644929b016c1aa493d99c618ea498c2ef05da033a472cecb1c5a048477f48a98a0641ba452c051010d1fa62da86c90b151f6e04a809b07e1175e08c84751d6e11ca195c6071a95095e8fa91ca81db13c407641e789c2456205fc0bf1d5d07560ea8489091a1f6a0eac7e9091e22920e9c7a303ce47da076d2b509b232740cb80ce81af2cec57b408b84ae03b416a808b01ae184c195824703aa23940e990130352021c09741d381ae022c07682d504ae0cac472824703a6075427d861310f622a43ec85d68d8b1b1409448e589f60b04080814b08bd22a641f80ed01ae0b54195824703a6022c15c825710f6075427d86130baf3f6422e810121e6175a43dc4fb23e204048f942578b1a095a19dd0c100e9095e07682d50116035c12b82c10676091c0ea8087025e3bf23dfc4fd23390cee0458257058203b416a80d70c260cec12381d5010e175e097865a87db40441dec17b0317062c844433b81da0b5406b84f70bb2074c2eb84f707da34ac1de841c84af035c04580ed0676176412b84fd05aa184c12180a506560d7c32d864b025e44ac786920a8677035c07682d50352091c12181b90bae184c07682d51aae035c07682d5048e090c0dc8099067622a427b85d704324be478047b7981a2d5a19dc33b09fa03b416a86130f6e1064052865b1c863c1a12bc4fd05aa095a25cc3c700e90cee07680d705aa091c0e9833b03520b542eb433b81da0b5412b84b909ee03b416a80d70f6e074c19d8d2b0bad0cee27884f7067603b40e982d501ae36342eb808b09ba13c427b92b11d3e035c2a585b507da083c18d842d077a490429290611a122c043d1887b0e06390c7eb82dd1caa290c1eb8e888a9f153c96b47b781da035c2ecc2d5048d12e627b8e430116137427884f7067612e495882b909ee13c431a842d022e17643df8dc28bb313dc2788d2b1b1a100423c92410a49175e1218c43044912e604584dd09e213dc06b80ed05aa091c95882b90ada045c16a824703a6075432886131b8613fc96584f7224640b423b43ed89e21edc695433b970e354c772432b81da0b5406b8571048d08e654685d5153103b62c680ed083208e4560861301da0fb4498808b04724bec2ec423981da106404582390656184c07683ed08f612e40b78d3e8657022c19580ed04720fb4963833b216e321451d860b17621ca438b81a9060e23c4135897a8677184c32488e525f50cae076841901da08e423d83ed0116184c19584b9067605bc6bc433b811608e419592fb0d4a0cea28bc211046512e680985d70bfe367219dc33b0a2e182c5308a5b097224f2195c0ed07da0cac30989318c962396809871582c2198e2878cf0865703b411c92fb065606a449885bf0c163a542edd18d1516138c53d432b835223c2076c23908f60fb4076832b170e0d342ed845f18062e64080894c865703b4045823908f60fb406b866311520cac1a683f108be115c04d8fbf020a180c7ec8fcf1a69198e23d88e5069a31da076c23901da2e1c56085dba3ca2ab2076c23908f60fb407685db1b2e390a2edc0ed011608e406b85db14ca272c3318e428bb71c54076808b047211ec1f688e5084a35e408085db02ba13622edc35106861094788864b1b1a488c2b585db09a923963528b1a8e2b03b469583bf0839176e3b6901f08e241e4073432b9c8608e2076c08b047211ec1f685db01da31dc19540ed8a9603b42b945db811608e497d832b047211ec1f6842320c634fc07e823908f61074065900d1709175e2ff845918b644ac097432b96362ea472b85d684af184c6ab42398b1a08e420c823904ae0cac51d90b71582321430592a31ca517665e185d88657022c11c8257216e0cac5e18c850bb3299416e8aa115722a1c55e83ab21510cae045823904ae42dc19585d9190a344c3d6871d0f423f7c608860b0a2e395452d84e314ad176668987ad0e3a496427f92eb25e20cee30589ed13ce27bc4f185bd0971)) (q (ReplayFast.packedGroup 6 0x8144474327826e44ba004c259001109b606a8fce83e31b043998368801f16d4193400b86460dd2004c18500c60a24004910521ba09b400781f08013002400586d698b70e2c62d4fb587be3ed23c0c20104521e0279cc4cf209124e693380ce926724cc9219211091e122449c4f3191f23cb62e289369c9f170c2e08a0e91e717044794e4b890e12345e94b0b85ba2cc2566cacd05b22c2a5a7cb0905b22d3a565c2dd05c22b2a4f9c2dd1599273e72589cf05c227ca725c2dd05b2277a48dc7b705b2249a3dbd1df1235045608a87b6947b3f6c58445818a861602515ca3d145a11fc50d451b8a36055a4f8c9f1045a08a472749f19c9608ac76f48f593ca27a423f89f0849f23d4515415789e2055a125c24b1e5a093c798424b8496095479c51eda3da35aa088c613022148362c5859ea41303dc6b551f7803e0dd263eccfb01ee31f28fac3ff0ed547ce30882c11ac9317e01e8c5e9c8f184472351ed81ee322a640cd1f01ee320264ac0f7192947ae62280f7182d479e30882b91861479629f84b4a2c3015c8b0453d8a7a10728efc2dd12310d962e1833506c9383e2928e0f019d473e2208379125140b657c82d91671132660d896887cb0f94264902c83bf0d6401881dea36700740188358a31f16f48f54fcb88463f2a412c0990b76170c4148b531049415e00c802903ba3b0a298c2dd0a6123567ed90571fad211e428884709be106442a48cf8832233446a84df119d233627c834d0fb522c627b8392915f233445884df115d233627184e71199211e42884e3108d3b0e04a80991855202e254880a9cc70d246e64e0f8c96030405e809b012e485a6ddc60d1cc536e60908ec29b6b36e47078db5045236ea707c22b045a37ca298c095013214c26f8c09b013216e26dccdb91be208bc707515f806200bc141513589f60b4c580414589f20d340a28d349e17470c57b43938c8e196a040c2d501523ffc7fe839321820324066830f0a4a020478550a385aa02a40ac8033231e3ffa613c0990136309a7e0c51912ad364616e8d9125e11fd619b8af68f0b186c4884373a1461e120f5ca95066e2a1a07bc1eb01ee11ec2f585f1071e11d20f5c6111f8246ca087c0d9021d03de0f5811f026a04cc618803906e644d407b80d51a8103de0f58135026630c401c811f00f61a442be80f686e730c430986110c2a0ddc1be837f0b3e359c6b287f506e62034729805d111944d60f581351f8211046b286110c2a0e5c7214fc1835207aa60ec971154a073c4e144c380ba30741ac443f8d161e0a21bcfc100f507ae59e81ea873f073c4df42c38c2a2a320f5c61103d6049c61882c10586121c246861503562a32161c1270c221854161915f15290b0e30886150586110454a42c38c2206ac1608d65073e30c20f5c1eb0c2224520f5c47b0c26184430a89091c82243c4868437087e120c3d88905122e44d430c84ff0a1e242c2ca891120c246140f587a30ea60b0c26151358bd617c41c7846e82a305446e147f38fe615820f6c24d03d91fd62ba91610b12015c02e8d731a1a3184675913501a21fd28e5c1851b9146462a188b49a6316ec8c84c0b8bde16d43088d311a2a361c6c28d930b4a15ec605493d8c3a24f242bc51310ae17ac2f88e57019d46f630891b38c2a390a8cfcbdb1d222fe28c3c483230d46365bf8e9116d5461e2448bd2a2c3184c30a87bca2bf18442408aaa8a2717ac2f88191031a11ca207c513081d215e2f585f110ad237602388dca2b3188c9264b85970a3f5a8a2c61505aa417a895c1cf1d690c9e19384cb0d0935d66ba8764853718242c5908105352fc600e8bf08537098c14d81f6a127424c69f512189f20d3422b51078c5a148c337488585c218746a5888520c135de19884e90b8235da87ec409195543e62158fc29a9707946a550e78ca608fc5aa50d9836e32ca867c423219b18d408b8474a193185432584ed0cb542de32c82429d5b13ec75650b5809602aa7f1cfe3063601d2691c4231a451f0e27084210a8a0cdc2bc83ab0f8542a66f08483238542666b484f3092a424e02d8456a08f0b8413e82c896a715442da40d3845e034c8234acd96a60b8456650918c4607945e150719fae0b6483840a386f20c4c0da83fd0145420e0e78ab283a3292c0e789b68083010411781d108a13f3e01d8fcea0f30df479e507580560d5a822c1c5043940b6204911aa03f07143664fcf840e01e27e0c6950e7612427dcc03700f53ed620091e69f5f0ea42694f7b80363dea7d6c27d05953dfe02e80330686077a72dc091011e396a7bdc02f06ad3cd616a92549e3f066c80241bf837e097c0fb4cb7877632da783c4eb0a221352782c4ed10553b5e06a918700f9077e02e81de9da7183485985dd1fa13b4630d85c70cc10ca630184d509b20ca49114ecb8c5a19ac28c88f788120f0a47acecb11ee11fc47a4a2b943228ac24088fc9d9712342438a129d5f19246ca4ead9fb2115a74ac4010b651f263b087c89d0f0f042694b998a8a1d7c3ba8b990ac5085610a920c9cff01742804e7b8a324b8a001c24d0005395e0e6840308dd394e2c4900a9c5b061c6e44e2987f644da6eec09904be033a6e1c3f5062e0d8a62fc37f07a6317a0e3c221043a071c2d946b380721aca64ec3090cb52376189837908820ce23fbc4ed0fed22667b382891f55) (q (ReplayFast.packedGroup 6 0x13540b786de89ab1c6c2cb8ab10c1a1c3c3af872910ca2a4c3ce8abf0c8e164c8a284d5156d1e7638b808125e2298a38dc8651526127c2cb8ab10f3a2aa40408a630c9a170c4e482d5228a45dc3238a9f157e0b74281871a90cb167453a859715621e74308849f1552139419a88650b86272416a8ffd22ee191c54f8abf0baa140c83348658b2e2ac42ce8a75066a127c55484e50c1a1e7438790bb0ebe178c2b0475b8c4e14644158e850eb64382431c4b11c7d1e7624f8aa90b3a29d4245847d24f51bee3118d4a89ab4c044e44081810213fc16986fb093e2aa44318865221225dc55e8e55157e140c54f864b08564b8c27884d5233a2ac481989c90ec62a4c8e185c1150a02a47ff83b72146091c20b801d00ba29d4112833504c2069c25a879ca3871bec91c5033a33a2ac493a8abe9cab218c432931492ef0204169886310ca4c5424f8aa9157e140c98340818df6442404089c91caa2af44bb90330b3a29d42e181cf206a0cb419a91d115253956884808113920b4c37d860b2386476455885c31caa42cc55f861d1922293a8ecc63701164c442c691d9156d470e884808113921bec2ca8599156e2ac430d930ea213127c554910914ea16748e18abc810321944319315093e2afc16986fb262e2af4308859d22ee29d404091bf15094c5e55f86fb093e468c55453158c5a499c989d3130616325a989c2d312620c3a988c9c91776170c27e8b0115614c3e2e190b2a61b1474335530b89f63732947c2eb061d442624f8aa90912122c9868abc8ccb13fc55f86190cc9432616990c8a09b0b546ca4e45884a354a37dc2d30dbf127c55484e509be2a4c8648a9e8ccb2afc36f8e45157a165c55889770cca0b5c37d904d05ba298a826c59d14ea127c55490770562126497f8a931392139419a85c3251d1bee55f82e1149d199655f86df156e391455e85971562150c4bb859d14ea184433287c50f8e1dc437d8c1b21b62724542930b2212244c6e792c314c641345275109893e047c7fe80750a0e1db48848086a61718447fe80a92181391655b849f155239148e1c47f091a49ea722c49f1552391483f46df893e2aa443188650b2a164c2c68a75157a25dc55884891a261e8c3d487ab0ee21b7c3b491e9150a4c4c32684e509be2a4c54f9063122601dc98881e326160cb48e188c303964c3a989c48923454c4610581cb039e4c3e4e4835d85aa0d72986cdcf122507260fa81c8a617108c68284ad0f3603f423185531de945562749154a45b13a4916530986de18c4211846ea433120c90c53038a864562255d10f14c5127e24f8957095606a448951bf8b2e164c5588cf9156d12ae25581ab14c540ce2cb8ab089574c0c2554cf98c1a150c2e0903321b512ae55b9309157a13dc55b859708322a1420d8a75093e2ac430685430b82436c3af870f09c613a454f8a9319f212ac8df5309957e1064542841b14ea18dc2478d130f46022c3b88ab1260b150c86d530388364c149815307a2ee2a7a982cabf05ba29d4247910ea607164c55e5301983625da6cfc6151b3d2f3e2cc8ab08faf0bc488b449f979e106c20c8a85093e2af42878515153e2afc271861901161f5c5584bcf883629d424f8abd091e120c93d449f8bd21674313849f0b2e2f3c54984f308320a4a5e7c597156225dc2ce8a750a1e2a7c21084e1066a2f3c4898077090a110c3a5873507052f3e27f86270a2a2afc2c98ab70b2e2ac42a18645179e293c5318cc50f8a1dc49218419150935de2418d76934f46dc4d352ff85a20c3a0efc05d03bd034e10080d2a5fb051c04449ef8b76170c4f740ed81da0efc28d80cea5f718343078b6aa5f315442aa8224a5df16640454edd89f2115a726c53f083927c676e89f11c990c8e8af8322a5cf11d406f8c4c854f0a9c1548263111d07fe13181fea5cb126483b431f8a86490a149c4231a7e115c02d8357005e0c7c18d831908de11d40cd813101ea047414980751ba541a6834828aa5bf18743a250f18a3243c2910cc970b6a0b5c91052d784fa1e5a96ac519259f10ac69352cb8a8216d25f5cbeb0c0632da963c48d1a254a062e39280a5870acc85852a989f2457290bc5bb2551262e2049216900b20144c589929ddf016c78483589dbb02744f88edd045e3bba95ac09d045621fa958ca69131b0cdc535498b93162014198898c900b20144c552a3845e08ac7914fef83323fba58ec2d905c22c7294ac38f183149fe1e88682a4f3036c359501d87ee40728adc05922b510fe6a5843f22b11c1e2d48707059130262e085bd18111d8e16890c8816f129405b452d8a5a1d8c26051c3a38615a239cc0310e72088a92dc62b0c4a167a92cc3bb0b6d495e23f90b28287050c87941db805a006c0ed4237846e158a92ac19d1cf1493627c8d94975b17042dd8baca4972a6c4b789c118362a72921c3370af148ce1a784aca443083c164521f8f621864551521786361a12909c40107c60f1a74ec1972111239647292131d3a049c6ed5213824a048c6e55211884a18646bc845d08f60cb47855201884644828efc49b1a7d2df606e8b7c9a5b0844823494f929e0b840a78d2d0f813f3e16f920697d70eec2dc4bd586821b2a48dcbeb24022f523dbc7b705c2246a0a8c0570a0101f60a8807c911f42040fc4325871e363463c83250b651b5e2a5857286d3) (ReplayFast.packedGroup 6 0x12bc2cd885d02da057440c87d9107201b4034805f001a38046f28db71db609c4134808f02fe0be434d876b0a721f72006c107095e166c42e815d002601a406282011bce0034142828906ce386a006c0dd02fe01a40378e1f001a044c36087331a3a388a062c107095e166c42e801302ba2064062883900de01a46fd8df31bc609c4134808f02fe03742ce82bf050a43741fd85391bfd21763ec84af00d601a474d886510ba08046e24865824e04941018e9890bb01ac034917e8b37008c06280170b36077240cc10722a1031608380c3035a03140838013004a3cd4160480f8fb212bc036880f024a3cfc1018f5c901f01b40358edf04063b9a062c819018a1f640358069004623844078173043a36d4738812513e1203e27b8013020e00946ca82c08fb31f64083859d2405166e2cd87d88fd712dc1e147dd80de01b40348e0d07f638223ecc1070582004a257c4af101e1674957446585b211947eb44af802618dc1608107820e004c1598867095e186c41f810700de01ac6448d4b09fe06a44298cc9109112be257885c8fa301b403482070402382a259c5bd0e8912be2ca883e820f041c41f44ab810245f442e4445815a01ea086c5c10955041e0868012804317042a18a2e802720fc25980130042041c3f787df088a13cc25486ff229a3ae473187dd065a1fac3f644458026008408387df107e0f5624b8b4e820f041c0108848820f20fc257810122d10086259886700261f4401081a910a5008600987d1107e11fc272806f00d61294644916909fe03bc2224013907e01ac0348021002e047c08384350025041e08f883f00d601a4010801707aa004e08388e5093a004a1eac3d5107e125c8c443d58966219c41c8865023e20fc06280c300da01ac0d684a90fb20a1417e83d511323bfa1eac0c501861f6414282fd00d220e403683d5024a38941448e028fb31f644194865823e01b403580690042005c08388c911ca186423d86391e361eb443c871d19ae0a8a401c06f00da01ac4328d4e8967200c25987d8914f3d247a2480390720314061859d09660bf4817859310060b7c4554803801a01b44538da9100540be2ce902e8967405c31291bf096607a48e1c4ff0cd546fe2ce92030026189480b85370cd50d8670e83611c413d262bd8f48a327209c2a1921aa2fb01bc03685511de145ee1038e0aa2f3016c918516980d201ac0a651579e6e190c79f48638c52218a6c4c2f3220d169e6c485a6a2ab0b5411f4f978b4a3e5a28bc6ed0a2d399620390f892ff26fc4dd847d138519e61148e6a85ff19ac17f44cb811a024c7324433899610247e1443192fe19e219ec441008e0cf2129c433086200ca0f8c47708561492085c1f10215085e02a81dc836b06d41298216a27b1564813c21b0b6936e66dc8e249877185461d4eeb9dd6409a890c48308fe27ea88cd2851555443e4bd9109839e273287ac42b08e508de2e1826b039e08da603c1970812422c01786d0946302a47ca4a0d941a2ef42e28a30941b170c2e08a0c947328e451885bf180d43ae1dd8caaa19f44843018d34a0d341a418250c1a19e430491f8a8ca19f2414486847d1211312616c8c4921214306245848114d542963068d30a14712649005099875232aa380c2d90e023a12095c48b025541d6316831924ce0dd2228c45121d6443207dc42323be126c6a580fb0632115a839c61b1539419e95680330ab2374a819c60b1a61127e2e0849e9cab006483a453b8a7639527f7c50325b534fe23d8d3f12653f2e27f87ca9f7b45a48304fb9841e2d4a775ceb71d4d3b3e195826310c9203602e8571101902be04784bd07ee02ba45bc0d1116d3a1616c8fac96173f7c84342a78c0a0a9a2d8cb0b17b909662d8860884ab096412a8f52969f1f548bc4acb95962d3a081c2e120dd03ee07d81030065396e2e09154917b062445e40b78c6202da72ac4e522f938fe30a8fca8a2f16fc28b4c6b832231aa1eec02d07b91c5627b87149bd70fd48c949c9871a272214fc29f1fdd0c9e0c68326810743040414ddd8c923cd26bac0d11f71352e24d90ce8247048c7164d2380da37721d1c3a30285333e3169266979f023472d4abf884642620c9c19321492af62dd92aa87b713841ed4a0b89ca282a1eec01b07b92ade2e0924895630bb464b4aa989ca487254fc4fb1f79054e23d81529527192c87a4a8585a2091a53ac52724b91e262dd8788914313844504a6384fe4732527c4e71bd527262018e4c870b0e1460c444da2321134079497780b241ca3ccc22b0f31061603181852279244e02b831b07ce0d5a45ec25d22f521962fc88bc8d5b062432f86ac8ccb041407e855289ab098c0fe44ab89ce0cdc23f8d7483cf182c23f81e6893f182c37790b30ee6177486d41e788421cb40f3875924fe1302040c4d5157a127c5548865152611fc33282d7010212aa432c66505ae135455e849f1552020453190631b5e244a332c665157e18b426a8abd0c16127c5548e790cde2adc27f85190c362a7c26f8ccf14ea330423f8a930dfe455c54285c1179d19960408a6305ba020453184d5157a197488784d5157a19940408a63093e2aa423f848d1526244c6918a4f1dd624f23cec4e5242a495a38dcecf0c7d1b7e24c82930da9135626a859d14e9135626a8a85093e2aa427391be89ab219454984fd24c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a7a2b3c00d0acd19f60068fd4834700340d141cd801a0732067c00d019d00ce00680328c2f00347ec45ad8aae48ea2cdc3bb24b2465c0e385f7095d15e600682d309e2221c6ab85eb261a24c4336455f8a22255a06ecfc101b9041e28880c3020e19c42fc862f0b6a36c4783452da176177c859451789d20cdc08685dd0bbe23042bc44c99cb61d92138c48704e10b1e169922a81bb29ac163861101ba4bec3238ffd14e229b427089bb0b26170c53986ef0ee61322163ca6b14da145c16392fb1c8629c429685c3137514b653b84e10dde1cb43d2876920fe29bc5398aeb0a55145e06e84ab8c8e3ff42f5835d1ffe06e425584c1844a12be130866c8957003416a86471ffa225c7ff85ef0bd619b474a82190cfa19aa1eac5c30b7627f21e8c5510fd10b1e20c80dc853f0b4c144c4fd1d5d094e1638eb483cf4b5c2af85d481bb29a453580dd03ce0f4497d829f14da0cdc2e083d5131e094c56f82b120ee0bac23d92ff156e073c4fe42538842094c144429f89d22ddc5c584210756425c14f8c9115b90a7e2a3829e87a3003431288870cda3b5417681cc83cf079c53442f19836073c13582c78a2e1de2134c2610c8e071c134901e83cf079c535429f84fa188c917877e83cf037497d8a7103ce0a7c17c8b78853f0cdc2e084e907aa4644144c593171d094e2a1827d0c461fca0f3c33709d21894085866d1daa0674037826105ea094c0f38a6c84a70cdc2e08ebd14e5079e2108ed509fe1dbc3bb87510e9a13042ea83a908f6071c80b82b31bba4302037c5b700de16d206ec0dd16b200345ad84e116be226c5b1859f21f639e40ce810b16c216ec129861d15aa0bc466780ce8217003487d8e79033a2d4c87e8fd481bb4bec06e810b0b3e18ac87d8e7919220bb40f3828916ce2dec56c861d021a4a445ba4289801a0a2444f931485130b1c648862b05122b7c30e810d053d079e2a88cab21fa40540f383c2858f2e542a28421066e2bdc144876f0c2e18bc33d827d15c1042e97d8b7716d62e34271842102162e2c1d582c7171243ec64884ab09fe2b742608cdf0ea90b1e2108b8d0a8e186c64884ab15ba4b5c3b2410b96ee3244085862b0aa243ec6558e7911ee405417681e78062460a085cb89171a324456e861d04fa2dac255842125f641fc3d187030f2e150491040dd81ba2ddc5b38b7b0b824a243d88b7508fe1e7206ed2fb09c60f442e080dd02162dbc5b883ab0e5a1d648d28b6d21f613fc26085df0e89042e08590fb09fe17043e190fb09fe138c5ca81e7053f4a445c1410ba5f6108419b85c109c6042c1d585450f862bdc27f876f0ebe19ac3a8875d0c2e3f942d682c70dc9042e8c88b8e81bb0f442e084e325f603745b8864f0e1646945b690fb195639e45a984ff07520b5c1078ff10bce0b2206ec3d106a6191c19b84af0aea18ac2a890fb195639e45a988f7202a09a40ce8261005e3bc414d908905ea0a7c6c991f3195e3614666828507fa047c06e817f021512be1e892fb066e170427186ef0ee6490c75e85dd172204343d88b8087a3138c97d8b6b171a2c6421083d1171616f41d5918f1fe613fc87d8b890c36151c4d48d4287a32e3421084e309560f445c490fb195639e427f83a905ae13043848cc687a3138c30d83d1095d12ae74884aa87a31084271907f0f461c0c3a487530baa0f4426084ff0cd617dc31785b5232a2b72257d25709571ec45bf43d5a45e1f0a1e5c47f23910be619b84e91a610a268e187c284e3396c77242698bf210cc3354253a4ae1ec45ae41e98c361d120ebcb71251a2e320a9c00d04a63a1c01941078bee030a063c00d0795030e288866a81630cdc589406f8aae23da00bc20f206d004e1a08edc801b00340d58013002d01b6703857b1c7101ae1898da2802f005c3fd40698b82258a00bc83f00d601b403481070faa005c26e8853057a1fbc63b806f0fbe1f8c0a980b10fe2140c8d140b199220032036c069020e1f5400b84dd10a6003408f82bd18ee01bc4338849109a123421084fd108601b487284ff199214b430d83ab095501b606380c30a4a01b2037c4f1002d01a608387d5002e137442984f100de219c63b884900d220ca037c00d018e030c036913b0a4901a623f806880d7069c0064017802e041c1ea40238402309200bc00d034e041c4298377002e219c01187df0fe201ac27f850303d221dc3f1842b04d101ae30c8cc880472124083885310ce005c037806b03ae21bc30c8cc909fe140c0f4802310f901b6006806f00da01ac05841e9801a01bc036806b09fe02c640186351a9e0c2c05841d7820e214c2728867091a01a67ed80259f0e1eaa011c42b0faa11e200bc867001a069c1698107002e0c2c012885308fe13943168022804b0094036806b00d221e43179299055901a642987df091a3f6c3d587690c5a318c33788b909fe35ea00bc06d00d2005c44640238c7e19bc43a87aa802f005c01181e903ad09a6037806b08f218c444287ec83d300341688025002e008c656865a820f06ac006401383d213fc5e6883e801b004c0839167001903162758d5680bf13b46af400d8b360034257806900be37f43e88e2080bf017c2578205101d017e00684af00da3cac3e88f5c801b1f64257859b001a203c10282071db50036257859b00da01ac034800d1bb2375c1008dd4801b) (ReplayFast.packedGroup 6 0x12c02683bc99ff139467f40d3849a034a6a1c60d0ddd10fe311843e8d6b00bc35a46df8c4e1b7a3bfc4e524ad0306060877e81db10ac0764d31824e49e2467cf11119d19ce339901e8d67049c3594003840a000a505c5bb1415347672c8bce9a03201c47644298c6e10a2674c80f253e0d7a672d2e1224212245094cdfa152177c8cd4cc99fda28ba5d5cbab2389331e5d491c8928322bc8e4467b8906123c4a044398c16151482984390cf5300660084e517c92f765ee84e517f5262e03a9049131611e264ccaf109ca2bf263bc489091e243225dc27d100e084416784bb1659318e1148b3a97a7494c5e94521992e14843ce44a989524532615c4f316f126ae27289aa97e72a9c2728a9097af2f9459c880714352f3654184e915212e660ac866293df27bc59c4b9592e211fc4b64b91949211fc52242ff880a0bfa5c7c24d1dad255e2918956971b2a9423f8a8e960b187430d8b04959b408c5fb49f393e62b321c3c473070e11e25c5cb4309ca2cc25c4cbe1090e25225c1cbe108fe2ff25c0d0ff15212bce57f847f15e5250e725894296ff13ec8318b798c620dbc24b842325ce49c25bbc61320a924969148a8d09d229fa48cc92512312dd65df84e917b92bbe5ba8ae709d22bba5bac4e709ca2b925b7cb4b09ca2ce25b6c51b08562b3c76c4b6b805e10b46264b69960611fc57c49ef93de2792356c3ff0d5924964928d2d11dd27be6968b3493d727bc4f58b4c96cf11fc91c4a17942e28542df8bd896c71ec40454b019602022a5a8cb510b7e27b2432c61510c92d8610888d49277123c241893a94eb29742738a56943b29d48d384e114392d7e27d8e6296b7146427690e0969f146464c4b1d89ee41524d6d07b09fe3eba4cdc9ad09ca266a58cc08300e92c560ce852496270b7452e4aeba15a16d2570c5bd0101175e31a85d695bf1c246e94add8936480256cc63701152b5e20680ce95ab16f41d5909a9287250c23f893a95870cfc3a84ab78b822222275c4eb0cb52a7e85690a7047d223e195888e945f108c23c451b8856146a4ffc1c70b6d27f624b930893e31854304865108b1274630a864b084a18224d4c411019d269e6048bbe931f1b64615497789f6180c3328458842f08fc10b8242929f104c0674939a2220202498d0f3025d22e630c84df117124be55f849506ae4532472c42511c91fc632487f091cb185432589a691c30ba406748c986de352a3f3c42d0fcd230653584e114d9227e2148a76913712547d54843892a45320f3c42103cd206628790f48e0341b444544298e020b4c44d889f103211ec53788430202336421485ff1875210e246890490330b4c43e8d130f423f7c42182e114de22a440c8a6c9087344c3d18add15b6210c32587631876274456a84e71469210e56d861915b2210c45cc5031981227e44d8e431136227c43e8d130f423f7c1708a6f115229b42788d130f423f7c1708a6f115229b43d187030856253a455c5bb1731227e44d870101ba2b8c0d38bf31a261eac3b4861915b62b5c6648d7f09fe2b64278847199e210ac23892e2913706ac3804899841e08c2380ca410e0221f444c889b162e418c48e848d258e224c3d0850310322c5244dd063120a4b44537489994821c0443e8a551f9a11ec2118d69229a3f2c80747019482187406e83d510fa22643808b1b162e224c31c84ff0a061e8c58a870309e233a4678470191362da48c284ff0a061c045b3814f09e233c244dcfcd08fe29ba44cc87d14aa29ac0d48fcd090e2412238c4b501ce11dc23883711b1921f606e8a7890330b847ef913120de13fc40c8fac90ef140c8c04819829e1fda1eac3d5163a2b0a1eac2d905ba2b8a06ec0dd09f60f543238819058e189436f483f838a088a3adc60d11690f5640c80dd1132218c1ea84ed0daa164c3ad43d59032037444c87b114e221dc31286150daa164c24c8423113625a452a83d50c1a21f44dd883f21ed226e66786470cda0a3c14b8f830b5a160c753489981ba206436a8423167e0ada43ec9fb17020bc45c1426984d219b243cc26100dd206640c80dd0c2a191c67248399cf2167a40cc819107121de06e885d8c8e451241cc9050f62217441c80dc90df084459d484395b6137c56c48398c8e210c41c8f0502c230ea25dc4bb197d21763d8811f01ba191c8a2886f10ee21e442e85c313fe12344fd487990f2170c4f08f2113fd21e658c8f21171921de43792df14ed21be32380dd228a21bc53885c313c227444ff89fb10eb445c16b8dae90df21bc53b848d14dd21be8e48a7684d309a403748678ede1d7459d486588461f9a42ecb8d125e2dfa426c521019d10a627d8d7908b2117c214842703162132429c32d1a8d21368bc8356909327ec26f89f8908729bc41fc4df14d920e653784e714d120de41b808090670b54054920a9033418c06e480f85aa43b20ccc19908f1200e0dd8ec88ff7445453947ed999e1fb23f9c1cf183609ac07dc7790dc23f4a006c00d01f51fc600690668fdf00344bb4665801a1992076c00d01d9154e00685528fcf00343f347ed801a4c4a3f4c00d21d1054600681508fc7003473f47df801a24e23eec00d17ad1f660068d008fab003470747d1801a3dfa3e1c00d1d591e7600689308eff003472b4765801a3c02280c00d0a011d4600692c88e13003495646e5801a)) (q (ReplayFast.packedGroup 6 0x1e8c3c38703124646ec26f8bd71f82284425d8bca8b4712cc0f081450c3a418c0d488fb0956187431d87a11fbe2a3c5528ab508fe1dfc46a85a31e0523ee2dd863b0f461e1c3b884398a8a414c6bd8eb483c30514259843915ba23ec31b85990352022c58d858d1f8209f430e8927127e16fc5a881e113cd249e4f28b2f165a16fc26f92de887323ec4f5861d028a418c0d4863b04fa1d143d187a1171610e44f748fb8c6e23ec259892185aa247e27e8de491f712cc0a2861d20c606a431d87a311f62d0c67f8b3091f71e1c31b8da3082e2c6a2a3c5470b8e4562259c4b30352051228dcfed1df502c619980b08967247c259861d028a418c28d863b0f461c0c490892311f6201c5034923900e284a490c61d0c761e8c381847f1242201c501491f828a418c259891f1246249c24188fb0b322d72493c61d0c761e9431b860b173a16f44b1891d1791248e0a284b320c6247c244847f124216645ac49218b7a35e248fc9212046247a490c47f235a247e49292de8a3712cc0a290630c3a18ec48f87a308fe4b4c49044b39e42051483184b30a36187431c891f12421e8a259c14520c60b54259861d0c6e18e43d1827d123e166449085bd160213c42c68b2103c22c9a490c60b0e521dfc2748b22923f2cbc58f85bd09ce1d1248ec2d519d112ce48c861d123a2e2c2598b24923b18742dd8925216524668318144887b16ec21e905291ff2f4c92984e117d122be78888ae91f716f427492de91f338ac71885a51c2123be4df84e5138510f621e874491d3187431d87a30f0e1e844928da304fa2d8421c89be8f6f182c7f0441585be24f20a2c081082a24040a284870f6e105452247b7828a105424784fb0f6e398c52047b7828a13ec20a848f091a1edc421832d0f62292c829861914a51ede57e8adb0b762de46e6929315fd105647484150f6e18740a288ef0c761e8c3d087031fbe246447c880711e21ec447f8f030b8e164447d48f9828a1edc20a88e911de246430e863b0f461c0c3b8891d11f216fc96f843d15ee375247cc8f90f622af447f491d882a23a448449198c3a18ec3d187030c6e201c12748ef91d210540a2891f0f62249c3db90610f461c0c48c48e99ac605142438a59082b23a448e87b70c3a051423d86370c1613ec70d863b0f4a2d8c1a484150f36242c5dd8963120d23a648e87b711d2187431d87a30e063402474c91d0f6e23bc491927d11d124766b1891d028a123424787b70c3a24842798e6314a924864f48b170b7e13743a2491d8c3a248431d87a11fbe1e8c3b88145091e247442187b1065a2bdc5388ab518563c0c2e38aae923b24740a24921828a123452e861d0c761e8c3b88843065a2bdc52f491f923e11fc490491d891a247426e84f920464b7a72bc90908fe243270dc61d0c761e8c3b8847b121a1224211890508ae0d241968af7121d1ede3db8d6385b224f248ec48d0c3a18ec3d1877108f6108c22b832d15ee2a923dbc6370576051470d891d123e11fc49087b105ee1edc6b08d630d9d247631b82bb0c3a247430a885d0d9e0bdc3db8d62923b13ec4908489123a398c98591a11245386e0a2848714b20514246848f0c6e13ec70d8b1709f60b5420d8b009c3705142478637113e106c0a2848d14b92c5e7318b16874f0bdc6b14145828a0202148c20f208d05160a28901052205141d34d5f8b7e26da1d3ca3f0c7e1eb438e896521de26da148c2910c7e1eac3b481450c6e0afc1d38e1b1abe14cc5244d5f85aa1374577841716010a460a28291149618fc3d187870ee216ec2a2927715ee29140e5832d1cb6357a148c637057e051472b82d50522217452492d114a5395e0a28a3e99d313c46f241458c6e33a40a28de78b322d8a1d3c4f70c260b546f386cf074e2c02711c10501fa1f62510cc4303f905167908a2119d2187431c87a30e061bac0a281cb212a29744dc827d042234b42df82cf046a299c8e4877f029e15c404e84dd14ea29647828f94828b33a431b82bf0b1a05142cc808b096a3d1c4b38e231ece392e0fe851984c6325a0a2ca2119d218dc2cc808b0a32051469a810501fa23343ec45198a36472428c91c694433c8431b8ce91c360afc7258e57096a013c2c688c51442259a72bc59919d1392e16a86130b32022c3238e39961a091a711c2011f3138860f28a609c370b54707c4fb1bcb16645804b8f840a2e3a148c4f31b3e0a446f28d6c9c1b0dc42cf4e01840a3e426f2c39d025d378e16a8b8499d33c8467443a7874e04ba674c637057e33a452f4dd980ee0e0a674c61d0c721e8c3b88dd90f0e16ec2a28eb515ee072c1968ce91bca379c24e8de29bcf391c6b686ce9bcb2bdc196861d1bc64c2c52e8a57021a29626f1d2a714ad376652f8eb51baf259c0e789b88523367c2ff812f08ba0a448794b3b8422171c59d4cc989ca292228dc5bf0b7a278a28cc62d07ba146c73d8519023a332249fd0b30efe24fa589cb13155927be3c3870313ca27bc1088a35197e137425d83a9169d375640388f89b8b0ea473d484d8a4621326d1c5bb1b4536de198852c9b5303745b94da3a4ca15147858d7b83960cb46744d7989ce4b7a6afcce91485030606680c098bf034462f451788fe145a6a5c64b20b51e660688798801f102400743dd805e0f72265c08f09952f562138bd4809b006c32986510c96) (ReplayFast.packedGroup 6 0x74a36bc6370a2a0f1425a874f15b10f161f2851515b20efc30983c50dae15cc2a686050c06191c66781170b063bac6a7847b0f4f13fc5d4863f198e1eac3d38a288daf0f141f2851515b20efc309832d20ea074c3eb862f0c8e11ec8668ccf0c0e1b5c3da41d38c7e074c66346d780321d921e2cad907ca0efc317930d078a39ea1f2c3bf15b21b5c2a5862f0c8e184c3eb90370b6619ac1f2843318a6411228ac3bf0a2a3a6245bc7450c3622da4a0c0cd210924761558d011bf51f663018e230d950a9e30185fd054d175e21183430bae0d441a187d8916313ec00d8105077909fe7888940839309fc0e44889911225aa415d06323fe24321dfce7f0c6e0efc06b82d31c1d153e2739284877f0efc06b86370a9e20ac1188e9125dd20ae1df882b0b1a22c457789db15e50efe45883be905720ac06b8b730c263a648218175150920ae31b8b73123a152c2da82190dae3a1c41592ee923b18dc48e8b7396e6035c5dd82d30c6e383a5ddcb73116218745dd89250e892dce74c8b730dad3a6631b92ee9bcb23544b342cf84fa0b3a458c63711620b4c06b86d725de041c6f24b5789f615cc7118b5681db0b540768219047d3a465588224877f1b5c1df8de49163184c45892ee9cff18dc2a586d71cfe4bba743c2d30dae184c2e98de49cff16cc18d8eca9cc7120c2214e5994fe122453448b794e61224553437386e622da70fc659048d20ae415831b1a55386e0cb80ce905720ac6954b739f82379249ac6350c1211d414b80748cf719ec5b984871269382685688009c0f15ac6e94de5a00634aa6eac4830ba936e624384c89b4717042e189d292a717042e189529af7186483087450f4635e451a85c112a535e64ad85c51325358e80a8caa9abf12044cf46d385ae445a2adc0290056156a33fc67f0da606d26a1c13908f134061558e090402387a67fc9a90b3d261e119926f240d219e4338eb48df31ca437c909090f318b443c8c969303261c4c089850a2e260a579caf3239121e65f488790cd533a620b859e981b188c0f28c0d1835332632381c5098132161768e7895e72bcc3a24c3f84020a2a5b6c1cf16a1008619b802096130bb417789a8838707ec0df81c30b690efe69583bf0b321072238c63109e22db41b78470946313f451844af895e2fa20ebcb0903ad1fe630687f897d32fa43364c2b88ce19aa0ffc1ff0cd90cbe197866c97d7065484481970ce1055e28f815697d330fc3354bbd9c9e2ef2415c8f7078619c406587e089b7136c4154bdf8bba2d422bfc5430afd2f267428bc91fad2bce30d861d15e52f5e3168fc104d309a4335428d84fa0b641464bd38b82193a5e5c5c10b86281a5e4c20f029e2faa5decbbf0b8a28ca5d2c60d23212e7e27f92ce973b13e46ab4b4f9b1a2d845a74b9181ce119c3fb4b7995960cd440e4b6385c20b74562473997c62f7c2e38be688934b7c3bf443b8e1e112485d875f087516e62ab87390b712d862ab85b296bb46348c3919e942b28542e085c314052c265ae8b6117b5285650a85c5173d208e96f8b08903b40b416e92be847b08f4411881c96c30cc419a8bbc96bb0ccc19a8ba496b3170c79644eb8c9613aa5a8c60d1fa12d3e1ba8d8d019a27fa2fdc5fb0c0e06740cc45b9877216e2598c8d312462c5423c492d9b723bda47cc8f91f0124ae49589350a0624b258bd049189a00bc10a49dd9e3200bc1e447e78c9215444ee87e7006523f66c68d2a91e323c450c848511f92bf6017835895e313ec27e835295d344fc31e4adf837e40da56ec05d06ad2b6e27c83f0957b13cc82041259ece049477449ef9c120de470349e796a640dc2cf49e58b6a16dc04d80c6900327944008f771bf927967ae917b1e55276602d835880f3093403c48f993b2081447c49d99ef23e5c7cd493f927e382a03cc0d5040a09e48c58078927f3dcc1bd8f748b4f169c75a492788f60dfc1be8ca3040e3d32491c0cd2251247e3069216912b183c387875f066a15842f190ba903318d4250811710311d3e73d8d8d1129145628a874e9233192c278919c8fb31f6456f48fb920e138c485482b969e20ac1db81590065146e5918337165d143e24492d9209e3f7206bc0d7010105162878c850856146a06bc1450352035a474c1cf03c309ac12940d781ae07840a290630b47332452244bb9af62bda06bc8e91232168c0f0863711f612ec4ec85bf23921d1406b861b0b222bca47dc91911d2078431b88fb123e47243a280d708fe1644907491f83c2357a47dc2d511d2168c31b891e91d324640f08b9103c2182c31f87a30e5216ec52545a383c2051447d85a303c2246449188e90b7a07843a2861b0b1a2bca491c1e1239216f452145a383c205142d188fba0c62bba474cae508fe2b9a3bfd13315e1168e0f085a30c6e182c48c86ef0f4a18ec8e4861b01ae165457945a38b7616f457444b38c761e946a141e78e92079a223c7710e9215842f1844683c30784040443d890613220f0c5a3028a12cc21e8add0c3a078431d87a30e0618dc0d4859901163f043bf87450b7e3394790477f900e28722d1c4b3087a12ee31b8920887b05140d4906303c2168c21e85bb0b7e285c512847f1e4110f60a281e10b4606a4831861d0c761e8c38192df09761dfc21e8807144910f630e843d11d112ee0a281a920c607842d1861d0c76))) (q (q (ReplayFast.packedGroup 6 0xa8a195d24f11d9046e08d81910656353a571c51f21c90d9624b8365069704141a586ca95b315442d9901507a12b4660184e517cd1d4619a8a7a88bf18342748020869f004c3a8834f020a117a561cad11555284e59b84e51691279e16a8b088aaf155c775485190aa137c42849b392121394486482b905612348fd40b78c6e390c05b8b80934326844d94945928a284a4ebcaad09ca2a5a10dc64915b1054e10d815293ab0bcc56b48b1a3c2354c1a58603204e185a449c0a711611f0e19a8333163d1d3e30085f32025006600c802b06b21f6a257c66d0cd6067456b43ed85f60caa1b2cac30f85079e0f3834501ae157405482d509fa192489e835d228a2c2446c81dd077a03fc1f641e7882e079c0448637068a0afc20c855d01ae10a44f3820f037e076463b888d1bca25920f3c4170832418c3a7834501ae157431b84170b3e15448cb81e724b612bc4f341e7868a105c2ae842908322b8c3d187491c92035c4a881e713aa28d44498aef06ca3c844eb4acf8bf2180c58141e797a2079a4bec97d12f528be10c8ffe87db0b541f64a13965a137c5974a11884a341465b8159018e465a4eaca1f12a3451c9288a8c82a713c456781529127284c4ea889305c2140c4ef8a108c573df4844434592a2185431584fd05a62e740d38c3b2192355c5b98ff91a0a28bc1a28087025e0c2c03a84011fc528be27e84ad02da12fc1f89007209228ba5cec9510c2a18ac1698b8d89fa0e4a5b6cfff16da0d7228ec51d21f52b8e830863f0c76187457147ef95c21fba4a8c1ab034e121c31584fd05a618dc5c6830b082e25425c6c6370dad254625a8d6d12a12dce2fa8ebe890f395c243848d15191a9e3538d9895c300c4763415197e23dec0a8462b8c6e157457080ed116618aa5b6c1b909812b8631b855d15c213ec5ac91450dae17fc0d58923083a0e5c1d0845695c32b8407681cb035622ac8308b698f461dc45adceb501012b862ae8b5b0c6e1b5c0d58ae10b3e0b4c89e84110ace085a5adc55d16b307640764b03895e16d2571cb0316d2122437f8ae29617170c5b64a2385a22c224efcb9f0f81079e31d87a30c6e18343a28a35143628ac4ef81e714452c266a585ef232d2bce6ce90aa95df0cd46ea4ae99b4a2c2c3b74ae1995610042ca841c90474a144114ad98aa21f7255ec5750b3d22d610792c490f33f0443c44b38c1612cc2ee88b4893f122424f4a299f7202024edd239221e3b4a4c6cbb30b8a289248ccae1150122ae5568a970a2e2a22429c5c30b8226f2419c55d123115562a18c0c839315540e444278c2a2e72007c603001d004e21380128ecb47c43b246ad89fa20ca057c183015d097612e86ac8feb13b490843e58c5a2d6a0a9c3e502a514ee23f853a8fbf108c6df46a786f6362a076c0ed1922074c07686370d4e3c9c315c6d705de0bb43ef8b090c56167a162c2c50fd91a9e0768583837a1fb2224c4492391153e1088866821b11ec42940ed81da04340e98ab512f62a240d58aad0a2e2a5c83184fb0c2a0b441188a851aae451474686d907572ba434043818c2a153a076c10d0b0641843d187710f52186416881ab01da020457b83ab1156171c4c68595070229ec8548a6887034a943fa8a6a81db04340d58f270c9245141c08a7b14fe11fc07688b914f90e0608685830c92451411881ab150a41843d587690f521cd43d187410ee218640d386d90d4e145c1c0896d121229ac246859507423822353ca8d1b7224321d5d0610f461e1c3b887a905a208c43b188ab041e171c65f83ab14fe29f454188b90b2a39621d5d2a5075629b42ca8a9c8b0704340e98a810b06185427d89db01022a143b19145034e1a9a4edc2d11aad1a9e36c8a9b23560eac353458383a62a0483087a90e6a2a3c0d58aa5171a22e454d897310b608c40d3890f0f6a29c407683bf1d1a0e842c147b5866237622a7c649157904360e9854f021a2ef44bd8a89221206ac55684e7088f2f7c3a2410d821a153c22381ab0b8641843d1860b0f6a13ec169861520c21e8c3b8912b0f4d264e83088f3946a1e8a223d0610f4a182c4de85c103563c3c4e143818b824c141c0410d8a9e074c086844720c21e8c4928a34888f04344798446931b2a0c19b8a9091e741843d187710b86073c4798c1b146a16545e6410da0c21e8c3b88619137a26fc2e081ab0219153e0e98ab503a627144c681ab1502153c552498d8b8a2a024a9c6370b3d0e06273848923d20ccc952850307b20ecc1c0410d821a0cdc60e8568888f145483087a30ee20b4c27b895312da25ac72d84e9066e1fd4223808101ee355a4a9c993133213a46bd4919866e0ccc6d448f38ee215a44798e7514f523ce945898c916f0cdc2b448898c9220ba3dac88912e11e9e6ab80808e9f18dc72146d785a63c7418745839a3e35541008cfa8a2b254c6bc43e5812e026c26b43c59e622d6447943bf85a6174a1a8c2d5123109fe3258f11084a1f720eac4e9090636da0e9c58d0b322b64323861303a60b5471c41d38a2a074c0ea85730fb222bc11e88b704fd07561df8ad903a6145432383c506a211ec0ea85d686a30d441a18ad90a2a0efc13f87090c8e381a1e2d06303a509fe11e827e83a70f9428a8ad9077e184c31b83c5126612d436b81d30ae6180c302854d0c8e333c2c187a72185074e31b8933065a) (ReplayFast.packedGroup 6 0xb5c38190d2933b3fe44a88ff711de465c83087a30f421e1c7ef8081101e2fca4ccc9510c9613745bb48ef958623bc492491b9f0a306a477c9510c960b1a415c9ab13311bc65fb84e517b106e64d784e5133902de4a889db123602dc49288ef01521f8c41582d3143a17cc2f58ad9055e3ffc1ae90bf1d1a06e40ee895d055a089401a824919d217bc77a859508d224cc68f8c4518e21bc46aa4ad981520b4c568d0bf061d28761df80b693b702dc4928a2311dd246e49288ef016e246c51189da923702dc49288ef0fc620ac48d834511fd276e49288ef016e13744ed90430bd62db24edc0b7124a23bc3f1882b13b62f741a28ad093b7276c05b834510562b0a4edc92511de1f8c4158977193218644ed89430c721e8c3819047041e3ffa4edc1a7016d268e552885189ca2a3a05bc0b7124912ae23d90f11d7624ca05bc82b158612ac47788510152079c05b89db1346494205bc951016e276e0e5835c816f193488a80b7090d268e31f8fe913451bc610286f0895720ac56188ef10a202a432689db128a12ac5b7861920c21e8c3b8878708722d1c1dd8ddf19560cb410f8b4493b723bc25589ac934719342b489a3106d26b63528aac816f10ac08b80b690a321443f18aa490a31394428497797b613945fc49318fae033a490c591011521ee3218fa290a31f8c547415385aa091c11f80a702a520ae308882b10a21374826864b12a121462e98a1c90570b5447748258c963652407c4dd0c9a26b4768480b9f7a453a3faca5909ca2972177c2ef220d1fbe09083728fc7165c49047dd9dda422a3d4c0a915091c1e2108a0a8973355c25c865a8d93188417088768d8f0b744c346b78ae20d4a357c59701b9188e311861f161d1aae26788f68d0b49a405046758c1a2cba225c44b06b1199630d91928a1b123c24386ff10f907de4bc90831395020e00f80310c9202140fb808300ea47f4873866515c1020e31e80650c96191c32483a90d8e484c286808d0d02020c35b912d0a0e15ec12e90070d5507de32586470c92450c0fd8fa103ee19d42ba850700ea1a0420080c901220ea48d5912d0d6e1b1c20c80670a4a097435546658ca619442cb8b008bff18dc2ff463185a6184c5c645ff9056390a2a9c19d0cf912b62e385bb15d10ee60e580ec876f0b8437d43ad85c21c1a14dc60d14e10a0e6f98f3d06fa3cfa140c59725dd096e16e8a5483db019c04983f52209034e0d880d3040207b20facdd714bd06fe8fb8086821b18946154101837e056431990630132157412d810101da0174570859506ad040608681010c6e0b040fa82d50c2a1b3c27585ff025e224c405808683eb06fc080810d03ea096c196885d01320a04325914502190a0631f87a30ee22bdc3d5876904ae12cc2e08bad176a4a0c5e2425b82021aba0fac4fb24e504360df855d0132282408081f504b61574040810d09ce138c60e86290fea030c887410d896604348e4425ba38226f20fac099037e157450481010b2a07d419685690ebe1ea412d882b0c7d096e0808d6883eb351c23d8836820305bc0df8159020218dc2ae809903ea0b0412d861520bd096e2ca893083eb041407688b315c20774332859503ea162c4978c1882b30d1406b4099837e185404c864b084a43247888d0501ae05643ee83b720b9056604c8f11037e432406b84251a0a154c3328159173d02662ba80990c0615047fb828112ee1994256832d037e11ec12d8af701010a0627d84190fb621ec19682d5104a21443ad4099837e13ec2ae8575084610641d6828320ba0a6c04c87db065a22cc40782808537341430a87dd03cd0a0e30a84230aea15740df83ad081a106404d8fb51f7e412434286cb08f600bc3f7835d0c2a06fc2ae829b1cf20a0a1d6c4171a0a021420683cd0d6e1a041dc83a91f6a0eb4342912d0d8e1a74286831107fa010c658836a877301d404180a903b22d52141c63f0f461dc404089391d6a276c31484df18390a064128851096506fe0df8633195619242ae828305020f048a28ad88503165414186330aa237c4655864909f6185431b842314c6182410d8281020a424c22e81510fc603b42ec86330c2a2d4c36483d10ce6418c234929c850715446f88cab0772108c30a8d05043506fe5a986490c2a108c1418ded020a03f45a981bf0aa237c4655803306423bd2141c5950aba079c30a86490aa2108c27d845d1ef62fc431882830c11314e7158e2f097a37a2001c57b0005303e0ec8599179706e43668c0f03b2325c045498d9796263245ac5e5116a4b2a1a3c34701152b562718ad49363357c4d84c0d86de18c49734bff8f461d4c57943e187c2196a5face171f1e0dec7c6498784d6261a5efc92717be0de470e4be7a572107257ec01b15f92f8e88983c297bf340479e4bd189aa41625ddcbf508b10fee7b183fb1ed1169e1d485a6976710b49598479081214921f6cecf07d92ea630886471ff9103e20780ce973f0a047664b9d884a192c30a91b723b92d262a59196966f183c5354b2f8c1e2a3a55bc60d156d268e1968dde933f2f8c2728bfe932f26c4272899e932b26544cb84e11345265626f8994965b0b548bb4b03a176178c3ad498585a24a3a4c1c98309ca2612447c55d183a139447781cf12d900362118a63001918a64b781cf138110ee306833508750a8e3148611111e)) (q (ReplayFast.packedGroup 6 0x13cc1a941bd8636202480a41ad804e3aac01f809f1aea03841e690150d5612dc0578f1283471a7c8718041804e3aac04f8469008105e67018f25013e3d6444692a082a3054401387af004e05e402b83e7063616641ad415187ce264416a839b1b06054424c844f1601060e1cd840107be39320bcc7af1b05050e1bb84071b1a009c1ef841d0b1a35a41a9413f82be39ca057c0271d56036c3478691017644740aa818303023da47af84090ace02ba09dc31b00a20e645644125896e400a072cc1f0d61014e714923517dd01067168ee8804f343c6868027008239cc02980c5008239cc01381771a1a343c7f340c58d9e02aa057cf530f323d62020c13b1c0601047b0802702ba3c4c33181a901a20184293809f0a7214fc8018f691ece3d9406080af097a3d8c12487e50806068a021cf6b04a23d62020c04301a20102021c027008614fc7b34043818a3ba40ae80e508f6010c013809f06fe038462f83cd1eca100429c84bf0c6a43e4331901508dd03960598e02818b009c021809f024a1cbc35080e501423d8c1e683d31eca405425b80c51e2605fc5be40c59fda40540138d0d02ce0312092c09f02f1039671485391ed103866ba80d118a9009e0138377013e038473983a51c063d64175878e81c334346878c14802342e486a8363002244e2020c13b1c05009e0728041027e009c7b081431c06038404f8d0d1a1e04947b181ad0d1e42e46178dc307e60fec7b2841d032245cc1f041ad813e06f2092c14311d6164c2cb888d15c231e2072c125008204fc0a180e1004e3ea42c98f0918f1038e1e683d32482310c3f48f6481c30104092901a8083049485e8e431ecd009e0138041024a406c25392c0804f009c7b18f6701c2380c071809f07d60f7c73980c11ec9038e0138f63024a027c4a6831b1eca03040d640e180b60212020c0271ec6049404f80df01c2412c7748f13111640e40208f67070a1a5404f837d1aea0e8a020c12515fa406c6868d0f0c4e15ac95d4027824a016c18c87bd008200a4013858d22450106020812500b61ef42b580e501c6016c3de831906aa343468792bb1f06189c1a34041824a016c3de831906aa00cc042880d035e157479283cd1eb2223402083a387d639ca1c2d03d1c0505e681c888b02ba3c4a092c09f024a0e1422a8179183210749668f6925d61f7c1d18fa90936333c4954179870a11547b283771ec20c5421a809f1b9a05e4739804307a60ce4390871321721a646e18d751ec60e447014455824a100420e8455092e3d9a22ac12508020e1423d879b078600c400f86e4870b0e5c09283851ec6114c7b3845500b6027c6868d0f2482310c3f48f650cb6427473980c1010a380a1ddcf25013e380c7ac888d04ef08bc1b941259a1e04920decd75035b05b4739412582de30ea060c37d062e0fd48b88d74813f343c08f81bd1c06027c7b38125024e063475584bf0c6a09dc1dd81ad22e641dc4998423018230ec20e43bb9a1e027c0de8e031ece049c755816f1a1a404a13bcd0f1a1a047c0de8e03013e04940c68f67024e3aac20d917302e2196a04fc3a102e639cc0de8e03006e0344030808d023e3dac7ac82510776027c34d86a30dea09dc180912f18d605f48fa8f688777089c115822f1ea62f2c79242eb844e08ac1178f53181e3c920dec3a5037905ce0b981751a1a343c32d41bd823e02220dcc39b15b902de21590d7094a11c200bc1b905d602dc1dd821120e209ac00b85970955005e0dc8285037a005c06b8996895706e405b83bb100e1c143b9864d1346151428e85628777020400bc92512a24b5449281b90776005c256828117b9005e1dd81b9037a02dc4a288ff132a09ac00b9070877725440dc8925037a02dc1dd8cab095a2dbc2558bc90e0a1dcc60d89a0895b0eec17092cf0b6e13fc107906f1296411a0dcc1b90b4512ae5fe84e517c106e6255895103724bbc256859b0aee06f405b8c01133e15e483084e50f5a4bb459a459b83724bbc49283bb195633a22bcc1bd016e30044cf880b168d15de0de80b70aee2dbc4748bdc8aef06f405b85770af2186483091530f5a4bb45c54579837a0b745094577816e15dc10885788aef06f405b861920c2454c3d68577171515e60de80b70c9a284c4bb81cf130d12b60de89a1132e1a944c141b98b26165c28e85791056266c4d0861f124a06f44c182dd0c9a3694256842b0ede06e43468d268af306f43fa89d7016e453c5f989a30a3f45d460d44ab8956147c2cb8ac28a3f249428f80b7044e254417589a30b3615e44b8459b8a3e13944d1892505d6254405b822712da15e6178859b0101147e5f989a3124a02dc1138951111e43ac0408eb50a3e1de2255c4ab0af2147c3d64579972a18fa28fc71d05d6335c88b44ab816e0bac13584ab0f5a1c743698302895718dc4a888270c7e12ac5f942eb8fea06f649288ef0c6e254416980b7044e0bac0de89990ba6076428e8ceb0b2a0abc24384b519f5147605b8227111e214460e41bd91de0d140de82eb12a202dc31b864b05a61efc64c8bdd21d61bc469691310b2a1e845ae8d12837b0bac4a880b7044e1374642851d0af206f428e8c8521f6147c067457985a62b8c0d38883019d0bae4cc82d309ba2dcc4ce857913ae0bac336457992a223bc05b834519322c145ee827d0c7615e433687a30de2) (q (ReplayFast.packedGroup 6 0x35c829863b0f4623b451a87d3079e241c028c7d713aa445a025cc1b11cd011e2cb890e808b38c41028f9a8087304471840418d7608fa01fc26b05be45aa013c37f201a3cea00dc5bf042209f41d640158c36188a002c005071e0042002c03f1c0600440028f650126009c755809f00363d840228f6907ee00541bf8f6708d23ba406c8187008602ba00ac0451ed2009c755803f1c06004404f8047008240e434a8014808f006c7b08011004e3aac04f8f671a8e11044948047079a06a460c4047813e009c00d8eab1ec23d9c220803f000a3d940228f69062a380c01c83390e421c4c38f8699203a35d409f8f12808b006c7b0803f1c0600440138eab013e11b4231846b029a3d9c22d844106fe24a200dc03f0022006c1a38c188037343c6868011003639cc2018027079a011c7748469008a203401f83ba808f343c6868011003639cc0028f651ed60fe401f8e030096011c7b4404b807e380c06880271d5600e404f81870619006e1f58057003500fe804803e808b3acc6b4841c807f001400883911a1a343c01f81a9183213f463d83f0807f00441c8808880233d8c008803f008a0e9402840458266320a01fc011031a3d8c0138eab1a1a343c7018039007e0df47d48f67026e14fc897917306023dac0568afb1ce601141e683e90142119c0bd8c9d0d363da40738f5f0e1a0a1445e40459a1e3434701803f1f523d8c1be8f670022063409b853f22e62bec739912f06ee20bc35b8178807f009c75580051eca3d8c04f8dc30e661a6400ac0ad01f100467b180051eca3ba400880bb002a1ae46e18377007e029479280271d5603640138eab008a15f404f80f0802b00147b28f631dd2004405d8dc306ee0c5c1fa803f004e3aac06c80670126027c6868d0f021e30dc44591cb050a3da47898f5f014a3c94022804b07621cf400a81af03663d4c6d886cd061238e2025c0051a1a168402540bb804e3aac06c80051eca0c5c1fa809f1a1a1cac39786e320720ec40878c371116472c2d082851ed23c4c7af804b9f0213343988669199100fe7748f63000a3d940138eab013e380c01c803f0096370a01fc03f004e3aac70180111dd203640028f651ec60c5c1fa8093013e0ddc7b580471ed2061c61b86b90d821b8c39983b106d6172c057c0ad1d2d011e04f8d0d1a1e014c1f583e90cb6010c73980d114760584789403f804e3aac7018ee9000a3d947b183f5013e011c7b04011804e3aac77480051eca3d8c1fa809f007e3d841e98e730022380c023cfa9008e30bc025c72f0e6640e434c84451b9100460138eab01b200147b283f5013e012c0af90291e263d9c0bf837917de0044358403f9dd20f347b181731ce600fc70186bd073201ee23b80538a724b3201fc0051eca027c01f80c11ecd00fe06880271d5603640028f6507ea024c04f83950a7e4b347b4818700863a5a00dc0c518310016002801b1ce610041f183a11c99006e0028cd51c0603440138eab00363d840238005013e14fc01f8fa901c20e84071403f804e3aac00d8f61008e00144e48463079a3da40d180a08037060c002c027000a39cc03d804b00a6006c7b083e7071606f200dc07b00363c4c01f8f69004e3aac06d80051ce63d9c04f8bef0d62435409185051dd1014e01f8f691ece3d8c0138eab00363c4c06d80051ce6027c02981511ec101ee01f8f690752380c03d80ad81aa3d6201fc0051ce60f8c20480271d56006c78980db000a39cc7b3809f007e3d8405780ab216a007c7018bef1a620f0c35880ad096e308a057c03f1ec210cc20480271d56006c78980db000a39cc7b3809f1a1a343c5f786b1017605d405783c707ba0ca425b8155015a05fc0c086b31dd23d7c701829d042502be16a8d0d1aad00fe00281511ce5006e09f80059ece009c755809f0036380c068803f1ec60df46ba80051e2634c405781251ec1001600d8e03013e3d9c01f8f6306fa35d434a873b0d221c8c34790b907520e6c7b480271d56133c8018f6108820c4c89b800509260cf41fe8664807f0ea400d839b1ed2380c7b38027007e3c4c04d85390eda11b40a6852118d500fe19080d1004e3aac69881ad02863d8200dcf67004e3aac04f8d0d007e316c7b0844107220d541b18ee900363c4c07280f28037062c1908407207e363404d802d003603ac07484730fce3ce201fc027007e04ec7b0403f9ec63d9c1d280511dd2009c755809f1a160c4c1bc8385007e44dc1fe8f6a80a33d9c0138eab013e04cc04380511ec2351c8e7403f888200fc395872f0e461cec19c849109ce0f5c8324385824640ec7144363826602221aac0271d563d9c686835507be3d842208321080e40fc6c6842b06c60e1487a439b9c06034403d4385804e3aac7b38f6108823acc20c85930b1a24cc5ae90df03ce2dc41bf81331c050d8e25b80271d56027c23684cf1dd23c4c0bf844c86ab101c80a841d0e2a13aa03dcf651ece009c7558e030072027c200835506c610741bb807b0d1e42e41cb8f671ec238a494a8f6286c7009c7558039013e0f341f183df1ce63d841bf80e086ab380c1a385271ece009c7558039013e3d841bf8441086d0d1e70183471e4a027c20c8f59111a3dac06a825104da1a5c37a910d04ea39cc1138990868f0e5c013805d0ae2104c20c82eb06a639545f886171c9a1162175c3e9083a) (ReplayFast.packedGroup 6 0x292430e89c30b861d14080801682cb163455289c312e230740b285c3192239e452e82d704d6261c1298a2882cb163460e897113862a942e18637155a186483091530f4602043758b530132083c92f8a5c820f390c29640eb88f618dc0e98599219e390a072cc910c6e2a9c06d91af0f461d2407285c30b76270c04082d11446109c54c8a8d15de105c53740e5a22a072c31b80db0f52157460e40db992229fc06d80810a8a17045558aad07723a3a06dc55d0c92026455380db066e20bc54640e3802e4a12070cc1d222902665558c91155a41843d18aa501c218cc07181d9250a03b404c801681c72aac324859514de038c54c8a230ec629fc5468e431cb5038e3a48aef228a2a32070c5c30b8216ec4e18a7f010232442ca82d114462ab4537842715324184546868915dd036e555860b0aea186c2a180db0b86170431d80e5138629fc3d182d114461dc43a48427153215945468239090e072c21082af04621e5c31a8117215a09ec15440db843e2aaa062c42306c902ee8af85ac815b48f437d409f9a6a074a023cab70f4500460098011120e011c4878013009624542c9859d1222038c4824047920e004c0a6858d121a244427385970b32245448281d30c36060c66084ff013e43944628046813f053448684e70b2e24542c689110c3616644828183198213fc2b68fdd0f4a182c04f80810b7a1bba04fc0130b1a244481b8aeb0ce2303c10c87e105e6011e47380eb1201004e009809f0302036c023804b122a106405d80c4813f004c48380e10b2e02b404f8910815f3bcc98240138026241c0c080ae80270384851890f0832004c05d808081c324540b280db922a022c025890e815f0f34057890d029a13cc487804b0dbe2452057c3cd120a02bc140890e818b1674040890d0b2e243c06280e08027060448280130096036c48a80c50932108c76e924d114a1aa2062c04b122a241406d890d12121c1c0628825121503864878181015e241205dc04b122a05fc0098181120a13f42a1804b122a18446ab82d511da170c070875b112a0cb405d40e1921a137c00b890b0932108c0b38eb28027060448287d308f6060c48a85970c4e164c487891103164304083842300263acc27c80e121260a7c07e87f12041062e20c8181120a060c48a85931222165c483809f09e61b7a0c1c04b0912243c0a6890c8303167448a8165809616644874107921a02be48384e70aba02bc056c90f0096164c48a409f921e012c48a859d120a24242748cf8809718dc04f8637020e012c48b817b0c6e041c025891711da170c2ae8011015a03cc223410782ca041c7e0891682cb041c48b8011120e23ec2e0810b0f0a1d12083c181068a324448b8165020e242a0b2c3450aba324448b90610f561da489e82d10fa6336c10b890d043206944a7410785a21d8c5848909120e13a48ea405f9bbe109402f8165196d038e2e093050ee618344b18fc1121502b648384e711f6243408385111daa02b2057ccf9122102b648a809f815e245c04f89110f62056431980810c16243405687a30c7618fc2ef847b0912121c48289fd0dfe3aec27f89071fe6242a056c0ad0f6e0202056c0ad0f622432057c915013e244430c80e50b2a241419a80e2813f020448a80af1206027c48b85c71b81027e30d80e5013e0044483833710ba2422057c91502b202bc6488916815f245441387a30f0e02042a285bb0c363fac0e5804b0b8e22642d4404b922a186447680af122a060c48190610f461dc4476818b009624420b3c167196d062e476855d068a41843d18a350aa218cc0c5890711f613a448488e501d9062e324818b0c2a465c48584df163a24320c5c90909c2465c4854183860224540c0d0610f5a1c74978890282ff164c488417b99220d120bcc5a5010105ce2e385470f923c0a0aac0810b8e2b020a8c2110d8d05362cb8de682873fd47da813f8a9a15ca09dce011c4904ce31a82a4824b184c2a4412383a22592087d10f156903e60fb8cea81e70cac48740f1a2b645ba075c2bd018503a616e89de81cf10845ff40e5a0a6020206dc011122e036c2e389110b26245430c90a901c7040448440db8cae194c7fe80da81c3020448785bb0022245c2e3861f01c2106407189151d4234bc85484ff07524bac48440e38022245c32580c50b7618346ca80e30ee21ca46d289b3228a0caa071c5c70c3e1f1433084ff08560b54269832b0b4d038648780810022245c2e3861f121616ec3068011122e106448684df0a06489a008c7d300a2004206dc8ed0656153a062c4f909de13d4484890b0e0e2432008c0c5122a079c487858d0022244448088e7057a079400281fd09aa03241878c6522e50046062891503ce243c2c6891112020aec06b859911fa2b7c47381e50021031648087d30b2624444738bd103ca001415b9059081a1e72061c1e5000903061698d568177457448440af8102454c47340ad8a4e005c42e84df1216149c00b80ad0fa628440578081122a4324481804711da239c19581e0815f137c48587d3015a149c00b8a11015e18c46488159121d02be26f890b0a4e005c30a8647084a1f4c508883f1a0a137406b80af121e239404f861b1222072426d40af89be242c3e98527002e0d343ec8b9d1a6902b648388fb09ce030c486409f8c761e8c3c380810a8a16ec4768d970102))))) (q (q (q (ReplayFast.packedGroup 6 0x163c8ed8075126a0a5c3c641258676474424c834705aa108c6e981250ade238c0d2433b89f6126421191d1068e0ce431a834f0bfa192c36a8355068202a410a833a86ab18d421186150526476c1c48934869f0b5427d8d94868f18048a2433d82da091a19cc4fb05aa18546ab41959cf606520dec27f037a0ce42cb8599119a005c61386471c86472477e88908673165c43541bd8672165c2c681bd10d50ce611e82d5112d06f60de87450c362182195c543161504761a289428107322c646865a80f716741958083023a01ea041c59d0b26020c63c42b58856399497b411da0ee42f431382b503420474217805308dd020e31390bd056a41dc308808306462daa195c611058e0a7c1df8ff9217a41dc2fa82b5162e4092042c63d009a0212194c8d920210c7649f89ef06fe0df47b84313a07a48cc043430d8c1a25ca184cacd204617045da42ff8dba3f4a17cc42325cd002e667800a85e308046fc42c399460d8215dc26b00ee083436e90ee854f0a5c1b3429d85aa355a13fcccf1b1224c211cc26b039e246a119c51f240d084e158812e82a316fc0a8420b89be140c91242098916121454641fd89061c6a01fc621007d07a632587dc831f0c74225411b831e046a0f0c5510aad074627d834e830717dc0c14165819605920e4c48b25b106f64578016835f0c8420386d10b0d06b66a184b4834b0d242eb41a38c161ee2010c60d0041063630682f88317122c3da41838bde0a9a0c0c61504fd059606682fe82170ddc47841078902490c19b926a81f7053453840eb8b7610e2072caff17fa0b7c5a240db813e02b40708aab01f6047c4b8809914920d1415e8aa50b1a2a9c0f280ea8133038455580ad0132036c0728aa481b7166405680e11922022a04cc58d01c22aac07d811f015a324455690610f461dc430c8971013e0b44552809901b6020420b8eb514de072c8548a85046202241618db322860eaa07dc90d034e02b2070c0ad02ca164c2ce809f015a047c0709077020e022407d4107918a1aec11840fb813e02b42c9859d14de25c403b80e120ee2a9c52481e5023e18f47059145218103ae97f84d500090386056809f0b2e2a9466a86430b3a29bc4b880770c220b44097865b01c229fc1998e27089e0d4a070c6111ffa027a061c2b1130902b642a80c301c201440568aa70b262aac4d68a5c81c3030c0568aa70b1a2a940f380ea818702b45538183013e02b455380c301c2042c5568a7f16a6083c30685c101f62924823870b0c9e095c16a917702022aaa07dca7f0b8202b455380c302162ab407d82570b26446207dc0ad154e18cc42a809f0186038430a810b155a2d4c1078cab0aa22974276842513a20f0410d827b21264b1423d87050f4a344c5968aaa81c329fc0568aa7002e2a342c68aa50b820cdc2c98595020e2aaa061c081018629bc0708aab01f629fc2de818103aa2a320c0c0ad154e06040c1c58d154906060708aab015a040455340fb81c22aac0618081015a2a9c537809f0fc617fc5528101002e337c54640e1815a164c55340c3815a165455340ad8aea030c0568aab235e1eb438e8aad25e22972061c0ad155a16745378597154a030c04085c701c22c4c84387c50ee24c1457b8a7f065a4aa2070ca6f002e247c54640c38b2e2a942a180c30b3a29bc04f86110c920384546833505aa4b0c86091771ffa08e453f874b0ebe436a070c649228a027a061ca5d149202b4556897102e6020432480e10b3a29bc2cb8aa5002e027c3088ffd0185038652e80ad155a292416f859d013e0b548a2917705ee224c0428506818733e453f40ad813e02b45d480ad0b3a333c20e40ad9556182c30d80ad002e2a3431d87a30ee21c0c0708a7f063e2a9406180fb0102059e2de872881f718bc30986470a9640dc3368d2b0cd6083c16b8433059209ec30440c3955615d406b81c301850386555809f10aa1f8c552805103cd02b642e809f815a03842d9809f1556165c55280fb154e270c4b88c1b0ef21b840ec8c1d0b3a29bc05686050ab2059c0c08dcf002201dc10581e303ca2924158911f111a1b346e8818282cf038404f8aab0b2e2a9407d8aa7138625c460d87790dda170c60e80ad14ba09ac119820f0b6d038604f8aab0b2e2a9407d8aa7138625c460d87790dc2076460e859d14de36340b38a5d01c209ac5248209041a229c03b82b31219059e07d809f155616742cb897114de2a9455389c30316059c5a0418b81f6027c555859d1b1a165c0ec8c1d12e22a9c0f28a490562229a0c1d2b51cd5060604f8aab0b2e2a9407d8aa7138625c460d87790dc230742ce8a6f041a059e03b81659b9e2432056c0ad154e03ee04f80eb8b262aaa056c09f1556165c04080ad154903864e1897104d60382056c9c30422157404f8aab12e2307460d82f110ce1dbc52e85c70dee2ab40568c91149103862ae89c312e2307407d8c1a818729244b882b90185027e0b28aa70c36270c04f85c30b8a16fc5528a7f010240dc5a4854b181e2a6469a857301d62a341968d18813f059455380e10302005c0b3854b013e16645e5903682cf060426e81670c8e0594553861b138618ec3d6871d16ee297406b911705ae481c4b8418182ca07a4553417f82ca03941a24167938618dc0b38165154e4bbc070c0e11549059e2e192ef154905962c68aa502ca) (ReplayFast.packedGroup 6 0x2c60f38159068a02c407180e510f205fa072c1e701c62a3405b9263002e15742e081fd0851038e0718517016e157421480e3066a14ec2f1847f0c7e1e8c3b88565039602c4381842103ce05641a2805f01ca0b545c288791f9a2bb2072ca051f820772071c1e714f6038c05b855d0851038e00b849e8163005c05b81e702b20d1402f86371636038c0728b1f158e1704058861d043e18e459987a30e8242641ec40e583ce0d1428b89e3158a2c4416a861d0a761f0c31c85e30f4605ec3b88703165615940e58291047d038e05b83450c6e2c6c00b81e71646146c54685c10e3502de0bd80b702060604071859501c9038e2e0805f104e360488a87a3066e072c38180e31436378c57c40e58302040c05b817b002e17041a281d101ca068a0e8c5171521060605b85c100be04949858b7f065a087c4e34103816e17041a2805f020604949858b7f065a087c4f64103816e05ec1a281031696145c59c410382060d1452c4103802e02dc2e08345066e087c5b38595168902de31b834502f6079c02f855d03022cac59189e3158a029c58f847f1a261e847ef8b63020622a427f8b21016e2c9c44289808303079c02f8181024a26f20c0c18102f6079c2ca8a8903ce08545d08ae5104e0b7c3d191850e0613fc28181d11735085623f8fcc83bb283c4e98a0320c20b7c23f87a30f821c0c27f8503140a07462788d3319e106060bd81e702ff2ee40f3841515cd05ee1a2815903ce21e202fc2a906360ba40bd85c3044e08540bf8181065a077426f8aa30f36017c23d910f106d06060f38873044e18542e191d309662aec26f8aa30c9610946828a6303a211ec31f87a30ee2158457b8541010216e40c042158552418c18d817b079a0ba415485c3044e157406d801114ce21b4438850d1b5e18fc3d187ad0ee21e1c38e830704de099c0808abb23a60cb40ee84df1546017c0408d17042a0b6c2e48315189d0c6e17482a902f60c6c19c833b1782139c479906324da252219dc10105510ce618d82a905d205ec0808bfc86370ba4154817b0aba2a248e98333065a4c2c43e42e985d20c6c07682270aba076218dc6190b861d1418d82e9044e0aa40bf82d309f241843d187870c2a1e9c26f8b3b02022a7218dc2e921920aa2174c2a905d241843d187a10f0e3f7c18d8993015a20f426f8a5b14221094040880f0202298218dc2e90c32170c53a874485d3186431d87a11fbe170c3a280db05cf3f34294907c8553005c0bd85c301b64a141e58a9682f7036c2e182a90c7e1e8c3d687710e061e1c38e82e709ba005c273817b02020ba45418da508ca418c521887500210ba60f3862f0fae0ba417cc887095d0ba60f3808115ee0cb43ed805082f7036c26f801702f620f453a8a5b142202041088dc5197d0b9e15488f30c7d0aa615487a301b612340089063002e28d2154c0db091a00442ae848901ba209c83182318b2a2e0210ac08118c62d6a0eed1c908f63b020e4c1a1019d071630a84b5126635aa0d7c2e711c106760e48767260905b689e81dc824b418c08c8033057a049421192870d961af40979144824b451408c906310ba029c01984230c92049424a845302da0afc06b8115074d05b632585fd0bea19240b68b3100ea277451881a1097e2eca0b6c64b0c9241241af8c18824b192c2fa8649162e01d446982f7124611cc0d58b148233418c27d885d014e00cc21186150932189c930807b25ce0d3c30082f7035e01d207ac49b17220f92053c0a7228903168b68246816744f406240a7a0c6125c01986470c921bfc32586511b9a476c03a89230bea108c30085fd13e2303480582f88067108c19c8347024a00cc83180a70dfe125c985833f0166192c1e480750232192c32386350d0e03d41c382a908ea102c0ce86e70a4903d602e863501e9046602e86351cda03d608c90c7042902ce0198615034a029c98586350846200a053c1a5014e0c6a027c04f025d029e27d80a70c2a18d40198423037606948da81dc814f00cc83180a70672069421180b30c9617f431a804f025e162c14a8299131502ce32885fd0c6a108c22e90d90b15029e328864b20c600cc19c842306e24124053845d009e05b458c40a7884600cc32891b5034a0d5c19c864b2092418c02783eb163100ce83181a5068e0ce431a84230c2a03d401980950ab64314304403381ea029c985833f08460d2c17480fd0462049431a8615006602cc85690810582263c09740b3846204941a3863525360ce4053930b08460d2c19f82e901fa00cc24b86350c2a02cc0e2915485d3125c3d742318c2a0ce41748635014e0d1c21180f5034a374c2ad80c5038a08c2174c0a7092e1bfc1a383390c6a0b5421186470bfa192c32888e313e2115c8ed807501fa0ba4173840f248e02ce059821481eb029c24b86ff068e0ce431a84231cda27f408c833b0bfa192c4f89237016603d219dc0a70846185453180c5034a415a053c33b034a049416a8423014e194422e8247067a449496e433d848e44944899025025d029e16a823f05aa238c19e83471ba61614211861514c60ce41a4886505aa029c12343498c6a04648fe82ac867b069418dc1250b3d085632580f50636085207ac12f01ea01d219dc2d5067906965af84fb05aa2c04092c3470672108c30a849923a20cec1a68343069204942fe864b0daa)) (q (ReplayFast.packedGroup 6 0x86e40c8cab219a106480a418d885a0c84866400d8c92185421184f31ad22afc10d800d0d690516072841904ae09640b59061046203940a6863f08f605140808bb104ba2d945cb818d1b5109762418ba717ca20cc819425982d603940a6863f20c229c424781a9128d095e2ca8231a35e05ae3d880e58c6e08c412b816b0462095c31d861b20c2096411880e504ad09662cc8b9284af095c019863f0c76186c8308259091209742ca8a3700be301212eca7100be280212ccbfb00be28b212bc63f0c76186c8308637170e16545c1423184ae036c0de863f0c76186c830847f091208c46d442578c7e036c2469063002108de23e8894809f013c676402f805e09720c2c02f030900060178000845b00bc33b4225805e0b92111c02f0ed5087e017909e842b00bc850420d841a25a40e78215043d083610f82150202083210fca6b04e210645344215806626ea106c5c30ff502fe05f81f882eb44940ba812f161a41340e24041918a01020fed2b103d30ccc3a841dd896201ea0d2c5931539068e0d181a50cba05fc2ae859314b627040ec8629249625bc3bc826b0dc207741064027804e41e2005c6250c8e184400541dd80e23cdc3219157004e0a0a0e8d25521f5068e2c981a50aba076403d8c9117a2068c66a888d12dd06965d4865d034a05fa0dac3770f6206d20d2c377034906d69668ed4834b333c3d8841c8347190c03d419580f640820c0c6431c7905fe551817f030203742ce8aa0830316643578b7a82ff05fc53681810b322a6a0c0ca7d0b8215740c0921f0c761d143d185db0ee22174080924a830329f42e082570e8a1654839417f82fe105c06e417f8b3229b20b5c377011505a60b4822d045e34a20b4cce10456339a0b0c87f256a08b479b4103880a386a049c421245902461108223019a371a047d1ef044502362df9280805f00bc04787a30c76186c42f858d012200bc04787a3012618ec2ee9061011a058446f823710250246017808f0f46024431d861b10be18fc830810302d220c43d8882108fe1234244881f0f9e232440d416982d20586017808f0f4618ec30d885f0f6205842ca80dc82d300bc04787a3012218ec30d885f0c7e418401988cb090616544564103805e023c3d19061020621c4017808f0f4618ec30d885f0b2200bc04787a3012205a431f81a50f62227423f88a282d31ec40b0c02f011e1e8c31f8489090631dc8318a8c820700bc04787a30c76186c42f906110621ec42c888211fba206a048c08f0f4600bc7418834811f1c0c049808f0122356c74282cd10e21b4c41a40e58c6e2482065c14d0379024e065802f10760394049883b005e418464888708197024c065802e81cb0d1404988810c3a18ec01740cb8b1a209c42f409390761e8c07280cb01261d8c42c86eb011a024440a85c31a4208d2049c85910961e1c66580810e820efc2f78093232e2112049c093011a17046b840cb8f461e1c06588591996222404040cb8ea6032a072c7a301ca184c0a68c910f4602643a9808f012621c43ca83bf109d0396381808f01220b3c41a40cb811e024c42584c7109d02ee3068bd2805f21a4072817f107600bc047809110e2356c38192f2805f3b5401780bb01962f3c32386111619032e8fc855320b102ee01791f90c4a191c3088ed5099e065c7cf862b17c613f40b08d56805f191c01786110176032c82c802f0c4a023c04980911e2a0cbc13089fe819705a40b5865a817741640468093012239f426586cd005a0652017c103005e024c04684cb18de0b540b18d94805f00bc59680bb019a032c8fc82fb03a206d40c08649076a068a05dc0bb03a302340818091005e2f3c62c8b2d05aa48ac0d140bb8c4e00bc5968ed50c2202ec68481b51f3e13440c0864904b106d60178ed50206023c0468e671cd2397c32f887081772cb477686490176046616a8288817700bc59686111f86405488d8be3034600bc76a8103011e023468e8e61011e023408c85fb257a3b8c72f8b7907a900be0c88b2d0c4e040c308808f011a07740da8409246e23dc2928649005e444c05d8e9d1cba0a3c82c41b58c4e1844049808d012231bc73e84cb21123e7c266802d0c1206d4292885d03a213042a58858836b023404980911cfa033420592f9036a217a0eecba9200906d664f81f91ced040e0818cc3036a13c482641b58206330c05481b5228a074600b884b109e023c04984c70c1a1d648eb8844836b165c42c41a3832640543088627235211e45f180cb09a1040e0b58611053a040a0bfc4f702fe3774081c103209906067768f0d2111040e049808d0122192c661818118b2040c637418199863fec32580a9030247f41128075019a0f1a0c0ccc32062024c0488ca51a6e1e4c6038d3a82ff039441d8815011a053442c859310be150c11b87fc82073c340f440e581ca21a44278103011e024c04884c70eae1dd4169817f108a13f414f8d950102191c665887110b216bc2c7885e82ff01ec23d8093011e1d1c19884a310810396072886882f7373c008410380f6126442540e585a645da071c0b1024a038c2e0805f016202dc07289fb0666087c0808a2681cb038c05b855d0852139c24f40e380be0d140ac80b70b42079c07189f513a6281c30e863b0f461e8438186f7091218744f188d517863a1416c828d036a36bc38040e3824a) (q (ReplayFast.packedGroup 6 0xbc6be8297057a0ae408f830100f106b609c813702221954309861506a60fac8068319079a00644ec9163025a31f48de8c7108a2092442b4139826e044404286130c2a355412d8353083246f209bc11104de0002096c5890045020e08880850002042c30985eb0c2218542f88083197604b46d58469035a093c6cd412d9ab20444042810b0c2618541bf837d1b1e366c1a983eb0806203472983cd083231cc67e80230259020e2f585f1021209bc23940018216020c000412d841209da041c0830223105c20d85eb0be20e8494a846e8107184c3088615010a020c0e284190a7e0d4c09c8d6a8107195432b812d026e482404140018bd617c423983af071a042c6b786110c2a32a46a081871ae609441ff8001023e4792000c0611a820354111868f044a40e432a865704da37240008ceb010604440024283845e1fba127c37b08320d4c6c7413986fe3592085c5eb0be2042c239810b075e30c41c6826e8217184430a81390216311429f83a10969080e8808abd06d5042e61686570c22185407b8c1701be49148088c13048e3084117824f0216106c0424139986204e409891ea840334441028d44804708040118c21040a3372011c207004508066168ce70406341a0dbc6130cae06dc100416982d23174628822918ad09be30886150a7e40aa12dcc2d06fe3522122c0f7190d08361068d5c80d730e461e8c2100d63092106cd491a9a339c0358d0681a303540688c5c83bb077461c80491841080610b81d880bb017430986570c2a07645708cad06b60fac06241dd807a00ec679411180b2044207cc6130c22076407c41c9894a43320bcc615090d05d65de87288233309461e857b1895037642e808a810b021406e8a7281ff0b74281864f1fe221dc105870b075217841648cab02f1039e321812e81bb164c06e408581ce046404280c18b8e0202042c0ff02320214073861f018203742cb829b14e20b5404085bb03ba07240d381ab02ea2b420eec0dd0b2e0a6c15881c984b6423a042ca410232020404280e712d205cc52a40858aea03fc16a804112d2039c08c80dd0c220efc0408a4114da0794042882f1ffa2cdc56a8a68823303742cb8a710c9203fc08c8a69228a117c53541198232037207fc0dd0b2e03045388969065626ea07dc82f01121732060c0c101cf03743578a78818303ec06084dd01ba26ec52080e71eb6192c10988c103ba0222073c0c1137625a426e80dd0c2229542cb8a7104b6039c30f864d210e2ba48b587c704021dec2bf40fb81ba165c06e8a710a860b8406084dd0c2225a421f89bb01cf171c16a87a6818325a406e859714e20304180825b0465030606e859714e225a460d876f0eba03742cb8a7109ba184452a8b3b0182020206eca7701ba039c07d855d041a0562073c0e714e2091453b80dd14e209cc04540e781ba29dc3058159001a1e9407386ef0b760202073c01714ee017c2ae80e71092432414740e7802e29dc06e803302b10376137889f14ee09bc14180dd041a0a2427e82910032039c07f8a77001a1eac3b480dd140233944fd89e1039235fc4fc41c981d229da07fc4fd05aa02a414e8a2f0bde0d740628e9503921d9407f8cac83930b040e240e794ee00347fb80e7145e3a540e440e7940227dc4fd919701ce27e2148c649105e00cc147c0dd14ee280435289e0851329dc137820d050600343d18a71051200cc4fa8ab713f50a2653b826f041a00343d28a710c16005c37785c114d108361068a70850729c402f820d841a06a4008426f8436022a133c85d00dd0916065808a816302c400b844880df1ec412280b104e6005c067862d0cda19ac27f821b17d209845a98b050c761eac3b48fc100de105c1338282848b18b43d882450cd613fc10d866d05e6221c3eb800d0f561da400b8289151a26a4137852a85131ec4144828d88fe036a144c62d0cd613fc00687ab0ed21ec400b82838a56036a122c0cb0489039624180e4848b0a0c16a824504fd0a0e30587b1002e00343d18729019624e2139c0cf01ad074e27b829c82c321fc0b086791d01033e0e98231019d074e0678631019e074c46387ec819f0bbc0678c910b0509be24480dc819f06ac64881a704e618b4141816505da09bc06742838cde13fc092801701b6414431f4273824a0472137c2d30489099e31b87b116b909763ce866c837b09ac17f8fce81270a0412e8231029a024c0de80d681270a0412e87e30b2e16640a6819906a229dc0408a871c862a5455085bd012509763f18599046205341409037192e086492081bd05e904fe09f896684b329440f2897884af37442ec4231850206ee79387ec8333217407a41778a460664883413f9c4228fa07ac21b226a05340de80d70b2e21ac0bb80f5068604fa07ac62d084605340de858d0b3205dc667837501ea06ec83192e68377114c5ab40f588464a1c0a6913501ea166424d8be682ef108c31686470c2606ec65e82310fa21b2a07ac58d0c8e30ec1a6821b029a06f4667871124021bfc07a8e5102ee2b6a118c0590c8e477210dc21b206e053464b81bd12ae09ca10dcc270fd905ae00687a30c161ca20a2c6ff16b103962448a8c801b05ac072863b0c7e41840a28649001a086c6b4816f1b3d086e30d81a9171100360b580e50c7e11ec8308595195630cc006867b022e063410d84190569) (ReplayFast.packedGroup 6 0x12a404240378876021201ac335010900be4e0805f153500a62cb8a9a8047073c11d40098c1a170405d90010eb640d434585e5187d000e6048bbf1d6a2f12000c001074a0024001847b000240f48f6400380020e940008089028e000c0004009a5fa0002001c1491ad500060008037001217ac30885f1074211d40018297026a0af2001cc311a8217ac01b85f100120e8423a800100520ddc0508d7300060012000c001005217cc3088023026600ba011c0011a8a00a4688824d186a0354100800906ee184c30a830104f21bcc349836918fe01fc01c8cef023e0ca46474001992e002420d8009006e17ac01485f30c2217c401e82ad054a072420b800108ce17bc01a8df10046432c0e640238052184c308861503b22d640fb8023002226c467d40358002119c0cd8009006a00a41bb86550c2617b430a8405072e026c0ad81ef1fea09241328ae11e12024401181dd044e017476b91ea807b002432b80370bd618442f88079061e0af40a5803b826a11d201ac03b000200d426780970012106c20b810324261db43eb8ab110f100ee0008035099e102400486130cae00ec1238ae1082e0f0a01dc001006a133c2f580370be200ec0c984748077000401a80090c22185424e876d00de272c30a8009093a005c01a83a9000213fc0a784cf06ee1db432e817f098a1d543b9861100de165455c861322162aca01ac009007a028c01a81dd0052008c0358001012e00dc1bb85ef082e040c12485b30076023c1138ed7041900ee0148023006e00241bb80d1007601f46a68cf5010631a201ac009007a01ac01483770c26195c8b281d922de089c01a8059074201745c78c8081470e5c004403b8052008c00483771aa2346c67b8c6d049a00ec041c22f1dad01ae01e8009072e002401b802918820ddc61c8083004601ac6254083801200dc61e8c2d0c26195c8b281d9182645bc1138ca707a6016434f8c170e4a23741d08c4480bb09146aa403d8002065c04b8009006e00a42ca83770c2218541cb810304ca017403787d705da302c8f382b9007a03e46a08005044e2e3a02ec0090836000420283a1005200dc1bb85eb0be2149423a84b700ba02840418d291a7a340c001c3fd0005020e00483a1072e00a40418d871aa2369c6d08d1b040a028a050c0371b32325435f8d66810700241cb802906ee0c5c6e1872b0e661b8c34c87911aba364c692803d06d101760148037187a31046148c4b023216941d94029806e00241bb8001080a106c0418c3d005201740cb876d1a4614946208c29096e312c2188dc280bb002420b8001080a17bc05080a91a4616d47fa80310b2a01740fd40a983220002050c0290012106c00084050caa17b40c8815a813719542f68097013602f40ad4083810600a602e8009006e17ac2f881770b2a07fc01485191351020e02e8009082e106c0008405006e0ddc32a85eb0cae18442f8808308ea066c69187d504c616540fd81b70082007401680ab189a05a408f86d70f1e0ae463040838742002203cc6130c22045405b8aca80bb195c0048595215a06dc11f83a1083600dc2f585f108ea072414c8d6b02f203e201bc38f001100be15c8d608013000429c91bd001230c4004826f1889002600086130c2a00bc2058009006e35546c5835322c20c644d2846d079a31c44ec91631972326c096828319f500de2318000801300bc000800908c63552004c02f0002102c32a86130cae185401b80190832118c03c80091b1a0f8c3b685750b1231c468f80d301e233ea004c001005e00dc231846d197236b412883cd01aa184c3088da1062a167c1fc8001081615d42c4873f1a3e16940048d390aa635f2017c02f006f014c000402f810a00dc017805d06f609bc6b3405d810a00bc30a86130caa006400086111a92361429a80d5096a364c233811f04a20ff46578a3b199a040c02e8207040a33cc68a825f036d01766a48d9304a20f3402e8cf308a2057c633405d823e000402e8c67015231d202ec3cd0caa184c04e837307e2089c3b684cf03b62faa01bc3cd0002184c3088615006e36646a6853507d612d4634811f00ba0dcc113822f03be33d202ecd4d040e017467a40378c26185432a80190002020c29b80010c22185430986550032020c2f785eb006e325c4268263241900de1f580d107be000420286110c2a12d408f84670c262bf427f80370a4a2c5474e80c902fa028407b8615002e184c32b861100ba091c0e3824b03ee30748d1810e81ef0c5c1fa86130c22080c0f640a19aa2369c65a8cd304a20ff451d403787d603441ef86110c2a12d408f83cd096e03dc6a88c6d006e028434f869304da017467b40f78c2618441fa83171bd6080c39e4083879a00042f585f11aaa10641ef83eb01aa36846388037010611d478f84b70d0a37aa041c001080a01e62f5825d00a2391a000c5eb0be204dc000846e805f1a9c1bf837d1b09000609c81370106044404280010216184c30a802f0a4e10641a9807906fe17ac2f986110be211cc28980f7026a324c15380df11a20a1c0d582a480f3035403085eb0be236b412883ff08e604d41538d7d0312197c2858224805f04e40858111026e06b40008083080600bc30986111c1900be04285eb0c2218542f8837508e615d42c4802f06fe24cc07b8131192500be06a80610c22362c68f8dad007a)))) (q (q (ReplayFast.packedGroup 6 0x176c0b54025834e009401781a9016e418c0378acb14be00bc05b806f060a1c643d2803d127a1dfa012c1a70352418c0378017033e182c00681170f461eac3d687a50ed21c74012815101c211ec072847f010a2964377830505ae16c402f8ab70b76056c0af842f08560fb405c814b027a033403a86ad153e43f45d1415f822e18d4831801708e613fc297415b94b201bc0ad414b833e06a4831811702a203840af81a708fe2964037800d0f5a1c7401283050b620b5c23d8635248e02e48569103029607cc10b415f80de11ec07280851cda0dbc0f841518352036a070c00d0f561da483181a9002e14ca012c1a70352418c037801705aa038402f814b004a05420adc6a5143505465168fcd13d10096012800c8297017c037863714561a9447a40e1801a1eb438e806f002e052c146800d0f561da429980e0829729642d8830481c32d0c7e68bfa804f1ec4070847b00f611f452c8597151e164c3d8814b002e07641bb897f0b8609ac50f86db004e008a0a5cc1d08fa05261cf8a8e818b2ea40da407586da3222032c1a7018a0b4c12386d9018a0b4c11f9143048e0d741138681025e18f4032824d227e192c32483010616057c03a8509078e48dc89689b507e60852062c1a712ba04bc325864904620c2c03a921305a601d4328864b0c9203141218f0d19660ef20a0c1cb01da07ac5594139815628e209bc2d3015504ce32580ba82630b54064412da25622fc8694119939a25ec5298a670fe62aea088cfb71f6612f478b410b8216044408c82291e9a0df47a741199f160df45fa411182160dfc1bd8bf504523d42085c111021608a470b83791c2904466fc82291c25042e6fd83791bf9040e0a090f281f30c74400891d17be249c1bc82f0800300041f040f78002074a078c001064503ae000829c81cf000425c40df80020e4a06ec00104d1034e0008bd681a3000427540c98002174a05ec001163902ee00086ce816b00047f340ab8002355a054c0010ce5028e0009044814300047fe409b80022c3204bc001054102460008a92811f000484040838002196a03fc0010c1101f662380da80f327942da80df0582060a035c02f0c6e01ac037808a80d700bc31b806b01ea022a035c02f0c6e0372017c06b00fa021402e802f00f2000407181d301ad01e603c8a4503ce368c0ea8a4280f301bc06b85a10c3a18ec0f387a30f421eb43b887030dee1c7403c807f0666360486d85690bca10f440e830305161e047eb407f8c3a18ec3d6871d0f461c0c3b88a7b066a15a423289bc80f301bc7278079142901f602e80e3005e035c03f808303ce2afc5cc807c8107021402e802f14b20cd424180e300fe157c041863703ce0d4c2648b2b011e157c25082f716c63f1a047c55f057e0bdc5b18fa48107186430e8ad280ff021402e802f004201ac0378a5909062bbc3a687ab1a263f6c569406b80ba038c01780d700d6041407e81e700fb210c4978bf10a022d82035c05d1ad2038a02ec02f14be292c02e806b05b2418c7dd8ea880d71ec455a8a4b00d601f47dd8f1a80fb418c02e406b94960b7c017863700ba02140d482bf05ee0044247889a80bb00bc042805d00d6297a03cc2df09063aa2035c06b03520392035c06f1596338c01e405d80de2ad4525802f14be021449d8f1a809700041df403d9a2628f2017c085068a292c01780cf156a25cc83087a30e06012c4e28d2d007a0202025c001019e0d1455a90610f461d243d282d109d6008402584190c162a0448c89628097000416884eb00420d1420c838115024864547403d910a00f4557402f81b612240678ab50053000416988b90ba60086010802f0b2e2a6c025802f00f6126402e83cd0b2e0d4c04283330052076431486431e8500a6025808500ba0ccc017807b09320f342cb835300d6189c08f802901121a747ad864325fe059429e406b8022373c017405d805e373c53e804b005e01ec163808901cd00a6017859700d600bc025802100520ac404282c7153629f44b793050eee1cdc02e8a8b0bd205ec0c580e080bb0084972802e805301ec66a82128043296c01780210051010604c801708fa110a010c001008200bc0d18aa3148e25bc01086450b3a004c042807705ba01744e08ddd0d9e022404085070b26481405a405d80461b748a7402192de00bc0d18aa30042020402e89c10c52054202ec021010200bc2ce8125010a2a2c00b891e8043000401786490b262a7402e89c1053a3ff48a284dd14fa0084545405d805e25bc0d18aa305ba08ca020c96f005e068c551806b02e6020402e828505aa01ac2ba804103ca00bc0d18aa305be0c0417b80010c923ff48a2829d0aba167457881fd1ed901ae0d2802e80bb00bc0d18aa30b262a744e0896f0c5206f202cc48b0109012e2ce802f80962a84551806f10ba06643d8802e8097012c52d86a51541012e02c804b0aea157402e8ce900b2012c2a18aa1019e2a8c30c80ed175a452a02ec00115420164025834500ba00343d187710c923ff48a28a8b063e29f202ec00100b9012e000806b154201641a2800d0f461e1c3b880cf154618641698a9d02022a2c0d3804b04e229f427e80eb0f4d01ae0008aa100b201761a2855d05a62d6402e84fd1aad017600687a30ee218a45ad40599542033c9778a9a807b41843d187031f72411a01cc32d0666) (ReplayFast.packedGroup 6 0x2460008a8680fb00045db40798002299203ac00114a101be0008a9480d7000440840698002286202ec0011059012e0008bc6807b0004601402f80022b02015c001139500960008960801f00044bc400d85a613f406f40038002032c51c400180ea003416a8003000218dc0128f27227a085c10c81a119fd003603a800f00562ad403a800100562abc006888500d1003603a800d0056292a006c00f0c6e4bbc001800d09fa04dc012c00f01550036007800d0f4600945ac804b0056182c5ba817480531bfc2cf402589f6000c09b8637001e4bbc01286ff00b900960018637001e4bbc00687ab0ed21e943058025004200a407080db188e08f45de802f078a12346bf402f800600ac08f80b2805318dc00792ef00b9009631b800f25de01740018637001e4bbc00687ad0e3a1e847ef87a300d2182c72280e101b600f439483c5016e00ba007c001000618dc067806f04ce0094007862f09f6192410d87d70cd6167c4ff86ff01ba10cc7228bbb014601e2007c0250c5e099c03784fb0002000c31b801d020a00a43eb866b0b3e2eec10e800f13fd0096037802504ce034c001405d8002254a014c21b00050006000858d0056165402e4001800201ac3198003005201f41e88d630e2a1d3a03ec00101ee000a014c419000301f40018cab0052192416a8000805301f400190eb004201ac5a986070c66163406d80a90b2a445c0428489117200a203ec58d0056165404280990a1e2a02035c00300d615443248e3f012218cc03f841f00fa106406d407d80061544010806f001a16340158bff156901ae00186490aa20244319807f000615446558e951f85000e03e82810005009637f806a800700940d58002804b009403e802b001a1eb438e8ab525e200be0158a5e804b000c0d580d68007000c01780b100fa0094055c029009700ac3528a5e800702c4001835d01b6000c03e80ed01ae00343d08fdf007a1e8c015860b00962d340b38b24809700343d1802b0c161ca435289a6807b00ac055400380fa02c4001800d0f46182c05380170e52105c0158918805300ac55a40258056049402581a7013200844a188b91569000e06b81250006009408e400381ae049400b81cb005600f43d1877110460194050800300520c2205bc02b016e2fec8a78a24816f00ac96890ef146502c605b8017016224e40b540b1927202c205bc02b016e01740a280d6816f182c00687a501b602dc86480211272311a05bc00d0f46036c3d08fdf00fa02dc37f8085091200ac03e8a5f00563f3455a40b78056182c50487290157139c8dc82e7164901f603e809f8f62036a03ec06f10ba033c03e809f13d602ac139806f0dfe00343d6871d0c6e0c1416b8838813f01bc05582730fae00343d187a50056182c62387290042233c04f40ab84e600343d1802b0c16282439484e7150101f607a806e80eb01d431b80aa80d318dc03e806901570664977407d805625cc03ac06f1d3101a64b9802b80d204940154069805601a40ac80f701c501a603a806f00d229643528a9680d3039400687a30ee201a40e58eb500ea01bc03e802b016e03dc05540e5801a1e8c3b88069039601d403e80e5016e295c03e8069039600343d1877101ca02dc0378a890b560032072c00d01d21e8a034c02b05aa01d431b8069017606a4160812f0db2091a034c01700fa01a4942806f115501a6034802b00fa01d403785c10b7603940408a7b0132295c23f92db09fe054a072c5c1151101a6037807d001a1e94305802100d22a24305800d0f4a01a403a807d14f6026452b847f1fdd02ae59486a5178901d603e80ed00560b4403e80ab01ca170408080d100e9040600687a3015603a60728ab71519039603e8a7a8157072c015807d001a1e8c055808501ca0cdc0378a8905a203240d581a70042026424388b881cb1dc42b285690a86170494b40ab80560b4400687a30e921dc403e80ed0396039405584dd03d2159407485e31cc503a63b885690b8229ea072cb69001901f6015807d01731924050407d83ce00343d187870ee200ac0408b5b0b76151425d402b80fa02042ae802b16b20b4c27e80aa80fb02e4010802b068a00342dd87a50c1601f40d5802a8173012c01540ad8752017e2698020808f1fdc010402b808e017c01584190171011e072802b808e045c3b8855d0c1601bc27d80ad1e2200ac50488470e5100ae04a802b08323e5402f832d15ee20a2056c27f0201027e212815715ad011e074813d015a011c080800d0f423f7c08b805f0c162734429809f05ce1ca2074c0d3015b221c080813d015a014402f89cc815b105c09e805f015a26e42ff8fef01d2008209ec419020202e42af862f01b904062ae8100822f15743d1800d020300bc20d80e281c313dc324808302de49c2023c0e300be27a4006804713c502e608b860b0172040409e86a51372295c0708a60827b182c54489cd1576038641391d30f4a038205cc117027a295c54482dd017225aa09ec13d0d4a29646bb8337010a36042ca8a60827b2a5c19b84e90965045e2e180e593721a944e640e1865a0ccc4b180851942008205cd0610f5a1c7490389bc816f170445b40b38b321bfc3058021016602dc0d48937078a258a05bc0b30b32125c37f860b17561bbc4c683c50042166437f875519b222c420f85f90c062bcc06e8bbc80eb)) (q (ReplayFast.packedGroup 6 0x32e03b8df48193009406e40c5824a0372061c4010fd501f626f84e300f902ee15580b1100102de012802b00f200bc9768778807302440a680e50072033a042c383010902ce1bd808481630df4042407380e60212057c37f010901de03b808481431214042409f86f2021204ec47d0109008626b802081331364010409589e20082049c42b0041022e325802080d71bfc189406980064bba02ecf5b0029015e0c686b4804b00bc1408f29002a01e401280db007a01060988020807b0b7402884df10ee177c02b402581ee00f404080e101be009402882811e521c3c3af828101ca049403785951bc20212012c0410c960094010403d802a01e4017803d01b60b7437480ba807b00f4010801500f20a04794802f00a20b74105403d807a020409980db00ba02e4048405d89ce00f40408069002a01e41408f29005e014402e4069805e01442ef86210c3e01d406f859519560b544f38033010a0ea4068809100de2aa406d403d8c96005403c82811e520394017805105ba010439487b31b76423c3e29131075200f2020c2270176010400b403d8cce178427f803d05950096270802480bb0b74847405781fe187c06f405180ae014404040578b7e16f42dd802b01221f8c07240518c92012c07285c30b8200ac05080908097000c1404041824a00aa014c00301150096092806e80332cf40a390b0801b15ec795400b874a434412b4003801600343eb80030c4a19ac44381cc8017000c00c85971272002a00cc0030b3a0314042400b801a1ec406d8025000616742cb80190c8e002c050885d151e4b0c042801114f60674548400b8006165c0148973000600942cb8029151e218c27d800b0b3a02144e2801121de1c643618bed025500a6014860d004a000c2ce8085008226fc40b88630022478c02889bc8083183400580030b3a021431287b104d6073c15d80110cda218c16b8017200100a6306802500061674042896d0ffe218c00891e300a225aa012c0030b3a021404f847d0f62165c323802501420b548bb8021084210d400b8237245a2a02012c0030b3a02143d8800b0b2e10d400b80db046e183c02a90f71389000e00c87b101be003402080cb01ca150c0148435002e0094006804100961f5c31782f9000500a6025800d0082032c072801900ae170c014806880af010400680cb01ba006406f800d01961ec4072804b0a862d4401480168097003402080cb0162024400680410196006406f87b101ca150c06e805c8083217403786470142024c072801901be117c048400b801601e4648800c8017002c02080c300190106005885d0c8e02842ce808500961f0c16a80c90042296421080190f6200345308a57015e0102025c59714bd002e2cb800d1922297c3d880190b2e167400687d71922015c64b800b13fe0ea4443808501b6293c0288a5680170b5c0fa81d9044227ac52f8da50ede1de43ae86ed12ce26e40408211025a21bc1298f2f046a09ec14a809d2546002c2bd804a80af00645304055801e165c4b9403b86660212013c0dd0ff1003600686250032191c2ce8ccf004e065402a803b08c219aa02ac0f106e900ee0068625058a009c0ca810d18d611e2013c00d0b3a189400c8647094e42c4335806b007600348588147001a16743128019094e021416285970c8e19ac03580c5159e0cbc216841f03b213fc5e880950f6202641ac8057004e01540ec8675002e39c46da837d0096307423e8a1720c9026620f846b01f20b0c0858054812b0b1400686250932108c59f902080d703c475b4027804e200202ac95512be2564505895a801b006472580550032037c0718005001a0ae202ac09100321ec402a8599144201ac02a821b0126166404280f50c5a0cbc00c80df00de0cc407180d31eaa15c4791406b80aa086c04980f50396166404280810f62036c03788a1028639ec01040558032037c0728f290b8201ac06e801500aa003c03a86f900f101ae07285c10032037c2a187b100bb036c2738b5080ab1ec43239145002d012e7998e6f04563cf200cc0190b2a014c87d4019809639e40e887b10c8e10342c9858d0cfa03945a980810b76151400c8c3b0486005c012c0dd16a100662c9858d01ca07442068e790cfa2d4c04085450b2a1ec432c802515ae026400c88b300d63c44761802100ba137c58540258b2607442068e790cfa012c2ca82ed0fae0ae401280a502c2090401540258b261f5c73c82ed0572098c0e8840d0cfa163402582d503b205844468024809739e40e880950b261e2c0288ad707c60bb4131826119560ae404088f9001d00f60a788ba802b06ac0d382d1024a005449984b501121aa40418011010a08c40508af1016e38ec03b800e802b0054040803d0432068479389a8807b005404082d10462090c11f805502d9005620b859501be106c208803d0376005411880e505a2012c5d7877d01c615fa025c0df0b42038201ecf27192206bc97f82af0022037c11880e50a8a168416881250262019404d802101ce42dc10780ed0b8e02cc01e8107009503b6072886702821e22074c59501bd0006000813881cb000455940e380020962070c00102a9037e0008ab881bb00040fb40d780022aaa069c001215d033e00081ea816f00040eb40b380021ce2058c001141902ae00081148153000497440a3800221aa04cc00111b5) (q (ReplayFast.packedGroup 6 0xc010835300de114c008809101ae24b201dc04b025e089c8a280cb06a620140b88ef91c4e04bc76281210f3e026c745401b806200f4022802d00962884002812f004207645708227228a032c0dc8805012a3be471380031f26093406a82750dea310c9208c790186023c00d8fb11f660fd40c24031807a0114016804b144200c45708003007a310c9208c79011e010a018c03d008a00b4510888c805b13f41e68045025e032c001809100960764022812f004203a40f181fb003a00b401880a700d631e40c7801b0076035c06380c5019208e405e40e98006012c0ec8045000a0244097888d01ae3e447a0824d08a2026c744404599aa008200dc01b1c49010e002813b018e001402280430af64522073c05b25ea01fa04ec09d10010396001897a816f02dc01a80c8804b009408c40e3804a04fa007c181001d0386012894081bf21ec00740dd804a3ac206bc02512f9034e151800e81a300946eb40cf804a4ada065d04d001d03260128aca818f00944f940c5804a273a05fc025064d02f601281f4816f009440e40b5804a31aa056c025225d02ae159800e8153128c00740a78c82003a051c627001d02660128a588127009417d4091804a0bda047c02505f902360128a60811700944b34085804a297a03fc02514cd01f60128a3e80f7009415b40798c86003a03ac025137101be258800e80d7023c05f40698ae2130a032c09501d5017e050803501090176007832b0b2e292a02dc02505ba466202bc4a7001d014e1ba80011e110096007807b0c860092028c593001d00f62f4800e80330064007403b9e8a3d0c0598df4804b003c0178025058e373c0154025801e00bc2cb800106a600ec08f803d01120684029812f00a2076404d92ff00ba058c85b802504c21fa46298057022101461a98f4300ae37d201ec00f0b2e000c01d81cb00a2043c08f8001005e06ac0448053183a04bc02d85030079016e1a98fb71c5e015e03b880480a30194028403b80760042028c09b150900ee6e7800e8073140c0494037801e189c27f850308f202546c6805e805f1674007402b811204ba014c029005638d40578fc88057027c0598e3680533f1c71980b11f89008685e800e802b170400a400f8002003a00ac03b1749003e00180290042005c0078e9f00a200bc06d872d0ed2005403a82af01a235fc010802585a6009200ac02901b601bc01080150056000c0178e9f00a2235c36480cf010100960458038801f000c0108015001e4bbc0ec400f804200540078037002e00ac02b806901ca0cac074802480af008400a8056806f0084001814d019233b405e402983560082012c06f00a2390c01b402180f200840018025005600bc74f8051002e1ca438b805a804301bc03c80291d3e000c01782dd00421064048405ba29e003a010c003005e0534274802109fe038a014c07900de000c74f8051005e009416e802b0052016c27491b1001d016e20b8090805300d401480e480af012c06e404789c202d400b403d85a600e604a8082806702742ea40279bea3b840908ea28003049401c81d90001006e7d280b31f4d0006831803300020af4019803d002a00e4008801b01ba0224013403d800200cc15f8039000602ac17b80c51e8100e600d80330051006e2cc801b00022dfa00dc0330006037c05380dd03b200e401980a701ca150c001800109f604dc00d40398066000415c82f701563d0200dc08100ea00ac01780e1003500ce24c80010c4e06542118b3e800300042cb800100521664000c4fb007a216c01e8033138a00e4000915d00ae0204108849900f6297c4b990ef0e2e1e1c0018593156a0234557403d8002457401c803d0a8215140408df100ad00f600086350b3a1b7c8ae8341093201ec019804720c600e407e86d50b26000c0ec805b065a03bc21180db0022016463c847502121afc035803d0fe101ae49c85610d8a1dda02bc0fd00b612643f880c700ae16ca023c001093218d42f484190b3a0a4a01ec817107a14c44394001800200e408280fd006600f4985833f065a028c3f880030102039406e8cd1016e003a01ec00120c600e401982c1002203740ec90f3004f032c007400180024c2c01c82d3006600f40818026807b000498582d320c602240978082804f03740ec85cd0105000601c80fd035600cc1698001020a0394211832d0146057401e804700d60cfc3f89223010202642a2802680d7011c01c803305a600040d580530079011e01c82d30356114c831801108461bfc06b806b00b21aa4041403d82ba00cc051845320c6004408280fd1e5203940778635084611cc861804702120c643f880810a8a00f437f80d700b2311c3618128807b0cb4072802780fa009a01ccd6901b6498400180e50072170c211845d065a49c46b491df1a7e00cc0548d0517aa02b41968f2901ca18d4051802f0e1201e401e92f101161c5c03f87710a821582056c0dd03b203ea054c00301ca170c794802f0122139c38786830e8613fc28180ad07b100e6930803300550086012802b005e13a402887b322620f3401c814d01a6039427b80e7010202a41ed9127059a0ea401040e7829a13dc07280510e1e1d7c3d99131026e01e445a856081c70394028870f0ebe42342ee856081a70b740d5807881a3036c720806e819f025409b40b5811602d2010c14f0041) (ReplayFast.packedGroup 6 0xf0006000402889750c3e00146c8400381ca00060018001009601445574003809600040018ab50c3e0014000800300122ad2000c001000600bc0038a97006a002c009800d0042004405080150e961cd402f40158002000c00d8a96801b000c00380511576003c529800d0002001c00180511576150c0178a97006a0c7c57b8565151202040e581c30031004e000800300a2001c55d8543005e2a5c01a800f00ee00440108a53002615941038c488027000c0288007157600bc03b80110042294c007800d8ede1bdc848400b800200bc0018007152e00d4028800f139a009400a802100ee0042003c001005e014400780070042004403b800d001626fc54880131835002e028800d001e00bc0038021002201dc01a80150016271a00ac8c300272624011400d800200bc003805100162a440068bcd05aa011a006c0010042004454880350142429458180810b820072005c61f000a00266c8800e800f000c003800901ce004a004c001000e1574005800f005e014400682df1e0618843e287c70ee21d243bd9303152200d457b8081002a036c20c8009150500560008a9100660192006c001148a00d45268015214a290c05c8080800f00042ae800b00a2001c00b801f001e00fc781800d138d007e4db805d1499001e0d48006801f00bc007804b0109003e028808d001e000c03f400f8002150c0458099006a003c03a85c301a215a43bb87370ede1c9c002915900fa0084008807700bd003e001800e80371754020400f80fe012c00780510119003e042808b000a003c03e93030f061a2c1db400f8042000400880850116026400d802f006a01dc05082d501121aa471d808309860d4c1f78e1e801b1f24981400b80a20014557800b000a003400785c10b76020400ec0b91505006601784190032006c04e80da801f183400782df0f72004e32e84dd0122032c283804d2031003e002808c801b00140058975011a001416f89c70b863f3c0e789870e2e083c3b8912b01024b2c2b1400b800a01445264005805e012c000800b001a2594006865d012215d4002800f00e2006c009805b0051004e03891b3098600e2007c575005e171c006800e800b00bc2ba85c7001a0014007c0070102363400d85b3004e0782002c0190096171c0408005001a002c32e81230aea44f40fd809101ce00f2002c005005e15d42e3800b001a0294462865d0096003c5838013000201a2009c06d006a000457a400f809607642ba88c5003644f47498091005201b400080b6800b003401780a30036001402585750b9a37f401d8dfb03f600b404f801d1bf2000404b400d804200442ba80c1002600bc0068b4f0096076401080a1001e007c09380af01623a947a680011ddd007e00980c1001a00bc02580a1001e15d45a781d90086008401d801f1bee197c05a8dfe801f01240008148801b00bc00980c10042006c2ba800d009603cc0ec800f169e3d42007c01b0aea15ec0158f2a801b004c02581d90182010c00d85c70cba003416e80bd1bfa01dc045400d8aea2d3c021801b001e01dc006400f801e38dc2bd801f1c1500362ba8b4f0096076400d8073008a007c018800d1ea100c601b804f0af600c43dd8f8e809f3d743dd8f56808b006c2ba8fc91e9615ec7ce8f6f0f7642b47c44013818215d419280c10086004c017801b0aea011403b804f1c7a15ec0158e0a809f016407b80da808b004c017804501420126000896c808b15d4060802f0ba2173c02780450af60122027c01b005700ac0f08aea8093019c0218013005e012c113801b0cba382c03980b31ee63d7410f82e31ede038417580ea808b17442e785c7001603040218013005e089c00d800f00c201cc02480451ee9012600d801f1f9200c4171821e808b089c00d865d0cfe3e3c10c8031043e05f417180931f91010e0108b3c8027008432e8012807b38d42bd8e04807737bc2bd8dfa801700bc01d85c70102012c04282850c3e15d432e808b01c600f403a913d03f6024402d86fb00361bf47b787610b0202c40058e04807b012c1428575044e2d042aa81cf03b202cc058801b00023cac7a791b303f500ee01d861f00aa079416f827d20d100ee16f861f0c1a150c01d830525ae1c5a01dc5e705be187c835841f0146006c08491410f9500e60fd80ba806f09840674005a5fa0012007c00f000900c606f8004805b0704002402b85320012013c135000900860558004803f0a54002401b80f20012003c07b000b000c01e8051000e008402b80a90096009c018846908c600dc01c8005005600b2002c01b050a014c1ba801f0622021c7138ddb1c5e372c0248063030e036408986b9045a06c40d98005215a384201cc04f1bea00b40df403783962b84027802d06e9009e02580070042015c0548001073a0d4c26191b3025e0f346fa802701ba026c06781f9043a36f470c888d1c4a095422840278042000402580a906a6130c1ae4007804202a400380770042015c0084007800e01c4010805701520004018846908c631e4784804b002225ec57087cd006e009c04d85d9183900c601080570036046c056402d8036033407080d28037008405f8051004202a4022803d005a000c0258031061a25ec00d803b0a2a010c0008017100a1ca47a187c5183a048c05e8cc5006f00e401b40438096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34999 : (runProg 6 (evenMask 217) (s34999,get4 s34999 0) p34999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h78 h80 h84 h90 h93 h104 h107 h116 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34999 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4130 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5257,Z971,Z971⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5849,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2960 121),(R Z6807 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4347,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z5367 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z6118,Z2255,Z2255⟩,⟨Z3326,(R (R Z6982 u28 28) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4784 u26 26) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2403,(R Z6400 u119 119),Z2403,Z2403⟩,⟨Z3589,(R Z7254 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z5116 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5688,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2637 u52 52),Z6592,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3789,(R Z7643 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4227,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1073 u93 93),Z5288,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6835 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4486,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1386,(R (R Z5395 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u107 Z2275 107),Z6180,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3376,Z7046,Z3376,Z3376⟩⟩,⟨⟨Z548,Z4831,Z548,Z548⟩,⟨(R u65 Z1698 65),Z5600,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2444 107),Z6436,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3632,Z7379,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5156 u84 84),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5712,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2719,Z6658,Z2719,Z2719⟩,⟨Z3858,(R Z7708 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4267 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5315 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨(R u116 Z3105 116),Z6888,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5417 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2316 u61 61),Z6240,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3430,(R Z7124 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z586,Z4867,Z586,Z586⟩,⟨Z1743,Z5631,Z1743,Z1743⟩,⟨Z2507,(R (R Z6494 u28 28) u88 88),Z2507,Z2507⟩,⟨Z3672,(R Z7522 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5200 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,Z5746,Z1914,Z1914⟩,⟨(R u62 Z2789 62),Z6727,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3880,(R Z7763 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4296 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2216 107),(R Z6062 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6924,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1566 29),Z5452,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 Z2354 62),Z6354,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3515,(R Z7205 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z5071 u84 84),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1771,Z5659,Z1771,Z1771⟩,⟨(R Z2581 u52 52),(R Z6534 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3757,(R Z7589 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5235,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1952 104),Z5782,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2941 57),Z6760,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4162 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5262,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5859,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6811,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4366,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1358,(R (R Z5372 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2259,(R Z6128 u88 88),Z2259,Z2259⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4789 u26 26) u90 90),Z493,Z493⟩,⟨(R u80 Z1635 80),Z5498,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2425,(R Z6408 u88 88),Z2425,Z2425⟩,⟨Z3595,Z7274,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R Z5127 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2649 116),Z6608,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3805,Z7656,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5982,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),(R Z6841 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4506,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1391,(R (R Z5399 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2279,(R Z6194 u28 28),Z2279,Z2279⟩,⟨Z3385,(R Z7096 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4839,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),Z5604,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2455,(R Z6450 u88 88),Z2455,Z2455⟩,⟨Z3642,Z7494,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5171 u84 84),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R Z6672 u119 119),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3862,(R Z7735 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4274 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5320 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2162,Z6020,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6897,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4586,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5435,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2323,(R Z6256 u28 28),Z2323,Z2323⟩,⟨Z3443,(R Z7131 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z590 80),Z4897,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6502 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R (R Z7530 u28 28) u119 119),Z3708,Z3708⟩⟩,⟨⟨Z859,(R (R Z5204 u26 26) u90 90),Z859,Z859⟩,⟨Z1922,Z5761,Z1922,Z1922⟩,⟨Z2837,(R Z6737 u88 88),Z2837,Z2837⟩,⟨Z3884,Z7778,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1187,(R (R Z5352 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u107 Z2224 107),Z6074,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3256,(R Z6931 u119 119),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z430 65),(R Z4755 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,Z5458,Z1585,Z1585⟩,⟨(R u62 Z2365 62),(R Z6360 u88 88),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1790 u43 43),Z5665,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2586 u52 52),(R Z6548 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3762,(R Z7594 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z935,Z5240,Z935,Z935⟩,⟨(R u104 Z1961 104),Z5817,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6769 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4184 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1032 29),Z5269,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5950 u119 119),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4432,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,(R (R Z5377 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2264 u43 43),Z6136,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3352,Z7009,Z3352,Z3352⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4794 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨Z2430,Z6414,Z2430,Z2430⟩,⟨Z3610,(R Z7309 u88 88),Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5138 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u104 Z1851 104),Z5700,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u116 Z2695 116),Z6620,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3824,(R (R Z7688 u28 28) u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4251,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,Z5301,Z1089,Z1089⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6847 u28 28) u119 119),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4528,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1427,(R (R Z5404 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2284,Z6204,Z2284,Z2284⟩,⟨Z3412,Z7101,Z3412,Z3412⟩⟩,⟨⟨Z575,Z4845,Z575,Z575⟩,⟨Z1723,Z5611,Z1723,Z1723⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),Z6462,(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3649,Z7503,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R Z5176 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨Z2764,(R Z6708 u119 119),Z2764,Z2764⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4284 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R u126 Z3198 126),(R Z6907 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4645,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),Z5441,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,Z6268,Z2339,Z2339⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩,⟨⟨(R u29 Z615 29),(R Z5060 u84 84),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1758,Z5643,Z1758,Z1758⟩,⟨(R u121 Z2544 121),(R Z6510 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3733,Z7548,Z3733,Z3733⟩⟩,⟨⟨Z887,Z5210,Z887,Z887⟩,⟨Z1930,Z5767,Z1930,Z1930⟩,⟨Z2843,Z6744,Z2843,Z2843⟩,⟨(R (R Z3986 u26 26) u90 90),Z7827,(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u26 26) u90 90),Z141,Z141⟩,⟨Z1199,(R (R Z5357 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u107 Z2237 107),Z6086,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3261 u119 119) u128 128),Z6955,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4772,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1597,Z5467,Z1597,Z1597⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6368,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3546,(R Z7228 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u107 Z1805 107),Z5670,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2602 116),(R Z6560 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3776,Z7605,Z3776,Z3776⟩⟩,⟨⟨Z943,Z5245,Z943,Z943⟩,⟨(R Z1975 u118 118),Z5831,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),Z6794,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,Z5275,Z1053,Z1053⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5960,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z3019 57),(R (R Z6829 u28 28) u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4466,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R (R Z5390 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u107 Z2271 107),Z6148,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩,⟨⟨(R u107 Z535 107),Z4800,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),Z6424,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),(R Z5151 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1857 104),Z5707,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6638,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3837,(R (R Z7693 u28 28) u88 88),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4262 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z5308,Z1107,Z1107⟩,⟨Z2141,Z5998,Z2141,Z2141⟩,⟨(R (R Z3092 u52 52) u64 64),Z6856,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4558,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5410 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2297,Z6218,Z2297,Z2297⟩,⟨Z3424,Z7114,Z3424,Z3424⟩⟩,⟨⟨Z582,Z4861,Z582,Z582⟩,⟨Z1734,Z5616,Z1734,Z1734⟩,⟨(R u104 (R u80 Z2489 80) 104),Z6478,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3661,(R Z7513 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5195 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,Z5737,Z1903,Z1903⟩,⟨(R Z2771 u119 119),Z6719,(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3876,(R (R Z7747 u28 28) u119 119),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4291 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6056,Z2185,Z2185⟩,⟨(R u126 Z3209 126),Z6919,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1554 29),Z5446,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2346,Z6284,Z2346,Z2346⟩,⟨Z3505,(R Z7169 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z632 78),(R Z5066 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1762,Z5653,Z1762,Z1762⟩,⟨(R u121 Z2551 121),(R Z6522 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3739,(R (R Z7578 u28 28) u88 88),Z3739,Z3739⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5215,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z5775,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2936 57),(R Z6753 u88 88),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4002⟩⟩,⟨⟨⟨Z162,Z4330,Z162,Z162⟩,⟨(R Z1207 u56 56),(R (R Z5362 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2241 107),Z6104,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3320,(R Z6972 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z467 78),Z4778,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1602 u93 93),Z5472,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2391 126),Z6380,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7249 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1820,Z5683,Z1820,Z1820⟩,⟨Z2631,Z6576,Z2631,Z2631⟩,⟨Z3783,(R (R Z7633 u28 28) u88 88),Z3783,Z3783⟩⟩,⟨⟨(R Z966 u84 84),Z5250,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6798,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4142 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,Z5258,Z973,Z973⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5852,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z189 u72 72),Z4348,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5368 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z6120,Z2256,Z2256⟩,⟨Z3331,(R Z6983 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z481,(R (R Z4786 u26 26) u90 90),Z481,Z481⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2404,Z6402,Z2404,Z2404⟩,⟨Z3591,(R (R Z7256 u28 28) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z5117 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5689,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 Z2642 116),(R Z6600 u119 119),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3792,(R Z7644 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u93 93),Z5291,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5976,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),(R (R Z6838 u88 88) u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z270,Z4487,Z270,Z270⟩,⟨Z1388,(R (R Z5396 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2276 107),Z6184,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3378,(R Z7085 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z550,Z4832,Z550,Z550⟩,⟨(R u65 Z1700 65),Z5601,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2446 107),Z6440,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3633,Z7489,Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5165 u84 84),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u104 Z1862 104),Z5713,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2723,Z6660,Z2723,Z2723⟩,⟨Z3859,(R Z7714 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4270 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5316 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2157,Z6008,Z2157,Z2157⟩,⟨(R u116 Z3117 116),(R Z6891 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4576,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u29 Z1459 29),Z5431,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R Z2318 u61 61),Z6244,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3434,(R Z7128 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z587,Z4883,Z587,Z587⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R (R Z6496 u28 28) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R Z7523 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5201 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5748,Z1919,Z1919⟩,⟨(R u62 Z2790 62),Z6731,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3881,(R (R Z7765 u28 28) u119 119),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4298 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5348 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2220 107),(R Z6064 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6925,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1569 29),Z5453,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 Z2356 62),Z6356,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3517,Z7208,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5072 u84 84),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R Z1787 u43 43),Z5661,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2582 u52 52),(R Z6536 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3758,(R Z7590 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z917,Z5236,Z917,Z917⟩,⟨(R u104 Z1954 104),Z5784,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2945 57),Z6765,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4170 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5264,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z5864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z194,Z4367,Z194,Z194⟩,⟨(R Z1363 u28 28),(R (R Z5374 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3339,(R Z6993 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z514,(R (R Z4791 u26 26) u90 90),Z514,Z514⟩,⟨(R u80 Z1638 80),Z5502,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2426 u43 43),(R Z6409 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3596,Z7287,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5128 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1848,Z5694,Z1848,Z1848⟩,⟨(R Z2665 u119 119),Z6614,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3806,Z7660,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,Z5296,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5984,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3055 121),(R Z6842 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4510,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1392,(R (R Z5401 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2280,(R Z6196 u28 28),Z2280,Z2280⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4841,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1706,Z5607,Z1706,Z1706⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6452 u88 88),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3644,Z7497,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5172 u84 84),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1879,Z5726,Z1879,Z1879⟩,⟨(R Z2743 u61 61),Z6690,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3863,(R Z7737 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4275 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R Z5321 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z6026 u119 119),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6903,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4587,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5437,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2332,Z6260,Z2332,Z2332⟩,⟨Z3445,(R Z7133 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z591 80),Z4900,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1753,Z5637,Z1753,Z1753⟩,⟨(R u121 Z2538 121),(R Z6504 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3712,Z7535,Z3712,Z3712⟩⟩,⟨⟨Z864,(R (R Z5206 u26 26) u90 90),Z864,Z864⟩,⟨Z1923,Z5762,Z1923,Z1923⟩,⟨Z2838,(R Z6738 u28 28),Z2838,Z2838⟩,⟨Z3886,Z7800,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R (R Z5353 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u107 Z2226 107),Z6076,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6949 u28 28),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4756 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1586,Z5460,Z1586,Z1586⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3528,Z7220,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1791 u43 43),Z5666,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2589 116),(R Z6554 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3763,(R (R Z7596 u28 28) u119 119),Z3763,Z3763⟩⟩,⟨⟨Z938,Z5241,Z938,Z938⟩,⟨(R u104 Z1963 104),Z5821,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2949 121),Z6772,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4187 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u29 Z1038 29),Z5270,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5954,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6821,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4444,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R (R Z5378 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2266 u43 43),Z6138,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3353,Z7016,Z3353,Z3353⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4795 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1663 1),Z5588,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2432 107),Z6416,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1852 116),Z5701,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6626 u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3830,(R (R Z7689 u28 28) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4254 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),Z5302,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4532,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1430,(R (R Z5406 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2287,Z6208,Z2287,Z2287⟩,⟨Z3413,(R Z7106 u119 119),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z577 80),Z4847,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1724,Z5612,Z1724,Z1724⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6464,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3651,Z7505,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z5177 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5732,Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u119 119),Z6713,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3873,(R Z7742 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4286 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6048,Z2177,Z2177⟩,⟨(R u126 Z3199 126),Z6910,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4646,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5442,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3500,(R Z7151 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u29 Z618 29),(R Z5062 u84 84),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1759,Z5646,Z1759,Z1759⟩,⟨(R u121 Z2547 121),(R Z6512 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R Z7568 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨Z1931,Z5768,Z1931,Z1931⟩,⟨(R Z2848 u56 56),(R Z6747 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z4312 u26 26) u90 90),Z159,Z159⟩,⟨Z1203,(R (R Z5358 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u107 Z2238 107),Z6090,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z462 u14 14),Z4773,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1598,Z5468,Z1598,Z1598⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R (R Z7238 u28 28) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u107 Z1808 107),Z5671,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2611 u118 118),(R (R Z6566 u28 28) u119 119),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3778,Z7608,Z3778,Z3778⟩⟩,⟨⟨Z954,Z5246,Z954,Z954⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6795 u88 88),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4207,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,Z5276,Z1056,Z1056⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5962,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3020 57),(R Z6830 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4472,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R (R Z5391 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u107 Z2272 107),Z6154,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3372,Z7040,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z538 107),Z4812,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6426,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3618,(R Z7356 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),(R Z5152 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1858 116),Z5709,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2706 116),Z6642,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3839,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4263 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z5309,Z1108,Z1108⟩,⟨Z2145,Z6000,Z2145,Z2145⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6859,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1443 u90 90),(R (R Z5411 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2304,Z6222,Z2304,Z2304⟩,⟨Z3425,(R (R Z7118 u28 28) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z583 80),Z4862,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨(R u104 Z2491 104),Z6484,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3663,(R Z7514 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5196 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5739,Z1905,Z1905⟩,⟨(R u62 Z2777 62),(R Z6720 u88 88),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3877,(R Z7748 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4292 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R Z5344 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z6057 u88 88),Z2186,Z2186⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6920,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u29 Z1556 29),Z5447,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2347,(R Z6292 u119 119),Z2347,Z2347⟩,⟨Z3509,Z7202,Z3509,Z3509⟩⟩,⟨⟨(R Z651 u93 93),(R Z5067 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1763,Z5655,Z1763,Z1763⟩,⟨Z2556,(R Z6524 u88 88),Z2556,Z2556⟩,⟨Z3754,(R Z7581 u88 88),Z3754,Z3754⟩⟩,⟨⟨(R Z913 u84 84),Z5218,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1949,Z5777,Z1949,Z1949⟩,⟨(R u57 Z2937 57),(R Z6754 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4004⟩⟩,⟨⟨⟨Z163,Z4332,Z163,Z163⟩,⟨Z1235,(R (R Z5363 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩,⟨⟨Z470,Z4779,Z470,Z470⟩,⟨(R Z1603 u93 93),Z5487,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6386,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3575,(R Z7250 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z3784,(R Z7634 u88 88),Z3784,Z3784⟩⟩,⟨⟨(R Z967 u84 84),Z5251,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4150 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,Z5260,Z976,Z976⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5856,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4356,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1341,(R (R Z5369 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2257,Z6124,Z2257,Z2257⟩,⟨Z3333,(R Z6985 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4787 u26 26) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5494,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2417,Z6404,Z2417,Z2417⟩,⟨Z3593,Z7265,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R Z5120 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1845 104),Z5691,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2643 116),Z6602,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3801,(R Z7646 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u93 93),Z5292,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R Z6839 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4488,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1389,(R (R Z5397 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u107 Z2277 107),Z6188,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩,⟨⟨Z555,Z4834,Z555,Z555⟩,⟨(R u65 Z1701 65),Z5602,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R Z6446 u119 119),Z2451,Z2451⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z794 80),(R Z5167 u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5715,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2735,Z6664,Z2735,Z2735⟩,⟨Z3860,(R Z7733 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4271 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1127 u118 118),(R (R Z5317 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2159,Z6014,Z2159,Z2159⟩,⟨(R Z3120 u128 128),Z6893,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u29 Z1461 29),Z5432,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R Z2319 u61 61),Z6248,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3437,(R Z7129 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z588,Z4887,Z588,Z588⟩,⟨Z1749,Z5633,Z1749,Z1749⟩,⟨(R u57 Z2512 57),(R Z6498 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,(R Z7524 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5202 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1920,Z5749,Z1920,Z1920⟩,⟨(R u62 Z2792 62),Z6734,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3882,Z7769,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5350 u26 26) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u107 Z2221 107),Z6068,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6926,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4730,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1578,Z5454,Z1578,Z1578⟩,⟨(R u62 Z2360 62),(R Z6357 u88 88),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3519,Z7211,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨(R Z2584 u52 52),(R Z6538 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z926,Z5237,Z926,Z926⟩,⟨Z1955,Z5785,Z1955,Z1955⟩,⟨(R u57 Z2946 57),Z6766,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4171 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5266,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5871,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5375 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R Z6132 u28 28),Z2261,Z2261⟩,⟨Z3341,(R Z6994 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4792 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u80 Z1644 80),Z5505,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2427 u43 43),(R Z6410 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3606,(R Z7289 u119 119),Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5132 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u104 Z1849 104),Z5696,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6616,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3818,Z7663,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5297,Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5986 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6844 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4511,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,(R (R Z5402 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2281,Z6200,Z2281,Z2281⟩,⟨Z3388,Z7099,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z573 80),Z4842,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1712,Z5609,Z1712,Z1712⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6456 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3645,(R Z7501 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),(R Z5173 u84 84),(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1885,Z5728,Z1885,Z1885⟩,⟨(R Z2744 u61 61),(R Z6698 u119 119),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3864,(R Z7738 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4282 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,(R Z6028 u119 119),Z2166,Z2166⟩,⟨(R u62 Z3191 62),Z6905,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4624,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5438,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2334,Z6262,Z2334,Z2334⟩,⟨Z3449,(R Z7134 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z596,Z4903,Z596,Z596⟩,⟨Z1755,Z5639,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6506 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,Z7539,Z3713,Z3713⟩⟩,⟨⟨Z868,(R (R Z5207 u26 26) u90 90),Z868,Z868⟩,⟨Z1924,Z5763,Z1924,Z1924⟩,⟨Z2839,Z6741,Z2839,Z2839⟩,⟨(R Z3978 u84 84),Z7812,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4309 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1194,(R (R Z5355 u26 26) u90 90),Z1194,Z1194⟩,⟨(R u107 Z2233 107),Z6078,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6950,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4768 u26 26) u90 90),Z436,Z436⟩,⟨Z1588,Z5463,Z1588,Z1588⟩,⟨(R u126 Z2380 126),(R Z6364 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,Z7223,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u107 Z1796 107),Z5667,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2590 116),(R Z6556 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3764,Z7597,Z3764,Z3764⟩⟩,⟨⟨Z940,Z5242,Z940,Z940⟩,⟨(R u104 Z1965 104),Z5822,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2950 121),Z6775,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4191 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1041 29),Z5271,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u104 Z2067 104),Z5956,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R (R Z5380 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u107 Z2269 107),Z6142,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3355,Z7018,Z3355,Z3355⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4797 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1666 1),Z5590,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2433 107),Z6418,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),(R Z5149 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1855 104),Z5703,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6628 u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3833,(R (R Z7690 u28 28) u88 88),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4255 u26 26) u90 90),Z35,Z35⟩,⟨(R Z1101 u30 30),Z5305,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,Z5994,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6849,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4540,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1439,(R (R Z5407 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2294,Z6210,Z2294,Z2294⟩,⟨Z3415,(R Z7108 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z578 80),Z4848,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1726,Z5613,Z1726,Z1726⟩,⟨(R u104 Z2485 104),Z6468,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3656,Z7508,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z823 1),(R Z5189 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1900,Z5734,Z1900,Z1900⟩,⟨(R (R Z2767 u118 118) u119 119),Z6717,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3874,(R Z7744 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4288 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨(R u126 Z3205 126),Z6913,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4652,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5443,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩,⟨⟨(R Z621 u14 14),(R Z5063 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1760,Z5649,Z1760,Z1760⟩,⟨(R u121 Z2548 121),(R Z6518 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7570,Z3737,Z3737⟩⟩,⟨⟨Z909,Z5212,Z909,Z909⟩,⟨Z1934,Z5772,Z1934,Z1934⟩,⟨(R Z2850 u56 56),Z6750,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3990⟩⟩,⟨⟨⟨Z160,Z4318,Z160,Z160⟩,⟨(R Z1205 u56 56),(R (R Z5359 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2239 107),Z6092,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4774,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1600 u93 93),Z5469,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z7244 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1814,Z5680,Z1814,Z1814⟩,⟨Z2613,(R (R Z6568 u28 28) u119 119),Z2613,Z2613⟩,⟨Z3780,Z7614,Z3780,Z3780⟩⟩,⟨⟨Z958,Z5247,Z958,Z958⟩,⟨(R u7 Z1990 7),Z5837,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z6796 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),Z5285,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5964,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u57 Z3022 57),(R Z6831 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4475,Z247,Z247⟩,⟨Z1379,(R (R Z5392 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u107 Z2273 107),(R Z6168 u119 119),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3373,(R Z7043 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z540,Z4826,Z540,Z540⟩,⟨(R u65 Z1694 65),Z5597,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z6428,Z2441,Z2441⟩,⟨Z3619,(R Z7358 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R Z5153 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6644,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3840,(R Z7701 u88 88),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4264 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5312,Z1119,Z1119⟩,⟨Z2147,Z6002,Z2147,Z2147⟩,⟨(R (R Z3094 u28 28) u64 64),Z6865,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4562,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5413 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2310,Z6224,Z2310,Z2310⟩,⟨Z3427,(R Z7120 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z584 80),Z4864,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1736,Z5628,Z1736,Z1736⟩,⟨(R u104 (R u80 Z2495 80) 104),(R Z6490 u119 119),(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3665,(R Z7515 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5197 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,Z5741,Z1909,Z1909⟩,⟨(R u62 Z2780 62),(R Z6721 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3878,(R Z7750 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4294 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R Z6058 u88 88),Z2187,Z2187⟩,⟨Z3211,(R Z6922 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z4670,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u29 Z1557 29),Z5448,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨Z3510,Z7203,Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5068 u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1764,Z5656,Z1764,Z1764⟩,⟨Z2560,(R (R Z6530 u88 88) u119 119),Z2560,Z2560⟩,⟨Z3755,(R Z7584 u88 88),Z3755,Z3755⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5220,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),Z5778,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4006⟩⟩,⟨⟨⟨Z164,Z4338,Z164,Z164⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5365 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2253,Z6114,Z2253,Z2253⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z473 78),Z4782,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1604,Z5488,Z1604,Z1604⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6390,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3577,(R Z7251 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z705,(R Z5089 u84 84),Z705,Z705⟩,⟨Z1827,Z5686,Z1827,Z1827⟩,⟨(R Z2634 u52 52),Z6586,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3786,(R Z7637 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R Z968 u84 84),Z5254,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6802,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4158 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,Z5261,Z982,Z982⟩,⟨(R u71 Z2016 71),Z5858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z6810,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4364,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1352,(R (R Z5371 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2258,(R Z6126 u88 88),Z2258,Z2258⟩,⟨Z3335,(R Z6988 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4788 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5495,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6406 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,Z7268,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R Z5121 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1846,Z5692,Z1846,Z1846⟩,⟨(R u116 Z2647 116),Z6606,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3803,(R Z7648 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4238,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z5980,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4494,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1390,(R (R Z5398 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u107 Z2278 107),(R Z6192 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3384,Z7095,Z3384,Z3384⟩⟩,⟨⟨Z561,Z4837,Z561,Z561⟩,⟨(R u65 Z1703 65),Z5603,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z6448 u119 119),Z2454,Z2454⟩,⟨Z3641,Z7492,Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5168 u84 84),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u116 Z1864 116),Z5716,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2740 u61 61),(R Z6670 u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3861,(R Z7734 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4272 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5319 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2161,Z6016,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6894,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u29 Z1464 29),Z5433,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2320 u61 61),(R Z6252 u88 88),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3441,(R Z7130 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z589 80),Z4893,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1750,Z5634,Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z6500 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7527 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5203 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1921,Z5752,Z1921,Z1921⟩,⟨Z2836,Z6735,Z2836,Z2836⟩,⟨Z3883,Z7772,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1184,(R (R Z5351 u26 26) u90 90),Z1184,Z1184⟩,⟨(R u107 Z2222 107),Z6070,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6929,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1584,Z5457,Z1584,Z1584⟩,⟨(R u62 Z2362 62),(R Z6358 u88 88),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3521,(R Z7216 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1789 u43 43),Z5664,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2585,(R Z6542 u28 28),Z2585,Z2585⟩,⟨Z3760,(R Z7593 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z932,Z5239,Z932,Z932⟩,⟨Z1957,Z5788,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6768 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,Z5267,Z1023,Z1023⟩,⟨(R u104 Z2061 104),Z5942,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6818 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4430,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,(R (R Z5376 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2262,Z6134,Z2262,Z2262⟩,⟨Z3351,Z7002,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4793 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5508,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u107 Z2428 107),(R Z6412 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3609,Z7308,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5134 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5698,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u116 Z2694 116),Z6618,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,Z7669,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4250,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5299,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5988 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3057 121),(R Z6845 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4524,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1426,(R (R Z5403 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2283,Z6202,Z2283,Z2283⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩,⟨⟨Z574,Z4843,Z574,Z574⟩,⟨Z1720,Z5610,Z1720,Z1720⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z6460,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3647,(R Z7502 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z811,(R Z5174 u84 84),Z811,Z811⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨(R Z2745 u61 61),(R Z6700 u119 119),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3866,(R (R Z7740 u28 28) u119 119),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4283 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R Z5323 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6036,Z2173,Z2173⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6906 u88 88),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4628,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5439,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,⟨Z3491,(R (R Z7136 u28 28) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z599,(R (R (R Z5057 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨Z1756,Z5642,Z1756,Z1756⟩,⟨(R u121 Z2542 121),(R Z6508 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z7542,Z3729,Z3729⟩⟩,⟨⟨Z877,Z5209,Z877,Z877⟩,⟨Z1929,Z5766,Z1929,Z1929⟩,⟨Z2842,Z6742,Z2842,Z2842⟩,⟨Z3983,(R Z7814 u119 119),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4310 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1196,(R (R Z5356 u26 26) u90 90),Z1196,Z1196⟩,⟨(R u107 Z2236 107),Z6080,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3260 u128 128),Z6952,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z440,Z4771,Z440,Z440⟩,⟨Z1589,Z5466,Z1589,Z1589⟩,⟨(R u126 Z2382 126),Z6366,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,(R Z7227 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u107 Z1799 107),Z5668,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2596,(R Z6558 u28 28),Z2596,Z2596⟩,⟨Z3775,Z7601,Z3775,Z3775⟩⟩,⟨⟨Z942,Z5243,Z942,Z942⟩,⟨Z1968,Z5828,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4192 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,Z5273,Z1046,Z1046⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5958,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3018,Z6825,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R (R Z5381 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u107 Z2270 107),Z6144,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,(R Z7026 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4798 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1672 1),Z5591,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),Z6420,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3615,(R Z7354 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),(R Z5150 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5704,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6632,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3835,(R (R Z7691 u28 28) u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4256 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),Z5306,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2140,Z5996,Z2140,Z2140⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5408 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z579 80),Z4853,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨(R u80 Z2487 80),Z6472,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3658,(R (R Z7512 u28 28) u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5193 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R (R Z2769 u118 118) u119 119),Z6718,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3875,(R Z7745 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4290 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z6054,Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z6918,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,Z4660,Z387,Z387⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨Z2345,Z6280,Z2345,Z2345⟩,⟨Z3503,Z7159,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z629 78),(R Z5065 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1761,Z5652,Z1761,Z1761⟩,⟨(R u121 Z2550 121),(R Z6520 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3738,Z7574,Z3738,Z3738⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5214,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨(R u57 Z2933 57),Z6751,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3998⟩⟩,⟨⟨⟨Z161,Z4322,Z161,Z161⟩,⟨(R Z1206 u56 56),(R (R Z5361 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2240 107),(R Z6100 u119 119),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4777,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R Z1601 u93 93),Z5471,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6378,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3572,(R Z7248 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨Z2626,Z6572,Z2626,Z2626⟩,⟨Z3782,(R Z7629 u119 119),Z3782,Z3782⟩⟩,⟨⟨(R Z964 u84 84),Z5248,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z5839,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z6797,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z5287,Z1072,Z1072⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R Z6832 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4476,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1384,(R (R Z5393 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u107 Z2274 107),Z6172,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3375,Z7045,Z3375,Z3375⟩⟩,⟨⟨Z546,Z4828,Z546,Z546⟩,⟨(R u65 Z1695 65),Z5598,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z6434,Z2443,Z2443⟩,⟨Z3620,Z7370,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z5155 u84 84),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u116 Z1860 116),Z5711,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6652 u119 119),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3854,(R Z7705 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4266 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5314 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2149,Z6004,Z2149,Z2149⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6880 u119 119),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1445 u84 84),(R (R Z5414 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2313,(R Z6232 u119 119),Z2313,Z2313⟩,⟨Z3428,(R Z7121 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z585 80),Z4866,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1740,Z5630,Z1740,Z1740⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z6492 u119 119),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3668,(R Z7518 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5198 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,Z5742,Z1911,Z1911⟩,⟨(R u62 Z2781 62),Z6724,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3879,(R (R Z7753 u28 28) u119 119),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4295 u26 26) u90 90),Z88,Z88⟩,⟨(R u71 Z1167 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z6060 u88 88),Z2188,Z2188⟩,⟨Z3231,Z6923,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4691,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,Z5450,Z1560,Z1560⟩,⟨(R u62 Z2351 62),Z6352,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3512,(R Z7204 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5069 u84 84),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1765,Z5657,Z1765,Z1765⟩,⟨Z2566,(R (R Z6532 u88 88) u119 119),Z2566,Z2566⟩,⟨Z3756,(R Z7588 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z915 u90 90),Z5221,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1951 104),Z5781,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4010⟩⟩,⟨⟨⟨Z166,Z4344,Z166,Z166⟩,⟨(R u121 Z1276 121),(R (R Z5366 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6116,Z2254,Z2254⟩,⟨Z3324,Z6978,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z477 78),Z4783,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1605 u93 93),Z5489,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,Z6392,Z2401,Z2401⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R Z5101 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z5687,Z1833,Z1833⟩,⟨(R Z2635 u52 52),Z6588,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3787,(R Z7639 u88 88),Z3787,Z3787⟩⟩,⟨⟨Z969,Z5256,Z969,Z969⟩,⟨(R u7 Z1997 7),Z5848,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6803,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34999 ok34999)
