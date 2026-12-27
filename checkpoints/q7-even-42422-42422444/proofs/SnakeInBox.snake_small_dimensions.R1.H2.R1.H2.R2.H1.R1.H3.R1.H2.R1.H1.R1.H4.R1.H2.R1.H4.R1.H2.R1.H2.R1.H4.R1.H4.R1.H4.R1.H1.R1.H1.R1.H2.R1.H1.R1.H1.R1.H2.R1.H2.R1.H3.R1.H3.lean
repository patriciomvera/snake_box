import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s38770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227993) (lf 57349) (lf 57349)) (node (lf 1008911880453079196) (lf 1035940071326973976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745161) (lf 136351925076026) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 8191048000041778364428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017453136398098442) (lf 94560952975371) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068532865974057410602) (lf 7822320292945868685340) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1745107) (lf 8855464088253328293964) (lf 1745107) (lf 1745107)) (node (lf 7584161841) (lf 6494001592850987663380) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013756563) (lf 119856096297014) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 1080973869248479272) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 972865488697360416) (lf 16711885001) (lf 16711885001)) (node (lf 17249018081) (lf 7010510430214329516058) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 1117018061242564708) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691389089) (lf 8486457131592242069548) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338081) (lf 720650714149552136) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 999900283486847014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 15369347235) (lf 1080990361923141656) (lf 15369347235) (lf 15369347235)) (node (lf 14698537163) (lf 119859653066816) (lf 14698537163) (lf 14698537163)) (node (lf 16040960227) (lf 7010528436916257636364) (lf 16040960227) (lf 16040960227))) (node (node (lf 385055) (lf 136348770959384) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 8855392004271011168284) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 125358553464916) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007699) (lf 891794097059708948) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 12482723847) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 1035951066443415592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 6124949611188743929864) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 101165405372442) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 16644137080) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5570617411) (lf 136350985551916) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564909216) (lf 792708308187611144) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244337) (lf 855785095679164458) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 95668720124038) (lf 6862963500321660567580) (lf 95668720124038) (lf 95668720124038)) (node (lf 778319) (lf 9150503904843137646664) (lf 778319) (lf 778319)) (node (lf 7315693645) (lf 8191264172823892541452) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 9328574504) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 14967005383) (lf 8855473106447699329120) (lf 14967005383) (lf 14967005383)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 1026930675532202056) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155389082) (lf 900814488306368556) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 7453151213295266594824) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 7969786161343779700768) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 123151745089560) (lf 10805829783) (lf 10805829783)) (node (lf 14295867593) (lf 13690830902) (lf 14295867593) (lf 14295867593)) (node (lf 1603345246266892386) (lf 8191264170624869285896) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3408193) (lf 891817192172601406) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13422895238) (lf 3187075) (lf 13422895238) (lf 13422895238)) (node (lf 10994520702001000833034) (lf 7084387479601361141788) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6510207049) (lf 9150666034429723279432) (lf 6510207049) (lf 6510207049)) (node (lf 13503521126143398363182) (lf 828747003763834900) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 1138728) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 1026922976333217832) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287332377) (lf 666609718516678668) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905708208312) (lf 7969885235038023893014) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 102815008776339) (lf 1117009264881107028) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732412989545260630046) (lf 9150449846254446313516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312652513886286) (lf 5903651732698609958920) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3277083) (lf 972865487422292000) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293657) (lf 442392) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486189767) (lf 7822284280641524072506) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 666609717644263436) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 972881980096708670) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1035944469373550616) (lf 1335331) (lf 1335331)) (node (lf 14564270217) (lf 9150485886046581620800) (lf 14564270217) (lf 14564270217)) (node (lf 57731273269289) (lf 7010483400919983849484) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552966797) (lf 109960223064088) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865974057410572) (lf 109961632350236) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794259) (lf 9150621000632472748108) (lf 1794259) (lf 1794259)) (node (lf 140753663541484) (lf 8191102047635353419796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190542357) (lf 131948911968267) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 1008918473160097832) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 101166881923120) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 747682207518474266) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736230924) (lf 1080990363735162982) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 141300197744801) (lf 119858310889516) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517664) (lf 7305658325498614562824) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424553) (lf 7453340380972290916390) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16107044888) (lf 1368103) (lf 1368103)) (node (lf 5167996941) (lf 9150593972437638709312) (lf 5167996941) (lf 5167996941)) (node (lf 16040878251) (lf 7453277316283856453644) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187979) (lf 774704900767711243) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 119857237147676) (lf 7449468971) (lf 7449468971)) (node (lf 14564368533) (lf 9150666041026793046100) (lf 14564368533) (lf 14564368533)) (node (lf 111830139851395718072385586) (lf 7969687076654419230742) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632912558071889926) (lf 900825487650652224) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 1035953265466703912) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 7305541231908302716936) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 891797395594592282) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 864776894657298456) (lf 1302559) (lf 1302559)) (node (lf 1859779) (lf 12482723894) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 855785096081817648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 7822194192156302082076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 116561655005256) (lf 7449731147) (lf 7449731147)) (node (lf 1941733) (lf 5682272796012252938260) (lf 1941733) (lf 1941733))) (node (node (lf 1140957193) (lf 109960491499560) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 954857684640038952) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907031) (lf 131956428636256) (lf 14966907031) (lf 14966907031)) (node (lf 2040055) (lf 7969786155846221561878) (lf 2040055) (lf 2040055))) (node (node (lf 10330573015638421438472) (lf 13422878792) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4094124077) (lf 7084387488397454164012) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 5682272789415183171592) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 891813892027105312) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 136347495235608) (lf 12819095707) (lf 12819095707)) (node (lf 116561924391106) (lf 14227767350) (lf 116561924391106) (lf 116561924391106)) (node (lf 1892455) (lf 5534689831825006821388) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 972886383511928902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 9150422815860589019164) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583932489) (lf 8412670172889455689804) (lf 7583932489) (lf 7583932489)) (node (lf 16175194343) (lf 8781343814799604269076) (lf 16175194343) (lf 16175194343))) (node (node (lf 792721505079361672) (lf 954857684640038923) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607919) (lf 918839882200645672) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 747674512212148236) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007725) (lf 972859989864153110) (lf 1007725) (lf 1007725))) (node (node (lf 6862900449933387776138) (lf 14630469639) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935583406) (lf 8486403088396713525292) (lf 105565935583406) (lf 105565935583406)) (node (lf 1576312102422429726) (lf 7305604282303086018568) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 12482723864) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 6272568601973985820684) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 972886378143219782) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3211615) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 1026943867054456856) (lf 1466531) (lf 1466531)) (node (lf 12175202411205714526218) (lf 8486421113790339317824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 8781370831999322030092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 123154362794008) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686285) (lf 8412634117704157593628) (lf 11879686285) (lf 11879686285)) (node (lf 14698569875) (lf 136353133035596) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541424) (lf 7453277320681902964756) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10182981044251920580612) (lf 1105974) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515669) (lf 13690830888) (lf 1515669) (lf 1515669)) (node (lf 104576584825608357357895706) (lf 972874284790382640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 7969759136447480545306) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 15436177510) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 8855464070661142249516) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 7305676339897124077576) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244331) (lf 8191246172719034187814) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 864776894657396764) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980237) (lf 125357211287616) (lf 13758980237) (lf 13758980237)) (node (lf 130857723248810) (lf 972878683977744396) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1695889) (lf 900805696709787676) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 9150593952646429409308) (lf 11879702699) (lf 11879702699)) (node (lf 14564352199) (lf 125358956118106) (lf 14564352199) (lf 14564352199)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 12885426187) (lf 86871553228934) (lf 86871553228934)) (node (lf 94905178124558541550600218) (lf 1080990361923141672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321755) (lf 5534689829625983565832) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1008892084880637976) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 12885426230) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 7453340364479616499720) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 7305766433879904206896) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 94568469331996) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 123158724870216) (lf 13893198023) (lf 13893198023)) (node (lf 16175177933) (lf 828744804740546580) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 126453166161960) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1080958476085461032) (lf 35737416605737) (lf 35737416605737)) (node (lf 999917878626533526) (lf 126459138850916) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1693419988264583272) (lf 972878684648833046) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590831888008332066826) (lf 1008918476045942860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 9150422824656682041388) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 6493929528659879837704) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 101165808025632) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 954857684640038936) (lf 14966841503) (lf 14966841503)) (node (lf 125358554317000) (lf 15033172022) (lf 125358554317000) (lf 125358554317000)) (node (lf 61029808365639) (lf 6272559594774731063308) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 118759604682840) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1269899) (lf 3539325) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 7822284264148849655836) (lf 11745452195) (lf 11745452195)) (node (lf 12396644405983100600336) (lf 116561923440716) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16040911055) (lf 828750302298767380) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 11543085063) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 1035933474257109032) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691792317210304249880) (lf 909804098395127820) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 892989) (lf 828750302701420570) (lf 892989) (lf 892989))) (node (node (lf 8043618172539877081226) (lf 1080987064931844192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015844126878) (lf 8043699245025388494892) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321423) (lf 693629116385280008) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 7010555472807673069606) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 918844280247222296) (lf 123705863954589) (lf 123705863954589)) (node (lf 7047028807) (lf 116560715481146) (lf 7047028807) (lf 7047028807)) (node (lf 1108012517094375590) (lf 5903651734897633214476) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 999917871512141912) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 15033171992) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 8486457142587358347328) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 7453232280287582666764) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647185) (lf 126452897726488) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 8043735265026314502172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 8486511196778003169364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 891813891221798932) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 900822189384204346) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161687) (lf 1117009263874179112) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510733439179) (lf 5460866824533992112136) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 8191147086930162090010) (lf 3482023) (lf 3482023))) (node (node (lf 121506840682645) (lf 16107044875) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231053472) (lf 9150620983040286703660) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214564942040) (lf 828759097586614280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 999890383721447462) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1035913683047612444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464460) (lf 131954281152576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 855760901994168332) (lf 1941613) (lf 1941613))) (node (node (lf 1302663) (lf 1080949681804935196) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 9150620974244193681436) (lf 11745452199) (lf 11745452199)) (node (lf 14967054487) (lf 131956025983066) (lf 14967054487) (lf 14967054487)) (node (lf 991349) (lf 8191075027137100775446) (lf 991349) (lf 991349))) (node (node (lf 18143619768329) (lf 981894679258415176) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 16107044904) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321749) (lf 6493920521460625080328) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 8191102054232423186464) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 10469212184) (lf 4228112407) (lf 4228112407)) (node (lf 15369576643) (lf 954875276826345526) (lf 15369576643) (lf 15369576643)) (node (lf 1859747) (lf 7453376393276635529224) (lf 1859747) (lf 1859747)) (node (lf 3277119) (lf 891809490222497840) (lf 3277119) (lf 3277119)))) (node (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1333122667527872520) (lf 1008892084880850972) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 16040714439) (lf 125357748158536) (lf 16040714439) (lf 16040714439)) (node (lf 15906480301) (lf 8191029990041315360788) (lf 15906480301) (lf 15906480301))) (node (node (lf 270353) (lf 136348770959400) (lf 270353) (lf 270353)) (node (lf 62126769446953) (lf 116553870131240) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568218308758) (lf 9150666050922397696102) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303956054201) (lf 7453340372176197894166) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194837147) (lf 13691347020) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211759) (lf 7822284272944942678060) (lf 35738356211759) (lf 35738356211759)) (node (lf 8265136760400524181660) (lf 7453160220494521352200) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3522841) (lf 855771897110446112) (lf 3522841) (lf 3522841))) (node (node (lf 53328528793625) (lf 1116987273641295896) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736546106405347334) (lf 16107044918) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798886) (lf 7305577262904345001996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 7453376422963449479230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217805837) (lf 1105931) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 8855301932278463594524) (lf 1417261) (lf 1417261)) (node (lf 12396716473472743178256) (lf 8855419052257054507084) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 7584211049) (lf 7969714097152671875092) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 102263909990454) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 954873077803057192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564368585) (lf 1071933685383413772) (lf 14564368585) (lf 14564368585)) (node (lf 2105565) (lf 7969714100451206758426) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521691) (lf 1035953267949748324) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047702560) (lf 9150503889449974857772) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926708908190) (lf 7010483398720960593928) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 855785095410728998) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454621) (lf 1117002666804314136) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 125356808634426) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 7010456379322219577356) (lf 66527500755045) (lf 66527500755045)) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 1080976068271767576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270279) (lf 7822320312737077985344) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243881) (lf 6125039685380314759180) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 95118293082253) (lf 9060139032) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786292748) (lf 8265042150715703230492) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 9150611993433217990732) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992432) (lf 828753600833699860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 123151745204235) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1117002666804314152) (lf 1466531) (lf 1466531)) (node (lf 123709622493385) (lf 792724801734443046) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018049) (lf 7305658335394219212826) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280084) (lf 15301640199) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197744825) (lf 8855392013067104190508) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321753) (lf 6272640657369000624136) (lf 6510321753) (lf 6510321753)) (node (lf 3309863) (lf 101166210678822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 1876131) (lf 1117019159478976536) (lf 1876131) (lf 1876131)) (node (lf 14698504387) (lf 8412724209487914467392) (lf 14698504387) (lf 14698504387)) (node (lf 16040960203) (lf 7453250294686092181516) (lf 16040960203) (lf 16040960203))) (node (node (lf 647199) (lf 1105944) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 8855473099850629562452) (lf 14295916693) (lf 14295916693)) (node (lf 811091) (lf 972858890352525332) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 12483354682) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503480342) (lf 1080987063388209192) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410684874907) (lf 6272523563778688778248) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 7453340374375221149722) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 85764591550488) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 864793387331960886) (lf 1630403) (lf 1630403)) (node (lf 1153045214430691488) (lf 855785093397463048) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3309873) (lf 972878685991010346) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 7084324429206577840156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 909391) (lf 112163608428616) (lf 909391) (lf 909391)) (node (lf 7315693613) (lf 8781559983183671934988) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 102263909990440) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 837764092583575592) (lf 16040583343) (lf 16040583343)) (node (lf 14967005335) (lf 9150621011627589025888) (lf 14967005335) (lf 14967005335)) (node (lf 8121147447) (lf 8191102048734865047574) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1035937874786959432) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816283967642) (lf 918828887084285996) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241755165) (lf 7969660047360073564168) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 792721502327144480) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 125351036780568) (lf 12819112095) (lf 12819112095)) (node (lf 15369609417) (lf 981901273039798326) (lf 15369609417) (lf 15369609417)) (node (lf 1603345246266916965) (lf 909801898499457032) (lf 1603345246266916965) (lf 1603345246266916965)) (node (lf 3440961) (lf 972881985465417790) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13422952585) (lf 3219847) (lf 13422952585) (lf 13422952585)) (node (lf 10994520702000933650442) (lf 7379535384781250838556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583948873) (lf 131954818023496) (lf 7583948873) (lf 7583948873)) (node (lf 1648379043718479918) (lf 7010456383720266088468) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10805715081) (lf 837764098019508268) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645356941328) (lf 1080966172666970152) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 66526426865737) (lf 666609718919331852) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200232120) (lf 8191246163922941165590) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 120407194820755) (lf 14228185172) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405487) (lf 105564659515436) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 6125012661583527231496) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 1071944679627227168) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293649) (lf 864793387331960856) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503794375) (lf 9150449853951027707962) (lf 15503794375) (lf 15503794375)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 8191264204709729747014) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 1080980466318344216) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303624) (lf 109964048269376) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642341) (lf 7305631306099873546252) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774704907479523466) (lf 112159246352408) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686315) (lf 7822338307344378200092) (lf 11879686315) (lf 11879686315)) (node (lf 1728707) (lf 126457528238156) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837104) (lf 747678908983590932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182728842672787832836) (lf 131950724382774) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515699) (lf 1035940071326973992) (lf 1515699) (lf 1515699)) (node (lf 1117015867454554312) (lf 855780694075883568) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1157561459784024256) (lf 6494019610548032061466) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 8855446056262632734764) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212121) (lf 7969741112153366380552) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457321) (lf 7969849215037097885734) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 16643981336) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285601153036) (lf 123158187999296) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040681643) (lf 8191147079233580695564) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187975) (lf 85770967105564) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 14832803989) (lf 131955623329876) (lf 14832803989) (lf 14832803989)) (node (lf 2023651) (lf 8191048005539336503318) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 981890281211904064) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 1080989262411497512) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 7453115184498247565320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 972862188887408666) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 900805692213133336) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 900825483422728246) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 101164197412872) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 972878686393663536) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (node (lf 26940786663433) (lf 8412490002516081475612) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 119860189937736) (lf 6375989319) (lf 6375989319)) (node (lf 1941709) (lf 5903633724897170210836) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 116553870016523) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 1008900880973791272) (lf 35737416622121) (lf 35737416622121)) (node (lf 16577716375) (lf 136354475212896) (lf 16577716375) (lf 16577716375)) (node (lf 2023655) (lf 792716004769005590) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 13422362635) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 7527109346167288709164) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 5903633718300100444168) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 909828290536620064) (lf 3326229) (lf 3326229))) (node (node (lf 14966579355) (lf 327704) (lf 14966579355) (lf 14966579355)) (node (lf 125358017413314) (lf 14630469686) (lf 125358017413314) (lf 125358017413314)) (node (lf 61029942616135) (lf 5682263784414951669772) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 108864000032838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3441021) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 102265050841116) (lf 11611234467) (lf 11611234467)) (node (lf 7584096333) (lf 8486457149184428113996) (lf 7584096333) (lf 7584096333)) (node (lf 16175194319) (lf 6125039689778361270292) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 981879282806915083) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 954868679756480552) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 765688910721662988) (lf 53332287234073) (lf 53332287234073)) (node (lf 1007709) (lf 1071939182069088278) (lf 1007709) (lf 1007709))) (node (node (lf 8043492070650799079562) (lf 14630838362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105565935583390) (lf 9150485875051465343020) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321435) (lf 7453178234893030866952) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 8191120071929467584550) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 1026926274868150296) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 112162668904506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846534) (lf 828744804203675660) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 999907975907491910) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 1859747) (lf 1035951066443415576) (lf 1859747) (lf 1859747)) (node (lf 12175256455500821782538) (lf 8855355995265201438784) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66527500738601) (lf 6494001588452941152268) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453707914) (lf 123151744958475) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 15906250925) (lf 8486421093999130017820) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 140753663525040) (lf 7969786154746709934100) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10182981046450943836164) (lf 442379) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12349489300) (lf 1026937269984591912) (lf 12349489300) (lf 12349489300)) (node (lf 104576584816600607743361050) (lf 96765278486576) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 1117024658043895920) (lf 121506572230805) (lf 121506572230805)) (node (lf 869299194036617376) (lf 9150611975841031946284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 141302345490593) (lf 7453250292487068925960) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309867) (lf 891803992664358950) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 900805692213231644) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793849485) (lf 8855473088855513284672) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723052202) (lf 101164465848332) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302667) (lf 1026906486007955484) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 14564352151) (lf 8855473103149164445786) (lf 14564352151) (lf 14564352151)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 12886040640) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178115550791936065562) (lf 1117019159478976552) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 5682263782215928414216) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 7010510433512864399392) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 918844280247222326) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 7969849198544423469064) (lf 15504007363) (lf 15504007363)) (node (lf 3473723) (lf 7969849220534656024624) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333122667527872550) (lf 837755296490635292) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 16175177901) (lf 7010438369321756573716) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 131948911853575) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 1116987273641295912) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568621060246) (lf 9150666049822886068324) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693419988264583256) (lf 101165136936982) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897410068490) (lf 1080976069815566412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 102266124582956) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 828744803935240200) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 1071957877122252832) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 1008900880973791256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1080989262411497526) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 6493920523659648335884) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 1071975470918910040) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 12550791339) (lf 8265006121918684200988) (lf 12550791339) (lf 12550791339)) (node (lf 12396716463577138528272) (lf 8265123241897275113548) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16040911023) (lf 7010483405318030360596) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 11543830572) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 1116998268757737512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900403601361141784) (lf 909804098797781004) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 761917) (lf 7010483408616565243930) (lf 761917) (lf 761917))) (node (node (lf 1286173) (lf 1117015860944044043) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8412634126500250615852) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 6125039683181291503624) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 7305703377987562766374) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 1008916274136809496) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 119859250413626) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 6125012663782550487052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375445) (lf 1071975465952804952) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 1035953265466703896) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 8855392024062220468288) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129453998121) (lf 747674510937079820) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 253963) (lf 131950455947288) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 8855446078252865290324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974931) (lf 972878684514615316) (lf 974931) (lf 974931))) (node (node (lf 14295408787) (lf 954865384912748602) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 14227767336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510733373595) (lf 5534653800828964536328) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 792718203792261146) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 16107266160) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027619828400288) (lf 126455380754476) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1013431976714764448) (lf 7010555456314998652936) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522861) (lf 8781650069469870669862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3211631) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1080949679992406044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 7453376395475658784780) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 1116978478555529244) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 126454307012636) (lf 12819226795) (lf 12819226795)) (node (lf 16577667271) (lf 136354072559706) (lf 16577667271) (lf 16577667271)) (node (lf 958565) (lf 720658410730946582) (lf 958565) (lf 958565))) (node (node (lf 48930482233367) (lf 1008916274136809479) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816351084699) (lf 16643981352) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 828743704423596040) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 747685506053357600) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 94560953106456) (lf 6375596055) (lf 6375596055)) (node (lf 14295867587) (lf 981896874993221686) (lf 14295867587) (lf 14295867587)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 909823888732012592) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9664798854) (lf 3473785) (lf 9664798854) (lf 9664798854)) (node (lf 1400875) (lf 1035913683047727132) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8855473093253559795784) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 675621314945531924) (lf 1957999) (lf 1957999))) (node (node (lf 401425) (lf 327687) (lf 401425) (lf 401425)) (node (lf 91880723694654925561987088) (lf 442408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 131956831289446) (lf 1777753) (lf 1777753)) (node (lf 140754200477912) (lf 7969849206241004863510) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 102814874558611) (lf 1026937272333533268) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211743) (lf 8412580083304722071596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7969885240535582031904) (lf 3162395) (lf 3162395))) (node (node (lf 35736342732825) (lf 11543085080) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 16643981366) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214755541699262988326) (lf 7453151215494289850380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195211) (lf 7969885257028256448574) (lf 3195211) (lf 3195211)))) (node (node (node (lf 80999653353768227677749252) (lf 85770966892568) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 119860458373196) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 8191075026037589147668) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403111059) (lf 109960491499574) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 1008916274136809512) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711885013) (lf 792721503199559712) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 720660609754202138) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 1080989263955099748) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 112161729380396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 13422362648) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047159881) (lf 8855473085556978401338) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 7305604284502109274124) (lf 57731273498697) (lf 57731273498697)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 1117004865827602456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512009) (lf 8265042170506912530496) (lf 13490512009) (lf 13490512009)) (node (lf 66527500755017) (lf 6272613637970259607564) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 105557411430407) (lf 112710479126669) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 8486403079600620503068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 125358016593996) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107185) (lf 7010510426915794632724) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 125353654517814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 13422362664) (lf 1466515) (lf 1466515)) (node (lf 136904298930389) (lf 91267720347686) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248952545) (lf 7453232287984164061210) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280076) (lf 15301640203) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115691323553) (lf 9150539918246993887276) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321697) (lf 828753600028393480) (lf 6510321697) (lf 6510321697)) (node (lf 3326247) (lf 1071957877524906022) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 1876141) (lf 15435874328) (lf 1876141) (lf 1876141)) (node (lf 8043708269824413548682) (lf 8486511185782886891584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906463915) (lf 7969759128750899150860) (lf 15906463915) (lf 15906463915))) (node (node (lf 647215) (lf 196619) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 8265123215508996046876) (lf 3154468903) (lf 3154468903)) (node (lf 14832836821) (lf 9150621005030519259220) (lf 14832836821) (lf 14832836821)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 12482723851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 1117015860944044072) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 6493884492663606050824) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 7969849208440028119066) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 85765531074584) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 954865381221548086) (lf 1663171) (lf 1663171)) (node (lf 1859683) (lf 891813890416492552) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 101166479114282) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 7379472334386467536924) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302214727) (lf 8486457146985404858440) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 972854492306014220) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581133446) (lf 105562444922920) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 864785690750451752) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 126458870415456) (lf 14161600663) (lf 14161600663)) (node (lf 7986798647) (lf 747680008495218710) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 1080973870792310856) (lf 48930482233353) (lf 48930482233353)) (node (lf 855786745484361882) (lf 1116987273641377836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 8191020976244990836744) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 8781442900588476366880) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 126450682626072) (lf 14966595743) (lf 14966595743)) (node (lf 15369674953) (lf 1035944469373550646) (lf 15369674953) (lf 15369674953)) (node (lf 1876195) (lf 972852293282758664) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 999903583229689918) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8264979100320919928860) (lf 102816082665643) (lf 102816082665643)) (node (lf 7584096335) (lf 136352864600136) (lf 7584096335) (lf 7584096335)) (node (lf 13503521126143398363182) (lf 7305604288900155785236) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1116994970222805032) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972287513) (lf 693631316683603980) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007707) (lf 891795196571336726) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 14227767307) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 7822320301741961707564) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 6272586614173472079880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 828755801064947750) (lf 3326235) (lf 3326235))) (node (node (lf 87045020344130017658339344) (lf 954865381221548056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13893165251) (lf 105565599039546) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941351) (lf 5682272791614206427148) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 909835983359918150) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 14227767320) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 7822338327135587500096) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 7453205258689818394636) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 918820095555379338) (lf 116557292929048) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 97318390292621) (lf 8043699236229295472668) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 9150666036628746534988) (lf 1728659) (lf 1728659)) (node (lf 132507124990128) (lf 7453250299084138692628) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980732527781374738436) (lf 136348770959414) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606357) (lf 1080976068271767592) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 855780694478536752) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 15436144742) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695665) (lf 9150593961442522431532) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212065) (lf 8191102041038283653128) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 8191210143922015158310) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 774704900767809564) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738507) (lf 8486529200181396406336) (lf 14832738507) (lf 14832738507)) (node (lf 15235375275) (lf 792710507210866700) (lf 15235375275) (lf 15235375275))) (node (node (lf 1302673) (lf 837755301926486044) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217428) (lf 136353669906516) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023635) (lf 693636812966674454) (lf 2023635) (lf 2023635))) (node (node (lf 10256632915856606773254) (lf 1080969471201902603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178124558541550665770) (lf 1117018059967332392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999919527894007962) (lf 8190984947447971807240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 8781650062872800903194) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 918820090991050776) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 918839882200645686) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1071957875511640072) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 999900284157935664) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 8486276978811053899804) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 8486511190180933402696) (lf 7449731143) (lf 7449731143)) (node (lf 1941677) (lf 6124994653782087483412) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 123151745089547) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 1026915279751708712) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577519767) (lf 8855473108646722584676) (lf 16577519767) (lf 16577519767)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 13422911560) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 7822257251347178405932) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 6124994647185017716744) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 972878685319921696) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 864785690750451736) (lf 12819095703) (lf 12819095703)) (node (lf 125358554284226) (lf 1035951066443415606) (lf 125358554284226) (lf 125358554284226)) (node (lf 61029942616103) (lf 5903624713299868942348) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 614411) (lf 3473789) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 7379562406379015110684) (lf 12550774955) (lf 12550774955)) (node (lf 7584096329) (lf 8855392030659290234956) (lf 7584096329) (lf 7584096329)) (node (lf 16175194287) (lf 6272613642368306118676) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1008911876090232872) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 855760903269236748) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007677) (lf 6125039693076896153626) (lf 1007677) (lf 1007677))) (node (node (lf 8043618172539944263818) (lf 14630469643) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 109962706092076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 7969687068957837836296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 765703203097755686) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972785569808) (lf 1080969471201902616) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1646665) (lf 8265096210403906191418) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260753) (lf 8781650087062056714310) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 1080987063388209176) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 112163071557696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731139051561) (lf 828753600296828940) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 139275) (lf 125353386082328) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 8855355975473992138780) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076821) (lf 119860995244116) (lf 51133264076821) (lf 51133264076821)) (node (lf 974965) (lf 792714905257377812) (lf 974965) (lf 974965))) (node (node (lf 10182981046451145187332) (lf 1138742) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638307680279) (lf 1035944469373550632) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350219) (lf 104465953628222) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 765696606027989018) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1117024658312331376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119024) (lf 125355869110316) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709890961569) (lf 8191120055436793167880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391789) (lf 909818391173873702) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 954848888546983964) (lf 56628540137507) (lf 56628540137507)) (node (lf 14832738445) (lf 126456722931776) (lf 14832738445) (lf 14832738445)) (node (lf 129757540335786) (lf 7453340366678639755276) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433739) (lf 1026906486276390940) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 125354795368476) (lf 12819243183) (lf 12819243183)) (node (lf 14967054535) (lf 9150621008329054142554) (lf 14967054535) (lf 14967054535)) (node (lf 1728691) (lf 7010483406417541988374) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 918844284475113544) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 15435874344) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 5903624711100845686792) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 1080949679992307736) (lf 4228112411) (lf 4228112411)) (node (lf 13758963907) (lf 1117002666804314166) (lf 13758963907) (lf 13758963907)) (node (lf 15504007331) (lf 8191210127429340741640) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 855780693203468336) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333122667058085896) (lf 864776894657511452) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16040714443) (lf 8855464086054305038408) (lf 16040714443) (lf 16040714443)) (node (lf 15906676941) (lf 7453160227091591118868) (lf 15906676941) (lf 15906676941))) (node (node (lf 139273) (lf 131948911853579) (lf 139273) (lf 139273)) (node (lf 62126769446957) (lf 11543085096) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004269683425430) (lf 131956697071716) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988130267224) (lf 1071957876451164182) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 87421711769747) (lf 13691314252) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 7379562415175108132908) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 7010438362724686807048) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7969849211738563002400) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1026915279751708696) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 15301640246) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 122058139566174) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1663115) (lf 9059893259) (lf 1663115) (lf 1663115)) (node (lf 12550758563) (lf 8412580074508629049372) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473472877428752) (lf 8412697194487219961932) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1080995317645164718) (lf 7305631310497920057364) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 11543085067) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564880044) (lf 12885426216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12691900407449987383320) (lf 972854493581082636) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14020074998952721350716) (lf 7305631313796454940698) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143888236565) (lf 15033491552) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 8486421102795223040044) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 6493974564656153624584) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7969786164642314584102) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893777) (lf 1035937872303685656) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745223) (lf 123157785346106) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 1071978764487688286) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1080989262411497496) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 9150539929242110165056) (lf 13758980291) (lf 13758980291)) (node (lf 66527500509225) (lf 6494019602851450667020) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385035) (lf 131948911722507) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230484) (lf 123159530176596) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 974899) (lf 7969849205141493235732) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 981886982677020730) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 14630469672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 5682227753418909384712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 16644104312) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 7305703361494888349704) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178801) (lf 7305703380186586021930) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 1116978477548240924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 647243) (lf 7822338331533634011208) (lf 647243) (lf 647243)) (node (lf 7584194637) (lf 891789699013197836) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 10470088732) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 9150666010240467468316) (lf 16040452267) (lf 16040452267)) (node (lf 14564253847) (lf 8486529217773582450784) (lf 14564253847) (lf 14564253847)) (node (lf 958549) (lf 6494001593950499291158) (lf 958549) (lf 958549))) (node (node (lf 48929945346057) (lf 1008916276754251848) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454634) (lf 837764092583657516) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321693) (lf 7010429355525432049672) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 828759099197227040) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 105557411561496) (lf 6375858207) (lf 6375858207)) (node (lf 15369609411) (lf 1008918473160097846) (lf 15369609411) (lf 15369609411)) (node (lf 13134604257418583777378) (lf 8191246156226359771144) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3350935) (lf 972874283515314224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960827576454) (lf 3506553) (lf 109960827576454) (lf 109960827576454)) (node (lf 90067113590792198824411146) (lf 1116978477548355612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978770998051014) (lf 9150620998433449492552) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856897071) (lf 6125012668180596998164) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731940489) (lf 1105960) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 864793387331960872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287332425) (lf 136354877866086) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477880) (lf 8191210135125922136086) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120407060603027) (lf 1026937272601968724) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 8486367059599694495788) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034767) (lf 8191029983444245594120) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 891800694129475616) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777241) (lf 109955995058200) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007083520195) (lf 7379562422871689527354) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 7969660049559096819724) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244363) (lf 891817186803892286) (lf 3244363) (lf 3244363)))) (node (node (node (lf 81000833945388945089052676) (lf 9060024344) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538393350157) (lf 105563585773596) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107603027) (lf 9150593979034708475980) (lf 6107603027) (lf 6107603027)) (node (lf 7584210993) (lf 720657311219318804) (lf 7584210993) (lf 7584210993))) (node (node (lf 12013723795) (lf 112155286749195) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564863632) (lf 1026930672914726952) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272265) (lf 792721503602212896) (lf 15101272265) (lf 15101272265)) (node (lf 17181802716) (lf 6272640667264605274138) (lf 17181802716) (lf 17181802716))) (node (node (lf 18143888187405) (lf 1080989264223535204) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618913386528) (lf 8265096202707324796972) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338137) (lf 7969714090555602108424) (lf 6510338137) (lf 6510338137)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 864779649745649808) (lf 1008918473160097816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973286921) (lf 126456320278586) (lf 5973286921) (lf 5973286921)) (node (lf 57731273498665) (lf 7453178237092054122508) (lf 57731273498665) (lf 57731273498665)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 1008911880453062800) (lf 13690830872) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125705) (lf 8486403099391829803072) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500754985) (lf 828750301761896460) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 105557411430411) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532865973856059404) (lf 9150485866255372320796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 8855473095452583051340) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 7969741118750436147220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220629) (lf 126453166161974) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 954875276826345512) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 101166881873968) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248952513) (lf 8191102050933888303130) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663780156267462668) (lf 1080990363466727526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197744817) (lf 116559775957036) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510288929) (lf 7010510420318724866056) (lf 6510288929) (lf 6510288929)) (node (lf 3408169) (lf 7305766428382346068006) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 15302230178) (lf 1117024657037197336) (lf 15302230178) (lf 15302230178)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 8191120057635816423436) (lf 16040878283) (lf 16040878283))) (node (node (lf 81605370723245044590002182) (lf 85771235426332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 126458065109076) (lf 121510599237781) (lf 121510599237781)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 10256524826167014998022) (lf 12483387450) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644571321) (lf 15033172008) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867162) (lf 7010393326728413020168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 8191210137324945391642) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489035404) (lf 837755296490422296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 1116994970222805046) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 972878683709308936) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 7527046286976412385308) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989323) (lf 9150539933640156676168) (lf 6375989323) (lf 6375989323)) (node (lf 1974509) (lf 8781650055176219508748) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 109960223064104) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 900814488306286632) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577716423) (lf 9150666047623862812768) (lf 16577716423) (lf 16577716423)) (node (lf 16712130791) (lf 7010555464011580047382) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454868) (lf 1117002667811340360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362575931) (lf 11543167020) (lf 4362575931) (lf 4362575931)) (node (lf 14832853205) (lf 666607518621007880) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 855785095008075808) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 131948911853592) (lf 10671579287) (lf 10671579287)) (node (lf 15369674957) (lf 1117009263874179126) (lf 15369674957) (lf 15369674957)) (node (lf 1941733) (lf 999873891047030792) (lf 1941733) (lf 1941733)) (node (lf 3506497) (lf 104465953521726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3391869) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 8412553052910864777244) (lf 11745468587) (lf 11745468587)) (node (lf 6510190665) (lf 8265096220299510841420) (lf 6510190665) (lf 6510190665)) (node (lf 1648378493358686254) (lf 7969687075554907602964) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 11879587985) (lf 918828887084204043) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 12482723880) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865689) (lf 720652914447876108) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 909809595080851478) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 1008926172627337306) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 8265042159511796252716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1576312652513787934) (lf 7010456377123196321800) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3375389) (lf 7010528451209908797478) (lf 3375389) (lf 3375389))) (node (node (lf 87046200935750735069642768) (lf 1008908577555300376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 109963645616186) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 5903633720499123699724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 8781560015069509140550) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 1400995) (lf 14630469656) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 8265060184905422045248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227497) (lf 7969714092754625363980) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918828891648401546) (lf 123151744958471) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234445) (lf 8265060165114212745244) (lf 11611234445) (lf 11611234445)) (node (lf 14698569923) (lf 131955086458956) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731837104) (lf 7010555462912068419604) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981046451145187346) (lf 442375) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1466517) (lf 1117004865827602472) (lf 1466517) (lf 1466517)) (node (lf 52232909840411) (lf 972874284387729456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 15435874315) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695649) (lf 123156845821996) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490649) (lf 747672311913824264) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 855775195645329446) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950750854) (lf 3359079) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 56628003282983) (lf 837755296490520604) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906480331) (lf 8855464081656258527296) (lf 15906480331) (lf 15906480331)) (node (lf 130857723248842) (lf 855785093665898508) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1433745) (lf 900805696441352220) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8855446047466539712540) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 123159932829786) (lf 14967054547) (lf 14967054547)) (node (lf 2023603) (lf 6125039690877872898070) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 12886007872) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 15301640232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 630578721601978376) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 954848888546885656) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1035933474257109046) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7305766411889671651336) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 101166881767472) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 9150359765465805717532) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 6493929535256949604372) (lf 16175177957) (lf 16175177957))) (node (node (lf 139277) (lf 125353654517800) (lf 139277) (lf 139277)) (node (lf 62126769446959) (lf 1035922479140667432) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568621060294) (lf 9150621013826612281444) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 13872496543863466164312) (lf 891813891356016662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85231410240267290920763402) (lf 981896878281670732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 8412553061706957799468) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 6272568599774962565128) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 999900283084193824) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 918828887084204056) (lf 14966579351) (lf 14966579351)) (node (lf 125358554316994) (lf 1117015860944044086) (lf 125358554316994) (lf 125358554316994)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211591) (lf 972888582535184458) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155211) (lf 3506557) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 7527136358968959959068) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510157841) (lf 9150539935839179931724) (lf 6510157841) (lf 6510157841)) (node (lf 132507192058031) (lf 6493974571253223391252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1026926274868150312) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 891789700288266252) (lf 66526426767385) (lf 66526426767385)) (node (lf 893021) (lf 6272613645666841002010) (lf 893021) (lf 893021))) (node (node (lf 8043618171440365453450) (lf 14630871130) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935485086) (lf 7822338316140471222316) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 8191047997842755108872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 106113677910173) (lf 12885426200) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286983) (lf 8855392020763685584954) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 675616916899020812) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293521) (lf 972888577166475338) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1117015860944044056) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8265096213702441074752) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 7010510422517748121612) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 253969) (lf 125353654517784) (lf 253969) (lf 253969)) (node (lf 15906218125) (lf 112160655638556) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262711230546) (lf 8412724220483030745172) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007735) (lf 855785094202769428) (lf 1007735) (lf 1007735))) (node (node (lf 10537312403) (lf 864793392365174842) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 1080980466318344232) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 118755511042136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 8781415875692177211418) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 16107233392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 8855473077860397006892) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441441) (lf 765686710423339016) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440941) (lf 972868785957175334) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1008892084880736284) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480269) (lf 9150666030031676768320) (lf 15906480269) (lf 15906480269)) (node (lf 130857051963562) (lf 7969849200743446724620) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 1035913685531148316) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 8855473069064303984668) (lf 16040468655) (lf 16040468655)) (node (lf 16577716441) (lf 126458467762266) (lf 16577716441) (lf 16577716441)) (node (lf 135255098540210) (lf 7969714098252183502870) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48929945346069) (lf 954873081225707592) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276699) (lf 1117024657037197352) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 6124985639985762959368) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 7969741125347505913888) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 1116978477548142616) (lf 6375596059) (lf 6375596059)) (node (lf 14295834819) (lf 13422362678) (lf 14295834819) (lf 14295834819)) (node (lf 1859779) (lf 855758702970912776) (lf 1859779) (lf 1859779)) (node (lf 3244351) (lf 7453376415266868084784) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940892388331929608) (lf 918820090991263772) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966972615) (lf 9150611991234194735176) (lf 14966972615) (lf 14966972615)) (node (lf 15906676909) (lf 7969669061156398088212) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 131950724382760) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 105557411676200) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568620961942) (lf 136354743648356) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905775325369) (lf 7305766419586253045782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008792731) (lf 13690830859) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244527) (lf 7527136367765052981292) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832738461) (lf 7305586267904576503816) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 8191210140623480274976) (lf 3326231) (lf 3326231))) (node (node (lf 53328528793629) (lf 1080958476085461016) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 15435874358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 7010429357724455305228) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 130854232637544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 9060139019) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473472877395984) (lf 8486484170782192386124) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1974385) (lf 7453205263087864905748) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 11543863340) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 918844280247222312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272277) (lf 76974069186572) (lf 15101272277) (lf 15101272277)) (node (lf 2105581) (lf 7453205266386399789082) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 15033171979) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702576) (lf 8855355984270085161004) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967070879) (lf 828750301493461000) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 792724800862027814) (lf 3277089) (lf 3277089))) (node (node (lf 123705863938193) (lf 1080973869248479256) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 8855464078357723643962) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 828747003226963980) (lf 62129454243941) (lf 62129454243941)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 1417379) (lf 15301640216) (lf 1417379) (lf 1417379)) (node (lf 14698520779) (lf 116561118134336) (lf 14698520779) (lf 14698520779)) (node (lf 108807456308923179341512744) (lf 828755799320117260) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 647179) (lf 136348502523928) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 14564368595) (lf 9150611997831264501844) (lf 14564368595) (lf 14564368595)) (node (lf 1007715) (lf 855765300040679444) (lf 1007715) (lf 1007715))) (node (node (lf 116558702747794) (lf 1080966174479351866) (lf 116558702747794) (lf 116558702747794)) (node (lf 11437512784544503578646) (lf 1026943867054456872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 5903588682303826657288) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 972878684917268506) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 16643981323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033746499) (lf 131952938975276) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 7969786148149640167432) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211569) (lf 792726999885283370) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3260783) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 10469310492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 647239) (lf 8486421118188385828936) (lf 647239) (lf 647239)) (node (lf 7584194605) (lf 7969903243938975268876) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 10469212171) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 131951865233436) (lf 12819226791) (lf 12819226791)) (node (lf 16577667223) (lf 125359358771296) (lf 16577667223) (lf 16577667223)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454618) (lf 864785690750533676) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820749) (lf 7305577260705321746440) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 7010555469509138186272) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 109955994943512) (lf 10805829787) (lf 10805829787)) (node (lf 15369674947) (lf 1117004865827602486) (lf 15369674947) (lf 15369674947)) (node (lf 1603345245998456930) (lf 891787499989942280) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3375425) (lf 8781623053369664536624) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576454) (lf 3539321) (lf 109960827576454) (lf 109960827576454)) (node (lf 10994466657705893576714) (lf 10469425180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510207053) (lf 126457259802696) (lf 6510207053) (lf 6510207053)) (node (lf 1648379043718676526) (lf 6272586620770541846548) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10805715085) (lf 327691) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 954865381221548072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 136355548954736) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315055288) (lf 855766399552307222) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073885339) (lf 1035944471588290644) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 8855301941074556616748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 675614717875765256) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244315) (lf 909815092638990368) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 131948911968280) (lf 53330676293661) (lf 53330676293661)) (node (lf 13893181639) (lf 7527136375461634375738) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526567) (lf 8191020978444014092300) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 8191327250706466537534) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000834017446539126980612) (lf 2684551179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316686594672508940) (lf 7527172387765978988572) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5704933443) (lf 123158993305676) (lf 5704933443) (lf 5704933443)) (node (lf 7584194665) (lf 8781370836397368541204) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161207443) (lf 116557292929078) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1035937872303685672) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 855771897982861344) (lf 16711950553) (lf 16711950553)) (node (lf 17249018097) (lf 828753601236353050) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477269) (lf 1117018060974129252) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018337) (lf 8191075019440519381000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 972878685722574886) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821505680) (lf 1026932871938015256) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7047028745) (lf 131953878499386) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642343) (lf 7969687071156861091852) (lf 66528037642343) (lf 66528037642343)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p38770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a39ec0a70e721cf443088510e421f4402a800907a945ae02282b3018945a602c9167a22607aa8b1c1b500d2458a8b2c31711f11e0e18b8782a2c703c418b910aa2c302c417d515f806201fa8adc43d00720e7c8ad515d8072456e1f983d6a2af455c05351598fce11ca8abc73d0e4a015a3a1c743014d4556254850aa2a700e409c8126a057143c2b4484d8b0240aa388c7250fd50c6601c8710862b0c6418a884ca2a30b4c16a8af4a1731ce4053484fa17208ea354c869109e1aa28a7c7250f4145361aa89e8a29704e4068824b053e1e0a8a4c37505c1429e05f80b9214d43c62c08476a1970dcc17d4783807243c440b87830472004c00390caa1e300e4394875521e1439e873823c8f7321043dc50d1814e43440f551478ea21d7a3c9c8170f251f5e3de87d6a1c7438c053473b8e76029a86bc32b014e435c0a7502b814e11dc8158738a28b0adc3445143806600e4068817500aa1d1e3a3810aa28344a41be513f81c20bca89ec039019201ec02a913b8e4a1cc212ec32b04b9447e022911ea273072415a836ca26f01ac12e513584a644ce3c5885aa2630d34168837c8e2f1c5c3c447af90d21eba897c7510ee944b63f887bd0e6d1cd63c988170e6944ae070829105e5022e03780e10522022a894c8570f851c4e38987f0a24f0acc12051258da2448e37a885510d2219a3c5c84b0f15448605680b900b51b4e35c847d09ce14cc369471b8e361fea88fc2b3214d447640e8588901321a440447bf85b20dda3d6c7ad10e61efa42bc85910ad1d063a080a6a237041c18947f590d21fd238fc3770e3e1eb288cc1c906e1438606f90e08e8f1d1c4318722a22f116c2bc50d580860734098478f814e43543c7511590a21dfa889c7750e4b21443925105807a092c88251118cfa198a887c0dd00b5443609c81e4a21700ec05390e90259442643987aca20f03041b850ef8f1e43bc16e51058066014a397c8630e5d405e85882dc909b1aa437a9017109942f635490bd104543de035803d041643dc12f877d2207218c3c750e7a1ce1dfa880c1f9073543fe01e90f6a1c71ce4430872c8ef701bc04547158fae1c4e05387150e851c363bd87830e1a1c4c39087d521c543f639e80a68e23029c39c873d0e1a1c4439087d121c7438c02b50fb814e0f5c39e90f990a21f4287bc20b047543d60cb81fca1e70e7c1ed50f180a6001409250ef90c61e7a876c045214d43ae87480a6a1cb4394053475190a21d42874c75121cf214439e50e58e7e415409247a38e261e8a871c00907ad4386037819701151d36430874ca1bf014c857c0a7215e1c823b0c8410ec1431e863877aa1bb06cc09250db90c21dea3aec8630eb91f3643087cca1b3029c86bc75d21ab218c39d50d38ee2079a868d0af0ee105b6038816ca19f02b417950cd81e604c23a9c75310821e02865c12500a643263a690c790c21c82862c1e52187042c860c773217f218c3a350bd90e6213285dc7130f0542e63c180a70e261d0285bc029044d42d6204806082e301c40b850b3841608e20b8c0fb02e142c6053879d215f218439c50ad815a42ae0578370a153011415f90a7841a0902030c04100c1212634187198e3221223d5c0e300b50dae038817086d30dac05f83688e3b1c743d54219842e086435b46d389321fec369871b8e362172852c53d03ba16223dfc7bf06f1428e36086050d9d42860a68182a0ff41fc3d6509f8dfe1b6a84ed04b005d1c7e38f87bea1370b645c85099841e089a84bc48109f6424a84ac4810aaa424e08e84aca1231efc3d2c8730f49423e0ef83788e2f1c5c3e1508d8d721b4a845c5490df942263b587f790b21fda403c80710e61d9a843c1010d6d42163f9908390e6201a840c80720ff21cc429507d81ce0bca83dc39920f30bc417480c4a0ef155c04281f7034541d615d8276a0e71bd44358717104e16f2838c50520df1c0436d481d90ae216440e506d80560f22835c21120d3083c1a150678992130408250658082039402d50278756409a831d05d07e236ea830c0ad016215e282fc0b1018207fa82ec3fb07de36fa82dc0470d960faa02ec04101c6017282cc009000a000421f83ef07aa049c82bc7d320ab21043a9491b80e60d0c48d5053838a15e2828c0b7017a00ba827c6bb0b86413637a882710b221aa825c21104261ada268c6cb09a2011c22883eaa0931b2436d504781c607040fe50458d121a4c15b904388b60312820c54f087140fe35586b109a51b8e38186e2a07b1b1c370503b887a11d281cc0e3038207fa81bc0e3206b010402d503381c60104204805c901f2184407420781e6047a100c207015a0802818c5090dc540be32c86fca05b0104072805ea05721843f35029856e19d2813c07508a2109226bc4d70d5a1342812c1c503fa07fc384858d0df9408e245848d203d408637a837710ce21a43e0501f844600ba80ec6c309da1b4a80dc5570df9406637a8807202f21cc4325015842a09da809c6b90da216f4808c855104b21a4412500f8dca14d4322900d8502402e37a8799109621b2804c659200f153c37e5005820605aa801c6b10d5a17c42f582c10481400635c86c30da53ffe60d834d17053ff62428487005d0cb637382ff06aa0d1c1964249842a0ae41244ffb85aa18fc1404ff98462094a367c6b90d9d3fde234846d18f9) (ReplayFast.packedGroup 6 0x495e8bd80549c77390c2ea8e3aa4ab153c04652538aea12242925251838e03ec0b4524f8a3e40122d0c6790b9619822cdc5a10df2166a926c101060205a2925c1c7026149260dc83170249491e24485450ad61492922c0f5037e062c0b45243844e0c0c18951f58c9247d2920c16902da040c292513d854a082c1958317227948fe0e18204a35316e48d4523d888210fc7f1523b8bba178c35b523980de069291bc5550df948d61d783ad0d6d48ce03582a70f1e1d0c00b87d707a9435e03582a721ad1e3e03582a706561e3a863d0c7047548c614890e0a45f457c1e4522d87221bf2915c38d0df944f689e8262a4530bdc3838396a44f0ca41b852258e42488e2208820a44344ec03e521f8e561fc423b521d839e04c290dc64b0c6942468488376a317010c8c55219817e07f290bc2a921f9485632886fca427154c37e521186ca0312907c6512035410e0e89042a41b19d4905c5b10c6948262c38470a40f19ac06252058b920faa901c1e700fa1dce3978772a403457c1e651ff8a7e1bd28fec23b002e0f5a8fdc45b23b147e614f85cd23ef19ec33050438586410a8fac5ab0c6947ce3a48730a3e316c42f851ef8c8e18d28f6c3fd0b0e016488981e6a3d7161c0f351e986161ada8f3c0af015a0db28f2c2970df9478e1d183c8a3c300b41e551dd90421d0c39087d723b9477e8258226a3bb015c8edc00907a944be2bf81e7225e049a869c82121a545664109158a3b30b0c33a50c3a186079a8ebc127228e05428eac74123a7205c33151d186020d0a8e7c329029d47363928056a39711648e4c3a307d5452e06983fd229546b68d68130a27b44f43c851c7839a43328e2c7c90de9470e22c80c4a383070c0fe50ef853a43bc12f51bf8c7620e28dec08f0aae06828ddc2c306d946e63f38470a36f192c37e51b5a09a17028d6c0fd0625461632a901aa3071cc43a4810aa2f30e8c1e5517387460f328b4c6f522c71f241bc515f87520e9c35b515d852e10dc0475153836e20828a5c67d088611ca8a4c2c306dd450e18891aca27b44548b850dd8272437287bc03922d143ce0339184909f00f442750e7807a439a878c0db230542e622291788e1b00fc38644d189a2134a3bfc03d0efd0976035825ca0bb11048784ffb8542452248dc06d22e521ce155916290e3111c879486f81de450a434c0672279219e038891a90c306b48a94859835a452a428c43f22b9212e033915e908b0a9487b484387fa417202bc03900ad014e01c805280ab00e402a405980720162288c6e50a2116fe35d85be8b831aec2e0414f80d2053a11cc03d047101fe033807e84bf01ac12f415180d205420a9c06902a50f5e01f83d680f7019c03d441180da10421eac03f07a90f6e01f83da87b300fc1ec423f807a08fa11dc03d047508f601e823c825b00ec09641278076049a094c03b025104ae01d812a824b00ec092440f80da103a209c06d082501f6033807c8103019c040449d8d7a127224dc6bd0935126635e849884c701ac131441580da1052368c6b90da1144e372851286671b9c19943318dce0cc2197c6e7065d1b5635c86d4892f1af424b426180d60982420c34d1ff5170e35d85c28b7b1aec2de405b8086016a3d4c8590f511e2642c8788904f2164413483990d2219a3f0c8690fc11e5643487948ed321a43b4401990a2006241ac8511069200642888008e9321443a4482190c242e23ecc86110711f2e43087d88f931f2c3e447b58f961ed23cdc7cb0f351e363e5878c8edf1f2c3b747598f961d6240fc821103d1fee41087fa8fcb20843f2476d90421db2418c84b10611f8e42587e29053212c414482f90e620ba3dec7bd108920de3de883690331ef440c48058f7a20123f8c7bd0fe1205e40b8842902b210440a48039082200a3bbc8410eed1bd643886f490db21bc37a486790ce1bd2432c8650de921ae43686f48e1f21ac37a40198e1e00621afc32b036a0a9c1af5171807a45c286ec0f100764372893c045224d425e2aa9096a0eb01cc83a442580ea1092049c06f0125023e037808e848301141204245808a0912121c0450485091e022824684ef01cc13b501580e640521f5c04707d504c60218130811b01bc046409180de0242802c071200905ae038816a82d301c40b4416f80e205ba8d9c6c7213d09260228248a363195437e51af828a079a8d6cd4102f634aa8d5c1c1219b010c86651698b0e0ff48b451a98b6e00ba3ccc84b0f3144160699104a34f191c8d2c7050d25468e1c786fd0caa089a8d0c709200d467e02181c10261467628090488f57010c3d5519b8e1240228ccc27921c1465e2ca91958b2e1bf28c9c1c50b2207fa8c8c579231f1224295518d8c9a0a623ddc8170f7542ce37c83948eff0aac0da832b21660d843bf88510f6d1f7e3de87de8eb721843ad518b838203128c4c20d044d461e1f184d4a1f70fc487d478f8f1e098a02fc04100bd1cfe18b8bd8814f1cfc053510f8082443a8c2d0e300fd249e1958926a3070fcc8c0c67d08e545fe2c884d4a2fb01ac885517b8f9a1c828bcc03900da1c548ad51778f961f241be5175a25e07aa8b9c39f0829439e87380a6a2e30a9485948638f9e1f6e43187daa2df01cc15880c4a2db014450747398072029c39c88610e42015c003884e85df0bbc06250e981ce07fa3e8c0a721d2)) (q (ReplayFast.packedGroup 6 0x209c423539180ea01cc32d9390921b4e3c05a8025048222b44c5890d11b24e4e1188f82a7231934319538fa6ba4d8c4cd938f11c2180c4c8538fa6ba4d8c9c786c71336268430c88e0a71f4d749b188ad25e64e3c4ca88d70c2608944be538fa6ba4e3c3058619044a233a9c7c8ad25e64d7446c860f044a26029c6c6c725e5431e8638056a7171ae4274853d24dd4e267d28e3304f63eba9c3c0b7016a01d403986ab0d8e23da9c2c54f0e1246da9c1c5010dbd4e060128240a6db01d4037865508714bce38186dca30f0bdc1cd4ea583fe0e5a730d2f30b11397e27f86de9173153c45c4e4980ea01bc325843892bb1fec24b49158c9e1bf247cc557087123de31a86370c8e19d245ace711cc205dc6ea48ada6aa0c944d0936d115a22d447b48b98ca2448a45ac915123e22e405a802504820e2c1bf822527021934361807500e60c4447c8855104a250445a860b0c7616f42d28634917302d4012824126c6242c9b1837f07160c440378071033e22e44a0ce5f26920cac752491f80de01cc8c648f9a11a1b4426d860b0bfe185c44b89791282139c8c3895c915b4db44719363123e0c449aa8325134223e49c088ad0d8602d40378073004a01c412088c30c324dc442d878b0c9a0a64162837f0716094c9a48ea5062e39240ba817b1bcd4d8e037807305da4d8a9c0c31100de01cc038819f034a0e2c9bfc6fb05314df603780710aaa04740d2536f80de01c49b7518789021b2c8c3537b8a9a13dc94f53798cca205c3a0537780ea01cc8fa5375815240d29b9d373119e17e446853738c0e184c4bc41878dea1dbc0c34ea580de01c47529348920f1b0c3608906a4df49bc387512380ea01bc21c4e6d8d72448a72fc0731cbe4dcc0bb817b1cd94dce72f806f00e637440ba8e04a247448c9b8c6190da14dbe2a881f903454db613c935d80ea01cc012935ca6d713849b4c47d09314d9603a80710a8e4d92724ce491b9205dc72553678046047a9b2c4830a553a969b283171c923a940be8de4a6cb01bc0388eed1cba05f46f953638ca60a62424c84910d5397e037807300e237d4777817d1cbd3bce7798914a6c30a6405a80a905f50c7e18f871d0da14d7e9068632a6bb47d411353458c26182c46b4f1da68a3c729a4c06f00e2398e9a48e62a6b71b0c9ad5349a69239cc0bd8e088f4f1ebc3d34ef386aa24ca731ce631de54d6e18f908d0e3b1c7442f535980ea01c48c7513b8062015489d884aa6af1c6c24c46df8d921b7a9aac023016604c29a9c0b501520bda9a8c71910d54a2e945870ea69f4acc24b534d8d721b3c42a934b904a20e434f85bc9cc7398c0be8df8a69305d40bb8dd6a68f05ec70753459c5e05dc7a353438566091a10ec21b043a1ada9a0c06b053a1d0299fc445073e0f6c4318414a67b039c1c582f2a67717541ec533981e21f4299bc54925914cd6036844710414cce1288f82a6630aac0de90fca65f04f4095532d8afa159a995c0e1051a023a994c1c9067205a2993c0e7264b070c06253238a9e10bc37e532181ce4c7e0e280c4a63b191c317531b85620a2c98cc20f04ed4c5e308860b18b54c5631d92cea62717fc30285f918a94c46305930f8b864044368530d869a0de2191c04306454a36244928ca617154427b90938902424a34ec69d064d4c261a682d520414c1e341871910b51a760e1869ca4af495c1ea53059bba04f46e4506f8c6e192c212469d8d92081427f906e8647011c26b431b86361a741915303806210a403e473584f61cd2980c29f21b11cd603d8735226d4bfe2f38242a5fb06cc078814ea5f70ad417952f9856a0dba97bc71108e54bd689d807aa5e7207c43652f180e60aec06252efa04e4bb63258630a5d70afc12052e981da03c46e552e782020daa3e8c03b0fa1451e076817b0366053c8a38126a5cb0bac32c808705314b8e22685cb07ad4b86058805ea5bf19f417052bd88a24af2875c1ad21d604aa96ec1c906724a2296dc33920e94b6614a82fd81c2023a17ac2fd015e0bd296bc39703321bf296ac5570112069a969c2b506e14b4622d9028a59f169c2de52cd8a9a1bf2965c54d24d94b262448526a58f03d40b452c5a112061a40dc76910354b0e15d836ea5831bfc95fc6470df94af61d583eaa5771bfc37e52b98c9e1a4a95bc431256b0e941e452b38ff621b2958c7010df94abe2a3848309594ab620f9246a557057c8e852a98fea20942de86a3092d4a9e29f842aa54b1c242cc52a38e0a168a950c3a707914a7e24084aca53b09b41a1529b8e0a1bf294cc5ab0c5d4a5e38481f9072d4a561a9833ea527152420f8524a523152c946528f8eda21b2946c15f0a4d4a2e3fb8498a5130aec1b652878e0e1bf2942c5af0b5a00ba939c53d24e54a0e241852485df0b9c177526b8a6649aa894d12906f14a0616a8284a4ff09b4318527da2461b3a93dc26d067949e6136927786020cf293ac507213d49ce0348067069e49c60ef8184a4df215c846526d8e121bf2935c47d0a25446615d8339223149a601e87d521f242ec87e800f0475499e03684491041499603780df01893b762a4852a9d5707943b9807a9d4f3a9c0d98edc9d4f3aac75381bb1e4d3aae0dc81b5037a3aaa76ec1b7036a3b72931c72f0f9d49861eb917b00ad497e3a6872ca4bb05f403d525b8b6218ba92cc551034d) (q (ReplayFast.packedGroup 6 0x442c43980671ad2063469444638082011c05e80b90882118421e84631b7a36e44b885790a2a191c2f951b1808e0104a2a8dbb0086355c2cb80ed10ee15441f684f7236121de0228047008236240218d57017202ac8c981fd1b7a0e2c1c081bb1b3a36bc14f80db062e110443b910aa8ab011c0208842a86700842a69432a40705f49014ee1806a032c7705453808e0114a28c6cb0be1513e18b88588be74a6c2f9544d90b61b52a25c56310321d5aa23d4170622511aa24c043008206c40dd8d4aa88f511c02083f307e2351a389c71308e9511e0238041288e34fc1ff8ea0a88f0c44a0b54458e361b52a21c04700861ac435584d8a8571bf436c850aa82f50ac1f99416a8831d5c40c8566a8570104023942b1b4950fe35a86af09b150f6069824b053e50ee41087d10e420014029543987e60fbc023804120c63712a1bc20b109d43fe15290fea86b06e43c154338a9e0f22a18c6530df950be88a823aa85b04ec0d681eaa6d314cc9b4542b808e0fcca14c3ff1f95509e01083cd0caa0f22a12c3f31e9146c601083cd23620f22a11c3fd07fe3fa2a10c71b0d9d507e3e990f920aa43f40068126a80b1ac435584d4a7ff0aac3c145f3a50e47ca2f7c5f30d5617ba9fac553253d47ce05c8ef58156081274cc1ad1b91254e1f693f5008e01049ff89531b4a0ff47e48ef522aa3a6277ad3ff0082011c4a98da500863b3c09a88a29dc305f48f94e0b9dc23bd40bd8e0a9dc305f40ba8dfa92a750141fe846708da0fb49fa88a3283e254c8aa8ee092a702e4055802103fe08140cc838f12a61bf432583ca92a71bf432a864f12a5507e451940507fe4ffc0238043283e04d4772541fa7fe50141ff80471d4147a62e291e8a83b107c31750eb862e0aac8755405a7ea501427484eb113d506e2908578a80b011c9ff8041008a36240218d5708c211bc05c80ab280a35ec0ff8205070236bc0dc8317055621cc6b4818d031634a469f806701da442aa02c3ed27ea011c9ff80411b76142c0218d5708ce36fc8aa8d3f0266227c4458611078e22529ffc46d132e0fcc1f883ef08c2119c1f693f5008236ac6e2850b07e20fcc02093f507da0fbc6e291551a8e5014a0880bd017202aca0d8707040a15e4a06813327fd506e02083f107de0fcc6e284a507da1bf4a0cc0210ca2193c1e553ff87e20fcc02093f507da0fbc6e291551a8e5044a0280b901565064a0681ff0a1608149ff8555071e1bf2a0cc1ad0a1a03b48eb81271ae21d3c29087db1b8650561cf840ea67306cc99c540f8a8e1bf2699cd1f1a6a34640bb8d329a3f503c68f817b1ac1503e0be81751a3947ce03e91f302194fd697993f5114614044a480b901560814a07940d282204cca0a8311282f011c0208da507e236aaa0ac0470082351c1f88d3ea82714e42c45261802e001c9305411808e010c0208d5f07e2355aa07c04700860ffc1f98ee502723d72a06c047008236041f88d7aa817190c2e1540985da0e6a9ffc89127fe119c328888aa7df010c02093eea80f1c843e683d4a4c7498c03e5405808e0104a018feb07fe36f2a01c3f307e2371aa00c6570df94bce3648f5b864a4bca770c04700860fcc77081391eb54ffe448846d11354fd6023804327ea135a36fc703064a1b7a9fec2d906f94fde36493f6a7f7453c16e53f99aa204dc69c53f7808e010c24084d4a7cf04e443ec87d27ce220a9fac0bd0172011c02185790d92122426a53f39b4e04ec6a953efa7da4fbc69d804300824fc60998d52a7df010c9f680411aed4fb69f68139027e39429f6ce71026a3aca9f5c23f0ea604b29f4c549236d3e6e02180411aba35fc0998d449f233fd47cc8f910b963e6a7facff51fd617347f64ff58b9e17547fa53e7846222629f2cf2f27c735cc1268d749e5f093c1288f2ea7c30a2c17953df8a961bf29eec045008239f4735824f1a694f6e74a8d39049e3a029ecc1391e914f5e11282f6a7ab16a42f853d38e4e1f4c1f983d500120152386c70d04754f462a581a6a79f0ab411d51cd88e247343f553cda0a20faa9e5c45907d54f267a1824b1e754f1e06080b104094f1633885b10bd54f0e21893c1874a10929dfc0ef02f605429dec2a3019a43f29ddc51f06d51cd610c8240829f0cac13d93bb029e00140098734a7771d8c3b087930e660974003807aa7731dec80d808ea76f143c0a94735853a1cd29dac03b03761d021d9c48b07661ada9d9c2a5047d1a461e583cf0952102a346c68d0dee1a429d8c1b90259105e2a4841724a5475e0d980f102ea04cc8eb53af81ba017a9d6c7bd0cc14eae0f093a9a2521b524adc6270d6d22ce4ad810911654e9e42a93a5904a16f2403c80703094e8e36086cea74312141e5539f8aa2167a9cec1c325e14e6e35185c0a733023c0d153978b56099c31853918cb2022414c538f877200ba905c643069a0b44144490d80ea01cc9054847908e242e45689078d924bca423d38f016a0094120935d26c622b4423890b11ae4e4c4c44847a71e4d7403a806f00e6243448391f50c9a18d446782990c66169431d82c50cb61a0c42385bc920f241c9c7935d27221b4442a882500ea01cc8fa864d0c6a25e42d293958c7616f29c8d38f016a0094120935d115a01d4039939323ea4e4431d8904a7234e4403a806f00e647d4326890505320b143419315108f) (ReplayFast.packedGroup 6 0x520631d86f4a8ff2154367547d83ba27aa49bc22b126d51ee0ef8182a83706fc10151cd81aa47320a7c2a1029d4eae27693aaa25f06c489750d7836a435a8f6c0d523d91e3e0da878ea1ef035487b53d381aa506a772c5f91dc94f2606a93d29e5f3cbc9e453bd80ce4ef2a3cc60727254b7e06d92dea66300f499851af81a246ba996c4412659168622685a0a1e3110c87850b981aa42e2850c34b21414dae299936aa76f06dc9db533b889a4cea98bc5f9262d4c9e15a9326a4bb00d492e54778ca21a4a12ec2a704b9417606c905c9ff7035c7fd5475888a246a438c03f10e121be09f886e90d300c443454698a9651a2901c1cb240551ce0e58fb6a20b038488250c38b2e430a2f9c0350be550263839408a72f19349cb54718a9e3922a37c5f726294bfe16092fea8db07448a4528d8a964a32925c0fb2495212e064884aa0631c04818501d8d72407294cc64925314eee0e593baa7ef13ec9fb4e5f8e02397a927c1cb249d405615c9014a8d71754386546982be14a2a33c15f0a4e1ad41a1546588b6518e15e80c4a8c3140c2cc545f90ae1b429cfc1f9273d51762fe8643259d1e1e12a92cf104a1e1a39ec73d0006004492b545b841a0912a2cc01107a941be8378630a8af04e49ff545581a61c329d9d0c900a91a761c0869ca4c30c0419f470da4c21c329a3c45b03a215e277cc20b276537fe6ff93471df1511e2a684aca873039c2cd54298c1a50a2a1ac60d0c02185c6675423a84617fc30c8afea8472c0c3018c5ca0c7508c831543381ca0bea421d42310863712a11c3f3284550aea148c570c322bf2a14c61b0c2e2cb2a13c5f70c1a182c62e531398ae4c4c6295225806248929ddc1032775506e1fe858708ed50663a9812aa82f037404654118906149aa06c1cb258d428629b90a0a79f1adc8af93238b6a00ba97ac7070d1d4a6e1a18370a44b032497a80528a47040c291836aa1eb070406f90f4a407114ca0d51f381f643528ebc64b0b6e107431751b181ce07f410282f305f6468e2a891958e0a50c2882c28d0ef53f660ff926d03f93ec632085bc9dcb1b042d390129c7b190480949538baa4f3a119c557034d08ae119941107e608aa44dc18d01192246299847d092d222e1bf869284670fb4a2382330266254c44894331c7a222c234889b28324a6a71ec3ed288e08cc0998953112250cc43a80d9035a08ac1f883f3008a01042138e3d1a5e363c21b8ee5026610fc076829f1f613b96115804107e60fc4a238133035a03644a98e3d1a5e505c05d8da1245644aa71ec035240508ce11583f107e60fb411994171fb238f4a0680b90156010401091f303fe430c77283c90796129437e8657011e34ba772c01f0aae465437e4e3d9fb208ac1f883f30466010488291a31a5e3b9421b81f91c79468e11983ed04560fc41f9804100420f2c69780ab1dca023c0fc86571c793f661158233288e505c0838fd926f612941f68021003e44148f990c30dfa171c1e591958cb2468a882c3f32819430e1c791f29fbb041c9bd4fd987da0fcca13802100ee3f641e4842d1fba50342cb93229fbb0fb4a154fd987da509c01083c9017202ac7ec90410aae07fca064fd980420f24a1384389f6f14840b54fb1835a035c3e84eab81963aaa7d3c37f06dd3e7628791d69bff05f40ba8dfe92e31f643324233a87208aa00cc03500ce03b40d685f301961cc4396875100322084119812488c706ec093422b88c6011ca14822b12e2118a6ddd2af079108aea2384631b7608aa772c0b9015607f40ff808d0b2a10dc9364dbb9dca36ec09a88751f3a0e048f9859107fe04d40238045006e3e4c7dc8feb053e035488281bb24493e766dd8047008a0ffc7c98fb91fba0a7c06a824b286936ee02380431b753ca616a834d06f93b96772838b07da02ec055802128320be432c865707953b960239423071647cc2ca838b232a47ca71ed19723e508ae231822b008e0ffc7ae4dbb87fe3b92694c0ed220a1c843a688608457254c23183ff0456511c09f80d1006634a407681ad2185254e2bd89529a53011c0218ee492e3011ca11422b88c6011c02183ff1dca118c1ff8047008a3e4ca23817308c60ffc4b8817d008e08ac71e48778a9210e2115c463288e022c0d6801d017205a419483ff027e034402388771b7634a4115843d1fc936ee0558db988620232694c06b00da3e9c7db833904961e0c7ec4877808e007414f82ab054a3ec49948f9c845702ac3bd8279035a03b409f80d10066011c01b88210e764394390910300a644141158877226e3e724b8c175008e3ca2231c0470082511c6d294551b76118c6bd89710af6010402380431aae06b40768133024e1d443ba8757103202e4055801d01b2079c0b9817d02ea34a46b4808d0ef605ac92a86590a1a1bf42c78dbd0882158a4b8c041008e010c6ab94471b4a118c6bd81ad01da04cc09387510eea03644a981e702e605f44b88d2892a716044a949718082011c055877b04f225c443b8d9092e3036402080470086355c0d680ed0266049c3a887750e9e440c0228d890172007403582a504161f4489b84610652079c0b481751ad117ce0be85f290ef02ac147877a8be7032c03e4463808e0104a2a8dbb0086355c07691b123e6010402380431aae0e046d781b9008a36241c58d9d053e0c5c43b80db08c6)))) (q (q (ReplayFast.packedGroup 6 0x57e63038b68abef191458855f58446577aaf9c349069a2f92af7d01f2bb657baaf8c6690d1945163499145227d57be08b8312abdb191414455eb98be181c58255e98746576aaf3cadb15ce0d5457a55df8c9e577c94c555f85a209faaaed55d2abd578658d88911639500e03782252bc2038404782f3077a02ecaed901f022e558a7f5d4031fd557961f883ff1b49578e25784b720955786112806f0c9e1a3434986f92bc24adc1d2843108aa023c9e180ab023a407c0ae952aabc3193c112868d04461714aefc6350cda09daaeec117005d576e1818305005d49be35c951924dd576625f84b30d6d575e7da8db704963e3aaeac2c10485574e22d868ca87b00f4a1e55bbab7654128f6c14523d957460ae852aab9f14e429d8c70ab9b0d541a39486aaaf36aca92cfaf04963e0aa27cf511b563b4c7e38faf289e3e0aa8fc5551ffa00bc08c84ac9853572ca939524983b21543fa8c1d11223124638846719393076657955718f53026a8f8c09183a1374614551faa3e138c26f8c04ab97319465684dd199557267e18fab06ea3d3239ec03f0e79571e0cd86fcab8b022447c55c397922fc41968c1eab830d1c19955bf8aa24ac2adec0f701f21adaad3d5a71ede093c6cc55bb838a0682adcd4231602316c3038c60ab6f1be40d055b58a961492ad9c99d11ba181c4c655b1aab24aec2a58424ab5f2f641aa8bfeab5b03f426a478f84161e3a661cb250462330aad5c4910a4d56a631e927cab4f09341288d84a4230d8c90855a58c9a568e2a8926c8107020c17582989927538c64955a1970e139c4ed559f89ce27eaacec6cb0bd9566e26a921d099d566681a840aab2f1b0c5ec559582be14aaac9c0af015a0dbaac8c5fb19b1563e30886130c162c02ac6d5190d9d2eee299853f1775562e2b5928cab131c0427f9048ab0f15442d155858e0a560e2a886fcab030c941cb5163a2c620b2abfccb72afb1b1c38085090db555ee2aa84aca79f1b2c9e753238b664c8aabcc15f067d55de2738a18aaeb4a7c27c9573879655c60168226aadf1fc43bc544da89a16f2ab6c4f9253d55ae3ca87c0aad30b4c12c55678e0e483aab2d12d08e15136414944caac70c9c189530d869a47149865561814e20542b1555f995e14cc64e555d8a7214c464a555b89f64a7aaacc5572a9d555e2338c4aaaab1b24280909eaaa714043705551826a3b22aa7c651257555363cd882caa9708c42ec5549869a40828e1c0472385551e8af83caaa8b2244a4fd49f0b8554fe26984d508ae15e239ac2c10e690a0616886f520421e6c1a9953f0501550e1688ff8aa830d4ca9fc25b24ed54f616c8b54a9ab0d340f094d50de91a0e1698682a94b1034a5252c386864b0c19f553b85aa1a0aa9cc20d0be154de37b839aaa6316a4a98552f8d9654baa9ac2c1048154ce1f1840aaa630f8ca5f552f87c617c2a96c1e106f941ee0ab818f20f554ae0d081a501be023aa94c02d0791549e26f84e309ce27caa92cc9d09d23122a91cc9d09da2832a90c2d30501547e60b84e918055476038801b2a21421629990849fe33d842c08ff0aa37543419e55198d861b045eb55178d7249baa8ad505067e544e0e181a0aa230cfc1a080732a19543e038807306813d5e2be85871ead3f7e7aa85811fbd54361838309005d48e60389238aa1708140d15509818602c417b5507a17e1ceaa82c1a1034a037c1025503867a18a435b50c1821a43040f345af860e16bc35b55018c9e4aeaa7fc5af0b524f32a7ec8390f820df2a7dc02f060e4f3aa51c4812945060e0ee8182a8f714f4a3d54a389f6528aa7cd4f90a6214ec63d54f998fe14d4657527d8d7249f2a7bc6b3067953d688e908ca9e7184c58854f1874a0f2aa77c07924e153b636586b6a907520c63f85431565520e29d853d152d4a560a592949927325429a8c709537194ca414a99953214c429b8a9a9533324c29e8a98a9d7196c162868e92bb190c41c482b92ba20aaa72c54129c9006601e8018a9d319049a754e789ba125aa72c5330a722a92a71c5330a7e31eaa70c8270f85537e06f877aa9bb1b2435b54db8a9e1662a6cc2c50cb61a3273fce7f1055535e29f886a9f5b0b447d65145a28a1a4aa6ac7c922614d3e35e934e82931ff43ac8148a9a71b2c1f184cea9a3142484f54c38d82530aa33c54b28cd533e37f8688a99b030c05882f3298d319e80582868fcb01e443687e508552a2ea668c67151614ec54d4c678a7a150c63354cd8a7e14e42a08a8ea997077c8b453a38bf24e8a73fc7fb093939a67348e7f02ee378aa64c1df2281531e22a868ea98b12440b38526a98717e436854c18c823b92959d2b3093952fe36585eaa97b0cf40e4816aa97746ac26b54b98c3a181459454b783be076c50845f58d9617d2a3ed47d14e952d6060836ea103420428954b386aa521aa58c22b129152be1158946a95b07241b654ab8296068aa54c6a70a25529e245802ea283450484654a5829649aaa51c6c9099d528624d949f8ff620aa80cd01924d5527601a90f2a937071c07d816aa93320e4a4bc8550da9525612085ee9f5b3cf42c08faca92700bc1849063891a1ada421d0631085421623e926b210a125aa48d2a910a9523e06d9158a91b0424369548b8e0a167aa44c0bf0409207640e86d4a90f44a48005485837e0312a41c2ed25e9) (q (ReplayFast.packedGroup 6 0x30ac4f781dd14f959feb3f8ab303b62862b3fc1e103be26e28b0c2b722c240a2904c3ef24115936324964cacfb17e42ed567b883e3b72b3cc2c1048d59de908927722de0e52b3ac4e70a82545a9fdc0d327f6015aaa9c6c92aa551862a6870528c159ce2a09671821212729a6c60b0c761aec9a686990d2e41ca5c6c54b257505260a4849c970b114c2124b7d8d6a1abc26949d3823a4aba4e8cb7d13a6137c4e849d9970a2e3427089d896fb13b42738b7c8bdb16c42f654c7a98e19ac317566f88461492b36c2bb06e159ae24684d4acd30d2c41c566785da1c1c1cc527185fe14f41a5927106aa1d9c884832eaccb194c94355258092569ca9256638086544407d802eacc317542e68fcaa8ab0a7ca2a565f81b64602b2ec19102d5455e01c915684330864122565b888a0e7c1ea565981de06ac0a856578afe06c48d7565581f651cab29c3890df959460dd812cac9f04fc09c8e4eac9b16ac31854118a8e5042b25cf7f062e3f0ab24c0d300ad3e6e39380549d7316c493f4e5980863e6c75c8e7b0272396275cc135027e3ae2b23c15f2c8b1ad419f564385fe0c72826d04d1f614476274911d214553d629c84df29e9590609a81331b0158f602180412c7a396ab1fc045008601046a68eaf027e0c44726563d849e34c29abd3570d9d58ee17f8355063958de93f826d29ed49fe326927ea8f70d3ca3d53c9887e4f2296fc2a325bd581e0999636abeb156cafa55958a96581aa57c647295d53962a59594a73f1c249cf4a99a9ca2a6292ec0cb24b93bd62a28ef4ab57152cad55233836a48cab1cc307067943ae01e90eaa1cb00ec872541f8076507ab1bc1ad111558d63c0872700a6001c11d525782724f241f9905510c200540029256ac6701a499c495d8d7625729a5c6bb26950b9617582e5018958c629a870eac5f41b408f562d904a170ab15c7bd0ccd44a689486d0ab5317fcad450898a6e11f4084849921124282b14c2b7264116260ef853d0b113a6e74d8da7026a3b4260ec07100de3072b13c07100ea14aab12c4d52932134ab11c4470a1e5052337c66f0d19588635686af0209547605980b506de5472b0fc0dd011d053e066814eab6b152cada561d827e04cc6a8561b8bca1adab0cc1f924b1585e23e849aac2b07441b655b5ab6a14ac92981cb018924f6a86893c833b08940ce493d8aaa24f40175613815e5222b00c1bf06d55096a128c3aabe3070c0cf53f1805e056ca8850938316222693081c3258506760ce84db1112424c3279585185206729f6c66d2c0a1a3a77ac56b2591219e9f68d7727e234ea0cec19d0c9e56121d3c6e50dce2fca0cec3a710ce22240ce811d034a069c0df8ef511120674433811d077e48e4af883c7023a0efc0d39239203e4514b0393c7084957c6b06901ea95f19a431843a7911206741d394af2c0219a4af882232532583472b560190ce30ec5d08b3b18ca332c66e86092c020b441de850b1f7a3adc81683eb1085580663284671921418e3659062abe316ac32786690c624054ace55cf8386479c102550b80e201cc1a15085837e081260ec0a90166542a35fd5cf193a14fc63f43a7ac0257c4444819d29620e9c11191451cae103495e81172c0e142c0d2814b00c2210c624908518950e9ea5888890c9e0674180960d0446395c8fa8073005e10e48af83a70d7e565460e908c9caf01d472b56118af2480cb07c1d1067d58360ad81170349582e05480b505e558260738204ac0f045c0ae81a4ac0718743028b34ab570574ad54eb781863adab00c88910ce067432785ab2c02581483e82f3015202ac21c841d0346580c0d3560585620adc318560381ea407ab00c64f0dfa1a1c95a9298abff0ac413b488991121be495c552785a20962444c5550aae549c44450cf817e433aac1c34716a5549e4339527056a564c179552790ce0c0493081932ac53ade05882f290cf193c38395830e0e193c91b87070c9e1bf40ce864f10ce07d40f78eb705da0a6438382ed26c6099ca9394b1018957f6327907b8e0e1a4a75bceb710ce063c0cc907b2b970c0418955278c9e19aca639298a0f70e049304867844a219c75bc55711134ad48a248678a961c1c0ce888909b6572ca938eb723ea4a6433595fd06520c044338707033e0ce449b907a9113152c383819d0a16018475b91f5253219ac44495fd86220e5c1cd8365268e0bc4191916e911301cc383819f02ae056c19c907b045604c46ad88889d6f155c95a4e57874a00ba6adcd5b1cf2350c09c8e56918f049c0068820911703b4093419d833a231c383864f2b8e0894383864f11161bf24f2c4df13c9222e3838557011e02bc05680e106e20e620cec8c70e0e193c1809287033a0654189888b24c1356e6be8d5b027e3ada6bec133026a35f2afac44724790ec61d88424aabf0d34aaf551588ee042c85f87e8a933115c1f548599ec237147de8ee910b23e5aa12cc0106aa2f6aa01c6b9293145162d595f49f5b142c26b4929a84a35da0acc1590a4d231e46383bf078e1554a01864f2b0a01bc112808f0156543408e8929203d24f608c892982b65452463d2b7118e19a494c48c7a56e500c3279585275e01bc11292990cd619b4180914522561be41938313022e06440cb850b24c257f49e5901f108602e447288c7127a24a48c88facabfb0ef4afdd593011d) (ReplayFast.packedGroup 6 0x240635888f68e2b006c03a802500e21c5429686b1200623da38ac90b003602cc05b80a9016a5abc127898106de01d403980710e2a3bf47b48f670a1e2474495835512011c56485801b016602dc05480b52d5e093c4c0935500e20dbc753803900ea01bc03289271e0a3c0c6f98f01088e0fe406482a70e2a596a493c90b016a02cc1b78251049e006c05b80a92d5e01d44938f891f0e3dc428783f905f6555449c4981816a02cc1b7807300e23dac7c689271e0d238600d80b3016e02a405a96af121623849c386dc91c302d405486ff05f65494470490b91a2242a46cc8d900e64ddc4c085fd0c1e262ca578994868b4ddc1a249799af6173c6b948c982f6380a45bc8d1108d22c67058e6490e3229c45b860911610d169ba8871119225e405a8025048602cc03980711b06358c47b86b32536361c1a2892691ef02dc05a807500e623da4bcc5cf132121c605a80b300e601c443889790d5e4a6a4bcd1f1016a4e0249ac17703cd241625483cc90e31724464807500de0194039807113424d5448289351d4e21c468d8d4f1aba3564153844b073e00fc06790fa926b241405b80b300ea01bc039807111ae4d944bc89891a46364c6968935232134b60138d2c9313235c9b285c9004e0a9c19589891a5b55f41e6498980e201d46b5839f088a235c01f80b7016602a403291910a9607fc1ed8d610fae5ae24bcc8d7016e009c059801b00ea01c44bc91910df24674a8883f1123125e603a807300e255f42a2852b0d6a0fc41a2891891af02dc05995890af121c646b89050b9201bc039807110e234b46b78d95065625e43e7875d25fa05ec1888d4492f301d46e0839f088a0fc41eb48718b9201d4013807300e2112c4388d6b1b260cac4bc83d907da528c1e6497980e201d46b5806f0f9e1d748a192fc90e31724037807110e21f3c3ae898912f2347419580f1276d262643887d3102a112c0dc807300e240ac6b249798b9221c487c844b037200fc03282a7019e43f2482c5c900ea01c46d88d6712f224146da49798d8e009c4bc957d20e20f324bcc0751b6201bc69380b7016601c48c88579126b1be42a4919d07e210a449a49058a1e4cfa46bc6c7016e02d403a8073004a1b7437b86ff241a5252468c07300e24742464c8c913421b1c46886dd0dee2432468c6c7016a01cc0128071048217c435988d1068622b2468c0b5004a09046c480711ad201cc6c880b300460d0c09883671aae36bc1959164919323444bc88d7120a17f42fd95551191241605a8025119e090c6c482311209235e4c485fd0bee235a4c4c97d0c06233a4bcc9810bfa23624a1c4890a5923464c588d112f2185430789432aaa2622b86d2bd0871305e32992ba94e3305c29e8a70ae172aa429e8caeae135c1c134951aae0f00bc0b39510ae0b16ac015826d061249fc8fa834308aa5c0e0b3842490931ae42ff8848ae030d4429e8838adff1bec344554d8c860a24aa685c0adfb41941cd56fb858618c2808d0110b7d5be62b58598adef106431756f5870251b2988c63b262145ee8bd965aa4c7033cb2d842924c55bce0dc888aade3169c83956ef841e395a64cc6c32251282664c84ed14115bb626f84e714255bae26f84e714295ba6b148688adcf0fa426b50b181b642c2b72c26d04ea089aaa5c6c52a951a2eb3c93430d155b8e7c18ed3062e3f1a927c33b249e540ab70c2d92dbf0d54b6ec6e7068e4082b6dd5ad2b355b66954947eadaf09a41a156d586061adab69c22505e958a622d9628a8d3107ca34560f8396583ab68c4890761590e1189642ad9b00e4b6656cf95920b645c156cd807600fc6ab56cb81a60944340968cad9316040f456c78072034c14e80a6a18303b40d690c0ad8b15142a8816aad7f1b0c9b856b58c9a09b41a0833d0d660404a398634a95f16c4a574df7ad7e5ad46fb56c381ea03e429356c18cd2496a793c1ab036206bc79356bf82fa37dab5ec17d02ea37ca11ec2ab04793c5603580691e2951ae226946aad77032402b56b9835e03643a156b78d8a08c4b1d471f865a0d5438f4e798d7a150441c4e659cca376272ece5d1b9d39d68f886749ccf377473381771cf1399673a81771cc9397672e81771cd537de70381751bed5ad60bd8ef099b35acc66c4efb82fa05ec77d4cd999b22cb459b85f716655aceb5896b3165617fc59456b38bf2182c59856b18c0e184c30c8ccc99b333646698603199d33662fe860f19b11dce30a8cd283db032c0be85f30ee607b2b57d38101895ab61258e1aad57094402c53f3a7e6051409c8ed0ad5315342d156a7804e0f2ab52c03100f55a8e0788126ad4303c40a8421d843a09dab4fc4530a424f02b4ec1c906724902b4dc7750e920452750c3f31d415a6622993c09d5314340b54d6d843a41d26a4cd491ada04e4754569785424342b4ac24f0b9e1c32b27c03100a935260a2813b1a910cbe17f832eac3b072c0b44d39ac9e587469c569380d601a46fa50b1854642c496f569180560f2a89ecdd71b92372c6e7913d1ba145d60d6917502495a3e0998dd4ad1b0a7417051eb8c9a56fa7efc0d923d53d5e7ab8fde955b296451b82311559085610a82b904815a2e0799689a24204c2b43d0ed2d0b02bc81a42198432091c07f80bf02615416a8281c103415a0e0718204ad0349a41eb884f8022005c427567facfe))) (q (ReplayFast.packedGroup 6 0x375c06a887282570fbc21f90a71b9e00f40d48ce301b2161c09d812b0eae1d443eb87f1100a1dd41ea83d9267611c46ca84f109ea3f7c0f580110c7a14fc1a790fd053e2122095c13b214e373c09597192e3d5c8e056805ea193432402c5721838607346e681391b911c7e1a3871ea8af429c6e7824f28ae377c20080590e421c943a693312e32375a86fd711214e373c01e81a921be01a46e581c703925c826c8c24f055a3642a2bd0a71b9e06a40e781d1038a3724a2b8dd6ae431e0c6eb571f862e375aa2bd4571b995c7637d8692ae37373481b8d18ae3306a40e681c91b924ba409350dd838607340e48dcd21ba3722b8bc7570fae0f62b8ad7112e27448468c57119bba4c140a281c11b99437686e8dcaae1f0a2c17b465f808e006c06292f1057e0ad46e88dcf0cbe374a332c2ad087619928abc0d522ad5abe81a8d18ad5b039c8c5567d87da4722797c5c905730ae46e8806b0566374c1608de300760a6c06d84430cfa4de241fcde30cfa110c06d85c90536030c1f1883f1b9200ec0dc966d1b9e0ae46e88f2f268159b60dc803b062e4fac87e910b222a004c11f53eb801a003c9f5483f87ce20faa47c67d291d555e1bf946caa4b04e4a51c1311b9152562648dde909b11044264f6b9ed61982a1bc33903a259b29edc04727b54fb60728dd32546378412693e3a152373a951c0e31b9a03946e984071bc23774340813b0b0e271c4e087050d261bec95153db86724eec0e893db1bb61484263836b0c5a421a9edc45703a24bc49ed93e1896a37729edc0c7007610f403680a70eee04ec2c381eb06e64b729d6d02d1ba5231e3f587e70ea2231a9c6c5cf1bc14e1e02080e501894e060d782a110414dd603582a721f94dce8af802ea69312e46ee53458cea378a984c0af016219d297ec3ed00c14b7e1bf8dd4a59b110c6f1520d838646c28f8c0d500ad474606d868108ed45fe2e7824d047545961f983ef1a3240cc6ee514d85624f828a1c39f1dfa376289dc06b286d44366e890fba5ba372a863c5d5089a43e488a83d7002e254a850c0db055a092c1f9946aa0ff035c0d88f8c9f1341fc6e88f8921fd41fe22b81d100824bc40718dcd035a40ae2648dc88cbf173412690ff0f0a1ef433d85cd053e197a7c6c67b0b9a093414f8f87001e08ec7c4d3ad0f093e1e14f803d26f136462e68f691b213dae40b87ee9ed3000c00790c69e0f01b421e87389dfb101402f47839b924c143c149718b4237823eacefd1ba9168615180db087e00fc1f889711e0e4b7c128824d1a32373c81b90a91b9a375c0d787d525c600443a187bd0b411f5615187d5102e1682783cf0704a2093468c8dcf206e42a46e683751bad3c1e2e583f1054619f421f8f0707ae3d9e3ea8f2f902e1992783c67d0546172c21f8f07107a1992783c0170cfa0a8c06d897105ba09e42e583f1222a20d411d861f1b9e16ec8c449718b960a8c33e843f12e21e72782c4b907de3772781c2c31a9d3bf677e8dcd233e03ec6e581b51bae3c061c095930d393bf60d5924b1b9520fe157844307d6132425e85c91bbe37740de8665265a205441f4e67a2fe13626fbc6430c822dea64bc4e709da325a45acdf71169399661a8bfd06aa2f5a725cbd518620d545fc44bb897612c435b4e1396c62d1c1aa8b529c17036c8774dff93c245344f74df39e9a35dc09e8eb29b83169cb3e4db5827a050c0a28e4a9b63034488649d9885a48aa4e8c9d113b136be26686b682b3152c0ac412b835a04aa6cac43f0b0e0fbc23b4d93819244ea48cc9190fd13646156824f0e71360e0d98d6fa0aa049a388c0d507fa11dc38880549ad744b42394d6982ca49822f6c6690bd9359e3e8941f002a0f52692c34303920cf2690cd671ad234941268d209ad3093c1288e129acf38b4b568d2e9acb569caab4d63acfe35626b0c1cb0a2e05b26accf2f27c63602696caed1a59353e3598629253534de35b83350c692bb657681e103ba28c2576caed03b628da696c9c1137a077c4d14d238af24d6406248d7a7b6235c6a3824b1d15346e080816891af235c1268d36983b050c68f499597922fc41aa8c1e9317191414349898c8e4fb24c0cc0b069e0d1c531497d8dce2f9a4b3c34d069e29124a8c42d0a2a5a624a7c1df2141250624094ec919f01d403991ee80374ddc00d88ce927311f408484989257400483f832c924f0094113401ba6ee01cca57801a923b1c1496647cf8f9e24663ed8410921737fc73349018a064a8a47bc0732a161acca5788f691f723ec4a88531129d23ee29a853b12cd2386281944680374dcc00d48cf80362384467861912f923869a2801b80362682460c6510d11006e011801b016e009c4608025279a467405a807300ea1bdcaaa86750c65236637c8c1c918323049ae48d7849e094474048c5864a4e32461c5450df92306326890c914f196480d48718d5e1acc2f547158c7e4c221a2cf4702723b3200dc34511b2006c38a88d111851c5600d890b11c21c5445388c1118a02d4059832906aa0d9c4388311269121c605980a903f91c56188806f00e2067c05980a9040a154491c401b91a2242c05a80b3003602dc05496af0e2a1b2443891f1132121c646b936526aa02d4059836f003602dc05496af00ea008c03885c90c12240429586f90a8a152c101919d11f62464438811f1281) (q (ReplayFast.packedGroup 6 0x31c81b916528d634623cfc8150ad11e3e095878f1bae03ec07f80fd0f3e353c35b479f88263c0433a8677025603ec07e878f1bae3c146ed891b0046007406280c71b9641d4075837106de0ca41b990791ba60b843cf875d276e132c6ef4f01825603ec07e80ff0f1e375c7828ddb0b9248ec7808dd89e0b18ac94d4f019236008c00e812b08260314063878f1bae586c6e780fb1b9641d407584451e02377c78281ab1b9a40dc8b2870d1a313c1678296809e0300f403481b7014e1d84913491b8046104cb0d8dcf0fab4cb46f0441392321f5421d80b10f1e375cb0d8dcf007a03ec6e5806920ea1d043a188170fbe246c6f1841308a237642ea89711ba6198433b92df05f5104e07d8dcb00d241d421d961b1b9e00f43a187df12361e3c6eb8ddb1bc610ec0349075007a1d0c3ef90fd0e4a43e43a088172532104c2878ddf08ae37642ea839f0cc20f5c2348410882710ec015841508260e7c2138dd907960fb420284031a323784780824f00b1246e21d845908b611546ec8ddf1bb6143c48d57158efa098e8818262a65b04ac126824f1ba64e1c68c478fa65a5c6448c80fb1b96586c6e780fd01fe5c5401e84cb0d6e18a43c75719a65a246407d8dcb00d241d40da961b1b9e00f407e80ff2e2a1d0c3ef97190ec203ac6ef971b1bb6143c9db832b1ba218a435b8415073e13346ec571b9b9600f4315878f8f1e3742b8ad7151bbe112c2238dd91bb636be3138daeae33246407d8dcb036a586c6e7803d00d241d405384411bbe5c5621f84c91bb14cb648c8de301f6372c0da961b1b9e00f403490750bd2029c87e881521f24cb46ec92fd26754cb607d8dcb036a132425e8ddf265a3772b89c5cd1bc117a607e80fb089e11346ef90671bb117862f085e90d6d0c662ef8de3089a17240348de107f21f5418c5075a0ea0a6cb0dc02904814bf61f992fd1a31177e2ef961aa0eb373c1528dd10556375c83a83390056008c00e950d055a378c01486292e26377c246949309960412b89cdcf054a37441568de30c56376c1558dd720ea0ce46e58329053e374c0119713003a4c9c6e680a5014203ac2c0850f276e1d9440c8562a0eb373c14f8dd30256008c14d97130556375c00e80c5054a3744014907505d64a22b89cdcf0556375c14d812b06e20ab46f184551bb611646ec839f08b6377c1528dd10556375c05280eb06520ce46e5850f276e1d943ef8414a44f489c9db4f019bba05146ea8f011b995c460dd81b7037a37246e591f31bad21360d8884c8ccb1734156824f04761e143de8664846f08dc02a541f88860abc87e5419849659229edd1d11bc14eb622c812b056e4e1c00d8de0a5d30b0c924c12b1f4d4376068814500a9360e9a18dce88f3507c1ea423d8746115c81b8dcd293212d42648ddd1b9208f46e785e71bc6378400d8739088611e239cc12b05360a8c6c14479835a00ec48c85870cf20fec4638476847b378439c8457206e3734095801b08f208f414d829f1b074e1c6e9423da93217242648dc9035a08f46eb8919227658cc6e893db1b951ce681b8dcd099237240d684c12932172409584431bc648ec6f08479047a375c161830106e108f618b9419047911e612693ac82575c4c095823787fe3782095c2370882377c0958dd927c2429c6e782370882377c0e88dd7039e372418b81c51b9a072c974812b1bb210f46ed89190b0e04ec92491750eae5c643f8867708f2109c2bb9026846f06a486e8dcd0e72346411b8dd7039a07240e88dc925d2377c6c197111bba049c3ab881926595c4639c8d190256376420397229b0704ac6ec80ad02763774203805e846f246411b8d8321ba37340958dd9214e373c01e81a90556029c3bb97111b92073c6ef8581109a19dcb8c81eb097a5c52b8cc0ad017e0dcc1ba82fb1ba55c468538dcf1232515e155966ca76704ec6ee4d839232429c6e78069013a372c0e381c91b9259b46eb4739a1ba373448c90a71b9e1ce40348003001a372c0e381c91b92375c09c93b324911ce648c8237214e373c0d48de1049e1ce41558dd7039a0724b908dc91b964ba402c8d830e4d437e3f88470a1bb246411b90a71b9e06a481b81bf038634646e58dd700d20aac9a287389233035406c971a846f04ac6ec82371a321014b914873923211c211bc5c902563764060823710e6472211bd0a71b9e0aac11b822f1bae5c8486490dc90e7429c6e788731bba5c446f0824f28ae000c86f48738256100c6ec484980d601b46e8862b1bb504ae8538dcf025637240e68dd7055607046e680d9109234641f9843f2e3217544398de2ae331c349a2c24f1bc121ce0958dc90382373406c81c71b9601a40d490a71b9e00f40e68dd70556073c6ef88491a320fcc4268677018202fc2e4867490935c8c21f812b1b92071c6e580690352429c6e7803d0382373406c81cd1bae0aac87e90f9039e377c06080bf07da213433b83d9267617249a2412b9092373406c843f214e373c01e81a9015a495c68c88731bae07246e580692e3204ac87e90f907b25c961f6805e825721246e6843f01b2495c68c812b1bba429c6e7829f1ba610244248dcd087e036492b971fa05a3462b8cd0a7271a373a439c8491b9a10fc06c90a71b9e0aac9c6966c909310fc85388491b9d04ae21f90a71b9e04ac6e68849a06e06fc0e18d191b96) (ReplayFast.packedGroup 6 0x8ec86d872100b212d46c88de0801f03fc6e4812504ba373c6ea83171bae098c68c823d0252172483a812b0566003c7d38dd2801f03fc6e481251baa0c5c6eb82631a3204a42e4907501d6036c125800f0702373409c8d6f2c69003e094800f0bba178c83a823d0b92098c68c80ff1b92049418b8dd7056600ac00e8023005204ac18c400fa0ea036c11e81290b92098c68c824b2276374407f8dc9024a0c5c6eb8de305723e1c007806906e643ea15cc67d1bc5003e06d8f8705c2003ca1787a085670ad415d8dd31ba2036c125913a84bb098c68c823d0252049407f8dc9007600a42f39127042a09046f18de11ba6374415f867b01b609446eb81b904ba4d041aa87a32d19098e09485c9024a03fc6e48029206e37340d682630572375a131c06101fe372481b8dcd035a08f4094801d004604ac1f093ed1bc2031448c82c3056a0afc6f18dd31f1a373a11ec0ff1b92098c68c84131bae0acc11e4413814604a42e4812501fe372401482b9862e373c15c8240847b098c68c843b01fe372400e8023025608f406282c3259908f69f6823d06bf11046ef42b388260182131c129024a03fc6e4802b003a008c014812b0566098c09c84431baa37346f192ff0bc617746e783171bae0b0c1c08319a9260d9a159c43b004600a409582b3015e3784128824f1ba645ac6e742b384821d8a131c099014604a42e480ff1b9241d4075812720aa58d41318dce825300ac09483eb01fe372483a801d00460c646ef84b50afe346498282b3014606b40dc81b31b9a375c6e593271ba650dc6e88d191bba24641f68ce119c63784b55868104a21ca439587a30fe25b2c16e847708e619142c1930c856700ac09483191bbe12d407f857f1a324c1448c83eb07da3724075812705664154393835f00b21d8e9a28dce8aff00ac094840507d50c6648c802b02520fac1f6848d01fe372401d907501d6156c0dd84410566346481b8407082637346f08ddd09a6166c3e888c720ba15fc364898f0bfe25ca159c02b02520fac1f680ff1b9241d407582b3024e1f4482a80031f350ace015812907d603fc18c4129824a03fc6e4907501d600a406180b10876115c22884590486377c6ed8de31b9e06ec0368919062e375c6ea87d10252017c34e8d1902723732094cdc907da104c6a78d18824b03fc6e4907501d6049421d845708a2377c6ed81bb00da2464885412580561d8c1f585c901fe372483a89190f1e377c25a8ddd0f6e34641598129260a0ff46e9875520aa049485d87271b9e0154003823e8f6f40dc11e813b1b990ace3c78ddf096a377407f812920aa4c141fe872705651e3e48c802b0ec60fac2e4848d01fe372483a80eb03761104885806927d6372c6e781010bc11d8e07f83ed0ec6415439384051a321e3c6e781251ba60acc18cc40326090ace06d96ab1bc10496014812505660c623c7c4051a321d8c82a87270eaa42ec1f690750f6e1e3c6e9809902491e3e1f69075268a1e3c02b47b7849650643c7c00704711d8e07f8dc90ec606ec0d68ddf1b9a40dc68c812981fe372407584b5260a04a23b1c0ff1b9203ac0964753849e3da48734413a06e101c9d98dcc824b03fc6e4803b20ea03ac09282b50562375c6e881b900d6104c48c90fc846f1d4c77c412581fe372483a80eb003a008c09580c5270e031c0738d191b9a04e40d6812521ca41540018727046d097612e8dd30ec6373c159961a84bb09746e58103020200a43b18f051b9d1d8e07f8dc9037241d4075831708261edc1b044138ea204b212ec0ff1b9206e41a9825b01d6052c12e81530a1a104c6e78f012279104e83a80ff1b9206e401d825b0296104c9a0881700524bfc6f185e90b9247dc6f045e980520912209c02925fe378c22784491bbe376c97786b320cd097607f8dc9037201ac01d90750ec2029c12e8dcf06bf0d7c16092cc86bf00a418cc24304c7179c966425d8ec61eec3c9875f222a082c18b825d04720b441af40ffa0ea03ac07d80fd01fe372c03484130f1e098c6f182b705860af41608dd31bae37446e780db065600f418c8dd90992377c6d78ddb276e111c86c43198826098c6f182c11b9e0c6415e8dd1041641d405782b71ba617a49c6823a8bd3092cb5743198826098c6f182c11b9e03ec6e582c31bae0af46e8832b041641d4b8a426388260c646e982b31b9e00f43c780fb1b9601a483a82630bd2246439d426381f6372c20983191ba60ad46eb82b11ba20cac1598dcf041641d4131431981fe03f4014891b1b9e0c646ec8f058bc2091218cc91b1b9e036c7828d19244e03ec6e580fd01fe41d401483190489489e1288de09e0b5a142094f01849a37826c8c4011bb9353e6c88de09237110c3c780db1f1a37823c7c413018602bc07d8dcb003a008c0db81ab036a377c6e68dd7208640dc99382bf1bc634646e98dcf0f1e42846ec478f8256197e32f8de0882703ec6e5891b1bb2104c0db94948827008c00e812b082603147808dcd0f1e378cb568dd30cfa110c063961b1b9e03ec6e580691a9e3e1a780c78f1bc6110c07d8dcb0356353c3c78de3004600740958413018a031cb0d8dcf007a01a483a8f009a9f1e3c6f1961b2e26373a48dc78f1bc6246c011801d0256104c06280c72c36373c01e80fb1b9601a483a85d5089a353c6e681ab1e031d0440b86669a9f))))) (q (q (q (ReplayFast.packedGroup 6 0xae46ec845708a2377c6ed867907fe3c1c33281b7037a082c6e58dd71ba20ce498d42b987f21c32131c01b02560adc06282451a3211546ed84591bb2456c3eb872b21f201b422d8ddf08760ffc48c82b704c60ace88f8dce84c7091468c800f0256093c99880591bae54941b783851b99091681a80af048a43b46e74245856637646f083f1087e03946e980c7016202bc15c85c9003640dc6e6932d053e091413142b9856637646f0801b206e373415c8dcf0b9e40d405780b1018e03949968dd304c60a7c21f83f1048b091474c968085730ae4b3c8de2856710546f082b91bc64eb46e984130d0202bc81b8dcd048e373c126857f0fde1e8c159457f882a378415c8de3275a374c209868108b240dc6e683a307d60fb4951905d0759105620a8dd10572378c6f085e30036003c6ea8041041e00bc1859234882b0ae46f193ad1ba637842f38dcf049a17242098681206e373487f91150f420ace7fd82b31bae37249f6806088270ae46f184591bc2006c020812b018a40dc6e682b91bc60b0c6eb81af057a374403593ad1ba637841608dcf049a00f414d80db0d023fec3d0879d222a20848b88441062e0eb68158dde8573378400d8041001e0ae42e685cb1b9e37641068361874600ba15cc2b91bb237842d08dd3205a0d842048ddc86c30ae46ec8de107e219e448c844d206e37346ca87eb21f20f6215cc2b906c2374c1d682b91bc219e481b8dcd08ae377c2c084131982166c20392e08827196c15c90371b9a115c6ef8581198a522c38296fe875b0f8481643618572378433c80b10cb60b1434683ad06c22cc21d6c0b1018637841268dcf048e0d861f0805e8573378400d8041001e0ae48328dd3049a373c6ea820d005e0eb41858f048573378400d812b0572373c1b08dd301ca45aa1b0c2b91b9e083481b8dcd25d6375c0d783750886378433d82c50cb61a3446a88d321610c663ec879c8573378400d8739206e373415c8ddf03620d846eb84131ba6036c33d83191ff5104e15c8ddf206e37340d8844f1bc2006c39c8041025603948b78dd1123244ea1b0c44f1bc2006c81b8dcd025641fc6e982b5270d0ae66f0801b0e7240dc6e682b9014606bc6eb86791f110ae66f082b91ba6036c2218f8c863300f46f0801b0082003c3d0879d222a499c11d8ddb04120eac01742b99bc2006c39c8041025603948b793871ba20ad46eb82b9062e04946e442b9a1fe1e043dc877d0fb60394007812b0efe0d846e5832906d614342908ddb0892450c20a42b3a06e37340078ffb21aa375a131c29f087e0fc42e791d10fd643e488a91fc847f10fc0d6813b07de08fc0088d66847f04ec1f7823e84bb115415b9386848b40dc6e685810b0e4d246ef423f835a11e211ed0db0f9a254c00b92e2846f092c06d800f02561c9402c8131260904a66e481b90f050496007812b026103fe0d89334801f003c6ec843f024a03fc6e64125801e37640948dcf22ca008c00e82371bc604946ef96291ba608f481b8d19271a515211ec2371bc604a46e781251bbe007401180ff1b9a40dcb148d190496374a07fc2371bc6212448c800f1bb203fc6e4907501d606b492b87d1047e346211bc919001e376407f8dc9047a374c11b8dcd24ae419468c4237846e08f46e980ff1b9204a46e7891920ea003c6ec85d52cda375c1c280e722ca0bec99d86771ecd08de0948dcf001e376407f8dc920ea246411b8de30baa59b46eb82b504b908de0948dcf01fe372483a80eb05860af46eb8dd103720c5c8be4129ac3617a407f8dc9057e375c0dc8f2e824b04946e780ff1b9206ec01482451e5e0902092c0ff1b92049418b81291bad04960078dd9024a378c2ea80ff1b9206ec83a80eb12324fac88541298252374c0078dd9024a378c2ea823702563e9c6ea423781fe372407582b1056a37446eb8317046e5942092c1291ba603fc6e481bb024a372c83a80eb02560adc48c88492216098c18b8dcd1bae0e14073836702b607f2131c1291ba6246407f8dc9037641d407587d122165a3c18b92e91bad04a607f8dc9037641d407580db0252346481b8dcd047a378c42487d1047f04ec85a8ddc847b003c4b88dd88253036c07f8dc90376003c6ec907504964e34934884f07b50496092823d1bc603fc6e48069001e376483a801d004604ac15b8919025203149c380e71a32373409c843f267104a611e8de301fe37240d98069001e376401d9075087611543a18ddb0fae0e7c97e83d4824b03fc6e4812b0296588411e8de31ba608fc09481251b9e0c5c6eb8023003a00ac0148f0329260dc2094c00f1bb210fc6e980db025108fe06d823d1bc604946e780ff1b92003c6ec82c31bae0c5c21f8128847b003c6ec825d047e04946e780ff1b920ad46eb8317123208f211fc919001e376411f825d92e2374a11fc0ff1b9204946e7823d1baa0c5c9248dd6847b003c6ec844d01fe37240d9907500d200ec3a187d70e8242ec0928dcf0baa03ac87290e7047e25c400b8dd307ae0fb4028971e824b04942f4412981fe372403481b301d641d4885412581fe003c0a581250582586a092d62110e217ac3588104812f040408185e0801f098c68c81290b92049407f8dc920ea0074011825d1b9e0c5c6eb8dd5001e025c0dd81ad0366048c6ef8dcd1b96115c1c092dd264e37446e9820b0496) (q (ReplayFast.packedGroup 6 0x254e3288705200d246e2c08d8c923318649b882d9226923563c5825291a719a475c48c78e0e194c1768692909f19b490348498d3e404a41fc69b0d2e150494547e59f8e3e941958f208fbf0f8c9ea47d58d862f2a3ddd6ed14111ee603a8453263d1ede65f863b19911e8674d87a11ca2050c6a947a1827a04dc69d479d85da0e523c7d3f31be51e161a886450fc91e0e1a8864500f2150c633478182b619923bfc65b2c991df613a938e8ec73e5c18b8ee88ea71aac357826d0cbe52941a14741a37a067a39cc6110b851c361a6895c8cf741943494665822e54aa32fc64d04da18d22f5c38306dd17a61dd85e3805e16e413a85a1883e486a2b3c3bb005d145e32c95c4881f11040de8820875b0b0c992435f81c2023c045855722564a1c17b42db81ea5972159c441019e10a428781510eca1d843ef8733081e002403e42458df2069a11dc1c92be108e606c9222846f4c4c98b942718c1061e33a84550c6904ae068925682531064092c64b24b5003e218808e800f0914007823701d20acc6ea80070556375c14f8dd306fe08dc057812b06dd004e14582f4801f08dc0738dd3000e0a846eb829f27c5001e0928237018e091468c8007087e376400982390882110c0078ddf1bc6373c25a81291baa5bd46eb40138026374c1228d190496061c6e74239848a004c0748236830f003c0034013800e028c0928dc9046e031c05880af0152091468c80e7088637346f18441001e04e46ef8dcf1baa555c6eb87d527fd003e1068237015e090c2218de3087e179c6ec400780264f8c1d682370156003c0c382db0e42001c3c290bb0fae159c1228d19046e04946e49305018e4ed46ef84b51bb20fcc8ed8414800f0eb411b81251b92091468c81870272373416d8721000e039c6e99305018e08ec11c85c90b420d7c6f08dd91f1a0e8c20193cb1bc5001e1228d19046e02ac054800f0412001c01784150746376216dc013048a34640928dc9030e375409c8dcd07020eb411b80c70072436c2f188210b4206cc8b88dcb1ba20ce48f34187875a004c0928dc9046e031c1228d190072338467185171ba6197c1b985e90e421c9c39486650eee1e8c6e682db05c206b46d881eb0c7e208429e835100d2061a2f4c3ad046e031c1228d1900a617ac00185e88ccb0e046ea465f8a2e374c00981251b92091468c85e30bd206ec6ef865f1bb24284a368de28cbf08dc0928dc90376377c05580a9001e13041d1802f098e412a2f5c237024a37240d68dcd0376377c06382451a3201648b283fd27c237622f4c5171ba604946e48245287a346228bc3ad002637541bf85170bc701ac034910c8a2f04946e4823701ce37340d680c7048a346401c943a875b08dc05880af01521f52009c1251b9208dc06382451a32375c0dc80131ba6039c6e681390bd20eb46e74013848a34649138237018e091468c8039024a37246eb81b90bc643f488a87510bd2373c18b851700264ec22f4c237015e43b22f1c2370156003c2b3c06b00da3744b778dda8a2f0c5c11c43ada68a4ffa1b0c5810acd0d7e11b80c7048a346401c83f323ba000c20a42638b920f6211bc5171bb2178c11b84572e22377a11bc3ad1bae178c28b8dd9008e04ac11b8dc9036606ec6e58ddf00e2410c32f8de2846f0d7c28b8dd906c2373c13182451a3212f42648ddd1bbe0ff42be82370fd64f6a1d6c5e30a2e37640dc81bd0759178e2f48dd100e60d7c28b8dd9008e098c1b08dcf053e091468c80db007204ac1d185e321fa01b46ed845125e203146eb82bd1bc620fc1b08dcf2e26263a2f1c5e91ba201cc28b8dd9008e098c09585e30bd60fac97880c51bae0af441f45eb848a346401c826301b60d846e7829f0a2e37642288ddb0496115c6ef93350f3a11646f1867d05c20dcc061812b0bd60dbc6eb45eb84c60d846e7829f01b6091468c803906be145c6ec84511bb601b43a188190496115c6ef93350f3a11646f1867d05c20dcc7fd85671b9a15ec9e345e986be145c6ec826306c2373c14f82451a32092c06d803900d644ec9a090fd0b92205c1d185e3279644446f145e3848a346413183611b9e145c6ec83ed080608da1afc4411bbe098c1b08dcf053e036c1228d190496178c1af81291bae145c6ec8047088610f46f18ddb00ea410a1afc35f0a2e12d46ec45e38a2e3764264835e8b43003c09581232945145e13183611b9e0a7c1228d190496036c1f9843f271a1c321f0c51702d50d861f082c11bc6098c05a8045041a25c46ec800f06c1160e3ec866287c301140958de10036031412382451a3237841ff82630d02094416285831bb2179c1f0868d1601160e13185a10ce2378a131cdd304c637822bfc2b12e1d10561f991f088270ff42be921f23e1098e13185c91b06098c00d812b0b9a173c6f18dd905730adc8e142639baa098c15c80bb24910ae61228d19008a373c12780471bb224646eb82ab087e0ae2131c2451a32098c12782b284c7098c6f1801b048a34640958415223e373c2f782ad082645bc0628dd112320ad403590ff1bae44542bf81251b9206e418b84430ea515fe1228d190802377425a84432662377a20acd8304c6378c1228d1902560ab4209916f1ba2246487f90db0e4210546ec844d05711056b3e82451a32016409293050746100c1f54413855a091468c843b1232) (ReplayFast.packedGroup 6 0x872438c3490696293a2fdc5fb10e2333c30a8c5c90e318242fe8c568bf72c0c59685fb16651cd635986af0d6a17c439a88709fab0d241a58a449f7f231c23c468b8d1608c46c74f5f8bfa3fe22d7c5af29251c761aa96430e3a501a6fec4291095359e7ea8fcb0896359a095d5f51b863f947af812b1dcd359e7e58f511da604ac6d54c558cf21a047df477380e252120a7c177029d1676384859c88f311e4ac7942b18aa1874595447988f231843b98b3688f350a4a15860f160500466b3801108f11476033806d1bf90ec628e8453076157c6b8b812681ff160407f4ef98c323be2af4cb9f2b8b0b4461c55b5889a0f62ad8c2d105b22e7264fc6bb0d7a327a896c43d085211c4896807e9c1f033c06c8e0eab530b6416a8a2cab23194c8d255878a5a1562ac0c17328e5555e14c95458dee168aa9dc6b72a4b1244247802ea8eb3f4c33e8faa9db3137c58b4ed79dae51d476c5521966e2b4c16a8af2aa3b110c33e8476a9ff039c1c282f8a9df151438096f8a9db168c0e28598a9cf16aca70d3b71f4d536e21a808ca997197c22a927ea98f1b9c60054b988064af2a53c64d0b7209ac31850c9827a4324093518d84da4632892c6b9224952960b39465892204128dcc07328c9454e034915281ff10f406c80ff2371346e0e483371a3551561f99454a9474d2453553e1a7c240faa4ac1b103763aeaa48c03b007a3b12a47c57d1fe1522e0b18577259151ee24484d29feb3f5cb308f829f333fd47cc546b8886523aa31ccad09c2332aa25c3692a1a4b0a914c0bf015a07340e09229219d51162d884baa87750ec0cf543d8066034409f8052a8774f440b8543780d60a7487e4863a5fe218cb2d54358e0a153c349843901c2509a947d47b0a7a4a3aa17c53f1cfe3ec2a13c77b08715076a0e8c830c8a2e4aa0ec6430c822de2a0cc4552781505631e8864a11307742709088a1230d5484896b68f4f4e1c3d396b68f5b0d543d69386918319a446054078d82181c36853ff9566137c551531f8c22511498f4a85950a181c51953f3819e43ca9f6c455084934c609d8d30a7d718f431d8c84a7c7099c31953e1a93250129edcc3917625afc57a53b78ce6496a9d9d027076213529a4d34914f943ce214843d21e54ec629e94caa75b0d548b4538d99be2cec16c8c3aa70f0d541975379954614f464e534986aa297a9a2ce7d1a6a094473753419cfa4ceeb208eba9e8b1a0433c8f4489a312242684a7194e2150429c8a729953331c2708ca889a3134429253399d2e3d1c0998ecca66b27fc31d8a02a66718b435b42a785560a9c7b25331942a27b40ef89b489a31224964925109a14cb6124824305825932992c16f0a5548562a99214926b06ac49a53238c7e54ea85dc641217524e62998938847f036411f4d9581b2365298fc53929cd37063608dc0a62f01acb63531381a65aaa986c4432cbd4c1e32394c6829f06d40a7530584964cca97fc44528294bf632c908aa5df0a3c84c425d80ea0972974c0c92c9d4b8601896baa5bf05d4b2c52dd804e5472966c651299d4a0e2a39282a567065c6c14d9183163642951c6472d814a2e033969282e3071c0b852698d8256a292bc041213948ce01f9232a493114cb0852278c8e56c2911c34d29dd00660998018a43f1904aa250f7828a43da6bec1371af948662d694fea40f1844a5c51fda896222a8fbc62f0c6a1164a3151dd81be226a49ac0cb1269470e0d996a2a2ff0a7c8bf435f85220d7a8dec27b2d4945f61d28431079545c60e492f087c3072c07a819307c145ae1c386fca25f04ec8975165837a4de28adc70529b5091e15f8246a28714ec26f96d8903b13b440e90a4a27b524436a4e9b89f63a6a89dc6c909f61b6a88ac653246d44463629642a21b1c1c17892b8a1ff0b0487642578c0e08c412b50fba8ba538489850e783c21384a0950e58e12561a86cd3070da142ee29f92a8a1630f8c3658481099d42860849356a0ff169caa5507586a218fc387479d8e0e1e72833c63f2a413b5665c814d157d0d161a28da29b5b3d4c76a81391b59402eada8421018a05662bb815885130d4403c854320160a22816c6c920575b4435b50078c8a5c027fdc3c303393e9e31a862f1f370af433a4f8dadd21a4a7c4c48326f613dc2b59247074a13448d5859a9f0f16a4a764f6989aa03ccacd4f67842a091c15f833c9e5f0ad417b80ad25a53c1e7988ebf02723612782c21524ee0d0c15f8f0183920dba77cc2d91f5d3a6e24083cb00560e8cacd4e998c96406a354c6e705fe1aa2728c5a10d6259ea6f9d1a923dd378e306860b18c9378638392be9bbf10fc92b4a61835a079a342c6870d0a1bf2521c7032b0129065308a43068e2902530c34d069229826eec35106962d426edc0472bd1376635e92b282df05a40b781cb0a49375e014811e9bab02bc90c4dd3822e4c8a6e8cce10d6648026e7c6e72cd137361aa8c0a9b97595c88990dc882b105421f94069b9303e4a534db18ae2166a6d7c0f502d5364607a81bf02d5360e06f808c9adf08945c44d4f85aa34ee1688b389a331244247901e99c71c1495f4c67abb61ada594cb290bee180457e4b2995fe18345944237846e50d463386110c0a3332633d43518ce334a670c64b2839319e2dd94352b2128260168277057a475a4b9c5b90b4125c6373834b2a2d))) (q (ReplayFast.packedGroup 6 0x5124076835d0ad222ac08488fe8ad301140208d730086352c00f83171af20dfc6ac435d910608c4af8422d808e011402180410b02036472c8dbd1aba363443a8883087e06b4076822d0fa1075e12b80370176011c021832309b650a44ba83ed006603541ae8581027e161444f887b111a220c02a81d720021c8442a87cd0e9a1fd444589451dc50d7601b80bb04ae02aca1480b903fe01141ae85691e710d7601b80bb04ae02aca1480b903fe510c1ae4569808e01140218eaf1e6a06ec0768135024e0e1e82a93c886bb093ca29897b10f9095e01b80bb003a047c0559429017207fc4ba804500820d741c382570d9621f472c858127b90e1e74485811cd50d7669a85811a89095ea14801d023e02ac05c81ff2886093c02380451cfa58f42f893e6817b011c021943e817702eca1480bd017215e4244803712ea02ac0ff8301125e12dc35b899d117a007408f855b1146077440e86070c264f7444c85a9112902eea1480b9006e02ec1b8825706ba007401b9429023e02ac05c81ff003e48ac9f788a286bb156c05c8037285225d40558045008207fc45e899d114607749f2881c84af007c05d80b901561bdc323864d05ee07fc1cc40379222228c01b838703aa50a44ba899d0d86407427688550fea258ca7a855b251a0136448896a806f228c4b18911285225d44ce84ed070e0754361900129ea215442d88530fea1e2c3d2892305fe0d740268891006d013609181bd26b500de43c84410ab6011c021803712d615a4244881509b2029c365804d01b6095c4c64387922217d4451801f017602ac02280411aca1a941c3916b05264afc17b46a5808601140208f07068a5b8c18b88b28beb50a449784db12ea0fb402380450086010445188f328862674488896320021b0c29c885510b6214c3fa88310f4a261c4bf865b088617d44c682310d4a176c48d8eaf1e7235cc0918945026a1f4c369879e9237011402089930272246a4c9c045008616047614987a8a656ca4bfd00110a61e9442d88310f16215429c86c32886011c022897f046251444c6497f8fea011c02186a52a96263436584d908f625fc24c46a5808a010435186a509320c8409981351ae525fe022804304aa04d409f8eae92c3193431848f3a85225d449784db114602f405c855b0af212bc4b0899d11e624424b0c01f0602057ca728343290a18944aac3830df923ce36189630a7253d400f80bb0172010c020837112462584943922b132e11ac18889551a724b5416988f292c31b9c00f86390dee545c1cc834911e60bb4453899708d625524a3c651250d0d7617f822d06ba0c724a2d6430742125a497c04300822514451942912ea24bc27684e112c125163c788a2927f49848a2493789ce0424a17492f808601041888d5a9167093c6a9489591662252472c5fd259d22ee2a28ce2915f1be43474021aaa23a4a00fc8a311ba40c411580bb017202ac0228041003e008417989870622089c46b88af126e07f445d855111ca592ca1589470c322514382891491cb24dc45d88dd004208ac49782d12856239249bc041015602ec46e802105e60114818831111ae228c0218d591a7204ccb2c824d2c7d22ee8188021015602ec179801f044e261c2ca90c30b8e1bf2457c021015602ec1799589130d008645180bb12fe237405c91b1132624dc9ee897b00420894457893f1166184c45d810912c124fe45780bb12fe02e48d88993044a010c4518041126e58c46ad822b225613e449f512b914602ec4bf88dd017246c44c9893727ba25ec309899c92f7010c020933a915f4fdc05d897f11ba02e44bd91b1132624dc01093dd2aaa22ba010c021126f0c448184021817625fc05c897b2362194c01092d5044a44ac1229237079d22be451822b115e042449b4993925e228c0f0897512f6194c010891d12a608941e7497f92f6194c8d2898692f7228c46e9031045602ec05c80ab008e011402082fb0c9a25fc4a28225062225ec46b89872ca2264c30996591ab207f42a8840b21861bf2b2cc043008204cc09f8d5eaca302ec05582fb130e08ac4a2804700821424205564f9ab205f469049879146237449780b9015601140208975040a07846ac497f8c9a089449788dd05b2011402080bb01560bec45190310172010c18888d71a72261cb258d590c3208140fe95bf12fd261e02080bb11ba02ac17d804511ae228c11580b9008634e46ac82052c96183c2fe8613128a261cabe8992ac97010c0208da1026a3b2ab21c43f07a9257e286842491332264084895eac6b195c91b548783b6521ab18c043008236d46a581371a69586e32686fcac231b94b1851438c82450a826c6410b4e4132abcc347270d50ae0238041081540c681888a2a6d306c40f34ed1ac963b42818d36912c650ac0208043206200749b493ef023e041c49780bb017255e41b78344aaf30d4c48886c306aa1b4c491896b290b0c04abc5031a0622672a15c0b901560814a589429808e010427e840aa6d352c405c80ab008601049b4820503fa140c08e87a0a6d352c4021804109f21e3a818c92f017602e40558045008601041b794b1206225d448888a3040a07847838345062e3aca88dd6e524ed41a688d93689fcb14dc6e74ccf99c21ac494949018a9a240262bc6b520d25492596c26d253a0d0435981d1229249fa10ec6b70676) (q (ReplayFast.packedGroup 6 0x41e24a6c01d2089252600e901e928b007481140c5803a0312017c01d005d24be00e8ffc92470074801491b8aa2338a488c34f03b60df247fc35d24fd23ce19395ca91bb3184620846b189d22ae4b38a6d06a22d52451d2410a5122669a7869b2a2d20ee29f91430d321a6c4158fb0903742eca3f458589ce16123b5c5331272042496246eb8d864492352c1e122d1178e30985f915fd161685d94968a3f0074372897d129a312c28f85850dd6178c3b581670d4a108ca86802f04ea0cf400e851f0b0a25f43728c4b0ed6059c4a686eb0bc6151c32386a5084600bc13a964d0cda0594943836e8d4b00740b391f504ea1a923b5c01d12fa147c2c286e51896253437585e30a8e120c29584232a1a0d0c00e86e5189625f44a6851f0b0a1bac2f18547090614ac21084230b56191ca8686b720b64a1ca088b2d16da310c33b86e704ea18ac45593f1005e2a2404980eb00f2339467c8ced19de11341578663036a20ec3ae81528dd700742d5841f243609d4a92801d083e16ac90d8275112a0ef4b8345e38b0a1b9462586eb0dca312c2f1854b1512310c2c285ab12fa1dac28d91f50cbe09cc5b68093043a01e436486e518961514614850b19e91dae95a86e51896178c2a58a890a8a310c2c285ab0a3e191c4be865f0a5a2db403c809324c234dc36484b7185233d22f1c5850dca312c2f186eb891e124444c45e392fa161462186e51896178c0b388a312fa1b94625815f1512052c28f85850c8e4a1c6058c490b561bac292865f0ab62db495d8ce318a230a40ef92231036504a2f1c6e518964ad429545858dca312c4a6897d0b0a120c3b583bb0bc51dae4be88dd11e649dc00e86e518961dac211897d11ba059c4a68275005d1dae4be86e5189623740af88f30b0a4a0cb5a8b6d0a3e4a8c62f8a890296310c2a38647250e302c62c86eb0d3e247495d8c5118ca488c2fc876b104e3ec2479c97d0dca312c28f85850a8e191c9438c0b18b21bb41a98339123a4aeca578c5118ca317c2fc93ab13f523764be92610dca312c2c28547282225f428f8647250e22ac1a186b328da18c2455d41103a2151c323928704e60dba2c2c51f0dca312c1e8841f2546317c2a48c590c8e22ac95d8c6518521612455c6e518964ab41e84895803a59ec0b3841f067237ca43ec26d29ee197a43ad0f92cb51a961df802e8bd30c1c13a833c8a3f1b94625851f090625344be86a52cf6059c00e85e88d4b318c62186a50f3f11ac62846a58dca312c2b586e51896147c2a3879f129a25f4a6286a524ed147e00e86e5189625344be851f0b5621d420f921b04ea0ef4a92802f02ce59ea43ac89510f9147e44a879f0dca312c4be887d115621d428f926090eb25f43728c4b112a21f46318c59115621d43cf841f11ba5ad447986ab2cf649dc9278dd091e759ec20f921b19c209cc10e845b0d8e19d246ed64729c921d66328c2910e922ae3728c4b083e15244a6897d298a4a4c35886a5243522563728c4b0ad6318c44a86e51896151445548bdac0a038417c48ab8dca312c4a6887912fa1b9462594c50a4a228e2118899803a253480f48958dca312c62c88952526123c1e64895912a310c34b869f18ca378c71e479f8dca312c4be88990f3e120c4558883913e0ce4b3d479f913207443cf86e5189625f445185ab1156152420f889f11063382459c45b232122ae3cf887c914722640e8879f0dca312c4be887d0a92107c44f83390a564644356845b1ba1227e325841f0b4218cc2d891fa91331e7c4be86e5189621f43bfd29328d21ac43bf487d98a221f4631479f8dca312c2b586e5189615143cf8701113214142cc48998f3e22563728c4b0e02151495893e910f719241e8479f98ca1e7c44a887b0dca15ac625487b8f3e319443d889598a2223627689fa90f700743728c4b129a25f42a294c510f6312424192832526108c80f94f090f71e7cacf8c648f3f21ec631879f03a225f46288c650dca312c43a8c5908d616ac6218549083e33842d0888388b60ce48c8479f92fa25343728c4b0f3e21ec6288c6518c621d462c85ab0efe21f62358c4290f71b94625856b0dca312c2a28c6310f625f44a686e51896319443a8c592c9a0ce443c852690f700744be86e5189615144a682c310f63124a08928302ca108431180c524da564a43dc97d129a1b94625879f18ca318c249887518b216ac3bf8879256a149243cc01d1a3121d637586ed26991e7e00e815f18ae4a423bfc549083e1684b4e85288da7181caa146a584ea17d600e95252cde00ba2f1c01d079659ec0b385e28b0b1ba434f93a30bf24e9a2b4c6b706bb00748d4432384b61dfa12bc6470d1d08b600e9467252209a4a92422bac02069a0ebc1bf031607f205ec33902d902ee1c2920c81730074aee401f8e0a1a2200ec01f003a0c941158949003e0074381938281571a5c3509356809b19548d0401d803a2372023c6412c21011637c839a80871c24880401da962267400e852f285225d4451891109da407442a885d0fea207c021855b064613e44b1804512d6152cb3888bc808b13b4448404389da429445e85550a9601344b14041ac5a215200ec01d09f250aa01bcd770b0236a200ec037285225d41f680b90156007405d81ff023e02f4189825703ae007408f8047008a010c020822d1afe35ec6a58d730882) (ReplayFast.packedGroup 6 0x122cacd559f8d6a5b6aac1cbd109be2f22aa8c0b914da0c4aaa5d5f32b062d8aaa2c1d1039a135aa8fc6cb07c642dca8f4b3daa8a0d341a38b3caa8b2e8c1a48b3eaa87550c551853f152d550e2a0854318e12a462a0853f152150a60f99428aa730d3ca9c553b81ea23caa9cc34d14a145962279164aa4b0c4c85b811eaa3f566c3588923aa72248aa8dc6cb07c650142f8551386ca49da3efc6cb0fbd54460ef9130a92f01e4a4b550d86a228e2a82c0df0531510e2aa811d077e510c25654fb9512150c62154f78a7a2a22a7ac65924253b5676a8bfea97f4dec1e583e71ed12a9e5538535152152ce29b8c74a9630c9c67254978212001aa49c6552115521e24b889897872f0c29a8bb8892f1a8424b547f86a20d3c56254678a8214e455954539d26058c76e545187920e8c421544b86960d2451654498e6a0f9c536449f8b8a127aa23d5bd023d326e043843894175bac64d84ed1415510e24389489db31becaa24b978c0e2e5a58ad4431db217fc58a8b209db33b6459154438c32181c66084df194550e605f80ad05ed508e07382f698b750e436694231602181c62d54398c3a185c3028b30a86b57dc56a542ba45a167aa14c56f0b3d504e57b8607187d4fde1f888b0a7e31c149d553ef9aca272a9f3ca3f069e2bd29cbc66b27814cde12195d5272d488e3738bf094ff1014b4393d4948b29143228a7e9bb319146ec449f893e1ada8ddc1c92375456e046829893eb456c303861d13e9456e4df86051389429648589aaa02f16b49f04971ac0657aa0c4c9b313fe01e44ea415389da423442f87c910ba207c42a876910ae078435c853d069e42948a083790882036c0de82a1202e456439d864500f2488c3ae89712c2206240778152989f0edc6274c2d82964cda58ac4df16292d26616860715dd2906520915b06960d445a453e58a8631a264bcc53192d481e27c83df2b31325e597860719a1314e2fc8afd8c262cd20acc48902b1270e3dd86070bf2325c4e145e3a40e178c9038c5315f94f7699280f50a554f3e1788692a78b422457353ab8c8e19a434453a792ce1a329d1c4830d6d4e86346931b295d4e7615782a31f654e3e334938787c616c4a5f53839b520c4a9b9c6512869456e1a78a409ba71c14a1c971d0b311ea6328915b1ba61ea2457c6fb115d4d6e22d82b701894c8699093578c16184c59c524f8dce493a144c64505114d3608d802ea677046401753278542103a990ccd50c322cba978c34f1cf14b662458dbca58b03d408f52858496357a92dc4230cbd484662b8d36a143139c85051b98e123a62860c1332181450e180929d02b623fa116c15f0602521411681d1258542ae2f68c649303070c85581fe911b153427b85988f63151493645ed976e1b0c8dc85ed111a147c62c8a8922861ec44c08c510a7a4a143838641242a310a4c0c54d19c51ec66248c592b3e2a2462486c30f6215043fa967113f51ec642a925b0d9d17b644691b917ba17b45db89810d72147c5f38c591512302c3d88c512762077c24086410f5a310c0a5814d2cf6312a3d8cc0b15121b0c28f921109b61ec40ea87a9188619042a19285a4b644923d8d2c50f591ea638292908bdb2edc3619285111a26048dc8be718b22a246058c29258a4e1c3d888570f52530cb1d8c5f04521b2c2f652c58296053477a8c4aa50b22349428bb6a523153c2d1528593022f74908ca891816521c4fd488d911a46e490892658e0e427292dc613160948468dc888d24222edc361851f17ce31646248c2918a214e48468855249e231c5b6524f86922572908c88d237215446f0520d884618ba446cbb7111a483279cc11d1e72511a446cbe718164c2c628888d068e52cc0f089faa41b2edc5ee91b90d86147c5f38c591892302c1a3891b1852314480094b30a7221540ea95170f5e2574320832f16da310c0a591f78112155c0d151b9a2de31928d8cf39095946a6385901aa2e30854ace516f976e1b0c62c931118c5450e5f3834b151143960fc90e49b9b19c433980c497bb44045d591011b9a2f72895c671278a114492d510197ce0d545db50738d7641ca861c64329a942ee29e9124a13b155495f4c538c0e314a403c8070a2541e63219516a08b12046de4a83950e26ac2768a82890b121c2429043843e00ba818c0b1018207f2811d2d9034d407e0ab82e4a017143c431422b84560692801c11d2742511a7fec11d2b953e3692595049e73047479c4f5f8392544a79cc6b52ac53cd685b816a812303840484ee3a8ba0b44416878d1ebd007600e91b88ee700743b94ec3803a54ea749c01d2a4916be00e85ae9d13007484e4e59803a512a72bc01d23ed37ce00e900a9bc700748b84dd3803a3e326e8c01d1be51df600e877c8f7300743dc4dc9803a37226dec01d279d36a600e8dd298cf0074633484f803a213a6c6c01d26e50eb600e83ac8acf00742b34d7f803a5c226b9c01d2e0d354e00e92849a4700746914d45803a524a69bc01d2a350b9600e82e49a330074b3b4cf9803a58a267ac01d27e124f600e893c99df007472b4ce5803a57ba62bc01d2421313e00e951e94db0074aed499d803a54324cbc01d2a21264e00e94fa931b00749c74987803a4e724bfc01d22dd25f600e932092f700749784975803a4c9a177c01d05dd25ae00e926492cf00748214963803a)))) (q (q (ReplayFast.packedGroup 6 0xc9418597290bc6516c240831106e61adcab98279043e1934b95972d21563fcc25d84b71fd65a4467784a50c6a05bc7d3895525de417c25f8ea71612235c6908d59006a3bec7ce80511d555cb693f911b29964762b95c64d20f53e766b88dc31f3a357ab94c5b112815c9e3238692ae4700ac1e64b099612119c2368b0c96132c8c2348b08ae3f5c7c4e55721a2de2c0ab8fc4ef09d62c92b8ed37d2bc95c6e2ab92d5071e40ba497d71307a25a9c8f0811d125e12b2b89c5550aae0f42743ce872dc609024fbd6411abd21663349171295d1d8e7f0876310b127c64fb89f108d627ca7f9d1791085369e6af83171b1d28567f98da693fb5c4c50a846913f95c6684c94aeae0f5c1c6c25717877e5b2ab8ac5b521555b2e53696caae27119c2368a02ae233dfc09e8ebeae1f45bc4fc4fcdae1e17342e78fccae1f3dec2e58f84ae1736b4b308f06ae13426497549ad936a11a44d64da79f920fcc6d3570787e63dea563c51f14662be45638af70d7a0a220c3c1870c6126de15e8276934b26d44d989b7134a5bfe3619310adfb061c97556f9908642aa975c6310c6601d41ae47a18f42272a760cf611b8a04e47744e87a24e4bac1cc40219d0e092c0104e879d0e04d476056f5ab960dc2b77c28f0685453e1278f7b1e6243466ef8ebe8b5b412c35b8e890b5a089a065c0cb21a10b861188c3e80a7034c12582e1229e014ab76d57107995bae88f90a907295ba6015811eadc702bc05f81feadb733bc1d2822307993cbe1c28f2eadb300cc0188006924703440f548ad91a222b2356c6b10d5a248aaf2c4a92d493fce1fe83ef1b49315662a8ff30cfa3ef28c3c0c30162417c8c345b5abca36ac1f98fca8b671acc2d985b52d974d34189546f99960774560542f88ce3232883c0c3220d49f610383129faf3f347c285cf1fad39fe73f946e9e5f0e6c79783968bef17dc2d3942e954b14ec29a854315491ea638287a8951f14dc29a8a8e8d2b1a5493e44138882104a5e1cbc90a82297a5ddcbbb178529561a78a5e94a7294c52a56c9909244929b0c07300de4d82b63c7f511215b069d78d84a58f49349634f8987823e228cfd19f09ad5af60ce870aad770d543df48fba6ca23eab5ac0d500a95abe1a18d251b5d5aae1de8948a363155408e91b0a32b15148ca56a5a8960c4ab51d67d296d5a562d48940ad27076c611568f877a3392b46c3e70a16566ab42c6af2d03142cacf567da6fa0efc6725679843e5542b3bc55701125834b31c517043e33bab28c05100c236aaa8ec3bf14d92b0e1a3834d158553fe854821524ed52fe6778516a96f0474921547d8a7a500a055c1090a8202ac73c4bdf8d5e567a5a5c347069a2d2a5abcb5706922f7aa14c6cb090213dca5f4a53869e0d1c5294a8daca22a32611ca7903c22aba53aca75296e51f461151438a8a50a280bc5a9202d20ee46891428bdb1b342f647a7868e1e9a2fdc4df1075178e2f185faa9df036ca8e546b89fe53ba38ec6c10e3946f606491bc90931a5c424436188820d8269bc0d91a6d2f8606c8be09bbf03446ef5443a6fa510a05ec1c901793a6e15a94fe8a3b01a428e4c9f8d72327a41fc6c91d351e162a187848d2b1a5441f441381aa104a9c0c2a328d534664688d189be712246f9520987f25a5220ac3f308291df6039877c90931ba44244d7f81ae4e0211cc1b104710d860d88360856706dc1594d73aa1e35ca69bc43f24112f860d896c89747543cb314b4daa1e35fa555d50f1a6d29d653a89b303c22aaa4f1c9e316b20d245f049e3869a0d1c5a649a793c60d3c1a389a694ab2e8c1a58a5493c726a41a589e294df59dc537835116ad59de1a6834f148d54e6a9c8a7d06a22d8ab38cab5069e30c2b37c6cb07c6120427c959aacdb392c3218e129b7b12049bd811b1b7959a65e0854314bd597e46883012b96046c822565d826a3ba2b25ca6b0a6e2fcab01cddb1b7956ceb8585310a6e2acaa25c3bb14d92fde01583e72b6521be7958ea31ec221bc6e248e1876e4d3449788e0969f0d2456a4a2fa89628bc1a88ac295c740dcb7e4ad195a217fc30c8ace83f307e42a8961901ea068a533cae30c262fda525ca4b14ce0d445a74a4b86920d2c52555358aaa580aa69c4fd29a554c63ef95352a613ce628190e51e71321e0e892d285fb0a4417e4b97961a181c6434ad1972e2b42858c7df21fe54c2575c4f921612b2656482d515d50f7639a83dd14d956b6ad686b6a967592c2ff861914712a9e5538543296559666478543157d534e244856b29a51c6e38d901caca314c4547564b9476181c55b4eed86023bb2b23c1c9229158fe93b8d2506dd58f63668326ac63498493b815704e603120b2c1652c6214a435a960eac63059429556298ca6456a776c2ef0516349272ed60f25850586184848d025e05840824a9d9162173c464ce5d2d7a23247764a9195222a72b02c303060a2632b01c11d2ad951fe2e295bca7cb32842738a1e96bb329c2738a24953b4f9454e4b4997aa17e45eb4a31969217e43098af0945b51fc518834d145929365ae8a4d069a29da5aec34f06a22d725e2cbcd09be2f12a52c309294957de1a88b52a58f4b1c18955f3862657c61db8a6cabdf1b2c1f184f909023da4ab655eb978214fc5e455dd982a0d545f555db990a14fc65055d5a4520e5c0e884d8ab67) (q (ReplayFast.packedGroup 6 0x4dec2cd92d103d9167e98d857f24c202c4755851b1f4d0b86421852f0096447c045831106160dfc1c6838b115a0c94178868905c20cf44fd847f00a6166c2b9894c88ff492c6b084d680a7014c6148a8309021adc69988c91cc622c460e8db5028a0aac00384cb1cfa39ec064844b24110b8698d9261109e492c0e584d6853f0e8c8e583eb0d1254220f6c5d516d905fe025837f064a0c2cab9828b067a3fcc8554111960a2a24088958d02df310462389f9292e2daa088c85510b61e543c5825302220b840b4c35100f257b2088cb6904622d0205ec5730ae2258a029c51f24c2242c5318a45150e3f54937404b817a0c4418588ad064a012c1c7805304460f1c1de804d2926357482f8c290a163a1c54c83eb2bfa210cadc8dc51f7a3a8c7cb8fe90066092c21f9455082a175c5818af9137e28cc23f90a080a70c9402580bd00a64e1408841159b6e36846a38d5f1b4e371c15080db037203b422081139226442a088c38f15fd014e192805300960e3c05e831106164fd455c811120125bb2088d05f1086480404bc3a320b5014e025838f28ee02f2025c0bd06220c2c456832506e6012c11182250caa0f1c0268d5d0a1630a4a2d907b00a60f1c62d809707fe56e204bcd431b3e362c12689c91632042451e40539a2e37147de8ea31ec23e5c019813f04960a7c02989c1137627244d1863f02fe51f2025c0bd06220c2c456832506e6044c1cc86f70df21c1c3848479012e142c1dd84930902045410f802f01d6012c92584bd097e12e45d186b721563fac0f684392bea4bbc78a816921da516c14d85c902de00e406a8ea108c200cc09f8f272a0e04420b7cd7102de143c6e141699fd605a401c80d51d4200cc230813f1e4e0444862874502ea208478d829f1e1111861f98f5c83db10c4316829882d336dc6d08d471b02363c6b88441007a01a40ba8d7f0ee22f82025c8ad064a044c1cc8709017a0c4404b850b0776045410f802f01d61204249870708f21bdc213830b020a05a485390ed042a516ca7f82c10bc205b414d82990b9242acb66850d22fa05bc1c180d51396012c75081110e8a1d2c3f881ed1e863d748788f6283db1f2c3a688611dae3b9c77581af24cd05be6df933f1b8505a6240830b115a02f41dd821f005e0c4408280eb09260c941cc870708f21be437b8373292205bc0b4838301aa07b4977917d010e0cf42cf81cb02da105c062829b1396235c6ac95d70096269408881af00d61d143a488210eea11840f5459fa48202fc060935e83db0e0c07584270b3d05be6db8d5f1b42351c6c08da701b659044ee89df08da45d208ac11307321c2419280970a16120424980bd06221c1c23c86f9084e0c2c1b990b72312089c84c95e30426412c19e84bb097e42acb668feb292a1d8c1c180d51396235c6ac95d7009607b48be816f2bea26949ba87490ea20454b7981751d5926967cf824b1ed907b66ac88d71a4216040f647639b6e357c6d08d471b2e36046c7844101b6590403590ea8b3f272c46b8d211dc235621c1cbb3268105a6b878e4d2e41025e192811307321c1c23c8709017a0c4418588ad27ea30a46e28ea31ec204fc4d2817502fa3cac722924b25de1d8c19e90a7041a516c0b489ab012e5012089c0bd061622b41c181130a9e402485b92910b3e12dcaf18d8c976704fc09c8e5a82270e0c05e832502262bfe285864b2425044e05e831127ea5c8c19280bd06224fd461490a921aa356c08984791b8a3ef47518f971ec234a47744113870651da05ed64f022602f40f981fb06224dec4568aff0b2a19249364aff8b56192495a90251cae41b48cf4af78b56192472b4ab9a15653fc9e540bd8622044c384830b115a0c941cc90a92c9e088c1128d5d017926b65818aff15ee2c045179268817b024c9bd92b520da0f24923929923ea43541d180bd2e4e47ec4d68b05214a2a224d6c9ad18b64fdc55c8609147926b67f5812b1766272c85289ac97672a042148f9d16212a0600396411bdd0b861708bb28bab2a0460e88b11192001c73485d500f230fa540ca8109ce2a1ab27c31102264dec1e855478b6226aa9e5d70f2e4245bc46b8c4702122a1a7cec8d71ab239347ce50a5ac9e235a77dc4bb0be13a9e1118d5d8b5226aa68fc609157127c64f082311449044e18588ad022627c41c7905f2e4e0f4411185ab0c924ad44d58fa693e30c940898c290a160c441e882250b56192495a80930c5e18d483682bd2632347c6ae839924c21c1c9258d5b13e1357686a93291ab6429268fc50b28a126ae83192d9005d044e18597291d4e16ac3248113071e417ca0786931d55044e18597291d4e19241df8eaf115a252407584810b561adc112809328b6124c18883731aba26ac25b84bf094a4a1c4f88b051c9a044a4d5d2af253e1be41cc8efb24962c1446b8d211ab2347c0be813f1355347e68f8a889df7588426b80bd268e18c2757d2bd27964a626aecea7115a19241df894901d6120418585ab0d6e089404997291aba12fc4214d5da8b6124c1888373108612dc25292871aba2c2446b8d211ab201440be89b51dc211ac4d84eaba7823e9a6aecb090227235c6908d5902fa00d408987450e921d343ba960717c23572726ce4d026a04fc757824b1d6139367268e6f049639aa726cd390272092c7264ea786163a9c35595469d4f) (ReplayFast.packedGroup 6 0x46c1dd83eb279a02c410f94270dee461a181c3e70b6629b44a042e18096006417088b72d4a006402582e1116e046cb5580190096154c4a382e128b60c0c1d7d5e510850c0e23c972122de31749c98bb485c3154c24086cb20960f1c39a89410b66089c32c912283933594582404b8032241c0e4801900960b84ae58313060a4c6c1e896db23e90b86025962e822b56e47e8404b80320c0c02595cb0626211c6ed80190096572c181884706260c1408a97148097012c0e4811b082a012c0e4811b06060b8495e839d0526087c9e683e5075e3e9a1ced5092ae20faa170c1c92ae612ac170828b052645ac421927721550c0e00c81c900960c0c18983050e6a0e7420ac22526a604521cec3132d4e376a181c11b061e4114b4a96a6839307240258019073a572c181945b1aca10bc1128b091516147c57c8b0315f6137c4d6430380320e741898303060a1abc35a81c90a16566c1e883e7044a4d74017439dac5e07260258019073a572c18983030392089420a90ab2d961174a2d8d65161111761f3873483930064189830503910e76187811b009600641ce8225082a4114a2d8d65085f2c24b90441580e602a4059915b03fe54da1cec11b03934d74ab98115877e2522025c04b0032241a025c04b05e21c1c00c81c901820454752438da3563eb208ac1c90182045402582f105da4d7400c92d3071a11441808af72a490e3600c804b039203049698115071a0c04285927d03da501414b438d8032012c0e480c125a60c0408a845303db142c93e84d68393045402582ed26ba0bc417487070032031491481c9062607941cb850b12fa2df20f2c1d10a162df20e4c04b00320bb417482f126ba031491481150e0e07940e483970a16375c0df897d16fa4984a9295ff128a24540f695868393079402582e905e20bb49ae80c5022a1c1c62b81d103920bac4a18559122a0f42175d6d1075607b482d8d6c83cb012c176935d022a00640f282ed05d20bc406292290e0e0e5c285897d09ad079617682e926ba0bc4062850b2a89045602582ed26ba1c1c00c8481022a030482f839725a60c04ae5811b219a597c2d686ab03ca114422b83e525065b2c6d7906a83cb079414b845d09ae129c342429788b64c720f2c45309ae129c48a85e31acd0456025801909020bc4176935d05d21c1c06281152b960c4c98d86af03ca07b400c83130d66572c98d91ee83db52bc95e41e5a45257544be84d8822b012c00c82ed05d20bc49ae80c524521c1c08a839712fa07941708481012d079617084d6822b012c00c82ed05d20bc49ae80c5245212040e8811505c2025e04b84d2822b1c1c95f84a72a89013e8d591ac8033006402791b9022905be1869200822b013c00c8557115a0c9408a9185071e0f1c1de850b185229b418881a12496088c6ad8d5d13f63abc4214115809e006408a838d1d31045600c804f115a0c940b7850b22aa124ca25971b216e42648c485670426578caec84bb0c96006402783250aae251c23c817306e6406c4aa838f24ee42ac7f58115292a0e0c06a8ea108c200ccb4d81e482df013c00c909506225c6cb76404f803205bc0958019009e0e340b78297064a142c0f642978b8e48da0f6c325115a00640b7804f033a425483695290616171c2e28cef1aba0894a848fa682df013c1c580192e260f44915811d2045058605e939e82230cfc0c992be809f006402781110257171cad14111809e0064456832506160c4411182250b8e17144d5945b033a04442858555077e48dc4aa838f19ea069c04780af2632061a088d09528a230a41e495b9073a0e8c7518fbd1b8a3fa47cb803304961052029cea32cba3712027c019115a5c4c49783d12d22478408e80532ae6013c1c786fd061636346778297096e4a0c115404faae6013c1928053215611e400c971307a25a4449784f7023a478445681a70342492c1858d8d052e411425b895528b604541c189fc80a7013c1e8969123c222b418095731b1a4114355972c809f0064b898707286255ca025c7072e4d0066025837f071a22b41928019009e014c1e396ab077a1954026949304460c142858d5d0622089414f811124ee05845d184d720c2007494c40538032012c1c6832500a604ac80486592426142a095c04b0032013c11390990426486a029c04b0032013c1bf838d07160c94948805304f21964175902f1f7e484ca6d8c29223e3d847f08dc51c8a3e5c7f78e0f035e00e401882ab21e5014e00c831127ea5bb2027c42f13b100660f6822500a60b840f684db00960dfc1c582c5115a0c94049830b223e088c2e385c51aba48ac25d95d9094a142c1e492b50a8a162c1ce8019009e044698d91f4809f49dc930825b0296013c0888a85150d044628f816f0d72504c56387832bf1013e088804f13ea27243048a228223044430e8d1e822328e43028a3c809f013c30e8609173232246528cb506a201e43b5404f92e22c645699497161d00660888feb2bea04ac0368019139626e423f8ea108c2013c0be8e391c3643ac6f7447f9a8e36040be8d2e80332a041c184291a8e363c6c080191abd0b86254962e83db014c025838d07a2129437e82932ae505fe07782b280a7012c1bf838d071622b4192817f06160c44045911f044608942e385c51aba48ac297829f10860b84adc859f067a27ec23f805310de))) (q (ReplayFast.packedGroup 6 0x2ed635d91b4976716dc1e54ba382663d825ccd2b30b4529a61a7834714d12e4e31886330b6e10925c8c6450c7e32325c5cd391cde35d409a8eb097030efc9a64b7f909e18c257ccdf715f125361ae894d005d2d06a5696150a4d233e5a088ce96ef00bc2118dd096e74bac039835d241a00ba563d365158d2dae34c907296af16944374b5188b63e9a5a5d46726f12d06358962693ab18ec4ea864309be2e0a57fd57915fe0cb2175c6c10d862f1208ac11505d52c265f2834b14f92bfe12d814b1ca12bee6bc81351d692be66428645172924363728cba8ec71d8c4868b6095ef1aecb784ac786ba4e8a486c76312192ae6a508fb09517057c72e928c950b1b4442a8a8522492a1e92592c3039a0cfa542c95d0c762e7a541ccfd10712a0629f94e894c71abc1f1959e949f1b2c27c83e32b3e5ca2522c3b72699289e09c8ede944712a44fc4a09a57a472c31749f79dbe04cc7ac49c9a94614dc610964b06aa2f2a268c54509a107e60fc8b9d0c762e4a1c1c38313ee351a46ec9c911b927f60b1810493f35ba41e649d58c8618ec5c544af8b7212ba08ac1150c7627524fac5b1276e4c6431a44af86ba12bc03992ea93bb3a4c293422b93ba08aa4efcc771dca31d24eec08f015a0daa4ecccbb0a6632b24e4c349069a2f8a4e0c15f0a96123c211852a937f030ca5a49ad8916537246ecb51068e2d82302c60511ba334a4d2c86b269e20a49cd49718b6e253650484a68c432fd4615835517a112be1ae86290c4202d42574943ad0e16d24a0cb4b16ad24be655863f170d24361a78a4e920f1b945e548c9919219043218b6e91bb18ec3208c8c91932dfc3228c6889a315ac26848b78dd62f52458c60b0bf522363738ced10e329ac5f5807916a521be325921b136e18ba421c52f236e2a2a3b5cff711b91d8e1a8834d14f51d263738bfe8c0b18f431d8c828bc3233c42792ea8baf4cd431e86411439175629e8c728b5b0c045368a090b5916ce92591c7067d16b635984a714d9167e4e8835127fd159e13b8186895f16dc97590510ce9129e20e921a894b518c515445d9952289a217c42124a50f9e54f835117010f960ab82f0875f1be41c881a2873b36ac7a881391da50e363738bf886cb0d9431f863d0c762dca1b2c3651722191464043658c82190c5bb42f186ca4982175c11513ad07e631f864319a50586a8c908c822b18fc3218a1c809f5464368404b9e7604cc745401980c20062021c64b030d0066025804f0032010cad1829326de010c0b09297056a439417b80e1273e58640fc84af096e0c3c2d6404f8096006402782eb044a0452175c70728620bb4a04879d0332066c9bf81ef05765bd208ac019120e012c08a802726fa0f3208ac04b003204547fe845c822b42ac027804b003259e41d185b4809f012c00c804f022a241c0ce41158032241c08a42e9861e1ada08ad35d009600640278ce500562514b55804b003259f4614850b05d2514408a42e980561b2cb46404f809e5bb2170d35d2ae229b214fd1cb1085013e0258019296d012e025870905c2013c95c972b00960ba4170404f80960b84384801905da4d7414f81f312c6013c2b882e9122a1654b7384d707ca3aba14fc04b05c20bc400c829f12a60bacb17831285d70064176804b26ba251438483970d5e1acc1808d6d25a6441caea82eb23dd0c0e182813085e30b84176804b05d3254cab942e180961c2400c8e5f05c2402411296eb05d23594b9083d109ee3fca174c04b05c20894384900905264b2c1e842e180961c2400c935d05c20e6c0f9804f05e20c4c35a86af05d10bc600c804b05c21c249ae830f2dd60bc402682232e2e58ba178ce5f044e54946b28213090213dc44697210d6e131c42142e185c20064ae5804b0e123cbc9ae82e100320c4c35786b500961c241cb81f3009e0ba66ed8e6685c3012c00c830f05c20e1414f9525009a58ba14fc709053d0b86a84830f26ba012c3848019072e039c0f9857f05ee346415b964d1cbe55c4a9290ab1b7a0f2c1ce83ae853f13dcb54404b8032241c025429796362b9c59389cb163a422451f41e5921a551a025c04b052e19440f2907a83db21c46ee8a6883cb079414b82ed00961944383829f03d9079614b82ed26ba0ba438381ed05c2006436583e912c648a4178831303ca1ad41cb850b12fa134a178c29700320bb49ae86cb05c2159a14bc1ed05c2012c14b8019257a0e8c8b983eb0caa089405894270df2461a14bc04b052e0c0c0f6801905e20f9a181c07300de4d749bf8e4885e30b8400c830f1d4e117214bc1ed05c2006418183e705c207b4181829705e10c0e9ae822522e50bc61d1917307d60894a84429785c200641878297043e551a14bc30f0d96129a0f6c2e10096006418187070ca2422c0f6839b072a0a5c1c684a4852f194438393470d1d07b61708019094a0064170830300961944217859f0d560c3c17887070a1607b481283972a8a258c22982968b3f00641708303085e0bb42b3c30f094f549418789450b5a1adc079850b202d1296b42831286070b8421783030032142c6148843022911fe3c793ee88bb11e42858c291fa110be013935d082b08941e6430385c2006420a83131bae0c0a20ac6cb2d010c0e3658dc90a163da2170c04b0032154c1708e4906060f9e6ed831286070c0c95e8553128e) (q (ReplayFast.packedGroup 6 0xba16fc5bb119224dc31d85bb06e60f9c13c815316222f0477386c310361b44645885b0462169c3c588310bb2094c12a8dc10546034c226866306320b7a1f3c5bb02a653cc2dd815311920f9c53789de87cf16ec0a983e71cd2291c2dd8365119224da1f3c15311920f9c4efcdf7126d0f9e3788ee513bd054e1f3860b0c22184c5278152952709b475c86732c7d2956a868ace949f0f9c64b8e692641236e46d8b0887cf1b341f388c9040259fc1938f50939f30d41a78aba926f520c5b543e7803223241f389cf126e1904a418b6b043e3b9452a834b15260c0494e8a4f152a1694770865f0a8e059ca3985f4952b190471e944d0d8613b44f04a4f8c823b945278cc495272fd42358bfe94ab293c55d49378c8224dc34c930e94a732ac2358c9c939f1904464948316d63ff47f543e7918e0f9a49bc6411c7a51343619582923333142fd8ca6903719a454d43e78e0e19043238de10a5e0f9ca0785ef1dca2dac5cd835115750f9e6f0852f0c8223243668ee516d60f9c2cf881a87cf39a41f348c9926e232430585f90c262c349f88b0a919323244e78937182a2f045888c8f1dce1b0c16c89191dca404c86c82291916169432d959c939f294c49b864d0e0a2f0458886c30da2216c3c588312756322c4e794eb1ff1294e49b8a5306ca2f045888c8f0d8601049b84a53926e37dc77297191915280e2978ce29193006449b8a53043e23244ac88e091932324529893710922f0454b95430d864494809834b0b4a2fac770864d0f6123265298937119218e431d87b1152a565c63c8e7b18da52345014a53926e23241b28ee514a6347c6454a5391920d9449b884917822a5c5888c8f2a862dec36183511cd9277e5ba83511525232646489371dca277a523ca9706a22dea4efc7090c8e4eac45d891d2a32277c5498a01291a31aa464ce871191273e5e08c8b151a2c420fdc1f303f5232631c87b10c8624dc6978e6716e2291c36188c9291a273a49bc93714a6182c308861302a5294e49b8fbf14a6323410f864114aa23848b785c31052216c36884692b2d2956320954316d6170c414885b0da24f6c3618a549f7f24dc52986412a722dacb2c96ff2cd1294e49b87051f7e50c4297864116d64c3c361951911a6294a7dfc647123a24dcaa195391fa924de49b8fbf264124de32089371ffb1b0c9874ee1860209b494e8ee11a4a00ac0b54ff795460d445c34ff38dca2c727cec02b1f3924de320966916d63fac73d89369fd7297c1a88b469fd3103412d86348417082c8774d978c322b823e1c6b90f821f0c6cb88389fcb01e49054fd58c822daa46dc34f068e29aa0a9caf515b61b0c51f8b391f7e236c46f8b2702a6272a7dfd3f1192d08d611a90ee96ff191c05f82bb16fd347e2a68d1e951b17f483f48b9954a2a323d4c8b90f513cae3248f2a951f14c45474fb18e12450a253c5b7094d3eb6384942a9f3f0d3c9474f9d804e4b627bac0b1240d08b6468822c900f14dc4034f6d855e4592426c0d910993bb64688eec9ebb0bb4b144f2f8166514a44ad443200502ee15a80ba8beb397c2fa4883912a220c3bf4f2b8186539a793c4df263d3c6e2ad948e9e1301c44ce4eeb89fa4a92144c2d305113b9e320863b191d3b8632f94cb08493b5e55f8dcf17fd3ad65598dcf17e93ac665c8abf1fca2ffa756c6c317913a9665093e5284224e2750c26d10fa0d04b1b8455203d3a2e326826d24fe34946e681869d0f0bb4ac84e7b8c9a4b2a5b5c84916d5399e2a68e66903717ec40d86c317a139a638393aa959f2b342fc8ace9ccf37841b24e5f80e201d4294409181225c9a088c301022139267248b7a9cb7033c8964b1795922c5a726c5ab0c9218d49cb964c892f1fd424b4db1a06236c2724c6450c7a2e7a707c3b919e937be13a893c9bbb0d8c94d4dd78462329a6e3c70925ea168ca7681fb83f6213a6dec6e715cd228e20f8ce10a92197c7d3845b0182228a6d3cfc107e6368a6cbc69728bd35c620f8ce12612509a24bc497107135b626f95769acf2fc460f8ca716361c745e4426f84de48426aecb8706922fc26a1c4fd21c9230e38288c29a732a5c3228a509a67138c4484755a3a61d5249bca5f1792278449b84e70d32206a697c6410c862d0a68ccd192bee29aa694cd290dce2dae5b591249a532ea436196c89a3f57bca144d1986920d2c5284d1790b211e2676c1bb23f932a66538ca119522c6a2f7c669295e4a8c10a90270bdd334e51f8537163932d6b26929904ee030c9e04ca9a8ba2e1a652c24f1ee92d865b09520991b02a405a82fb123d322681b840a9907193c8d24c37a21e419414c4b37a2be0f3a599c34f27612c0e59b8b330c022c0a5b0d5b1186e56c45b0428385a60a0a5bcc63f16f1320618083431a4a3cd263bc54b02ba19924f2c4ed13c931d663a8c6d0c8a2e0a63ac63f0c7a2dba639c5fd243d1eb61a387ac85d70baca014c69864e5c748d842eb85d644924f3c4e713cd0c7e36182ff063d2d861698b6085cf194c173868e948b4d9452292ae98bb18fc31d8acc9257096c4954c478d6218ba620c21f2d952f8e111898c82f30d54abc8c9906ee05e4ad44b9d829a1e9a5c8d0b72e112de616990d8928f15244a34a7b97222de431e8b9c845708aca954a6994d229ec1a58be2987f09b4b574c1d85862d025e2c4af2df9) (ReplayFast.packedGroup 6 0x23220bcc31904d6082ca8c86d110a61e9442a88db06ae05e41d395b30866449431d855c82f309ac366820b06321c2c0a9854925fa05e218cc6cd04d6082ca8c815306b60c0418c887d02a609ac105951906b60c642dd85bc8633153c3688855104a192c18c8d712a721ba41f3435b82a6153c135820b2a321b4442f87c910a61e9442a882511b605e41ab835b074e10cc2ae863b224a157e66989c90f7d157659c8cdb2d6e2ffa219cc3915ea29f4610863b0a6e39b21adc64b05be228a1abc82517b24c545eb417984d6236c10595190da2217c3e488550f5e20940a986bb113e1ba41ab835b074e3ac454281792c950d6e3258d710b4a404a1abcbd7168e517456d431da4f209b433189bf23b218cc15a84332319082e10582d78d9a16ec62985b1271e345a105c81b041619a446993a0852f29b4b94420b84d654643688855104a082c37892cf139d082e36695190da2214c3d2885b1062215413581531036254c13c82970cee0b5c18e855d1182217c3e488530f4a54641358357041639948478aba8417217c3e488530f4a21543d7820b07da217c3e4885b106221543b4826b02a6109ca51835b06aa49cc0ef8ae712420df49c08a8c86af0d5c662455d90be1f2442a87f517a22f2c52f81df06f20d4c93c83c1132a560c448431dab662024a8c815304d6192c35d8c3515ea2ec461085a704622a3432d855d060249e4136929d06a618cc0a5831d081a52a22aecbb12a322f94354847d0782359a16bc29704d6054c40d89532a321b4442f87c910b620c442a87f504f2109c2dd88490bda23c416b855d1cca2aec8478cc48abb054c135884910be1f2442987a510aa1ebc4a982790cee0d5c2ae820b86ee0de406b81df041629aa2aec85f0f92216c41894a306aa077c573837d29b22a321abc621164e44445fa42d7ab66217c3e4885d103e21543b48bd117962b6c4878a5f175213a40ef894f029a16249d4837d030a15742af835705ae5272478c6cd186a2bd45d88c2112662a34699865b1ace475c1938c4091830c0443ecc3f2ac5212618092790cc626fc776866d0d19206e14b85bb103619a4a57868d0b7a4c6a40dc29704d616ec40d85bd1481206e43e95190da2217c3e4885b1062215441282970cee09acad9881b113e21245c78b9b15aa294447888f504622a340ef8dc119320df4226835b055e0b5c8ea489f986a2bd4a2e8b6284170cb4b1d9111041521f64a981529093190c9a5481b920e25745a345bdadca320214bc153083e4a8c14b85bd082e054c135864b076a152420f83c12a321b4442a87af104a16eca1395931036212457f95391952519c5b5864316a617a46b9484982a609ac1e08a7110923b945268b6a909309ac3218b62903754643688855104a09ac40d429782a60a5c2de8416852f09ac0a9841f254654643688855104a0a5c4248a2d28ba293214bc87d02a6107c95193732a321b4442d8831113e2db456a8b8f1736054c77286ef14a22a340ef865b052e447244fc26b16c5212620f92a326e61b4442f87c910aa209432188491dca2aec59a9511198921263218af528ba21246038a772716309243ec26b02a6107c95193732a321b4442a88251037206c5a395190da2217c3e48855104a2b6ca2e913114b6077c5e6481b975e2cfca2e8ad68eff09b4253927b1e120d0220bc41f0a924d643258489082e463c94981cb0872021c691884f27c5198e136963e8b7b1c149f4459f84ea2aaa14bc55b199d09ae2dd826b264209ac0a993850c2617e42dd8707128e231c460921515323fcca8c89c3159e295483c426b82a600642cf865904d61a6c3618a5f07822f0c5e491a12b061b5442a87f5093204244f0426b84d6054c1e0801884d71b4442a88250b3e054c13586f1052e23443bf83e78b4a16f214bc1530b3e227c13586f10de61b4442a885b10620a5c1f386bb0da221543318dcf17e62fc4a4689e88cc7215455193ff25510f9e36888550d760c649888ed6852f1aec4a38a9b10360f9c32d8eb5052e2a543318dcf14de2a345fe466394be2a3455d426b8da2215444f859f10fa25643fa87af104a054c31d8cab14162f6455f826b197224e4514426b93361964331841f05be2ffc31a82ff04b609ac1998e93029659ea43ec6d1113e167c0a98707128e2a6c40d88430cb621f41f3ca9b0cd64d8c13683e724f121f642d883110aa0a5c43e8a95149e560c5468b5c952b2f245468ca6949f21543fa8a4e94df27845d490891795293e24e8891148f0424507487da7fe21f22cfc89f0b3e277e34c86970d862d1c5e88a5f1fd6190c29e90728b3f00640a983c10b3d232637495b316d5167e366889f11921bcc7fb86f10b3e44f2464c89f11921ba44acc849224a519c55190bb19391ba637486ef1509232636888550fea209444f86cd02a616ec38389471532230465488c9126f190c5b548c993a229445c4893913b5227e9c28152910715249ac866290fb2a8cb638aa88aa7154c241841f264a00a45ab85bc8eff0c042ec4663883e197c43e86b111051766136927b29960f9e9728c56863309b493c889f0efd0b7e2d285be82a716ec0a994f30b760f9c0a988c905be31fc5e08a97182a077c1a78c9906a60d5493c8bea85bf0b7c3788ee50b760f9c10f815312b22a5c645834b0b622fac13683010cbe3b841a1842302ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c90792370b560f2418089ac84af083c13b931b0cda095a219c43306b515be2a4864b114635c2219c54b083e10cca3481650d6215ba370d1f51e564c6230fc6bd29ad176e12d90668b9716c42f1459d8bfa169c2ed457f87c61b2c7b4444d89b60f9c1ebc56b0a8a1672156c6c90dc103360669436847b56f44a4830f1359005e2dd8f532c9a08f400b8f48847b59347a986490b5616ec7a891710492282479883ed080a0ab42e68d770cf2110c330824f0c3e20d441e40179ea2005c10a8f31049e09346bb90651e79005e2268f51002e35dcb438f3120ca3cf48fc883d07e2431a00bc5cb07f2005c33c861e802f172c2268833106e1f3486d87d90e560f5c00480170afe08f47989687223e35dcb248f3c8aff172c22682151e620ab48bf824f0cc23cf46bb867701ca15fa4ebc9ed13ae273252ad3c72612522433a4a4d817e2932529cd5b1b6a294c6be81411a95294e6da8d311a69275e16c82d113ad293e52782d905a62d62527cb8305a2306a4f6c2d305a227b22fbc4e10bed293605682fa945b3cfc76381391b35279e2c089f29233069c48c81a49393582405f89c88043235c0298021026e050c6a8824d1a9900860108d8b13cb09346cf405380a604dc0a18d5e93bf0ecc21249d5867a0ad4b1f49cf8d761af458949c981ce0bea4e1c54f236d26f6056924c93772e2c1c188d71ab2094412681331a99269601c803f1b49266e37c8245034a06fcb41444b9ef6112c7c0495992b20b4484d4959959a0b54595494f9e8a3d8c33e8f429267271c4dd82d513792486229857884430884017491faa0a456a48cc1bf2c11243e32a85ab1ae1241e314862b2bbd24062d58ce091e318fc9a8868291b7114472b48c98b6e496c61f48c1947a0d2c57248b9881a3742459c647109e1a2244fcb3b0bfa337243ec6470a9a140c480922d1b8d21663738b5290934d3c35190728ed71aec3b5483188fa2a02415c5b727c11dae4d2869f0d4220ac2e045ef8ed6331ca178c608bab2a9445c8a8f0ba914e65c78539170d178e6e692ec8abb01cc0378298883b09a4b1c412582a6049418e86cd05af145c20e80750ab9082e2b685e2824b049416b820a8adb16c442c420b824a192c0a99585024a0c7432585bb04160c04b728b910cda58fa105c31d0d9a04941058855104a16ec1b48327213252bc7e38e652cda4b3a092c31d02a61b340928c8d0a2e10742aec3272cf1049636685ef28e2192c0a985bb024a07c40fb8b910aba373466c455d8d9a054c18e83270bde51c4092903703ee07c42dd957105ea192caa89243213246245c88209032e3734a8c8faf1f4a35949c493111c1504962dd86cd02a60c7419385ef28e242dc17a812509b6192c2cd856d243a42648c48b9128da49dc990857306d641dc81a944e824b0c740a986cd024a323441883270aba21f2418c153024a17bc32591970b11049618e81530d9a31a4366831d064e0bd42f781530b7651c4418887d07da21240f881f7024a33647e841259f56109c2e485b11b9a04949768fd328ea10644c3939d08863dac98648498bde0c7441882f50b7621242cd487dab1e3f42424c6cd064e192c85b8b91243a4624a368ed12b922ec2418c6cd063a0c9c2dd883122de01848b985b4906313f42f7456f8c964104317921b010a00722b6c64b083e15b42b79041010a0314a7086b106ba0574b3d481b96a218ba2f7c31d0c96054c36691a88b3f1074017435b88661ac41ad431d82a616ec18e859f0e0e4afc2a585570bde325a2cfd357063b054c18e87070b3e154495f459f863a054c93283e7063a1c1c0a9909d063a1c1c0a99567257e152c2f795190d9e2154412826b259e190463896c718f50c760a9859f2b4a00640a9953507ce1b5442a8825063a1ba677385c28d5331c42358caa8b7b152cad585f48b3f054c2cf85a59a8600622cfc5bb02a60c742cf83e70aaa0474aba459f863a16ec1b280410da90d5e5298c70863b054c2ab831d011246dc1ab8071075e247a2c4c0890aae4b540d1811700e20c44b3c802d297d0d5e00c83b50aae46dc2c483572cf1162600c855f862215761da967887cf35b4a914357871e4b5218ed38500320f04366855d13aa27442af815309b6082c42a80190b62298c1f186cb20c61adc2448357063a0f9409883e709ad157e36689d10416215441287bb28ba16222aec55f0ab916267728b348abf082c42a8825281515765cf8b8f170e18ec29c913c84171b5436886c30415154e750918c8867107ca7243e78c9615e488b96f686b7155c20f8ce128d2057c0b288b286af5574927431d93ca279c5f643198b3e33d2184d24b02620c2419f426b9232322a105cbd12b0613a41e08bb682f3190c83941538b76082c990826b02a616ec0bc831906022a4c2de85b12dca168218cc20b0d9a09ac0a98357063a1c2c97e89df06310d5e13588db04161aec1d3835706b61b0c368885510be1ebc3e483e70c76157c41c43e797fe3b54abc435b84d6236c1058bd914be2f2c31d853716d50d5e105826b17621b0c219431da55a054a18cc26b04161b4442d871910aa1ebc412815302f216c42d0825b19c2196c46d86e90aa6570c18c831d15fe29ac2a08d28863b30e457a8b7916c50c665ec8bb126462d1a0bcc20b0d9a054c135864b2a320c64385817906021bf49f4831d2a72) (ReplayFast.packedGroup 6 0x3dba5a8cf810882015c70a80dd01c2037c7b7888f1b0a3cc438980c7165605145a5cf07167f12f47bf4b2b80721fac3f387250472000c02a488f8e262c4a02bcf8108821c4c063806700ae3afc01d81bb111d2c2e81384078a1a158a02bcf8108821c4c06380b1015e02a42038f3101c65ab46c28f6f00622c2c02b872b0fe22c4e8e88f82961736149828f6e9277361401880391ede019c2208713018e02bc2148e5b08e209e413d87e71eca454c20793191dfe0ce47bc44079f0206c403384410e26031c203888f904255843f3850d08e2109c2148b0a880f075438980391b0a24ec2038f7f0b36223c0a0968b1d0524ee49d84bd0b351c4e3898f7f161b0fec7c14b099d062b3e5678f7c8e270fb40588aff1f060ffc6c280e501ba038c1d184b51ede385479883eb097a12c47c086810b0206c475f803b0e260a84151829d1ef23e147b2923b066a2c22389c44100ce031c3899561084e10a42868b0ba04e3df2584c2a1215a3de257fc3ed00c25c1a56bc0ed230510062008f82959f05cc0bb8eff01ea3eda566cd9304f62ac63158f64955b12e47834aa58be63a0a54ccf311b0a3c1c09f90cd1d052a3e0b592608d7f1aec31d88648a731f9c3b880d30b0e07ac16c93d286b71afc5a5853906b655724a6d5591ff514e635f853904f22d2c297955d151e4d644a64a97883e1b824a6c94d041e25ca29cc6bf2aba2d2c29c80892b2a087c5a594bf0a712a5674995d1005d2a3e0ae84912cf52a3620f8516950b40c46ea87732316041241ec83d266129de9bb822094e318fc38a9541201929be7fd8e4c94d74d1c924863294cb342cb6e4a4182ce2dda2d9c3012b962b8c2d98d65070a0e7251bc1672d5527f6331927b058620ea4f6c7d9295d2756a1281251c9526be1608249030d25e636386da8d8b1b145ed4963860258fa4acc30113a9247e01880351a8d21c62908b8490871ac435981048f2f01ac90b4345868a0fc41ff8d7a8f131dd43a891c28d2b05dc719468583ea0312341c81b0a4914660e8897a8a2b18fc34144618c92088ca2481e4884b18645bc42f38f121e5a152c3f30549074e4ac8c2f15de0b4c5ad414f80ea0e940a78425018602c406084551c9a22cc346828b0e0e0bca0a7c1d30d1a189c1d2807508c2053c24194110446319c4a4934d099658820a7c461074a074c346862b0c4e1154336868900ea0f2495c86ff0df221e41128c672c0a252433285270126522c25b84cb098e348c205946501c60c441f38fab1f863e8c7188f4d029e3c7a252cf411ec2093479b446183a61a341d292b90dfe1a24901862b155657f403a89492b56058c19392c6854b5b6402a41d383a6146c3449203074a01d415294c512910d162308d80854b4c6c0e9851b0d0a59320e9c5ab0c9e01d448f84550d0e0adc28a940f27564ad41a28963094a231c1d2899705fa06a41f6934326364a2c03a906503a6146415241d3a67a074c0978948854b368c7e28fa11ef238bc15280310882455a28ccda31ef2093c7e344a580ea193c1d28689123e1a1c28a93df281e115442186850a324eac95a834512c62524b0282b7132e231c9a1940f05fa3464aaa812f03a627f499e81070d2a26bc4bc8871146e27b41f3c3e7094928de51b8ad493db1b9c4f64a37974251e45cd49ed893a1fec42e8dd92002324234acd1917922b6c52f8ba917822f6c5eb8b470c0e1b9c32295830d2926be6f583171c2925e65518b8700f231c21a2c225123e1a1c32783a527564d0ca0792b50d0a14649ef868910860adc17e8997058a01d4179907d01ca28dc633960514b2588418883451e3a579c3108e651bfe0e740ee878f2972453c4bc488d9eb235e41278f32868b2904a518345111a26a44d786bd13d9296607983132aaa0c9a51bc075129127b669c9020923f193c1d285ab0c62265c98d45158a2a2452344c64f0e0a1a2422a88c32781241e483891f1b7e09346c4491f84a2092c7c949079f7236741278f729147006419344cd81a2016218fd5d7063e09441278f70863f366c1268d868433247cb3341d9807e01b422290fc807b29ac18890b503aa29ac483832720ca0e6488782450e0e1c2445181212496398c93082192d0e40d44f6803d146e29645588a65155e186418f403d818e07540ec8f5720c2143401e85871d3900f601e81411c6e3c947d98fdb00ce4efc21f93008433443c0ea88a32496398c5358907064e41941cc82450e12006426683e309923d5c10c8aad13d929ae85a8fc3028204ec74b968b1d99241e4838a63aaa6018252dc311048927b67c581411d09241e483850100c1241e483910f062227b2521c4d509ae122483049ed83aa228c925819e920f241c380919d00c1241e0ea8a432cfd228e451813302763a72451ce5302823b6a41ecc2303ba5a4c61344879e7e0934799422b8aaa4abcabd84870455095e38292bf0df61c1412b91a5003e18a427e830100e607ec8a680e51ba6102c26084c70d6d07ee335896303f60bc40e5859a906f1b948064833a4d632823ecc7d910660f0c84c4833a132193cac28832906b04ec09e8d8090671f6410780731066383c98d89070d1920ce3ec864f00e6083c1dc92db106619ac41a86f90d260bf44ba80b9033d20d6332898c90671a2434686f90e0e0bf40d181c32c111f663ec819d21311f6637f90990c9e)) (q (ReplayFast.packedGroup 6 0x2214065432b835e000c70a806701fe1c4c0638039006209847bf8587028a07a486e87210e4e1d344108777054e0d6449a91af265e3bfc0b98ebf06764942001c713018e037407080df1b0a3dbc7988375035e09847bf90f703d2000c1954261896a1e4c7bd41e98b0e05148b390dc81ff03fc0f48443087e10f47c28f7b1efa1304263895a83d3098470a83611efe07a46c280df1e6205142c380e11ede0ec444787108763098470a80df1e6207a46c280ff015200140198e83080e3dec6ef83b11d7d101e1308e1501be3cc407081e91b0a0d847bf80ff0e26031c2648ebf1aca06b4864432b828a00e40d78d7f0a71098613080a9016203fc05787651e6225f47b781e91b0a0d847bf871306564ba46c9872b04f61fc47b2914b1f0a18ac20384c3887a3df21d8c0f30996130c2b44261815202c407f80af0eca3cc44be8f6f03d2361438982611f0a110c151867d06564ba42c18720865707a46c283611efe5c440a187dd1d05098621380ff08523df41d288711dfe5a641d88951015202c405787651e6225f47b781e91b0a1c4c31586231eca0a7413d832b04c22c2c3c847dd815a4332195c32906563de4b298c1c8ecb07a46c2803106c23dfc07f87130b0e43740a287230e4e1cac39787770fe224d477f8765084e10a455247658e26031c05685f300fa11c4741843d159d07a60f48f7b01ca3dbc07f871307461014a4c84c11f0648ec34087dc83d3037470a806701c63cc40728f6f06c23dfc07f80c70152212c21384291efa0e941d8969910e2143477f8177035607a40a880eb01e215a42658ebe83d310fc01f85870eca1d843ad87f1014e1dc46ca82cf03d1212e21f80e31e620d847bf80ff0e2634dc3f587e921f21f6c39791db01ba38540718f310be63a0c06380ad00fa212c0b981770a1a2c266d78efe8fbb1a346314361a16a1f7470a83611ef610fc07f80b1015e02a46c28b091e6225f47b78407015202c407f80af06c23dec3ee8b091e6225f47b78d851c2a1c4c585842701fe1f7470a84291efa0e944388eff076202a405880af06c23dec5848f3112fa3dbc21f803f096e12e435b8ebf0c4e06cc9de8f8496131e4c6c24ab19dfe2a96b4f8f7c9097031c05685f300fa4bfc58447dd81fe0d847bd80dd1b0a037c7988793897243421b0c4b501ff02c405680af1f02110407f85811e62038c4b580e71b0a38547b78361080f1c4c0638f8316e21a0497b436181fe03347bd80ad015e02c47c085811e6225ac70a857d1efe10a47be94452971033605680af01623e042c08f3112d638540718d850062039c7b7871306c23df4203842708d603347c293c105461e4c98293fa8f273dbc13d80791eca083c2de8d650d1a28ea203c3611efa02b405780b10b023cc44b58e1501c636140738f6f0882101c13d8f650c563e14151867d21e2474c3f74407815a02bc05885811e6225ac70a80e31b0a039c7b7871310962c2c39843618b023cc40738f6f015a02bc058896b1c2a038c6c284410e260e7c1b08dfd10ea1cc21b0c4290e26031c20887dd0f961c943f392e105a611ca07fcf8108821c4c5528f7b01fe38542038f3101c6039c6c28f6f0062097c7be84291276396c16391cc84bf0d84066c0e71ede038c6c28067007e110438980c7015a18ac7b2829d019a440c3c9873b276a06dc55840cd84f60a7401f825f041233bc58580cd036e06ec77f80fb1d7d2c2e3928b70880f019c01f84410e26031c0d88407109a43f45858d8501ca3dbc447c6811f05101e1b084410e26101c6c280e51ede0a747b2888f0fd643e4315965b1ef9101e0d884410e26031c0588b0b0fd6204c238842708523df420393c0961701240ea8713015a1c9454c92e886c3110438980c706c221ce7be8565873e10a443943619f0a2c2c7b780e71e6200fc3898b510aca41743f3880f06c115965858f6f01ce3cc40d884410e26031c058865d16ea1fac40984710aca109c5bbc50d27812dd63898b59a1f256d25a8cf311f0a019c389884d169719e47c14b0b80ce00fc2208713018e02b415194ef0fce20848a981bb15633bfc75f80fb026103fe5528f7b007e3e0438980e101be3dbc7988ab11efa01b407f8f85054619f442640ff9efa037c79880e11ede00fc7c084410e26031c5858427010a10d423880ff0fd20a8414e87db1ef23d94b11969d1dfd2c2e7be806d01be3cc40d880e11ede03746c2803f0e262d2c7b2829d21722c2c4264b4b81c23dbc06e871301520a3c107809321321f647c18d650d022c04589c3b92aa12c2e2e4867726112ac60708f6f08821c4c58980df1e6200fc22087130fd61f9c87c8ab128b208e2552cf8116a22a947be8b0b1c2a2ac60708ab096173e045a88aa51efa2c2c6c280e515632ac47b74b0b954a3df45588f6f01ce2c2a558c2a3053a2ac47c24b0b954a3df405084410e26031c5a587210e56203c3f88471084e2c2a5abc1771dfd2d2e798803100921c4c5a54aa588821c4c5ab87eb0fd21c943978aa51ede038407380e51c2a3cc46c2803116974ba486e8b4a954b1c4c15082a3053a3de47c28f6516b23854214820f16e236140718b75154a3cc25bac0b101520e8c202802f07d6416c2ee95bc96e34c149704b59858a1c4c06e80df1b0a3cc47c18d65262650f478391c71d052d5e38980c708e210a470a80e11626) (q (ReplayFast.packedGroup 6 0x4470a80031e6202ec7bf97111b0a01747c183ed080a05dc7bc82b5070a0dba0bbcf7b0036032c01d80cf00ce06e40bb8f8119f23e147e68b59283d05de7bd80cf00ce15f4078825d10e503c67c28fcd0cf23db205dc01100ae3afc01d8e15019e000c7988001216a361409a8e8301763de40bb81fd2c12075c0b981990b22165c77f86fd1f0203c40fa417780063cc400880571d7e42d46c281351d0602ec25481770b2a164494b8fad023e171c14990b682ef00440018f310722015c75f8001216a361409a8e8301763de40dc803b1c2a033c0ff817303164b5c77f80f102ee3e040fac4410566435c7be86251ec905de0678067000212d47bd843f21ae3d94158801d0f723e147be82af21c64c0a02bc0031e62070400090cd1d06015c25e8f7f0286050677e8d8480af38540018f3103824334741803524963bfc0bd80110262008c06580cf00023dec01f80571efa498c1f6805f2e0d015e0018f3103824334741803524963bfc0bd813101d600ac01481411ef206d486b8f650562265c02b4141838204c40118385137e25d209dc2b708aa462a07fc3ff1f05004600881731c2a000481a8d8500623dbc0678f831aca006c1ff91f10e461cbc98191bd1efa3d941d2820f2aa100467b7888f00223e0a073c2791cb5004600090351b0a3dbc70a80cf00063cc4ad3801107fe2dc45198c630e521cac34687a30fe2039c8c98f8108824744239857b00f208041b982e281cf006cb8881c1109d00461f68f6f1c2a019c0018f3100023614ad3803123e20044395919308061fc422591d10af607fc0d481c322ae0a847bc40119b0a3dfc205841300223e0206fc20514161b8c22e40cd819e35ac03e40cb888611047c28cf91f01000e0008003014f40d46c240a3800240d2050c00100bd000e001804903aa05147bf813f1d063c1c05080b301e612cc25f8568814301240ea8a9880f7006c7c1405780ce09dc31582791f0a01ec15790e2800704fc1084001815a02840008e1501ba2a640008e1501ba36140708f6f00063e040508f310e26031c0408f65051e015a040c03903621604220806b053a4c5ca1b884d0eee1c940f582d90999015e0008e1501ba361401c80e11ede000c7c080a11e6206c42c0844101fe1acc35786b5018e02bc10d8277043a0cd477f8f7900d20dd4b4b400180063e040508f310b02110438980c700ce028c23887e90fce1fb4397877700ae2f8403e8001006208e46c290651ede0b240404057814e3a0c0508f3100ae02b40b981771611029e0018f8101423cc42c084410e26031c01a817d0146559403e40a380ae02c4213842927823df2050c0031f0203fc05880ad015e25ac0738e151ede028474180a70ebe032c13c827b01463d9477f81b7043609dc0bd80ef239d032e0538731015a02bc058896b1c2a038c6c2803100ae031c6fe807f1efa109c9e040a781423a0c05680af016225ac70a80e31b0a000c7c0871321f21c94974813502863afc7bf84bd1ef60334b2d81f481430c3c07f405781fe143402b80a11dfe029c70a817b1d06000ca0881730d661abca2340a781fe14340508eff00ae037c79881750421028607f805702e626f202bc0031f02110438980c701963854033813b1e62038c0738d851ede00e401880570afa03347bf8f7b014212f475f80a72d423bfc051814100f63de4993872c814f00c401c80670ebe1d843928733014e4b84163807a8283039c7b780e31b0a03fc3898d1b0146062c43481351d05028600180cd1ef63e042be8f7f037612f475f405782763cc407380e3019638540018f810282028402b893b1ef607d612f8f7c8283031c38980031f0211040658e1502763cc40718d8501ce3dbc2b180311026204440a87250e5e1fb4970807b05a611da09dc0031f02110407f80c7015a07542c081b106063afc2b188190ef2079c783813b0281032e07f80ad0606000c7c080df1e62160406e80c71d7e3c1c53087750e4a032a072c429074a3df2051c0ff0d661abc35a80af04f209ec1954011896a1324b88400380060294051843f087a3dec7be84b509923dfc75f801101ca3614b8881f481cb3de41d180ff0e2602a407280e3080a0e4c4ce8bdc83eb3e0c07f86b30d5e1ad438980c7016202b405780a91b0a07d4798896b12fa38547b78d6500621a0486493fb01e209e413d8eff065708747b241f59b0a161c06587210e4e1d343bb8861238646bc07595811dfd032e6c2871325d2133470a80e11ac90046001843f1ef612d4008400381fe000c0658f7f096a12e47bd8ebf065642d46c2826127923cc482a859123863bfc68d833703ea573a195d0b501fe02b40578d85155a04d474180f70952047c0fa830106cd032e00184db002303fc35786b50152004426a83a3133a42b2008c0ff0d5e1ad407e84c92b35000e05880af01523de40018e1501963cc4071897d1ede0a840088f7f065606d40dc8eff24963afa195cd850072019c07f8713018e208439092e9028608461878e8280233de405480b1015e032c798897d1ede0a840018e1501c6361401c806701fe1c4c06384b509723dec75f81b900221d0c09a87d71d06596c10880f719de3df2065cf7903aa0cac6c280e50726032c0a0d0b51efd032e1958d8501ca3dbc1ba82a1035e000c70a80ad0b0e032c0a0813b1d06433475f40cb80ce) (ReplayFast.packedGroup 6 0x109c2188f7d087a11c43f587e90e4a1f6c86e8009082103c66c28f31000a3e040cc8f7f004e0fb40018173035238540c88eff03563f7c07887891d7d06a606c800300624ba439187270e5e1ddc03e9303126a109c55840f182e636140028f8103323dfc00181911dfe06ac7ef877709924f247bd400583323dfc01383ed000600042be844101e205cc0028ebf00b6361406a81a91e6206c4b2b91ed0eea1de439287f125d211c470a8427040f0bf46b241a9800a05668d58ebe800b03c40b9844103323dfc2be802707da000c0dd81591b0a06a43a68211024e3cc40028dca82b30664090855b0436009a078c44103323dfc2be855b004e05640788f31040e3afc10881a91b0a086e20284d683530fb400181a91f0508460dd80030e9a203c8e185631dfe14346c841a981aa11042be87210fce1ffc02c84770c3213d2078c44103323dfc2be855b004e0fb40ac800301b206c40788ebf0076224c96284d71dfe10140d491c283d3056400192c516ae26c2078c1b101b211040cc8f7f0afa009c1f680030002016c6c28039042241742388677084e023470a806700624ba40f4872106e603c411c42118362036400187eb0fda2cac392877725d201644918e150596022c7b74205a4be470a101d15d06bd075e7c183d31b0a000c00090f90e4a4ba402a80591c2a00246b2885122ba3f3415b835e8333066479880d9004e000c20484031b0a3dec0eb817304063afc25c8f81036216040f387772791080e01384031ef610246ef8d8483af009c2018f7b081236147988159023e03cc86841a99b0a000c000875120aa43f4393829b25d2016470a8d650ef60a541af4199804e0fb40ac8003000210242018d851ef606648c9811f040e3e040758ebf070e118a0cccf830036361406a800302e6065c70a803125d21c8c397807d2606109c7be83a519ca1a42078c29b059e0bec7b7402782b203c485a819907920ea401383d10a161b2411e41999b0a03c40d48f7b00060fcc0cc8f3104c2279c7c04199800606a47bd93c920aa03541f9843f03ae05640cc811f0fae065c39592e91c2903c60d48f7b000600047bf80a11b0a0fdc0788427040a415421f821101aa3cc40cc90f90fae1fac395847125d215f470a8f81032e071400c82028333109c0d48f7b02b2000c000965b07aa3df400492b700aa385439181990e5e3bfc03e91c302e6081c75f4211887e0fdc69b87eb21f21c941ea800921b903c60d48f7b07ee0564001800107920e947be80f12cb638543e992b3011a06443bb8f3102e63bfc0d58fde83af06a40ac80f901e6075c7bf84d50d9230a2102c0032791075e0ac97230a161b24a3f41a982b245cc0d4819b01ee075c0ffc5a920c5075e1d18eae83374d9c0cd9172835305641d183c922e6155c9b6815922e60e8c672419b874625220ccc18b0032506a0acc00309523dfc0ac81a913e6066c7bd83a30946075c6c284a91efe05640cc8ebf0352000c00085870afa3cc47c08457038a526482d82051dfe470c82a872725d238540cb81fe840b01c40c580f5132650320ebc159014106a600083fd03e906662548f7f161a12a47bf815903363dec2648f810afa06620cdc4a91efe066c0d4815900023afc0eb81f580be36120ebc0032792377c82a8f312386364477f41a989523dfc1f7843f07a60564001800126ca06a475f84d70aee15d4062829b047e3cc402e8d8501aa1cf4b1981b91dfe3de40c5940d06c6506a0d4c4a91efe066e0cd858723563cc20cdc4a91efe0fbc0ac8199800627ca0acc4a907820f147bf849300020564acc8001011a38541f68003080a36149748727100613cc27881530b0e15f40c48f311f021934812415989520ab41e083c51f06006c7bf80030232313c051840b2a6606640ac8f7d085238549598f310b0e284450985f9142d05661568f830036000481381591be60d741388cd90c8e17820ccc9ff140a17e45004177800627ea078c3f722f64ba202bd6331d7d004681b8f3080070044001910f1b09000e02b80f10022000c798800102ee49540ff417780ae03c400880031e62070c0e081991d7e080409a90b324623a0a02bc00101e2000c7988057033205dc0fe41998022443c0018f3103823afc0088d852e2204d42cb8e8325664024870417781e200440018f3129be004402b870923c9015e008910f00ae3dec0018f31000203c40ff81c11d7e06fc77f806903863de40d4905f04025b8c21f803f00223614b8380d5026a3a0c95990e12462109c3ce8f6f27020a847c290fd0cea43e413140f180ae3dec21f801100063cc40008197031a066c7418eff01e23614b838135028600cc75f8f7f038205dc1028199036e12e47c041999b0a01a40cc9653245a3de47b782a11aca455a0ccc00122b905de00880031e62065c74180f11b0a050c7bf819b0002165c8ae86fc81e3443c00840578022443c02b40bb803243d202bcd850022000c798800100ae3a0c09a8143167e3afa02bc3a32566065c8708435086e3f640e09711080612a420a401180ae3afc05d80b30182028c6c29711026a3a0c25480110746100c1e6905b07d612c42d48c66802338540018f31017606fc77f81c51f023dec051970700ae3afc0bb8f7d03863de400880b3019600ec06780671f0603c47bc8eff0c5648cc7b241778852402a05dc0571d7e)))) (q (q (ReplayFast.packedGroup 6 0x79c49a81b11dfe21c47c040ffa16a001474180350006361407f8009085200547be40ff81fe36120bbc0010862023403a83a52cf2023a00ac3a500ea000c000806702ee0fb420184091ef636144d28f8301aa4ba421f81d70e421fac3e683d507b200547e6819b08aa3afc25c8f8103563cc40d4918a82ef0014741800302ee065c25a84bd1f023afc0dd888b20aa1c9c97490b51b0906ae0028e8302fa16040cc417795fe05da0d4c3ad0536103c7bc419b80064f2482a843f00ea001474180011bbe470cb7984631e623bfc7bc8f810f7221c44b382b5084e3e148c08f6e832f0fb4000819b032e07d20cdc3ed00023e040d48063033506a61d284510356409c286851b000a3a0c0018001088206d475f8ced08de160423381a91e62226c70a41b587da001425e929f079106ae1f684510002109c2188e15019e11040d48ebf00c602920d4c067000a3a0c001800101da06ec3e8888b05361d3c3b9872f0be63cc20cdcd85032e0fb40028e830066000c77f819b084e10c40528e15019e3afc0bd820500f9066e1d2902728220f220cbc4b508023dfa0acc0051d0605ec07787210e461d6c3978151000a3a0c0bd8001036e06d47c08f7908a6261c4ba8158811703b4a20846280f7109c1e4405b8036000423b91d10cf23dbc15c8f8480b300147418003039e07140e58ebf1e623bfc0ba8a6080634ebc70a400580623dec03d8f7f00b6000c00083ef000a1fac392808b1efa36e470a92e9014d00160188f7b00b2065c03d8f7f07de10fc002857b0146361406a8471084e102c1e4419780b65ba2045c07b1efe0fbc43a40599ef601ec7bf83ef087e016c002857b000201641d283bb1efa023470a80cf0ac901662498f7b00f63dfc1f7843f000a15ec00184f10ffe20043e687eb2cb63df4040856b00b10206a5d859a80b3114c5c293c3084e38540678470806300c40938d848063016470a8031010201ec7bf80050af6000c1fe92e90e561fc4045842708523df403a8451204e065c388867703362d2c7c2419b8af600047c191d11ede0adc0628fb11499065e220856b1f01022e001807b1efe0ff4974872b0fe21c9c3bb80c900b600142bd84710882110c21e8f811f0a3df4a398075159a3bfc7b7893501963cc202cc07b1efe016c00181271b0a03541fe81970fd61c9402c808b1ac9049e0008efc8103016c002857b0006000407580f301ea3afc77f803b00d206cc0408e15011a03c409387570fe207d40cbc05b0002023403d8f7f000a15ec06a83fd013103c62188f7d087a000c00083ed080a36147c180d501321fac3f387251042016414d82032b4d02060798ebf01ea3bfc001808107da10146c292e90e421d348e1408181e63afc07a8eff036603ac03d8f7f000a15ec00181270ea241543ba8727126a3cc402e8d8508024ba203dc05b000a01ec04080f109520e8c0cd9173079203dc2a7865503fe5c32078c40300f50206002800100b602342a7877b206a3614001808b051e065c8f28f6f1eca3e042cb80db1e6203fc040407b8002001481a8d850af63dec03d9707087e035425480f1084e11c40eb87ea832f162c2c791e481e3035402d80050af6000c000808d079238541d292e91efa1cac21490de80f73dec002850300b65ba41f68001206a36142bd843f01aa3e0c0eb87eb08e211dc8e884270cee19e47b783cf1f0a0adc9eb405b80f638540cb8f3103223bfc0d5806902e600142bd800301b2079c3ba87790e4a1fc40788f7b007e10fc869805b1b0a5c1c266809908ee0b3417e8f6e80b703c47bd843f00f638540cb8f31000a15ec001817301b2000485a8f7f07de016a078c001028201ec70a81971e62064477f81ab000a15ec001817301b2079c3bc87f10eea1c9402480ff099a081c04cc4270862130c238407b800a05cc2bd807b1b0a026479880f11dfe01c40cc83ed2e0e0ff41d18f7f19ca24120ccc0c900064ba40d487271f021ddc9b441599eca46f47b740f1813201dc00285512955026603d8173000a062c77f809902b102966c283fd167e5c1a04ccd850af63e0c0d980310192000c1ff800925d2109c21487210e563df43ad87f12d4214349e0941908763e1433c847680f7004400280cf000242d47bf81730af6000c77e8f7b07de10fc02dc02700b63afa013c1ad14c203c43b84009a5d20324910400583323dfc00285871e6246ac03d8ebf03323dfc0048027000a161c6448f308013009c00281991efe161c798821107da000c0528099088610fc21e845f08ca032c7c28f7b1efa3dbc2028f831aca361498987290f462b3416e91991c2900160028f81004e000400491ab1d7e07a4221843f087a3e147bd8f7d080a01d43dc8f8301963dbc6b286810cda2c8a0f4c009000a3e0401383ed000208447bd81e9037206cc7bc8eff01ea062c6c8941b07c251cc28696531efa457443184291c2908460028f81038a009c00180010746101422b8f831b0a006c06a80c5053658cc77f80f503164914a0d826f005d07a60cc8f7f004e0fb4001905901e21c840f496b51b0907a681b800983323dfc01383ed0006000479880d90012101402d8f7b1f063afc21f823f035a0a6c07887710fce50b46ca91d106e619dca198f6e81e31f343a683d5002a049a004cf3103323dfc01383ed1b0a03c400481e91c29002606c8001011a) (q (ReplayFast.packedGroup 6 0x3a0c00a858101b200247be8447006100fe0028e83002a160406c80091efa111c447803188ea1fac3a89606804f00fc7bd83ed014a385400a8581036200247be806d000a3a0c0008403080a3dfc6c28039004e03c4018403f87da029470a80150b0203640d880091efa000c000839f007e3dfcb2187d321f21ddc3f580991fbd00fe1f680a51c2a00542c080d90362000c000840903ae1dd43f5809903cd00c60b9808c804f00cc86e9113235d00560048f7d087a00547bf802708023614052807d1c29009e0458f8500623de40d780151efe3e040048f7d00da00147418001004e361401980d121ba033439382a70eee00742c38058804f00147418f8101163e1400080311ef2036401f80df054e00740e58eff02ea073c75f80151efe000c05285871c2a009c0658f7a807f00fc7bd80a50196385206fcf8101163e1422d80311ef206bc00a8f7f00123df403680051d06000c00088210ee2029470a806f01be05d477f81cb018a0adc7b783750b0e07aa06fc1af00123df403688210ee2000c7ef408b8116029470a40cd8072037a045c0151efe0334200808a819b00c47bc82af035e00547bf80091efa01b40028e83019a361401c803301a2037e85790dc819b00c47bc82af002a3dfc0658f7b007e06bc0048f7d00da000c00080d90b0e5ae486987f1013305cc04c808c819710149d74031802a3dfc7c080051d06000c00080a501b2161c70a806f12ce3e140188d8500660ff486e87110e5619f43f88f6f01320bf2018c0151efe00047c080a51c2a01bc4b38f8500fa161c0188f7b00123df41cf8f830cf24b8c87c87eb1b2900c6000806f12ce3e140e88457018a0a6c15a8f6f29de19f43f788170cc20e8c2029204802b3e0425a80cb002a02940189706802b3e0425a8f7b00123df400280151d05032e25a8f7b00123df40028e8307da005625c965b002a3afa064c01b00021a0433c8f6f26b63e12053c7210f961042045cd8500fb0fb49d74015a0ae581a008c0bf1b0a035401c800100223de40dc8015019625fc9ba8f64802b3e0c0018f6f1aca1a0433789c680233e0c00182c312ea3e143468d650cf2271a004c00902ee005470a4009801205dc70a4009800a3a0c004807d1e6100260028e8300223bfc0bd80088023103404580111f0214840538f7b08a600240b9965520a6032475f40a7881a022c0088f81038a00043dc84531b0a01d400283ab014e3bfc290800902e640140b5816d020209cc9088a84814f0eac0028e8302f6065c0ac408b824e3dec7bf80051d06000c004817302f63bfc0538ebf019203347c0857d01150336290845320a503260028e83000615ec0458f810a42164ca39858d005646dc5c2408b887e06ec04540a7837e5954823903901f65b1495240a5800a3a0c03ec17d001100466c280c91efe3df40028e831b0a00cc01c800307fa15f422080550e221c8439388030022203c3e684410afa3df40028e830006114422a8f7b1f0a19e4ada85d32c8613c427a865d0da215841d0849522a64202008cf7f0afa36141fe844100060014741803300aa1cac3f88471084e4f04286800b9b0a3dfc1fe80051d06000c01980550e42203c2be84410ac100260028e830006029c00880ef1dfe01c40668d8500123dbc7c18d6507fe1a049128a3b160209e492183b919c9002606680051d0600440768ebf014a033403e82791b0a0014741801101de3bfc03880ed1d7e002c07580a7019e00d4001800100124ba421384290e4a3df41d28cef10e2083c7c08f65088206ac798813b1d363e147bc81bd0f2d03360028e83002203b475f80ef1dfe071c053803500023e0c02f903707da10247988f7f0b0e033433c86811f0a3dbc12e82b71efa039c17b40cd80020014741805f080a3dec21f84091efe40dc79883ed006a066c07280cc80fb36140028e83002203b475f8003014a21a2008c0051d0600d400180ff1efe05040cc80111b0a1d1c974401180023bf407f8f7f028206640028e83006a000c03e842701be04343a2874b0eb620140088f810afa13c2008c3a5000a3a0c43896991dfe143496f801081bf029c07f807d01be3e0c0d4868120ca3dba0d4cf7b087e03fc7bf81410332033c0028e83006a000ca8a40df89263dfc000857b0b0e15f42358f311f02071406f407d9ef610fc07f8f7f0282066406780051d0600d4000807d019a1cc439b90f90fe211c469b857d1e623e041ec87b91f061a047e682b71edd06661f781971ef5050607f8f7f000a3a0c01a800300023df421481411b0a5c9400180051d0600d47bf8f7d085205046c2800124c63bf47bd414187fa002207fc0cf000a3a0c01a8003216a361400a8f7d23064c0a053c0ff1efe19dc0028e83006a029c7be8429087a2c3406640a7814e0e8c07f8f7f0cee001474180350006065c0a08f810afa11040668711084e361481384051b750506053819701fe3dfc00081a91e62161c0cc81408353029c0cb83a3000205040acc075000a3a0c01a800325d20024213902710e214340ac8efe814f03fc7bf8677019e0014741803500ee000c7bd83ef087e033421384291efa01d41d2819b1e62029c43896991dfe143481b8d8502b20a92053cf7b087e3dfc33b800300023e042be8711014d066e21f80051d0600d41f780cd08523df421380cf0006161c6ca87ed0eee) (ReplayFast.packedGroup 6 0x50410788d12aa2045c0b9806102760c0400c90931e0a2a1c0a48479044e4bbc6b28dab1c660e7413c9224829300641808f05150e05244df88d11aa619247ce83a51f4d052609d83011f3a3594a278c5b16050506030813b0602006493b8d2506865abc16d8d9102e63c14543963f0586593423c8d65073a36ac7199389244904ee00c804505e9049e1de8220821b516c05140ff8e061882078c60f0b8503be4db8cb481d7120c95040e78212076c0a440e581ca111c2278fe681cb3f8c2248fec81bf04cc6ab40db9e421a547a8401f8e0a270c00f40d59d6e4c1a00fc01f044a1a248a2401f81aa4ddc3278019003e320c27e81fa81ab16ac32795850e0a1bf42a28ee11c9a095c06a92612b264bec34940d58032193c38286fd0a8a56142d58ee10a9a41b40b590cf0d25032e7e68ff481930324065802d077a089a065c4890a924d6420f8edd02ce00bc13a80ca819b315c19e40cb8a92233c728897314810326066841f0a924d64065808702ca032406a82ef274e49da06ac41f01960a4406a40d99876332c0ef8ac081ab574c06440cd883e0a3c06540c98a92397c06485490a4a123c72f94c52085032e328887681931524a62841b2085029e27d82ac814b078c06d837c814708c400040a18796141c1e740999d6e433c4bf408b8f7e2cba03ec35324f2392a03dc63b0c7e2e5431e863b190a18ec650807b00fa19dc04588550fea224431d8a8d196101f631d93e480f718ec03e807b194101f631d8a1e80f719dc37784e700f6022c42a87f509321a6c03e408ba6421b5203dc63b00f501f6273908d10aa1fd431d86ef093a01ee0848ab480b70d745bf4059a29a256202bc54f25610156a2d8000808b0a2c4ac403f9b6e289c7ac40318d821b12013c027206a02a45f14027ad0e1f7c002840507860f142e285c7002a00c401f9035064e4c24013403f8812337481a9065206e0c9c05893092b263aac01f87bb0ad6166a01fcc552b9230ca018c405081200542e383c507865a1c3ef8005221e40d48329037261200c466e803f008a49b43dd8c5519b500fe66e951926120c4401f8055033e496407d906109ad015602a8b5d18a9015655b8ca319665234510403f87ae11349e88c5519822cc455b8a2103ba1292018c5c5206a4c2405880af206e419488785c7091a00ac01180292d0e3aac013831127a229b411286b70ace059ca5283d7099603cc018803f153a2af43018a3c807f3e6478d8cca80630f5c226890b18aa52cc7f88aae804f028cb308fd6802b00548869034802b102420285c70786001481a90650cf602b405891a70df2564c0a7801509ae03f452c4015864e15e48c8815d02ce4b1a004cb1b1bae2f22002c5010d920014004848d2cd603f42e286b680130014ac486c90a02002400a8a4320690056b448009800a140420540058a02467437c86c9000a0024a3d924b259100466c589e51b890026aaa919d0dee0f7c1f180088017516c18f40098b560f0c75540058a020ab436484c123d1000e2438f588003000c0008f80800700247be80050852385421380151e62477477f80a31b0a0354018850f0015000600a8f31000a109c01380091efa10a470a80030146361406a91dd1dfe3e0c00d843d0002071422b80c509920a6c02b40058006028c6c2801107da0014741803301aa015439587f100123df421e8f8300623dfc00a8f3108e211cc2be8f81038a0322018c0110806009a008cf83000a3a0c0518d850066009c00a8f3100123df4001843d01aa0ffc02a872b0fe2004475f81c1099212f402d8f810afa3dfa008c003014636147c183ff000a3a0c01980d500aa1c843a687250036009c1d180151e62000444591c303763bfc7c08457293200443b94027804e005479881c1000a46b2013c0091efa3dec013803f2cb60fb40508030807f00247be839f088a1f3a018cd85004e5c1c0028e83006600247be8f7b073e111400180d5014e0152013cebf084e00247be80151e6200042148e151b06023c8ee81731dfe009c06d803e804f06cc0028e8301da3dec00a8f3100123df4013874f0ea21d740ec81510536143c7c081c512d6116c7c282a305523dbc1468f64804f06cc0028e830006222a00ac003000200540d880a501b2160470a8031084e02340b981e70eea026400a858101b2029470a80010062109c0468173011e009c03781d5000a3a0c1d1807b0796124c2aa81a100b23afc86080332d81016607d82208063029470a8027006200e4b604031802a160406c80091efa111c0d8806d000a3a0c001803121fa1cec869910302e605d477f809901b200247be8015088e06c403680051d06000c1d180591d7e03b43e840598002029470a877b04f201bc07d949b24a200bc5a683290672082489b8f648063029470a802700de00542c080d900123df422381b1000600c475f807d0132022c7c282a305523dbc7b28059220a19dc0b984752ade079a04cc027014a38547bd8099275e5c1a04cc00910ea3df2045c3a323961b2c2ee84c518cd01f60528e15002a160406c81b100123df400180010eea1fac0f381eb207605cc167877b007f0a447b74031853600542c080d90362000c000803f1ede00c433b807d0ea21dd486581ea80fb0014b038e8280b30a6c0528e1500020abc1548f791eca4cac1468437086a45ac17c4031800a))) (q (ReplayFast.packedGroup 6 0x53c426b84d5038a1abc03f92471b224b0cb7c407f8076035c100403b864e00d404680d7004600ec2549691079612ac8bc94f1075201fc09b817f02a2033c8554151a48e05420bfc9bf2b2655144bd92f92aad05460408573151d033e1b49425019d04de0a9865f18b20da472580cf9f820fbc7e1407f81ae099a01dc03501ae008c01d8c5902a6319201dc02301ae45e47a483ef14463d3201ac02301ae4dec09b83270402099c738808d1c0e00ec7a481511e960e7c01a8279019e10a403f873121f2590c030892882a3008cb48802323c233ba01dc0d726f608040118279097a12d401d8075257a376cb94403b9e963acc7a781bb1ce203b401d8e07006a054406793f308520a6c03f87310ea2222c096817f1e024ce20bfc359182904de011813702fe45e426b417f80465a4406b92af090202349bd8137026203049e080972496099c0e0832702a322d47388f4f1c0e3bc40bf8f4a812f025c26b4137a6f6023406b8151039e07140e581d1064e22d41338e711e9a381c7788f471d6604dc9a4914682a34dec9578481095a254437d8579222e115c0a894050c5d054601196912439023606b941700460544959808d015a0c9c86684a907961e3c1d18a1513f50546193937b01ae008c100941700de5a448f0808d005e02b41d1813110ce27ecb3f892881af008c240855502a204749bd81a50112035c36581b71f1a56ec26c82cb22f106de011801881af05442aa811d034a022401184812af60b3c91c90970c9a06dc50480d7064e0b2cb4882192e29035e011811d02a215540d2808901ae0684b0d838f0c9a48b424081b7141255ec167828f0c6226bc0e4421986ba08641644151823a0542167d03300be03740d34151804600640a841c98b6a0722165c5552ab64dec01196bd2c6905462aa955b064e4dec011961b0e16054416582cf074a0e8c1d4865f215616d402f80dd13350b3e01183ca85971554aad937b2c361c2c0a8864d064e008c159808925aa24644cd9613037e46341b792e711f227548559729257a369a14ac32704023d44133c0d902a629d210cc3a50cbd07f61cf844507b50606a7a8023280220fa011c3c509f21204a9a821f148a060401180a901662344b3790350262211c16780a9016607f40118131064e1e3c4508153112d060627c821f148a23840c083e315d64184acc4181843e0edc9a695f303020664193418189f2087c522821904da0e9c133828f0516516c1db934d2ada1be437d95350782120447085d5005e0f1436f82dd153633647ba93c11f4e1aac165812f06e215e41cc84cf206e0f4c14a8cdd0c0a00c466b82df15ee208c460882f11ae34842ce82310302297214ac31d2a321b4442a882505c60a5465f8c8509da0b9214ac9cb0bae0a52172cfef08523912171ca1b199a32f42768c5485bb08644638f751f35086610f83b7269a55b437d95f30902238427c8a452a6a0f0415a8199064e0b743138219017e02b40608f5d26bd0866355953f24963c0c88b8219099e4c241ef82e522b50b7627c821f148a0f047ba8b92859f1b24ac4953e859740fc6b088428433194c1768218859300bc4ce96d68573564c8ad40d78e0e4452068c0d101ae368215bc0750b3d0ad631893ed0c690ace20b870a835f16dc08d934d035e2b1c82880b3123a15e2158c405081259aa154ca750c1e20f20a2cec1106a0512153c01b00de01cc03887e52712238a152c5a70bfa05e2151c6cb17ed0a8615085fd0c062872150ca1b0c1e288214ecc57067d0a564728a1e828b357c0a28eba852717f43c3428d8912401213dc48d2b5909c65ea80a3165d07d6a4f81f4848f091c9a1839484df15342a783ce826b3b2409a8d9e84c72ce4696894e84c32c1463182d32a79097eb72931a823f03d40c5811e84bb2314b69423f8dce0d1c9d6423d869e471448842398e2e3fe2110c4811ed1086e0a687ac84230d1c9fe40a18616457c7ad8211213e49d4a6880a1044a088c2e295010df61a4c2ac960b1d8508460cd83c88417056c253835d0c962aacb23863082831c1c0a042098d7646fa103c6412c5908162d589ad1d5d080e28289d283ff138c89e40ff8e0203fa066d50b019907ee2d8882a83eb14fc24d41b3869a06ca0f5c5332c2d07a60148f2e825319c409441e391f60d6a0eec0731bdd075e35d904c8157139c05541c78d7a125a0dbc5ab176506d637d907a836718fc94041b18a7e2ae20d7c5b1095d06ae4689630835359f40cdc3110333556c37c913a832f082c23c417b844a31620bac70502e905de18086ff02eb198c33682e682db330c5e7416b8cd24b320b2c6ff27550566368885510b61e5438c884106464c8a0a8c3c5033905263c18fe90f09050632387d927be29ba09dc41f0c9627d42a48879146e14aa07cd5e91671036e7658da1026a3a52065c9d71265005e00b830111a2032c10f826d253a4aac07a88c9005d032e00b88d101960c4443c822301f22e0406d40f991a2270467240dbac5e4b14b3d40cb8196005c09d84790622089cb729389255625cc04940cb95aa018409d831129fe359200bc31100c204ec1808019028205247828a8702a2047c96296e901f24b0c4cb88890182036c0ac83eb23b23594065801715e228e40ed89c481b711e49778d6501b60e744d1415986023e1a0a8c141041e23445c096e48293) (q (ReplayFast.packedGroup 6 0x26c04a8f110afa25da04dc06b00d23c5c006809b05ea3c2c33e88ef1a7624b204dc647171a5564a668b92812b01a403586d91e19017e034806b1e260034313805f0dfe1bdc945806900d622f47858f150d02266202fd28b00d201ac31195c703fe3bba006c18b0392055428e806700da01ac71181c1001a38d48f38de2801b01b40aa80670392017c72181cf04ce070428e81711bda33c4679800d013e026c04e8931124a255ca7c821906aa0d1c09694150ea9017e0c58267038207240aa851d02e2017c03680671c8246ec71a86c9012a136424696011c1a07fe2c08976812b01b4033851d02e237b4720806b1c4602547cd8c170326063c0038e0d026616044494095812a027c03680670b92179ca2b8e18839f0724036806702aa55640e08999044a33cc1339097126224944b6898506b60d1c0ff86be8317099c0e081c902aa017c326851700ce01b40358e230a3a03041b5810325ce062c31494dc831714740b8862f207e14044bb895708ce252a0aac05f0382099c0aa80c301820db40e78419031505560aa8067039201ac02f928b19d607041338977126224944b6818b068e14c40ff82252ab2261435f899882ab1b240e0826702aa4a240e792e70a464cca0e7c1c1039201a40338df9034b24c449283551225055631581c900ca529c0e7855723ae055405c81a482ab475ca53806502aa00ba0e7c2672781017e13381c900d2019c3648237015a03040e581c5039e14748fb8df11bca409c6fd93b30a02017c6ef8d1c846f099c0e081c912421b2428e836b25ce4eec01486b70af2019c03680c308b6115c2d8826b131d070613381c9038208dc14b8921051d0a5e034806700d602b406081571bea47dc4c39260851f0724034806700d60a3c1368df4851f070474c81c902e60254006806700d60a3c19c93911c4e387cb0491f30db238146f4912f1c490a3e20e815b297e070211bc64b11f1070613381c10dfe445411b426b9c76090c70c426784ce072432c841f11f1099e2a58c170381091e14c8919062259e20e4c08903921bfc3299115171a08de1ad806900da019c4b6895712ca49ac40687e30856190411ac225130907064cc81c112ed08664b681ffa212420c034806d00d6144c49289310d4e57020e4c977011226640e0c46b12ad062e0b890270d9250fc26c89df0182148a04cd1eb2b7e026432584ff2b7e225443d4099836e062c2a887012afa14240e4952b038202640c685a281331544a95806d00ce01ac0d3800703ee40d40ff8e231a56092404c81431c3238a4125887e8383142438081c083ff01b40338e3f03835a7c2cc418b8aa21c040e0818b09fe168a0e0d5bf00d2019c03581c10392154438084ff173107263808e98838337d4312851c837706ccab58f28836f06dc4cf40a39206028c46641b78e060c944628247131e244c05188de835f0894668417f8caa3fec8d440a58b761b3418e8125014a00d418e8153014a033e3668080814b04940528c7f014a327403f835b008216ec32094c102a2033c5b341518c2207fa067d16f189a234c2f640a580fe029406785fb0c26184458240cf80fe049462180a509be184479386d50d464042052c0cf00fe04940a9831d0082054461e8bb902fe029438e8b0682ff13a40928bb916de31ac0bf846d18d905fe46994af12562fa20a8c17f0c2205420bfc07f008216ec8b785ed16ca53044698c4482a3190427486d510aa209439c40cf80fe049418e8041019e0544606846718050546092831d182a0c742dd86410bf63b94308916f0bda2d544698c06819f01fc18e86cd18120d6c0928c0f193a30143208611227902ee1a3832d2c765aec42240a596de025c5f4407f80fe0294a6080bb271e033c5e88bc911622f62067c6410b761b0c990930e8177029409285bb192e09aa052d53502a501fe18e8125182a054ca9a807f063a04940a9804106b6033ca8c8b7b1782322ca61885510a6217c3d287c901761ebc373834706aa58ecb5b832d0412029411a8376819f049402080cf16f503de1808f04819f4e3c0928ee7019e1b3418e938f0e160d6c3268153024a0c7404b93df26ae0e9c3758bc0819f0c740928153068e02ee5f58097860227f203fc12518fd0106092815300fe190c2dd86b9012e02ec0678991191614ec02080f710aa215c9278bfd24ca30d41a69611196e27040af81dd026f26741a140f7944a40742768b490da9033e2b6804180fe190c2dd932100821b5426d90948177025c03f8c7f198a15b466484692a6a314204bc6431dc90236161906e81030c9cb51407f84f2054c03f89ed010101fe18e807f024a02341a68c2b063a305430585fb183d0236305835b126d020618e835b0c8604940408ee515fa2daa040c643069a3b942dd8c251832304451885fa80ff0c741ad864304f22ce4309812516d60d347ff8c270bf6304a037c07300ea02d405b935e8077008c06b84f726f600ec32b83c7077e007c2d58a772e0a03dc83184d11b623aaa01dc54d19c600ec03a803507760a5c01a803b004601d427b83bb01ae3e249bd92bd046e02042b98daf1cb22cb419389d51f8d00ee01a865926f600ec037808700fe15c42b980c529c21acc35585b9035d01fe27b80d726f6008c240859b017640c404b403b806a19642a68438806b00d40118481007601748d584a922f2) (ReplayFast.packedGroup 6 0x32ba0c5caa90d3e1a8452381b0830b31ec2348cb882ab0dcc0aa817181e22e220aaccb918f611ac8f58cae813718fc0ef9701013503c6610827905ea32e4ac48caf0c7e0d3458e82d1141e0784a9687c102aa03c4ad9820119f633f4a6a40f1869a2c741689589195e54b43e088250c7e03c464a835b0d7a138441c846b1a2231ec36c8e9881e32c7427d944301e232c20aacd091a0e3cf441c82012d460d6a09ccb1d02aa32ec4628139046232da0aac019163a0c746588225171205540b8945b196e181c507818119720f0c00f910d18f632bca7c8d05011e191480e84ed24de386c42d827d11a9060616991352d7d05c618e8cb1044654c400c4155863a32c400c8b1d045208c43ef8cb682730c944628054826f179412140cf819e092c1288f96819f32947de409f8d964f5204ec23113c1026e3e08f288133057c4e087d9026d01b635e91fe80d70d244784069869a0a92033c351054901962998a70801b237c0328855001a501c4c7806712261b0c368861d13324e3c4a54067801a019442a96bf12250196034806500da1e543b4809900ce01ac04d809d013223b493988a8813702641b980cf001901a6032806d0f2a0264033806b0a9a338c03481b311e901a604c806700d623bcaaf8b3880cb01a4036821f00ca026cae540658602019408e88c9269901a649287af013201a4abc8912813702641b9963d001901b64b2809b013e2024034806d24d6255c4b6809906e60034366812da5fa4ab4159409f90120194034806d013e16ac096926b0272239c47585491202168415e9319019210cc09d890e82731e5404c806700d602761a6809d04fd04b63ca809900ce01ac474834d04fe0b44465409f930a1e5404c806711ea482c46f409b813608d43ca88f50132019c035834d1315026e3f0812d12c90266498800d063a261404d89991226007c04c800d114a40744bb409b8cee0264006891311be5afc4cc40999262026404d809e825b01b40338641254d027e006831d1309026e04d809f133103564e08948813f003411280190d9a01943279287028244345f1809f0147007c1e283c30ab1027e383806502ce0bc4459409b90aa08943d78795124a23d4034806700d60d24199828704fe0bfc32282c5121223f43839476813324c4006831d130a089447a88550f2a18fc46f806700d60a0a006c1b71262003404c88f4801b237c006834f00d2019c03582d1013e026c14286ef030a1db43e39130813f027c006409b8f321f14898400d801a22fa04cc099001a06dc034806d00ce25b445f8931069e026c4b2847d0145026e4cf809b12ee1c042a681808147201c04fc1db1149026e00688bf036e026c1a78930813714f404c899f036e01a4036806712da24c493981df0ece201c841821908f611f4288830112ca156c36484fb150e134a04cc09b013225da04dc99f0e021514b0d409991be06dc498800d117e0d3c04c8925133e49cc0ef876d0f8e4ff40bb89988133003445f8099133e51ac4bb4099813201a40339271122502660db893080bf1aeca40400d933e06dc04c90970d92017c06a80a302b60c0404d800d00ca027c096961302aa258a096c30102b62a1c032812d02720d740b8833d243657ea0b8c30102ab09d46c6413980da019c6f68e0d02662292096c30102b601941d98949025a08cc59b412d82b60c041d9894925de0c6410589bf13bd027e02f80d50146056c1808a87001a01940338007031a0d7404f83b3005e04b418c409f80ce001c887806d00d639547468e771a8209cc3ec8139227e027c74840d580be028c0ab8301150e3c1404d893121260b6c06a412d84ea26fc105902c81ab019c0358977114a07847028e031bce0ce470483171225028e02f8301150e3c14498800d00ca01a4036806724c222241a192c32b2609d406a81170172448409688a501463bdc6f882b7011d028e363898f00d207846a486d7014504b6032848b0ad103567af823b0df61be49dc409b80be02561808a8a80bf2494006805f12620da4034806d00ce01ac1a388f512260d541978f231c6a1ecc0ca879903664b044cc405f801a017c033806b2a9624c447a80950f821e540d987d9133102564bb88df05a254b4452405f80be480c034806b126224941b4891306aa3c3a02fc09500be0034033806b11ea026c06a81a51c410356498806700d644e470e809d85a2237a04dc9250dce003447a89312a9601a4033806b032a0644aad835b12ca069435e83310f661ed43cc86f5036618e495d8998812b017c006862b202a18943168095299e25dc04d818d117a02742808999129e161c62a409dab3a263c95e8f90813700343158625012a533c0338e47133219f417a8e2a812b18b400680950dfe262413b802d01aa489a04ac09b012a003417a8067133219f433c8e2c813718b4312800d0c56017c04d8977117a16040c6809c813f220444382d5113902563168625001a18ac02f8977012a063404d88bd0b0202764a78998812b017c364800d12ee18b431580670b0238440df96130a46087202fc05f0c56017c006806900ce189431680951c023cb404d88bd1e3219f44cc409b8dfe1a3c4c4913e812b017c3168625001a026c4bb806900ce160404a89990d1e262489f907d1be1026e37f8977133202562c088f51262019c03581ba80bf01a40358f1300be))))) (q (q (q (ReplayFast.packedGroup 6 0x77c09c8c590142089412e8c6316da098404d820119f504e60ef81390a7a2c14067851f040605946314203a7fa017e3e4805e831b425c067406980d2317a09cc34f031901a600c820518b201a42e48bb7160a17f4118813900aa01844fd823706d2080a11bc26d24f20c04a7f89590622564c34e8a871375081611280688407516c7c7413986a649e45ee4069846e01a42d580cf0142318c0c68b6d05aa18fc1a683730406172428f8b0505ea180c1808bb728b608141188d0302721b2454388f10e2a1adc75e85d108f60c5211bc0cf00d20284631818d16da0b541a68be7160a42445db4069960a080c62c818d0a3e01a45b642038b922c145db82310a5e080c06780550dfa4ac436c835b18a24254a7b42038406191c6314203819e08dc00c8c0b04060c047828b050dee147c123904918b213ecac489fb06b631440c5846b15123a646214237960a006460582d9176e080c1808f050cee317c11882370c9a0bd47bb42478dee25e436385a909764f52101cb050492033c37d8c1718c6006410182d91815080e124865700322f7406786fb182e318c62c86bb0cb218e40c68c4317ce5b7412385350a7e53ec03f8203189109263248647160a006462c8c6305ea09843078bdd06d23ed2123c79f188508de37d80cf0bfa180c62c950118c505ee0ad835c819f05ec067801918160d341a38b6d012e2f9a0bdc0cf18ca0064455815302f5033e632823722de08dc6328647019d08f628a832320cd08ee30c8158846f319400c8225160a08dc5aa8bab0d8608ec63184252d7e196c42a964d0f2a176a11dc0c918c908de632823718c6032611280190ada032211bcb050c3208945b68bb70d860562067cc59019e029211ac89100fd01ce0398075243508ce2a8961a84531b9429b8838813f478c04f421d8786316a10cc0610b69085e1008ce681e31f6453740c9803e02840ce945b0432032410b834d01e1085e10b8b8f17362d1c528823103be080479d40c98142007c582971f166a2c1410c801f0142067485188550fea2c9c51f8adb03be119cae68b1115ce0f1c06495e08433516c0508af5186a2ec41939478842f181c30e8b6881e354641688217280e044442f8a5f01e22f4210bcc5f198a2aec27494c882231b4c899940681431bfc8ce80190141037e4e580df1609028610b8225219e4be4b0586ff014208a48a2821d044604445c092c48143085c112960b219e1bfc97c85ab0452451411195cb043208cc36480a084670ef43648d4484531bfc0a7842d12290876112893e84331f648fa42178c9e1bfc34942099cbe27720ffd4c50be9076e14587d883af38e470b824f1a4d073e36c8dc483930c9c7d740cfab0a054a008c0cf0021037e1c1834507fe0fc406f8d3e83833ba481b8ba2837f3924322863f191d06ee65f8041171d003600696b8836f00348ac41a590ce28aa07cc0f922a22d8c16c8ad48323465403f418d8032302a0c5c63b0d760b6411e4185935616a411341718486092410b929a823f572c180811f02d742641a1415182a20e520aac3692b2601620a8c25f24ed028e0518914827308c416c8f7281e3077c8bb407f80fe2e245e581391842054462580f1196205ac0118c9481e335bc03fcbcb0272015c65d81511896555407840578faa015c0a88c4b02aa01fc658415582aa32e40a88c4b044a2e2402b8caf078a32541ad83c31c9a137c63d87d9211a1914554885506a2071a0aac057195e0544625846b078631ea02bc15500ae32e43ea9311196105560aa8c21163a015c65c86190faa08940ac8b8882ab04e45e54057963a007c65886130faa1b340a88c4b02e2308402b86d1192a21541e0882518f619040aa4171803e0c746584155a59e4fc465b415182e232c458e8155197618740a886d510aa20940928c7b0c82170a0b8cb1d02aa32ec30e81510daa216c3c583ed141e014400c82251842549c5c4415587da00640aa8171044a2e240b280f082e332c40b88cb92b1211b4657417187da06340aa91b302d613ec64a4155963a45b458e8cb702e205545e58231196232e431d829282ab1bfc0c28b1d196e18241f68154830b06140c58b88830b194c32c8184831732dc0b88cb1163a18241f6818b1972194441f83d083175174416878d2ad105c61f68019031608940b8418d803230820c5cb1d141e014465b860907da1bfc327815580c21a2c5e54151941e13bc2758cbb2b1232ba02bc15502a2015a0b5c15500ae05ac0a8ccbb024a31ec32081511dca312c9c78cb682d7015c24985bb0316312c0b58aa90dfe483c1e8418baaaa015a0b5c057163a18540c5818d0ff220a42e185bf0c82169c63d816b196d063626d9673141d062e30a91b3196e2f2c2d382310b7e20b43c6916d04a9055602b849314060d6a02bc00d12d232e431d80571976182c58e82d902aa1bcc3ea937121b2217c22187c927fa1efc15796b90f7a3b9433341559972015c65d860b0c76283c273913c80af055465c863b163a183c0c586ed0d3e192c02b8caf141e07849fe93a50f81062e0aa849306e625bc325818b1552155cadf835b031a0d1c1a68bf3171209b404484a7048d063632595bf195e32e458e82d904121f04a968a0e831732e458e82d90c760d3c73c87c11222283a0aaccb918f6538c0aa8aa9069e06146258b1d0c1e062c23581d72afe) (q (ReplayFast.packedGroup 6 0x111407242098a121b7a086c10d19b907fe1e0801683f30d3414081f912a6507200bc019002e23ca0c1c5a100fd047608e957b090a08aa0a3c94700fd04b6112865905320b1493b8353019a335c61d812d15820d3c1bb87c1104a0482066d677233603348cd8182825b30ec4d0822519ae07fc0ea814725aa332c4a98209025a3002104c55f002d07fe1128cd70112155c61d8b3b03fe254c66f938d0c76183c1048c012c1a0c042e1882d0f920dec1a9833d04d252fa104c22519ae07fc4a98c3b025b0d1c09641ff83fe2a3403f41ff81ae30ec0ff83472cee30020ffcc3b195a0f9cb6387c106f20d4c3bf9424828f0784515412d951a243461d8b3b0d76337c31d860f0b8620b441487c910d64ff44ec81d5023a4b52090c12d18762b0459d807f121a14dc090854f19c6337c0c58a2a82432b0403f8c3b01b20484600814d0f5a2f6a090cac100fe14dc4868b3b069e080c66f88d319ba227c2d385be819b0c0403f8ac10cb2268400c83c114560f9c656810928de24e43f987fd21061d640a3812104da49e42ec875325ca033453586b107be13620c1c019128e337c0ff8ccb15820f046568a2b07ce51bc441818283ff18ec1e18cd6830730041a594c70212150435e86f51cc21dbc2ad8c2d030507a61e280c883971aec86141b384e603320cbc351172904ee10782b4826f3ab436841018a9201fa064c13b026e03ec9bb822500321b34064951d0202065c61c801905ea2e7c16881c8832f03ec00c813b026e03249bb951d02021b3411282f5032e0c9c77c419785ea2d8c16981c8820308949bb822315ea0404093413b81f601a430e861701922ce209bc13b026e086209dc1b301f608949bb82230b5a040436888550fea04dc00c82f502763ebc5278b16827708942d6968f00d2138c0e5813b032d072e2d5856f046906ce06480fa832f41a403f41639686295ca888bbc826f1b3445141279672056456a4101830a546207dc01d024a0f4400e80a52616054a075c6c31761027e0068bd4803b1b3400c8069064e287c0cb9651165d005603f822901d60ee400e809f0df216ac3249377002a18c4317820f131a03ec0a781010e164ddc53683130ad65b0a080c6490b56005431880eb0772083c07d8d7326361be41c98127020219241dc9377015e339481241278c9216ac31883b9041e35cc9bb898d041216f40b192c681f719242d580150c620aec07d8101844a4c6207dc0eb077219242d580150c62083c9bb898d057603ec04f86f903fe267476184b7020245ac1c4932d004e132c23f410182ce04da07dd3771d261be43838b4103fe059c4ce8e5c802b005416186f9091210bc33a8707183a591ca36906b03fd005607583b9003a1be42d59377024e053c343866d23ea083c749898d1ae62a5413b852b0a4a4f7499b810101f600547618d65096e1e82093d30901d60ee437c864926ee049c0d981cb20520e4c43c8ce5204a149a0e5c42108b614a20d9c127013e04de77a870a824f19242d580eb07721be49bb81270d0610843158675155602fc67292c681d7088c324801d01d607a4034809f0df216ac9bb802f19de17d45b983bf23ea14ac34186870cda072c383801f033a213c99293290cbe0ceca818093096e04dc265829f01c630a40d941e9803a4ddc014802b2d9641b200ec6f90b5619249bb83bd083e24042d0820f1d2600bcb3d929303d2059c00e8c9b10dd08a603f90b1044a4ddc1148219077e252401496ca84534ddc09d421980d2478c10c41b39f9e3b44ae48e3108522eb2093d37710f1029e7e5824f1b49027eaa986490b5601a4030809f141216d204fd03d024e029c04f41278d8e192489580a126ee107c09d89011e56049c87f8e75092212d4949409f80d2027c8f1894282eb09b4326833d2c7e26fc1618b928223180403440a389d601a2045c2ed2cca09b48c692772a2606541808ddc80fb1c1c05140778b7200a413a830720d61684a5e405782a630c2006c153186200340a99671156a015c03b8b9502222cba03bcc850a86172403b85c90d8601f464b8b2f28b644a438e82310002077c5fc830b02ea32fa03bc6cd19aa33649f587c30115015e0a99671001a172436186cd00ae01dc66a8cd90da2217c3e4808b80fa022a03bc05702a62ad4b38800d0b921b0c03e8c97036644a202bc153156a59c400685c90d862e5402b807710be1f2459791310367077c4a98cbe80ef1b0c64b86d080af192c36686b919aa336416a863f0da2436442a865b0f2a08a402b841f0c6621dc12d80770365003600682370ada4c8211bc15319a1003636181530da2217c3e4885b0e3221544048237130659c455a8cd106ee0df41a98e4b06b201f40ef9261172a32fc0a5824719aa4c8c221962b0019091e32392a311762474206883300ad08de36181530da221543d78b2f19a20b641688cd5172a52bc469825b065a2fe2102c01f11865614640418d83a2378c72c4165818202c4459413995f220e2067c15b2b2626fc4c38740813728ac034806100a250941b48da280d301a4ac480ce80d300646058069019e05940c6813918b21aec04d8b05176e01a406786c718c60b6431d96df17ce0c0484b9200831b026c0c6835a8273026c1b980cf0a3e02840d4822518c60d6c6248b6d04c21af41a6871514e2440204dcc5106e601a4067851f1512) (ReplayFast.packedGroup 6 0x13b48a04039803a0034a2d80c9003600e43038619078a08a46538abb17ae336c00f8a25198a1c6cb394039801a088c112864926ee0074a8c80c900361ae401c801f01761ec447081bf2a8601fc372807d009e449442b8057046204941a88181157d001e188800680fb297c4f0948d1791015e09b8cda8073003400e945b044a032400d8039157629445598a5f137208c4276901d03d2215442d8aa306b61fd43c583c304a6024c69c8e1b04fa521a01cc00d0192007401c8bd113c2013c27688550fea0f14b398bc88073003400e945b044a032400d86b90072276c50c8a250462013c42a809f0786281a01cc00d003a546436681e907ce1b3c42a87f500ae00e4b398c9c8073003400d801d2a321b3c42d878b0462094c12a80d30072214c3d2885528b6089406483ed0d722074220807d03020b1c04f81b7024606f418d409f884e024c04f407d80fa2e1a04fd00700f233a202bc01d194e01f4662400d803a5464064803500ae19345ea8ab5192e003450f809f197e01f40118ca0813f00d450f87b125963a9403f40578192027c1e0803500ae00740dd8ab5192e0294650409f80ae0074a8c801b006a05e4a2d8093037632145ca8af901d62ad464b8cd1217601e41188ce880af007401a8cd1006a032402b809f270a04ec00e818902f2516c00d860704620154188813d1a0a2e5407581268277191c09d41898c720d9409dc2570409015e01a80c90d9a015c19393852ae20c4409e813b04de338a09eca91154e140c9574057803600d409e938512a6003402b82f51df22f4a09ec0c9003a00d4366809f01261c249ae8ae305c25494189854d0a0621f42d18cd9235638cc7e88dab1da604f40c4413b803a1b341b28cd9046d007609d80350456007211bc035071a292c45b422b87c616c49c3952f0e6a1ab42ef4207a90a01fa039c5b100e604a410380c50c96468418086cb07c6418c35b84891e6a08640988a4321523bea10cc3b50631081e2d88073015e02fc13985e2832f16c410a82410ce6258204fc035013d05e601a8bd482a729b401783131aca03d489092c282774ddc06483b9044629b4aa34137973641d455d41278d724494361959714be0a245e04125970e276ca468a5081df0f0406440eb832e2ad2052ca1f00fb137c36a88550fea59ca020c035143d006e06480410b564ddc05280eb0d9a03bc00d8b3902821c1c886807d02ca262462b8d690189006e020801b078611ac58840ef95b61b0c052804115ea03bc59c81270bfe42c459a40ef95ea029456a80410b5619249bb80eb003615ec36686b901320f0c0498a3f1622077c0a48079042d035663b937701a903ae02081e9006a2cbc57380eb147e08945a782251b7a006c2bd835b16362b5426f88990c7e191459c894d162103ae01a817301d628bc1a5822515c103ae01a8b2f003636f458d84df0af60d6c44c80c9044a0f0ca1a40bb87860322055c63f044a2b5200dc01b164e272c06486cd0082088c00f832726ee238457a80c91672089417a8ad501f22b6c58d834d0c7e342436183c32cea033c51f401b806a006c593801f165d006e593801b014b00d4023c225165d006e0648b3909fa011c00d85ff014a118459a40a5aa3e5aca023c035165e032459c89cb078a2b5458d863f09ce1b5442a8d43147e0d440554041965e00d618e8125008e16ec36680350081011e02080a502a6468c9ab804702a6010405291a3024a323c0238125063a02ec5d6822b15d102ee31d804702a6010418e812504f22f0436186d110aa214c42f88250f5e1e943e4809717d64b3c05d404782a6010418e8097063a03bc023853f02f23f541a380eb0da2081c42a404781de054c02080a523464d5c18e8c1f068e1b9c3208153008202948d186b9026e215442b8839008e01fc5e48219195503be0a98041014a468c2dd813b174a2fbc0778ade827704ec0bcc153008202948d19356823b056cb3140fba9a601fa040c52500fd010618e80fb023a0204020411d823a15ec052411d81f62e3c040c125010103ee0a9891b014902060408152811b03249be811c81034d5c36685bb01f63ce4046823710aa1b5436895a10d321a5c0408178846f08dc3668327011a1ae417a8081107203e4684408181020da412395e7045657aa123c2f50d9a0c9c07c8fa8846f190c31d891b173d020605281530aa2338c9ab808102a61544671958b0b7603eca9a812517761b0c1234081811a0204305863b16d502060a9855119c6562c36682370102565c123c5bb024a0d94046807f0dca324c89240958296056c19c88b924d502362dd8153048e0c0404a96e52ae2089c109963f1556030c0464247814a054c2a88237024a091c59e894113c608ac2c289ca848f0324a9a9538846f338c9ab422b8c261b0c09280a502a6154467186d110aa209437440ef81de5afc42a8825063a054c05280fb024a08aca058b5284572fac0778c8d023a2fc409dc58513d10476281811c81df299c3058d96819f0ee42d593770c92088c4a480b918ee0ad407780cf1c1d03c61e08c4f005a16e409d4099813203c2114c6cd0452007c1f342298fbe336a10cc095045619dc114835b043255e40a58ef484331ebc3e0821884574ab41ad422997e214fc5f58125083e2fe411286e084331bcc10c853f16225aec5f5421996365aec5f840e5a47a))) (q (ReplayFast.packedGroup 6 0x14c429a80e8810308ec080886f04820204014961c802b07e49bb864f002a0ee44ce8be302ce265c1a181652b2626fc0aa818d047a01fc31588ae82cb1c1c0e4816505390056050801f002a040414041498d7a0522140c08b02ea027a00ac0a10c9e006437e8327002901a61f8806884ff0fcc034427d87fe01a213bc3f900d109c61fd806884df0fd4034405180a201a2135c60900d109a630a806884cf1394034426188da01a212fc3fd00d1097626e806884b3186c03442578c1a01a212ac50d0ab10926286857880ff149c03f42478a5201fa120c52b00fd08f6296807e8477107c03f4237884201fa11ac42300fd08ce2b5807e82cf059c03f415f82be01fa116c48f00fd08ae248807e8453152c03f421d8a8e01fa108c54500fd07e6244807e82e30afc0b841f58c8207d20f6d37708c107a61a3909080a7041c0294165816e05920e4c707279d00e60578038837b191c6e341bbaa1e154a0dbc10902f106ce0de81b703663e240dd41bd809e150c04f41bb80fe14dc02741b7809e150404141b3811614f4027412d825a49e20d3c01901b106962d385c0832b3594064418f844a061c320809e82eb119c034412d810e231c180812d045a05d2096c26d010e231c32989590571021e1368653025a0a6404383011a4a2344427868c825b0a4409640d381a6012c0208641006905760ae807e821b24440bc4009801204320c4c00903f1061e0048cd6825b002409640cd80120332090c00902410606004946e8137002404d417b801206920bcc009145505b6004816c81b3002406c4169801233720b1c00914d10586004876282b300242f7413d801229ea09dc0090c0904e600488dc826f00240f6412b8012531a093c00916c10496004938c82470024a0e411f80125092078c009134103be0048c6e81d700245df40e9801231f206ac009178d034e0048b248193002459d40bb801230ea052c00919bd027e0048c90811b0024600408b8012332a041c009195901f60048ba680f700245a2405b80122b92027c0091581012e0048b0e80930024569404380122bca020c009163100d629d84e10ed500760048bda803700245d0400dab5601fa004c009044a00d400e8cd1001a516c1888270801b00d450f804f0086328426f801b003a3344a03885d103e21543fa800d0012010461890e7043e156c02d4041806a287c00d801d19a2501c42987a50d82325c0208bf90092516c5ea827104620bfc1c7804b0641013e0648041001a00d465f804f07820232027c035001a0074668804f00822fe400d8009197e5694618885f0f92468c66a821103aa0d1c360838d00f64f94a8b85892bb5016e2de8234809f0024006801d003600d4a03804f197a468cb584049806a00340048233197e0034004864d27be01fc91b8035003a006c6688ca1280e137c024400980fa020c020803500120e34006801d0036334466a8bd517f2191c38e83491862501c383956710aa48dc02d407d80fa020e0048035172901f600d82d30012007400d803519a201f45ea40098082003400e801b0d9a4ddc04181410dc21034045855701de25c410e8a971d32013c03f88551012088c67280b9071e06840a5926b00122e1c65581811791022e0f4808b001a020c0958041013e0d245fa80a508d62faa052c00d010601041a486cd02822ffa04fc6cd001a020c0a08b9f001a020c0958b7b08d62e3a045c00d010604ac1ad86cd02820074045804f10b61c6442a87950082006c04f823d10b206fc175409f81161b34006808302820074a8c81bf00821d24892408b8d9a003404181410256010400e801b0c0e186462d8ad1172e0f1458a8bfb19463304322853b0dce0d2444c408381064ddc00680410d9a25c4a584083801a033c064405b806a1ae4aed813880870034a9a80c88083032402083c300820324006822526ee010c11185510f022632021c0c900820f0c366800d008208949bb809900b601fc02186490192136c078808309be007400d86cd13a2331466482d300fa560a041c6cd001a010411293770132016c03f80430c92032426d80f106ad016e020800d044a10cc06a4043808600740b08049ad8e2152021c6cd001a01041129377013203240f48c9d07861aa2020c00d003a006c366808300b63364027885b0f16010c16282f5287242dc12c81310092010404596a3023e0e72045c31107160e0a021c0832132022c006808307ca42dc09894ff00b60104468801d0d9a336400d927706c60d740c380430dee1bec2d983810622069cb0f8382811700d402d801d0d9a336404181d30391016e041800d0116027c96e90b70fb249dc4b1959300b5027e323800d2ace23dc6f0854b216e55c43ec83012a260ad41a186b10d56063c0ca925701d2213c97a408b810600340458de10fb20c0493b834306fe064cae5408b810600343ec895881070034041808b012d020e136864d001a01bc04f808306024a7401c817b1d15027e04b800c80af00ac5f195708073030c0d9400d801a089400e95190192006c01c805717ae297c5d88b470c0e501c168815910aa217c5ec87950f92007c1e1816902c5015e01c800d044a0074a8c801b00ae007c07c807d186a2e6c11d8cda80fb181c1189135280d015e006822500720074a2d9539003a546400d86cd064e59fc0008231186a2e6c6628a2505a2) (q (ReplayFast.packedGroup 6 0x228cb51829480c7008c032809526f60f1c0ac802300ca02549bd8063010a05e40ce80992bfa018445190e910cd0266030817a810b018c04c84bf026203f424f406381320efc04a937b0046019424080b300c612fc0978d532daa00ba031c0ad00c606740424099812a4dec0118065033a00641938098812b008c0328095033a007c25483110032026610080d91ea209c47a64095878e01940118481061e0efc2548311012a09c40348fc91f0e3aba04ac31102aa0562042c01902f501fe00c8023878a01fc01190b72cdd01fe0328023030e13e40b4909500fe1bb4033407f80ca13e484a81b3030e05a42d383c10046048c03f808528c208cc3728bb4810b13e484a8065030e05a42d383c10046048c04285c1105a1f24064801b01760364898408580ca01fc04284f9212a06cc0c381690b4e0f0401181231769021638386e5043a4afa03fc07f09f212042bf806500460f0427c8169078a061c66c909501260214033c1b30192006c033804e810b0a0467b407f89f24a7c10e84812af60f14011806500fe1b2c8ef407f8dca061c35d81b3078204f40b48cd9259e42dc9ae88292be221ac84c813700eb3494754834280e70714124406580e61b2424080650046477a032c07509f61b240cc822109020e8c03291c880eb13ec364819904420fa4240811b0956580c038807501664d542699071232101ce0cc83c50d9213ec240811b04424864174406581824334b12405784521554041847d0d7a02ec2a8808b0aae027c02b86e50a5e0324032818700e6089400d94d502f101ce32282250035019604183e71501015e37d8017011a010e1a380ba8073005c324800c802f003401c83c30032005a01cc00f014a027c00b95a30411005e479800f001a088c03f80b90772005a007c08700fe0264006c043010e2344007800d00ae089a007c08700ca0374372800f0c8e049c0218039010a061c32186bb213249dc1a995490175015e014802d0b720462021c08700ae05a4021822680af01940078e990e16021c4f6404380ca192c02b8083001a1b940078e990e1601fc04281870c861aec014802d20d609d46e883190296103404a812910160d34413945d0085015e00780650c9601fc054403986b6021c07481e30189003e03280570aae559c325800f00fe056c0398301003200e410c8339178901ce032808700ae155cab3864b001e055c039801880af01940dd808701c2228c323800d11a20f943838647216e015c3ec831124ee0a14347866b12be3742070c0e11bc21c1c18083e52b965b940a8803903264a6a070c1bb00cb1694032864b013e038429a86e5019202140c386bb010e062405d40658276027cac280a5010a568c05d82d5069a003437281870d7607fc03280828277003429a9585014a0214ad180bb05aa0d3437281870d7629c2094c53320310466017827525d618d422a895e81c3021c06ec15f060205aa062c55502be07c4835933b2a5502a61dd893d03ba082c8354085810e006a006c15f0019003e04381c320d601fc37e800f0162021405481a303424e64094824306020cfc4aa812902f2471c06286ab037a206c26b84a90a160f0c2048cd9073903160bc91c71b9204a40b480c11b1a1adc01581190b563c0c062970b05624eba062c3df079902a637e808501820e2419f83090d6a1abc35981bd0c5e116c26c4085818202c4043841908a2114c9cc8389067e0c24a1f400f810e070c006807f03de068c054800f010a2dda05bd3d91d9d02a60e1807f03de06840d1906b015202b407080dd24c225546e481c326be0cd40d0906b00fe02dc079817903ca05a48ec81711b5a00042e6839c816f15a41ae8fa70c5e17940ca40a980fe070c1f280c480ff23dc037400d8452003403a80a9016602d405b92dd0276568c691400d84521bf400695a320d607c403f808f845600ba03fc22903e241ac043807f0482164c11d81a303ee023a006c2290dfa070c00682370276090422d8c46838709cc1a183410d665bea006c22903e241ac0e181a3034233d44ce802f0686003411580f30a320744120817901ba18b4ade84b70bd61e3a0e1c229038604ec0e29190838707bc11481f120d6070c0fbd59319e9070e06287b90386591403f41ef83de1a120f8c22d046a0902043c0872b4a07c40ab815b24f24b748a488fe83e3498404395a5051607dc0f892dd258626fc3598335075a25820f8c08703e20a2e043855103460c04b774087825a021c0ddc247013d021e136864d0112155c74c808727221c2c8b581ba848f0294104c46b011504ee0af8229048d021e45386ff010d013609d804d027616ac3248fa70e121bf45bb8210837b030405880b711b506c6112813ba70a027c09d8e7b030e336409d870903620844b0d41b182d2169c141808308fa06c209dc0c902d233640c3813b259e20b43c680a500360b4c1298231003902f600c820902f210149ae80bd0982131c2648573051616340de428b8e120e6c2d18ed90732294c18683e10d1e3c0c35b4289842208cc7754287803618fc05242839fba0064104828301050a16969837f2b950a0e00c82090b4a05e4084804e82f705e410083270f1e12a40bd4281813e013c03c801a84bf09a406441c982d209ac064418d81422cba0b2c26b04d23342088c11104d62ce20aac0611b56097c27b8fd081d3) (ReplayFast.packedGroup 6 0x1b24ac482ad246a1b7425d84b11d121bfc109811701ea4b0c0608a4d07d6054c91d8074802f1ac42509446802b0a34961400fa06a3562006c0070a02546a004ce4b0bfa579a003c023001a001c00c80c90012180c30781692162061a004c01d01061af406480090036005c0038015001e009a00ec00d003200ac858802b0cb6007406480090036001c0b482312c9a096c017808d06920b4c12982f320cd00be0038677001a002401c804c805700ac00480148057002400d812b011a0d240c3801700c6413a013c06b0119007e16080c3017e02bc185945b0b62172c365902b0c6d005e006835b270a020c29f809e801303240418009013e001c11281870c1e19dc123800d0032001c33b8283036207d423e80fa8013002435e808280130034066808d0012013c1a5812b010606cc031919b0e1e1fdc0bc83e72ce5002632c800d114e022401780092cf200b401594be801301c41d7855c800f02940038017001a231c00f8927003e0034463800905c25492004c00d0e0e5bac00c9567001201bc9c1952e80130034463801502f2007c0c380270e0e5bac000806302da002406a807b006a01f2013c00d118e012402d834901a5007e0bc800d118e005400c8707004e44341e190b126ba24540b480552c0a25145f181b502da0c4c08b80f501e6095400f83970f1e0e7464385cf047a52e405b8036803f193c4c09025029e08f200bc007001a0294463801909fa350c00f9525060a2f7c05e859b16fa07cc09840078106029400386bd001a00644638063002a003c00e808d01160bfc00f8017030e0a240b485a7034a11f401890bc802f13f400f87a905460f3a003c179014a13840038109002d00d61a4803501d5005e00688ad009e032400c8707118e191c9c78e99002e01dc0b4809f18e6061a003c00d00324e3c0b4800d000e05e445688c7009e006c064804126d61fe4414945d030e193cab38016808308a46f04007801a231c00a81790e0e05cc00d808d2112051c04f80790122001a017c38f14b5003600680a50106010402780bb00820034017806302564bc43e080c905b20432020c04100720232020c0bb003a010c02b832906b60c9c02080ef009614cc032404186b614fc29a804100cb026c07d800880af0ca41b4811f001a018c1938d15024a5b72021c32906d2047c006806300860b5c09382f514c9010e1948369023e00340218659044a4d841939679076a11e47e34043801a049c04180c90a6607a438f816904b616c40c1400f802a04aa006c00d00ca023400680432346010c007800d044a061c032812b0176020c16b83e7013e0d1c4184043801e00341128c9f00ca058c0958063036621b43fd8083009e06dc0f5400f8106003c35e800d03220d6c032812b0ca6018c08f804310ca442405d9021058a157404f8101003a08ecabc821f0109003e0068081001a0194095806301760d1c30f806d10521ed40078169295e096c196801c801f2394064400d80ae254c1ad80bb00ae0034031801b0106032435e82d1001e4a8ca57823b04b620da007c0c900360d6c05d8057001a19440b4808f030e0a9487d812b001e0362047c08300360d6c03183c3011e30a40e387c0811f3fec1e180c9034e44c2043c95306b500360b081390aae003202bc05702c20324031809f0176006c041804f00f2024c043801f01b244c43e082171cf1021e04f807901760b440418063030e3f94aa6879b0d3e01b202bc057001a04e404f80830a7e021c0c3808300c6015c3b58ce307cd021e078864f002d0036007800d0dee2452031c08700c6191400d4017833a050400b8be300ae023a031c063013d005e00b87d9228a593422a8b76811f0574332408780c6063a040c225030d018e04a8081118e023c194811f010e018c0c386f101760b5c09080d922c5023e03181870c86006c04a88c700ca0232043c9530129020603181870c86006a031c095003e021c1e18019044a005403180bb009e036400e821b0119018e2d58080805f00bc0314087844a021cab38286810f021c047817e812b021c052408f803e0292043c63b030e0894043408183f20202043c677050d02160a581f1011e090203fc257109101de11486fc80d301a413f8daa80eb0804131406f87c61cd2032c12d005f49e4ac9808704da1934037804522b601dc253899d005e54ec94e403b86062a1a00ac0390046005401d8063014a01361808f6702d20324041804f003600741698009046205e408480652a120e2c1bf804d067e06049628e6a80cb0c047b383111d01018e00a80a5002a00ec09382f500ca1af403a828700c501d60b480c90c06344a032c0230105018e09381b302c220e43e0804f021a02ea01dc3010d9623442d890630d6e07e401d82752a8d00ee1808074802b0c0446880151d4e5b94a57401580ca005400c803b1bc1005600d8065002a1b942d580630c8e008c03f83c30106013c0a4809e80ff05a406481c90176036400e82d1047244c2032c02300c60192033c30116664a547cf406580ca061c0b4801b00fe378408086e500cd01fe0c38169019202ec06c90fa80cb55c41e740638c8e007cb7282048077008c00a801f07860952011c02300ca018c0c3825f00fe019401d808501ae018c14a403b810a008c0328019007502160118065010a00641938154810b019403180230032)))) (q (q (ReplayFast.packedGroup 6 0x35e0178e6481ab00bc6ff40d3805e384a068c02f286503360178994819300bc77940c7982e001a062c02f15d9030e01788d8818300bc8b040bf805e59fa05ec02f2b2502ee01793c68173556400340b7a366001a059c509000d02b6280800681571b6c00340a98e02001a053c6c9000d0296363800681471bfc003409f805e305204dc02f14e502660178a7c812b00bc5774093805e245a048c02f183d023e0178a78811b00bc1b4408b805e0802044c02f13d5021601789a8810700bc4f74081805e30ca03ec02f05e901ee0178b5a80f300bc5624077805e273203ac02f16bd01c60178bb080df00bc61c406d805e30c2035c02f186901a60178c2a80cf1b640034065805e2b72031d19d000d016e01780f880b300bc1548d2c80af00bcb694055806a2a82027c0351469013600380052dc9011e017923e802700bc009404184ce028c64e402980520102021c02316361af40178007008e010c0268001008a080451f8af5164e272c0f084e10212019c2808d00808700bc0038047147e010c4e58045164e015459786410c76190c5888b3915aa008c0808177009d015600380a101562ce2027d3c51635011e00380430aae2c44023863d0c82063459c4047805e001c57a8045164e010c29789cb15b6155458d86bd03c208fc57380010df24672021c02f000e2bd40228b27139607840218b2f01422ce40238ad5069a3ca431f87c1009e06a458d835b09c2071a027c007005e2bd40228b27139607840218b2f01422ce40238ad51e521f0431f834d05ea03e451f82010a7a33ec54140478086011a026c02f008a2c9c51f853d04022bd44e581e115b62b9c1b495e719fe08fa021c02f15ea011459389cb03c22b6c35d804d1622008c1ad804f00aa010c11f967715cd01560178007009e01345888659139601145938023163613841ad8af503c228fc9f382010212015402b92bb1671015e01786bb1396078431d916900ce579a02ac007002a340436c902e809f001c0178045009a2c44011835b0d7616ec57a8b271396078456d8ad50c8608fc573954f167203e417a8f290f821c343728cfd01ba0802026c007008a2c9c02686ff08d62ce2026c02f000e2bd40228b270a76272c56d86bb03c2190411f8ae7233a0002025c3110029012627f8006808b56240034043800e190c31d8ad5182e2ce2020c0070082028465f804304d22c9a021c02f00c2000400c8b270c4200e450c4041805e3324030800100322c9c3108a1904b200e60288db6806f099c6d94035806a0d6c29b8036806b00d46508007000a00e4ac48261193900e600380a1195500d658d802f183e00e401a8c9d141a00dc372818a807300d464e800709fe00dc0178007183e2f246559555236600046538b9d17e100de00384ff0e0208441198598806b00d40178c1f03be0d3c58d820327fa183c34f87c1104a4e5201ac02f183e077c2bd8007005e2c6c6559555040228340308001003201444ca8d78806709640288d46806300f46aa402fa5e6001a015ce9f04a234f200bc25904d2287200ac0072aa6005400c8061002e368a00cc01900020da2013c9ef00370b645144015800e4bcc0038a63000e006c6ff80270142579c1a9801500a208941e282f5054e3594a2d86c707ba16a410683131626511a00ac027044a001c01380a10036579c17a8e13002a3662014c17504c2323a013c01b2bce392c013826900c236ac0288dfe804f554c003401d800223444c6401bab960d4c93b820f24c203d400088d1131a0d4c88d401784fa3f1a00ac2d32b89000600380150002006c18080192b122a1c030820101be001c3648a87004e008c00b92c51cba136200ac01d000e0054ac486c90002272c030830100322a1c00d80f711a2556474c8b390db207ec521827b0be200a4b558b290289007600386c9212e0c049174015800e0c04364909711a2457c67292008003006400a8959000200740ed82f4802b001c00080610602006484b801b01ee23446b28907002a00ac13f8d8e8057001c364827704de00bc6c54015800e0004030801901ee359418888d72b121b2400d890706022a1c84b88d1002a00a46ac89bb00560934127826f1b3e00be36c920122be3a642e292a10b5d00ae0038173005603b40d696070e9e1d4485f80d10eea043c08581e7006609740e78e99245d00a61808019210a222200ac0070002018400c80f71aca0c4446b95890d920c04543801b11a202bc05680b1018e564c521963f25860c7c36c815b02be0aac74c824909b21ab424596d11292410c3ec930901ca059401581b901da0c5c0894001800e1b2400383010002572c0cd80150142480200ac00706020004ac4806100322a1c00d80f7002a1364b0792c3240600a400e82f4805308046ac88d7120e20f412c80d1005200acb0387570ea21f5c01781fd045e06b40ec402f9b86092c7dd402ba50a3b2a014cec51eee3e540d69607059a1d440ec4015800e00641809589040203dc00a80ad149a59fc007402789ae1354b0780148003006c00c80f7062201840008069014d006e00383010d9248d401188d10036410c4a496ec8037001c00d83112b1201841808019150e03dc246810502b6080401380b108b201643468d6300e9009e00386c900520c0491a88d11a8a16c41f5401d8032011200dc007003203dc18088d12b96) (q (ReplayFast.packedGroup 6 0x24464e81e10026003c00a830101de02b409a401580460d6c07f807d0122033404692231aba3ecc68590211e7e019c31c8c752036022a009c0230002006403080cd1b3609f47da400f808a00cc0078225197e01b40218013001e005401f8033035e180c0f08097011600aa019c043007e0054009800f00b615ec180806900d600cc235810b011604746454069802a53fc02d857b0086004c00780692cee01bc0198117206e01ca037c023012217dc04f40698af6183c05f808b1e7600cc118807080b7010c009860f007e005400794ff008a33145e8806904620b647bb80c1011100fe0078015060203d2019c60f03c200ae0258e7c802b004c007808d00b6029c030802b008a01bc1128015021e00cc12b8261163d00ce0088fe11d3e3d6401f8075018a4d546d495d8802b008c00a803280df008c02d80a7008a0d6c0158061011a004c0078081008601446db80cd01ae39fc037408184b204441308b2080b70114011800f00b6024403484e10026010c112806d0c1e02b40258ea280ff183c037c22501b1016e009805b17ea00140118c9d0d7a0d6c0218bd10f6e5b8202dc02306b6004c0f0805b244600140218bf119420d1c101405b800a02b401184e10d7a07841ad8013008601bc5fc860f00b63d82037c2d9011a1b9c1a394fd040619fc06c8fe080b7004408b811318a900ae01184db008202a405540139672003c037802b060253fc077805b06a60cf4132801301a2012c81b812b06ea028439f8e80802700ac180805b06a60cf4a7f8b39002601ca02dc02b29fe2ce402d807300f3004c07d40738096235a02dd4ff0602016c032c0bd2069016e007833d007a09940689037000500ae59c808d01ba038c086806f0056011407c402b81ba023402d80450055016e0258e7280570784664400f80b601f4064802b001e33540158b39008a09a42fe80f7060253fc0778065001a0202032c02306b62ce403e8cc903c22e7c66d81cb002233f2015c045001e00ac03e804300da016c032402b80fa00ac007805b004601cc03c8ca080e7008c1ad8079197e2e5427081e10c7e0d34056807280f3010c032c60f019100ae011807d001e00040158045021e36f44e78c5d06b6010409180790e2a0254032834900fd01e6011835b00f202dc565400f801e0014070402b80c2006400080bb00560b4c06940e180c201f4021805b017503260258e948143012c727400f8192011407b800f06a62ce403e80a101160384025812a814323442f48e0e801f011406480f729fe2ce4076807d008e02f400780e10786028207bc08d01ba03b659c807d01c700ac01e804b206e39ca015c04b00563a3a064c0010032018459c805101920376ad7806e8193012c69e40c38456041205dc05104b23682049c0c9012502de56186a4811300040568088806f014401b40898c9a0c04077826d01ee20ec61b804b01ba294a03dc0d5019a1384078401582de005200fc01f002901d6186801480cf019c00a4035806a2922008c1ed002201140458075015a5c4a03ac015002204840f68067236e0f4400a8075002101de185801480eb019c03140118546004405280ab0152022c2d8821f018629b44d5401180460042039cd0f1a2253f202ec0a901161be409440118086038c04880a501560174054808b0186040c09680b7024a508c03a806f014a02ac05480470176022c16980730112138400880d91f6501ce00a82d3014a02ac05480470176183c7de8fb50616138406a80ef00e501d60929423008e02ec045807700f601d4270860f0022034c7f040e3814a02ac02e80a90116030c08180b706b607540718043170e0d3489887c1194232ac497860f2695038e05280ab00ba02a4045812d016e0494a11804706b6075408a834d01c50046a7f80110355038e02380bb0116010c07689db29fe06ac270801181c6004208ac0a5015602a40618103016e04dc08a86bd00b604bca7e4115822a13845cf863b0cfe046c7de41378d7a02dc6a7837d0f8204bc41c895d0c7e04da081c0150df202942d483c30772252418881032a5504de0df83c319a904be3728d111a1a138410380d4825b02dc05280ab0152011c045835b03aa327435e812d025e2f445c78d4f199218fca7e823f0dca081c5fa412f869a2e3a096c0a5015602a403440ff8122353cb67407387c601ca02ec0a5016e02ac02e807d0152011c000805b025a03fc1388fb4825b367c13e8fbc810b26d43df8084825739f49a28e6f2d0e0934735403b839a00ec046407f8c7601fa08fc10d023d01ce05384d509ae01cc0fc4129a3560392023c0bd008d040e08190868247024456c8adf02465b7a016c0351545009601680250631033e0678bc081ff03fc12e80cc805f00d454f4027805e009a004c02f001100ee017803a819f00bcaee40a1805e033a003c0a1000d049e01791c0824b00bcb094123805e2b22090c4fb000d03fe07f8006819700bc065411f805e4be2002c005000d025e0178096823700bc0e94119805e258a08bc02f1391044e0178a54821f00bcaf3410d805e2932085c02f111103f6017899a81f700bc4ac40f9805e582207bc02f0cc503d60178a9281e700bc4df40f1805e1882077c02f150d03b6017954a81d700bc4d340e9805e29d2072c02f1f190386017883c81bf00bca5140dd805e375206cc02f1c95) (ReplayFast.packedGroup 5 0x4a641dc97028017002c00189cb0542006c7da40158006272c18f9277002a5b92009c00313960354046831f00c200340094015814a29fc03040138006272c4f8808d000603544e58f8f1ee20a8411280ca801f008c5068083140e276c35e834d201d002e0418003801e041c001811f00860234a7f803b00ca011c4dd40038006003c00981090132010c007810700160c0403c800129fe03bc015927724c2056c107801d25de018c05680fd0041002e001800f0026042408380430016037406f8093008a03c401280e504c202b400a40258df2155c0318028802b008c03d8107002a02ac018802500a500c603f860f0c06036408180d6802b029406b86030382014a005c0450046000c00780130212041c005804109c2018c04d8015004b443c07e400b801e041c00a910f00c200f4005401580860054001800f0026042408b80310066023a00ac0430006003c0098109063e00d401f80988017018c05680fd01163d52001c043001e002c16c80330006041c01a8047004a004481b804d0c06005406b404d9b42036c028805d00c5005681b8077000203bc0568014808f00d400c808d017a011c093830101de00aa01ac01128b5009681b831e8007002c019800f020e00d4012808d00060b640268b8b249606842a8855701e211ac067404da21e01841228062804b00cc0078107060253fc0778024806b002c16c8033001e004c084810700ee00d400094ff01de26ec81a80af009a046201ac08d01be3cfc09f803d1b3500ce0278033001e01f410f9127044a047c009810900f2419406f8045111a003c09f80591b6d00ce007810700fa4b54832807905fa00c4a1d807f0705002e019803501ba002c018804f808a045a018c00f020e01f404692d520ca0bf4a1d8afb026604fc018400b81ba02340058003807e000c18f403f8046003c0839687214e011401f924b01ca04c4adb855700c641b201fc9f715f628b412881330061002e06e808d002240dc0054035801e041c000830129fe03bc03c8035206e02b40104035801e041c01994ff060203bc03c80259376443c81a819f015e02f40ad8119004a0074b724003807a000a015c0b30042443c0154033801e004c0848abe8027008c0098225012201141ad8c9d03c200b46558bc919421aec31d823f012e2fc2016c0230059004e0228012805740dc92c4015820e0052009c0a70025005609a814327f1004e011802b00fa03fc009800f020e005488780fd00c500ae0118091193a07841ad80ff00fa00d4027808b00aa33f467d863f29a900560118091193a078407f807d001e041c00a84db02864fe4055805d1ae9005601180ff00fa))) (q (ReplayFast.packedGroup 4 0x6e02180010036001c135801f0ca20004002802113d226e44f08ee30f4e276c0a68101018d008600c80610071007e00c800100c2036401c8a1e8037035402882670036039c05c80de8017002c32880050059007600180070025006e0118086802f008c4fc4005800a406a00ac00500c5004e01183d08023008c048400f804600ba006c0231945002e0118caa800b028c001c0230006272c005924b007649844f480d50dce0034002831f009601f402b8291008a0d6c08b819f1cc603ac4da808500be26ca002c0230006002c01d924b24c227a437380d51396443c030968b0f56067c7318005008a03ac4da808513660d6c02f400d801608549aa801f21d9002e005800d21da02d4106945b00ee0612006d45b041a065a005c0030016003403c80d4801b002c832800b00ae047c00189cb001a0a844f88f8e801b012c005807d04f2047c00189cb00220a440eb800d1d3e3b7c7ac891f24ba05f456b400d8016015c00189cb001a005a005c04b0026002c1a992772dca0d4c93b825b24c20004001822501960f0c3be800f02cd002e0098001001a000c4e5800b0542289400189cb013a009c7bb400b801603cc8ec80132c9a0c0400091190efa0f0c94c83b912be030a005c0130002000c4e5831f24c249dc81a80b1002a4c24005877d0786) (q (ReplayFast.packedGroup 2 0x1c00080b900250006008856d0032001c000806101ae043c00480d500a2004c05c80df002e04246a34005800a15b40014005803a002c002800f01720032002c001003a002c06b80030ca2001451280198086001c00c806100a200dc0108049011609a40748d7880170004005801b0222010c06e80211451) (ReplayFast.packedGroup 0 0x5400086770005000600280030106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38770 : (runProg 6 (evenMask 217) (s38770,get4 s38770 0) p38770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h76 h82 h84 h90 h91 h94 h98 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3727,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z807 u76 76),(R Z4854 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1838,(R (R Z5586 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2672,Z6929,Z2672,Z2672⟩⟩,⟨⟨Z271,(R Z3983 u76 76),Z271,Z271⟩,⟨(R Z1098 u18 18),Z4992,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5740,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u40 Z2897 40),Z7096,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4340 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5135 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u107 Z2276 107),Z6335,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3302 126),Z7323,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨Z1638,Z5272,Z1638,Z1638⟩,⟨(R u40 Z2463 40),(R Z6791 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3503,(R Z7594 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z897 82),(R Z4895 u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u117 Z1911 117),(R (R Z5631 u63 63) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2746 117),Z6973,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4044 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z5018,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R (R Z5778 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u57 Z2943 57),(R Z7156 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z493,(R (R Z4417 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5173 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z6718,Z2336,Z2336⟩,⟨Z3351,(R (R Z7360 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4732 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1674 1),(R (R Z5312 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2505 u104 104),(R Z6837 u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3547,(R Z7643 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z4923,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5661,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 Z2789 62),Z7024,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4132 u84 84) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5056 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2226 107),Z5844,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3020 57),Z7223,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,Z4492,Z559,Z559⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5210 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),Z6742,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,Z7440,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4761 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1749 98),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2585 u18 18) u34 34),Z6871,(R (R Z2585 u18 18) u34 34),(R (R Z2585 u18 18) u34 34)⟩,⟨Z3615,(R Z7734 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3866,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R Z1047 u53 53),Z4966,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u40 Z2035 40),Z5705,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2848 u53 53),(R Z7058 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,(R Z5109 u84 84),Z1207,Z1207⟩,⟨Z2255,Z6029,Z2255,Z2255⟩,⟨(R (R Z3121 u116 116) u122 122),Z7274,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z637,Z4582,Z637,Z637⟩,⟨(R Z1579 u63 63),Z5245,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6764,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3446,(R Z7484 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z777,(R (R (R (R Z4812 u63 63) u76 76) u91 91) u127 127),Z777,Z777⟩,⟨Z1797,Z5511,Z1797,Z1797⟩,⟨Z2655,(R Z6899 u116 116),Z2655,Z2655⟩,⟨Z3672,(R Z7792 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4863 u76 76),Z811,Z811⟩,⟨(R u98 Z1859 98),Z5596,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2676,Z6937,Z2676,Z2676⟩⟩,⟨⟨Z293,(R Z4002 u76 76),Z293,Z293⟩,⟨(R Z1102 u18 18),(R (R Z5001 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5745,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7104,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z453,(R Z4359 u91 91),Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5141 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,(R Z6495 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3306 126),(R Z7330 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z678,Z4700,Z678,Z678⟩,⟨Z1642,(R (R Z5291 u63 63) u127 127),Z1642,Z1642⟩,⟨(R Z2477 u64 64),Z6811,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3510,Z7599,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R Z4902 u63 63) u76 76) u127 127),Z917,Z917⟩,⟨(R u40 Z1928 40),Z5636,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2758 117),Z6986,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4055,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2177 98),Z5786,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z2948 57),Z7184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4422,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1447,(R Z5178 u84 84),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z6724,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z7381 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4738 u76 76),Z705,Z705⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R Z7688 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R Z969 u91 91),Z4927,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1993 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7037,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4144 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R Z5063 u84 84),Z1184,Z1184⟩,⟨(R u107 Z2233 107),(R (R Z5851 u63 63) u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7244,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4510 u63 63) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u62 Z1509 62),Z5222,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2382 126),Z6748,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,(R Z7446 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4766 u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2613,Z6884,Z2613,Z2613⟩,⟨Z3619,(R Z7750 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z4977,Z1054,Z1054⟩,⟨(R u40 Z2042 40),Z5711,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u117 Z2852 117),Z7067,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z386 u104 104),Z4215,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1217,(R Z5116 u84 84),Z1217,Z1217⟩,⟨Z2259,Z6051,Z2259,Z2259⟩,⟨(R u62 Z3181 62),(R Z7288 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z646,(R (R Z4645 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1601 u91 91) u127 127),Z5253,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6772,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3452,Z7572,Z3452,Z3452⟩⟩,⟨⟨Z782,(R (R (R Z4825 u63 63) u76 76) u127 127),Z782,Z782⟩,⟨(R u107 Z1808 107),Z5532,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,⟨Z3690,(R Z7828 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4883 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1894 u53 53),Z5603,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,Z6945,Z2680,Z2680⟩⟩,⟨⟨Z297,(R Z4022 u76 76),Z297,Z297⟩,⟨(R u82 Z1114 82),Z5006,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2128 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7122,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2319,Z6519,Z2319,Z2319⟩,⟨Z3322,Z7339,Z3322,Z3322⟩⟩,⟨⟨Z683,(R (R Z4708 u63 63) u127 127),Z683,Z683⟩,⟨Z1652,Z5300,Z1652,Z1652⟩,⟨Z2487,Z6822,Z2487,Z2487⟩,⟨Z3521,Z7615,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z4908 u84 84),Z926,Z926⟩,⟨(R u98 Z1957 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6997 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4076,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5040,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2217 107),(R (R Z5827 u63 63) u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4467 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1471,(R Z5184 u84 84),Z1471,Z1471⟩,⟨(R u62 Z2351 62),Z6731,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),(R Z4744 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6850,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,Z7698,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z989,(R (R Z4936 u63 63) u127 127),Z989,Z989⟩,⟨(R u71 Z2016 71),(R (R Z5692 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2812 126),(R Z7043 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4172 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R Z5070 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2237 107),(R (R Z5856 u63 63) u127 127),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4528,Z621,Z621⟩,⟨(R u62 Z1520 62),Z5233,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),Z6753,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R (R Z7451 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R Z4774 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2625,Z6889,Z2625,Z2625⟩,⟨Z3645,(R (R Z7764 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),Z4981,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 Z2052 40),(R (R Z5716 u63 63) u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u117 Z2863 117),(R Z7072 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4249 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R Z5122 u84 84),Z1228,Z1228⟩,⟨(R Z2264 u43 43),Z6077,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u62 Z3192 62),(R Z7297 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z651,Z4662,Z651,Z651⟩,⟨(R (R Z1605 u91 91) u127 127),Z5260,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u107 Z2432 107),(R Z6777 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z4838 u76 76),Z788,Z788⟩,⟨(R u40 Z1824 40),(R (R Z5550 u63 63) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2663 u116 116),Z6917,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3696,(R Z7849 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1900 117),Z5612,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2684,Z6965,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),Z5013,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨(R u57 Z2939 57),(R Z7130 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,Z4376,Z473,Z473⟩,⟨Z1360,(R Z5155 u84 84),Z1360,Z1360⟩,⟨Z2326,Z6713,Z2326,Z2326⟩,⟨Z3335,Z7350,Z3335,Z3335⟩⟩,⟨⟨Z691,(R (R Z4727 u63 63) u127 127),Z691,Z691⟩,⟨(R Z1656 u94 94),Z5305,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2501 u104 104),(R Z6829 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3531,(R Z7630 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z4916 u84 84),Z938,Z938⟩,⟨(R Z1974 u104 104),(R (R Z5651 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2772,(R Z7007 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z327 71),Z4112,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5049,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2222 107),(R (R Z5836 u63 63) u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7199,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z551,Z4484,Z551,Z551⟩,⟨Z1487,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1487,Z1487⟩,⟨(R u62 Z2360 62),Z6737,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z7420,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1741 98),(R Z5454 u91 91),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6863,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3610,(R Z7716 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z166,Z3861,Z166,Z166⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4959 u91 91),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u71 Z2022 71),(R (R Z5697 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2818 126),Z7050,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4184 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1200,(R (R Z5092 u84 84) u91 91),Z1200,Z1200⟩,⟨(R u107 Z2241 107),Z5866,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3116,Z7259,Z3116,Z3116⟩⟩,⟨⟨Z629,(R (R Z4552 u63 63) u127 127),Z629,Z629⟩,⟨Z1558,Z5237,Z1558,Z1558⟩,⟨Z2396,Z6758,Z2396,Z2396⟩,⟨Z3439,(R Z7459 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z765,(R Z4782 u76 76),Z765,Z765⟩,⟨(R Z1790 u43 43),(R (R (R Z5507 u63 63) u91 91) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2635,Z6894,Z2635,Z2635⟩,⟨Z3661,Z7776,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z267,(R (R Z3971 u63 63) u127 127),Z267,Z267⟩,⟨Z1076,Z4988,Z1076,Z1076⟩,⟨(R u40 Z2056 40),Z5729,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2884 40),Z7078,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4316 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R Z5128 u84 84),Z1232,Z1232⟩,⟨(R u107 Z2270 107),Z6099,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3202 126),Z7303,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z656,Z4676,Z656,Z656⟩,⟨(R (R Z1629 u28 28) u64 64),Z5266,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2451 u127 127),Z6784,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R Z7588 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z800,(R Z4847 u76 76),Z800,Z800⟩,⟨Z1828,(R (R Z5576 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2668,Z6923,Z2668,Z2668⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z4856 u76 76),Z808,Z808⟩,⟨(R u98 Z1846 98),Z5588,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2673,Z6933,Z2673,Z2673⟩⟩,⟨⟨Z287,(R (R Z3990 u76 76) u91 91),Z287,Z287⟩,⟨(R Z1099 u18 18),Z4995,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2115 121),Z5741,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2900 u64 64),(R Z7097 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4343 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5136 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2279,Z6405,Z2279,Z2279⟩,⟨(R u126 Z3303 126),Z7325,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z675,(R (R Z4689 u63 63) u127 127),Z675,Z675⟩,⟨Z1639,Z5274,Z1639,Z1639⟩,⟨(R u40 Z2465 40),Z6806,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3505,(R (R Z7595 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z4896 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u117 Z1914 117),Z5632,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2171 98),Z5780,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z2945 57),(R Z7168 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R (R Z4418 u63 63) u127 127),Z499,Z499⟩,⟨(R Z1366 u28 28),(R Z5175 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2339,Z6719,Z2339,Z2339⟩,⟨Z3352,Z7364,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4733 u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5418 u91 91),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2506 u104 104),(R Z6839 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3550,(R Z7648 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z4924,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5662 u63 63) u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u62 Z2790 62),Z7026,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4136 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5059 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2228 107),Z5845,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3022 57),Z7224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4496,Z561,Z561⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5211 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z6744,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z7442 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4762 u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1750 98),(R Z5465 u91 91),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2586 u18 18) u34 34),(R Z6872 u116 116),(R (R Z2586 u18 18) u34 34),(R (R Z2586 u18 18) u34 34)⟩,⟨Z3616,(R Z7737 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z3868,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R Z1049 u53 53),Z4967,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u40 Z2036 40),(R (R Z5706 u63 63) u127 127),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2849 u53 53) u63 63),Z7059,(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4200,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1208,(R Z5112 u84 84),Z1208,Z1208⟩,⟨Z2256,Z6031,Z2256,Z2256⟩,⟨(R (R Z3123 u116 116) u122 122),Z7275,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z638,(R (R Z4586 u63 63) u127 127),Z638,Z638⟩,⟨Z1581,(R (R Z5246 u63 63) u127 127),Z1581,Z1581⟩,⟨(R Z2423 u43 43),Z6766,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,(R Z7488 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z778,(R Z4813 u76 76),Z778,Z778⟩,⟨(R u107 Z1799 107),Z5519,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2656,Z6900,Z2656,Z2656⟩,⟨Z3675,Z7820,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z4865 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5597 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2677,Z6939,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u66 66),(R Z4006 u76 76),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u82 Z1103 82),Z5002,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5746 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z2926 u116 116),(R Z7105 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4360 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5143 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2294 u76 76),Z6497,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3315 u127 127),Z7332,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1649,Z5295,Z1649,Z1649⟩,⟨Z2481,Z6814,Z2481,Z2481⟩,⟨Z3512,Z7601,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R (R (R Z4903 u63 63) u76 76) u127 127),Z919,Z919⟩,⟨(R Z1949 u34 34),(R (R Z5637 u63 63) u127 127),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u117 Z2761 117),Z6989,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4062 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u98 Z2180 98),(R (R Z5787 u63 63) u127 127),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u121 Z2955 121),Z7185,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4440,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,(R Z5180 u84 84),Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z6725,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,(R Z7393 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4739 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5431 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R Z7693 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,⟨Z976,Z4931,Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7038,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4151 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R Z5066 u84 84),Z1187,Z1187⟩,⟨(R u107 Z2234 107),(R (R Z5852 u63 63) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7246 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,(R (R Z4511 u63 63) u127 127),Z599,Z599⟩,⟨(R u62 Z1510 62),Z5224,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),Z6749,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7447 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2619,Z6885,Z2619,Z2619⟩,⟨Z3620,(R (R Z7752 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z4978 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u40 Z2044 40),Z5712,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u117 Z2854 117),Z7069,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z387,Z4223,Z387,Z387⟩,⟨Z1222,(R Z5117 u84 84),Z1222,Z1222⟩,⟨Z2260,Z6055,Z2260,Z2260⟩,⟨(R u62 Z3182 62),(R Z7292 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z647,(R (R Z4646 u63 63) u127 127),Z647,Z647⟩,⟨(R (R Z1602 u91 91) u127 127),Z5256,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u107 Z2428 107),Z6773,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3454,Z7575,Z3454,Z3454⟩⟩,⟨⟨Z783,(R Z4832 u76 76),Z783,Z783⟩,⟨Z1814,(R (R Z5541 u63 63) u127 127),Z1814,Z1814⟩,⟨(R Z2660 u116 116),(R Z6907 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z7830 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4884 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1895 u53 53),Z5605,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2681,Z6960,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u66 66),(R Z4023 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1115 82),Z5007,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R (R Z2930 u104 104) u116 116),Z7124,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5151 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2320,(R Z6527 u116 116),Z2320,Z2320⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩,⟨⟨Z685,Z4722,Z685,Z685⟩,⟨(R Z1653 u94 94),Z5301,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2490,Z6823,Z2490,Z2490⟩,⟨Z3524,(R Z7616 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z4909 u84 84),Z928,Z928⟩,⟨Z1959,Z5644,Z1959,Z1959⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6999 u28 28) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4098,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R Z5041 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2219 107),Z5829,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R (R Z4468 u63 63) u127 127),Z547,Z547⟩,⟨Z1472,(R Z5185 u84 84),Z1472,Z1472⟩,⟨(R u62 Z2354 62),Z6732,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z7414,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5443 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3594,Z7701,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,⟨(R (R Z992 u18 18) u28 28),(R Z4952 u91 91),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2813 126),Z7044,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4177 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,(R Z5071 u84 84),Z1195,Z1195⟩,⟨(R u107 Z2238 107),Z5860,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z625,Z4542,Z625,Z625⟩,⟨Z1553,(R (R Z5234 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6754 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7452 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z754,(R Z4777 u76 76),Z754,Z754⟩,⟨Z1765,(R Z5496 u91 91),Z1765,Z1765⟩,⟨Z2630,Z6890,Z2630,Z2630⟩,⟨Z3647,(R Z7765 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1064 117),Z4984,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z2053 40),Z5725,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u117 Z2864 117),Z7073,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4250 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R Z5125 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2266 u43 43),Z6079,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u62 Z3193 62),Z7298,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z652,Z4667,Z652,Z652⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z6780,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3470,Z7581,Z3470,Z3470⟩⟩,⟨⟨Z794,(R Z4842 u76 76),Z794,Z794⟩,⟨(R u40 Z1825 40),(R (R Z5565 u63 63) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2664 u116 116),Z6919,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3707,(R Z7851 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4889 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5614,Z1902,Z1902⟩,⟨Z2685,(R Z6969 u116 116),Z2685,Z2685⟩⟩,⟨⟨(R u7 Z308 7),(R Z4038 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R Z2161 u34 34),Z5771,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z2940 57),(R Z7133 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4384,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1362 u28 28),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2330,Z6714,Z2330,Z2330⟩,⟨Z3337,(R Z7351 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z693,(R (R Z4728 u63 63) u127 127),Z693,Z693⟩,⟨(R Z1658 u94 94),(R (R Z5306 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2502 u104 104),Z6830,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3534,Z7631,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z4918 u84 84),Z940,Z940⟩,⟨Z1977,(R (R Z5652 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2783 62),Z7016,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4114,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2223 107),(R (R Z5837 u63 63) u127 127),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7200 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z553,Z4485,Z553,Z553⟩,⟨Z1490,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1490,Z1490⟩,⟨(R u62 Z2362 62),(R Z6738 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z7421 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4751 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1743 98),(R Z5456 u91 91),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2560,Z6865,Z2560,Z2560⟩,⟨Z3611,(R Z7721 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3862,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1023,(R Z4961 u91 91),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5699,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,(R Z7051 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1203,(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),Z1203,Z1203⟩,⟨Z2242,(R (R Z5867 u63 63) u127 127),Z2242,Z2242⟩,⟨(R (R Z3118 u116 116) u122 122),Z7261,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z631,Z4566,Z631,Z631⟩,⟨Z1559,Z5241,Z1559,Z1559⟩,⟨Z2401,Z6760,Z2401,Z2401⟩,⟨Z3441,Z7470,Z3441,Z3441⟩⟩,⟨⟨Z770,(R (R (R Z4783 u63 63) u76 76) u127 127),Z770,Z770⟩,⟨(R Z1791 u43 43),(R (R (R Z5508 u63 63) u91 91) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2637,Z6895,Z2637,Z2637⟩,⟨Z3663,Z7778,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z268,(R Z3974 u76 76),Z268,Z268⟩,⟨Z1079,Z4989,Z1079,Z1079⟩,⟨Z2083,(R (R Z5731 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2885,Z7079,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z424 65),(R Z4324 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R Z5131 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2271 107),Z6305,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3207 126),(R Z7305 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4682,Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5267 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z804,(R (R (R Z4848 u63 63) u76 76) u127 127),Z804,Z804⟩,⟨(R u40 Z1835 40),Z5578,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2669,Z6925,Z2669,Z2669⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z4857 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1848 98),Z5591,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2674,Z6934,Z2674,Z2674⟩⟩,⟨⟨Z288,(R Z3997 u76 76),Z288,Z288⟩,⟨Z1100,Z4997,Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R (R Z5742 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2908,Z7098,Z2908,Z2908⟩⟩,⟨⟨Z436,(R Z4348 u91 91),Z436,Z436⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2280,(R Z6443 u116 116),Z2280,Z2280⟩,⟨(R u126 Z3304 126),Z7326,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z676,(R (R Z4691 u63 63) u127 127),Z676,Z676⟩,⟨Z1640,Z5275,Z1640,Z1640⟩,⟨(R u40 Z2469 40),(R Z6808 u28 28),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3506,(R Z7596 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1919,Z5633,Z1919,Z1919⟩,⟨(R u117 Z2755 117),Z6978,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2173 98),Z5781,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u57 Z2946 57),Z7173,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,(R (R Z4419 u63 63) u127 127),Z514,Z514⟩,⟨(R u90 Z1433 90),(R Z5176 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2342 u125 125),Z6720,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z7366,Z3353,Z3353⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4736 u76 76) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5421 u91 91),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2507,(R Z6841 u28 28),Z2507,Z2507⟩,⟨Z3572,(R (R Z7650 u28 28) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z4925,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z5667,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),(R Z7032 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4140 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5060 u84 84),Z1182,Z1182⟩,⟨(R u107 Z2230 107),(R (R Z5846 u63 63) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3033 57),(R Z7225 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z4502,Z564,Z564⟩,⟨(R Z1499 u125 125),(R Z5220 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),Z6745,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,Z7443,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4763 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1752 98),(R Z5468 u91 91),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u98 (R u82 Z2596 82) 98),(R Z6879 u116 116),(R u98 (R u82 Z2596 82) 98),(R u98 (R u82 Z2596 82) 98)⟩,⟨Z3617,(R Z7738 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1051,Z4972,Z1051,Z1051⟩,⟨(R u40 Z2038 40),(R (R Z5707 u63 63) u127 127),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2850 u63 63),Z7061,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R Z5113 u84 84),Z1210,Z1210⟩,⟨Z2257,Z6039,Z2257,Z2257⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,(R (R Z4587 u63 63) u127 127),Z641,Z641⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R Z2425 u63 63),Z6767,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3449,(R Z7568 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z779,(R Z4816 u76 76),Z779,Z779⟩,⟨(R u107 Z1802 107),(R (R Z5520 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2657,Z6901,Z2657,Z2657⟩,⟨Z3677,(R Z7821 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1871,Z5598,Z1871,Z1871⟩,⟨Z2678,Z6940,Z2678,Z2678⟩⟩,⟨⟨(R Z295 u66 66),(R Z4010 u76 76),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1105,Z5004,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5750,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7112,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z462,(R Z4364 u91 91),Z462,Z462⟩,⟨(R u90 Z1317 90),(R Z5145 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,Z6499,Z2295,Z2295⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,(R (R Z4706 u63 63) u127 127),Z680,Z680⟩,⟨Z1650,Z5296,Z1650,Z1650⟩,⟨Z2484,Z6815,Z2484,Z2484⟩,⟨Z3515,Z7602,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R Z4904 u84 84),Z922,Z922⟩,⟨(R u98 Z1955 98),Z5638,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u117 Z2764 117),(R Z6990 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4068,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u122 122),(R (R Z5788 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2956 121),(R Z7186 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4459,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1469,(R Z5181 u84 84),Z1469,Z1469⟩,⟨(R Z2347 u125 125),Z6728,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7396,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R Z5432 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6847 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z7694 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,⟨Z977,Z4932,Z977,Z977⟩,⟨(R u7 Z1996 7),Z5688,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7040,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1189,(R Z5067 u84 84),Z1189,Z1189⟩,⟨(R u107 Z2235 107),Z5854,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z609,(R (R Z4512 u63 63) u127 127),Z609,Z609⟩,⟨(R u62 Z1515 62),Z5225,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),Z6751,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7449 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z4771 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5489 u91 91),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2620,Z6886,Z2620,Z2620⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),Z4979,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u40 Z2047 40),Z5714,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u117 Z2855 117),Z7070,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5120 u84 84),Z1223,Z1223⟩,⟨Z2261,Z6067,Z2261,Z2261⟩,⟨(R u62 Z3183 62),Z7294,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z649,(R (R Z4647 u63 63) u127 127),Z649,Z649⟩,⟨(R Z1603 u127 127),(R (R Z5257 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2429,Z6775,Z2429,Z2429⟩,⟨Z3456,(R Z7576 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z784,(R Z4835 u76 76),Z784,Z784⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3692,Z7831,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4886 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R (R Z5607 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2682,(R Z6961 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z302 7),(R Z4026 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,Z5009,Z1118,Z1118⟩,⟨Z2149,(R (R Z5767 u63 63) u127 127),Z2149,Z2149⟩,⟨(R u57 Z2933 57),(R Z7126 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1353,(R Z5152 u84 84),Z1353,Z1353⟩,⟨Z2323,(R Z6533 u28 28),Z2323,Z2323⟩,⟨Z3328,(R Z7341 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z687,Z4724,Z687,Z687⟩,⟨(R Z1654 u94 94),(R (R Z5302 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2493,Z6826,Z2493,Z2493⟩,⟨Z3528,(R Z7621 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z4911 u84 84),Z932,Z932⟩,⟨(R u98 Z1968 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7003,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4100,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2220 107),Z5830,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z2963 121),Z7193,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4472,Z548,Z548⟩,⟨Z1484,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z6733,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1739 98),(R Z5452 u91 91),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2548 121),Z6853,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7703 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3859,Z163,Z163⟩,⟨(R (R Z994 u18 18) u28 28),(R Z4953 u91 91),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u71 Z2019 71),Z5695,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2815 126),Z7047,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4179 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1197,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1197,Z1197⟩,⟨(R u107 Z2239 107),(R (R Z5861 u63 63) u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7256 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R (R Z4550 u63 63) u127 127),Z626,Z626⟩,⟨Z1554,Z5235,Z1554,Z1554⟩,⟨(R u126 Z2393 126),Z6755,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7457,Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4778 u76 76),Z758,Z758⟩,⟨(R Z1787 u43 43),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩,⟨Z3649,(R (R Z7766 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3895 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1067 117),Z4985,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z2054 40),Z5726,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R Z2876 u127 127),Z7075,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4251 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u84 84),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2267 u43 43),Z6087,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7300,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4670 u63 63) u127 127),Z653,Z653⟩,⟨Z1614,Z5263,Z1614,Z1614⟩,⟨(R u107 Z2438 107),Z6782,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,Z7584,Z3471,Z3471⟩⟩,⟨⟨Z798,(R Z4844 u76 76),Z798,Z798⟩,⟨Z1826,(R (R Z5571 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z3708,(R Z7852 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4891 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),Z5615,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2686,Z6971,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z309 7),(R Z4039 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u34 34),(R (R Z5773 u63 63) u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z2941 57),Z7141,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4392,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1363 u28 28),(R (R (R Z5171 u63 63) u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z6715,Z2332,Z2332⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z696,(R (R Z4730 u63 63) u127 127),Z696,Z696⟩,⟨Z1659,Z5310,Z1659,Z1659⟩,⟨Z2503,Z6832,Z2503,Z2503⟩,⟨Z3545,Z7636,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z4919 u84 84),Z942,Z942⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5653,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2786 62),(R Z7020 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4118 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5054,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2224 107),Z5838,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7216,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z555,Z4486,Z555,Z555⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5208 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z6739,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,(R Z7434 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4755 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1744 98),(R Z5457 u91 91),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2582 u18 18),Z6866,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3613,(R Z7728 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3863,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1044,(R Z4964 u91 91),Z1044,Z1044⟩,⟨(R Z2024 u104 104),Z5700,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2832,Z7055,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R Z5102 u84 84),Z1205,Z1205⟩,⟨Z2253,(R (R Z5868 u63 63) u127 127),Z2253,Z2253⟩,⟨(R (R Z3119 u116 116) u122 122),Z7262,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z632,Z4568,Z632,Z632⟩,⟨Z1564,Z5242,Z1564,Z1564⟩,⟨Z2403,Z6761,Z2403,Z2403⟩,⟨Z3443,(R Z7472 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z771,(R (R Z4801 u76 76) u91 91),Z771,Z771⟩,⟨Z1794,Z5509,Z1794,Z1794⟩,⟨Z2651,Z6897,Z2651,Z2651⟩,⟨Z3665,(R Z7780 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z269,(R (R Z3978 u76 76) u84 84),Z269,Z269⟩,⟨Z1090,(R (R Z4990 u63 63) u127 127),Z1090,Z1090⟩,⟨(R u57 Z2089 57),Z5736,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u40 Z2888 40),(R Z7080 u116 116),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4327 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1234 u84 84),(R Z5132 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2273 107),Z6307,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7320,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z663,Z4684,Z663,Z663⟩,⟨(R (R Z1632 u28 28) u64 64),Z5270,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u40 Z2459 40),Z6789,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z805 u76 76),(R Z4852 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u40 Z1836 40),(R (R Z5580 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2670,Z6926,Z2670,Z2670⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1853,Z5593,Z1853,Z1853⟩,⟨Z2675,(R Z6936 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z289,(R Z3999 u76 76),Z289,Z289⟩,⟨(R Z1101 u18 18),Z5000,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2119 121),Z5744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2913,Z7103,Z2913,Z2913⟩⟩,⟨⟨Z440,(R Z4352 u91 91),Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5138 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,(R Z6493 u28 28),Z2282,Z2282⟩,⟨(R u126 Z3305 126),Z7329,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z677,Z4698,Z677,Z677⟩,⟨Z1641,(R (R Z5276 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u40 Z2472 40),Z6809,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3509,Z7598,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R Z4901 u76 76),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,⟨Z1924,Z5635,Z1924,Z1924⟩,⟨(R u117 Z2757 117),Z6979,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4052 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,(R (R Z5782 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2947 57),Z7179,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4420 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2344 u125 125),Z6722,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z7367,Z3355,Z3355⟩⟩,⟨⟨(R Z704 u94 94),(R Z4737 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5429 u91 91),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u57 Z2509 57),(R Z6844 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7667,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z4926,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z5670,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7035,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z334,(R Z4142 u84 84),Z334,Z334⟩,⟨Z1183,(R Z5061 u84 84),Z1183,Z1183⟩,⟨(R u107 Z2232 107),Z5850,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3046 121),Z7239,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4506,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 Z1504 62),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2380 126),(R Z6746 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7444 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4765 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1755 98),(R Z5471 u91 91),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u98 (R u82 Z2605 82) 98),(R Z6881 u116 116),(R u98 (R u82 Z2605 82) 98),(R u98 (R u82 Z2605 82) 98)⟩,⟨Z3618,(R (R Z7739 u28 28) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z4973,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u40 Z2041 40),Z5710,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7064,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4211,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R (R (R Z5114 u63 63) u84 84) u127 127),Z1212,Z1212⟩,⟨Z2258,Z6043,Z2258,Z2258⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7281 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z4624,Z644,Z644⟩,⟨(R Z1600 u91 91),Z5251,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6770,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3451,Z7569,Z3451,Z3451⟩⟩,⟨⟨Z780,(R Z4819 u76 76),Z780,Z780⟩,⟨(R u107 Z1805 107),(R (R Z5531 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,Z6902,Z2658,Z2658⟩,⟨Z3689,Z7822,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨Z2679,Z6942,Z2679,Z2679⟩⟩,⟨⟨(R Z296 u66 66),(R Z4021 u76 76),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1108 82),Z5005,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2126 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u104 104),Z7119,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z463 u26 26),(R (R (R Z4365 u63 63) u91 91) u127 127),(R Z463 u26 26),(R Z463 u26 26)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5146 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2310,Z6517,Z2310,Z2310⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨Z682,(R (R Z4707 u63 63) u127 127),Z682,Z682⟩,⟨Z1651,(R (R Z5297 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2486,(R Z6816 u116 116),Z2486,Z2486⟩,⟨Z3519,(R Z7603 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3784,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z924,(R Z4907 u84 84),Z924,Z924⟩,⟨(R u98 Z1956 98),Z5640,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6992 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5039,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),(R (R Z5822 u63 63) u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2957 121),Z7189,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4466 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1470,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1470,Z1470⟩,⟨Z2348,(R Z6729 u116 116),Z2348,Z2348⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5438 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6849,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,(R (R Z7695 u28 28) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,⟨Z980,Z4935,Z980,Z980⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z7042,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4168 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1191,(R Z5068 u84 84),Z1191,Z1191⟩,⟨(R u107 Z2236 107),Z5855,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3092 u64 64),(R Z7250 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z620,Z4524,Z620,Z620⟩,⟨(R u62 Z1516 62),Z5229,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2388 126),Z6752,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7450 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R Z4773 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z5492 u91 91),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,⟨Z3644,(R Z7755 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,Z4980,Z1060,Z1060⟩,⟨(R u40 Z2048 40),Z5715,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2858,Z7071,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),Z4243,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z5121 u84 84),Z1224,Z1224⟩,⟨Z2262,Z6075,Z2262,Z2262⟩,⟨(R u62 Z3191 62),Z7295,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z650,(R (R Z4648 u63 63) u127 127),Z650,Z650⟩,⟨(R (R Z1604 u91 91) u127 127),Z5258,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2431,Z6776,Z2431,Z2431⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z787,(R (R (R Z4837 u63 63) u76 76) u127 127),Z787,Z787⟩,⟨(R u40 Z1823 40),Z5548,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2662 u116 116),(R Z6915 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3694,(R Z7838 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4887 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5610,Z1899,Z1899⟩,⟨Z2683,Z6962,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z304 7),(R Z4028 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1121 82),(R (R Z5011 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2157 u34 34),Z5768,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u57 Z2938 57),(R Z7128 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4372,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1358,(R Z5154 u84 84),Z1358,Z1358⟩,⟨Z2325,(R Z6695 u116 116),Z2325,Z2325⟩,⟨Z3333,Z7342,Z3333,Z3333⟩⟩,⟨⟨Z689,(R (R Z4726 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1655 u94 94),Z5304,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2499,(R Z6827 u116 116),Z2499,Z2499⟩,⟨Z3530,(R Z7628 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z935,(R Z4914 u84 84),Z935,Z935⟩,⟨(R u98 Z1969 98),Z5650,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7005,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4104,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5048,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2221 107),(R (R Z5831 u63 63) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7198,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z550,Z4474,Z550,Z550⟩,⟨Z1485,(R Z5190 u84 84),Z1485,Z1485⟩,⟨(R u62 Z2358 62),Z6735,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,Z7419,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),(R Z4749 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1740 98),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6854 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3609,Z7712,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z164,Z3860,Z164,Z164⟩,⟨(R Z995 u28 28),(R Z4955 u91 91),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2021 71),Z5696,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2816 126),Z7049,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4180 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,(R (R Z5089 u84 84) u91 91),Z1199,Z1199⟩,⟨(R u107 Z2240 107),(R (R Z5862 u63 63) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3107,Z7258,Z3107,Z3107⟩⟩,⟨⟨Z628,(R (R Z4551 u63 63) u127 127),Z628,Z628⟩,⟨Z1555,Z5236,Z1555,Z1555⟩,⟨(R u126 Z2394 126),Z6757,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7458,Z3430,Z3430⟩⟩,⟨⟨Z762,(R Z4781 u76 76),Z762,Z762⟩,⟨Z1788,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1788,Z1788⟩,⟨Z2633,Z6892,Z2633,Z2633⟩,⟨Z3651,(R (R Z7768 u28 28) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,(R Z3915 u91 91),Z247,Z247⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨(R u40 Z2055 40),Z5727,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2878,Z7076,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4252 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R Z5127 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2269 107),(R Z6095 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),Z7301,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R (R Z4671 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1628 u28 28) u64 64),Z5265,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6783 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,(R Z7586 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z799,(R Z4846 u76 76),Z799,Z799⟩,⟨Z1827,Z5574,Z1827,Z1827⟩,⟨Z2667,(R Z6922 u28 28),Z2667,Z2667⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u117 Z1905 117),(R (R Z5616 u63 63) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2689,(R Z6972 u28 28),Z2689,Z2689⟩⟩,⟨⟨(R u7 Z310 7),(R Z4042 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2164 98),Z5777,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z2942 57),(R Z7143 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z4412,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨(R Z1364 u28 28),(R Z5172 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6716,Z2334,Z2334⟩,⟨Z3341,(R Z7358 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4731 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5311 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u104 104),Z6835,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3546,(R Z7641 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R (R Z4920 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5658,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 Z2787 62),Z7023,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4119 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5055 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2225 107),(R (R Z5842 u63 63) u127 127),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5209 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z6741,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z7435,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4756 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1746 98),(R Z5462 u91 91),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2584 u18 18) u34 34),(R Z6867 u116 116),(R (R Z2584 u18 18) u34 34),(R (R Z2584 u18 18) u34 34)⟩,⟨Z3614,Z7729,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3864,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1046 u53 53),(R (R (R Z4965 u63 63) u91 91) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u40 Z2032 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R Z2847 u53 53) u63 63),Z7056,(R (R Z2847 u53 53) u63 63),(R (R Z2847 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1206,(R Z5105 u84 84),Z1206,Z1206⟩,⟨Z2254,(R (R Z5872 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3120 u122 122),(R Z7263 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z635,Z4570,Z635,Z635⟩,⟨Z1574,Z5244,Z1574,Z1574⟩,⟨Z2405,(R Z6762 u116 116),Z2405,Z2405⟩,⟨Z3445,(R Z7477 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z774,(R (R Z4810 u76 76) u91 91),Z774,Z774⟩,⟨(R u107 Z1796 107),Z5510,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩,⟨Z3670,Z7791,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z270,(R (R Z3979 u76 76) u84 84),Z270,Z270⟩,⟨(R Z1097 u18 18),Z4991,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2091 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u40 Z2890 40),Z7081,(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4330 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5133 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2274 107),Z6313,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3301 126),(R Z7322 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z664,Z4686,Z664,Z664⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨Z2461,Z6790,Z2461,Z2461⟩,⟨Z3501,(R Z7593 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z806 u76 76),(R Z4853 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u40 Z1837 40),(R (R Z5585 u63 63) u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,Z6928,Z2671,Z2671⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38770 ok38770)
