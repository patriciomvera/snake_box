import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s29932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998268757737479) (lf 90117) (lf 90117)) (node (lf 4362477585) (lf 7822338321638029361206) (lf 4362477585) (lf 4362477585)) (node (lf 123159329734856) (lf 1130525561656688652) (lf 123159329734856) (lf 123159329734856)) (node (lf 974903) (lf 8781559997477323096102) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 105560632983576) (lf 647199) (lf 647199)) (node (lf 4094009373) (lf 1035930176393625658) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930377) (lf 1130517867088445482) (lf 136904298930377) (lf 136904298930377)) (lf 3260687)) (node (node (lf 51129505521677) (lf 8412580074508629049372) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840344261) (lf 1008916274808094792) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 6125039683181291503624) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162443)) (node (node (lf 127005875298467) (lf 8412616112101741101100) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 125351842578522) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164705535475786) (lf 7969849200743446724620) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359103))) (node (node (node (lf 872488965) (lf 1035951066443415563) (lf 872488965) (lf 872488965)) (node (lf 12550824083) (lf 1008906379203444790) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262711230532) (lf 1130493676758532122) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2056379) (lf 891820490707484740) (lf 2056379) (lf 2056379))) (node (node (lf 1237139) (lf 112157702848536) (lf 1237139) (lf 1237139)) (node (lf 1441187619047604256) (lf 8265060184905422045248) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321693) (lf 104465953628222) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 954875278302806092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307497681061) (lf 7969741112153366380552) (lf 130307497681061) (lf 130307497681061)) (lf 3342681)) (node (node (lf 10994736873683535806474) (lf 954857686519414828) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 1035953266137808996) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 828753601236353050) (lf 15906676941) (lf 15906676941)) (lf 136347495104523))) (node (node (node (lf 188423) (lf 85767946993688) (lf 188423) (lf 188423)) (node (lf 135802505339063) (lf 8412580091001303466042) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966907031) (lf 1130500274231050272) (lf 14966907031) (lf 14966907031)) (node (lf 210014640652382) (lf 7969885260326791331908) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 30238247673875) (lf 123152819290136) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033746499) (lf 8412724209487914467392) (lf 5033746499) (lf 5033746499)) (node (lf 6376087583) (lf 1130517868833275972) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 87046201075363972785569808) (lf 9150611967044938924060) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964745) (lf 1035940071998275660) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846534) (lf 1071957875511640072) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424613)) (node (node (lf 90673421238059478307651596) (lf 1035922479409578028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 138003608412254) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 855785095008075808) (lf 62129856716849) (lf 62129856716849)) (lf 837764092583575563))) (node (node (node (lf 614411) (lf 900819985864507416) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 8412670162993851039802) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1130500274633703462) (lf 66526963769417) (lf 66526963769417)) (lf 3514795)) (node (node (lf 50031738724379) (lf 774704905331245084) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 8412634141893413404744) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345490649) (lf 1130534362850115672) (lf 141302345490649) (lf 141302345490649)) (lf 3277119)) (node (node (lf 15235080355) (lf 837764094731173932) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1026937270387376212) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121098341) (lf 7010456379322219577356) (lf 8121098341) (lf 8121098341)) (lf 3424627)) (node (node (lf 1450155) (lf 7379562420672666271798) (lf 1450155) (lf 1450155)) (node (lf 7449731143) (lf 1130522262853320712) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7969849213937586257956) (lf 2023635) (lf 2023635)) (lf 102260621656075)))) (node (node (node (node (lf 286739) (lf 1035940071326973963) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 8265096208204882935862) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 1130494776001740822) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1071957877793341482) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1008916274136809496) (lf 3288473613) (lf 3288473613)) (node (lf 4362592311) (lf 1116994970223247418) (lf 4362592311) (lf 4362592311)) (node (lf 50033349713947) (lf 101166881873968) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 10478164998020038606860) (lf 9150449837458353291292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377247941) (lf 1026930673317609544) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7674566185375712411656) (lf 7181492323) (lf 7181492323)) (lf 3539277)) (node (node (lf 2617548809) (lf 9150485875051465343020) (lf 2617548809) (lf 2617548809)) (node (lf 13691871426) (lf 1117019159478976602) (lf 13691871426) (lf 13691871426)) (node (lf 13355938164155175485482) (lf 7010456384819777716246) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473791))) (node (node (node (lf 4630618117) (lf 1035953265466703883) (lf 4630618117) (lf 4630618117)) (node (lf 1515685) (lf 9150611981338590085174) (lf 1515685) (lf 1515685)) (node (lf 990910679573217476) (lf 138001058578458) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1711431637323710524) (lf 936857586492899398) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10403111059) (lf 1035944469373550616) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744825) (lf 954868680159297600) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 1130511271360757822) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 1026932871938129996) (lf 15503794375) (lf 15503794375)) (node (lf 129757741858980) (lf 7010555456314998652936) (lf 129757741858980) (lf 129757741858980)) (lf 3473755)) (node (node (lf 12550774955) (lf 1035922479141044268) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 1117018059967430756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 8781415875692177211418) (lf 1957999) (lf 1957999)) (lf 864776894657298439))) (node (node (node (lf 1677860873) (lf 85769423388696) (lf 1677860873) (lf 1677860873)) (node (lf 9076653869361651925142) (lf 9150449853951027707962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878626533526) (lf 1130517866417356832) (lf 999917878626533526) (lf 999917878626533526)) (lf 17249018081)) (node (node (lf 10256632915856606773254) (lf 125351842578456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051105) (lf 1130514570432561222) (lf 53332690051105) (lf 53332690051105)) (lf 3522861)) (node (node (lf 123158188531868) (lf 1116978477548781596) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120437257) (lf 1117004865827897420) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720617126) (lf 7969849198544423469064) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441003)) (node (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1130488177992351752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 6494001601647080685604) (lf 974965) (lf 974965)) (lf 1035922479140667403))) (node (node (node (lf 80999653353768227677749252) (lf 864793387331960856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584834534455803985946) (lf 1008908577555562554) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691792317210304249880) (lf 1130512369261789222) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227913)) (node (node (lf 85232590957989897477251082) (lf 819740900128636956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 6493884492663606050824) (lf 141302345490593) (lf 141302345490593)) (lf 3440961)) (node (node (lf 1351717) (lf 837764096207568940) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1035944470044786772) (lf 119310502109321) (lf 119310502109321)) (node (lf 991333) (lf 7010501415318493364236) (lf 991333) (lf 991333)) (lf 3424633)) (node (node (lf 1400999) (lf 8265006136212335362102) (lf 1400999) (lf 1400999)) (node (lf 53331750412365) (lf 720652914045222924) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 7305703377987562766374) (lf 2056371) (lf 2056371)) (lf 102262098051079)))) (node (node (node (node (lf 1204357) (lf 116555749425163) (lf 1204357) (lf 1204357)) (node (lf 1499315) (lf 9150539923744552026166) (lf 1499315) (lf 1499315)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 999900284157935664) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 109958679560216) (lf 5435957257) (lf 5435957257)) (node (lf 12953575611) (lf 8265042170506912530496) (lf 12953575611) (lf 12953575611)) (node (lf 12765561280206010400794) (lf 1130511270421233712) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326231)) (node (node (lf 10537361549) (lf 8412616103305648078876) (lf 10537361549) (lf 10537361549)) (node (lf 7822338331541218279556) (lf 1035937872975020104) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7010501413119470108680) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 319497) (lf 8412634126500250615852) (lf 319497) (lf 319497)) (node (lf 13691871426) (lf 1026943867457142880) (lf 13691871426) (lf 13691871426)) (node (lf 7315742797) (lf 7969732112650693017622) (lf 7315742797) (lf 7315742797)) (lf 94560952975371))) (node (node (node (lf 13221568645) (lf 126450951569419) (lf 13221568645) (lf 13221568645)) (node (lf 11437260579116744491030) (lf 100063075188790) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967054535) (lf 1130514567479771162) (lf 14967054535) (lf 14967054535)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581))) (node (node (lf 14295474323) (lf 123151745499160) (lf 14295474323) (lf 14295474323)) (node (lf 141300197630113) (lf 954868681635692608) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832803997) (lf 936853183950094398) (lf 14832803997) (lf 14832803997)) (lf 3277089)) (node (node (lf 35736342732825) (lf 85769423896604) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 8486511192379956658252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8781442887394336833544) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 1417261) (lf 8412724198492798189612) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 136347495825514) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584211047) (lf 7453340374375221149722) (lf 7584211047) (lf 7584211047)) (lf 1008892084880637963))) (node (node (node (lf 13422895236) (lf 900814488306286616) (lf 13422895236) (lf 13422895236)) (node (lf 16711622839) (lf 8486403096093294919738) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 1130496975964553252) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195139)) (node (node (lf 48930482233367) (lf 1117019159478976536) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 9150611986836148224064) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1130534361642156102) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 5973352521) (lf 116555346821204) (lf 5973352521) (lf 5973352521)) (node (lf 6913040457) (lf 7674737322161552801800) (lf 6913040457) (lf 6913040457)) (lf 3285391)) (node (node (lf 130304007577765) (lf 7822257256844736544822) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1130496974085505032) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 8781397866791225835556) (lf 974931) (lf 974931)) (lf 837769590141796363))) (node (node (node (lf 112711552966797) (lf 102262098051096) (lf 112711552966797) (lf 112711552966797)) (node (lf 1126004372998078618) (lf 1116994970223067194) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 1130525563401519142) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 10470252690) (lf 7527109337371195686940) (lf 10470252690) (lf 10470252690)) (node (lf 97926681079912863791333380) (lf 9150539933640156676168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 6272568599774962565128) (lf 141302345441489) (lf 141302345441489)) (lf 3547567)) (node (node (lf 15369281699) (lf 864785692495446060) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 1117009263874408532) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925769) (lf 7010528436916257636364) (lf 925769) (lf 925769)) (lf 3219847)) (node (node (lf 1958055) (lf 864791191529979958) (lf 1958055) (lf 1958055)) (node (lf 62128917192781) (lf 1130496974353940492) (lf 62128917192781) (lf 62128917192781)) (node (lf 1126035161941164210) (lf 882806693175001126) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 954868679756480523)))) (node (node (node (node (lf 1597587) (lf 126450683035659) (lf 1597587) (lf 1597587)) (node (lf 12550856883) (lf 100062672404534) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1130522263792844822) (lf 1744981) (lf 1744981)) (node (lf 140754200477880) (lf 8191327243009885143088) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1204243) (lf 1008918473160097816) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 900825486107148352) (lf 1581121) (lf 1581121)) (node (lf 6241869901) (lf 1130517867491098672) (lf 6241869901) (lf 6241869901)) (lf 3195163)) (node (node (lf 2214846491) (lf 918820091930968092) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1117002666804641864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693637) (lf 828753600028393480) (lf 7315693637) (lf 7315693637)) (lf 3490133)) (node (node (lf 401417) (lf 954857685043019820) (lf 401417) (lf 401417)) (node (lf 59928820162635) (lf 9150621011627589025888) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194605) (lf 936849887629803542) (lf 7584194605) (lf 7584194605)) (lf 125351036649479))) (node (node (node (lf 1351813) (lf 136347495776263) (lf 1351813) (lf 1351813)) (node (lf 101717107957927) (lf 7527136375461634375738) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564253847) (lf 1130534358689366042) (lf 14564253847) (lf 14564253847)) (node (lf 7986864223) (lf 7674737351848366751806) (lf 7986864223) (lf 7986864223))) (node (node (lf 1745053) (lf 136347495645208) (lf 1745053) (lf 1745053)) (node (lf 1153027619828400288) (lf 1035933474257322048) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338139) (lf 1130525565012131902) (lf 6510338139) (lf 6510338139)) (lf 3309863)) (node (node (lf 53330676293657) (lf 1008892085552283676) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852103) (lf 1026932872340865100) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 909828288926007304) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)) (node (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 138000118751274) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958118) (lf 6494001599448057430048) (lf 1958118) (lf 1958118)) (lf 85769423388683))) (node (node (node (lf 13422895236) (lf 94565516541976) (lf 13422895236) (lf 13422895236)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 1130512369127571492) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 10330573015638421454856) (lf 6862963500321660567580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235375299) (lf 1116998268758081600) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 1130534361910591562) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473723)) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 8486511196778003169364) (lf 114912455614661) (lf 114912455614661)) (node (lf 925799) (lf 8191327221019652587528) (lf 925799) (lf 925799)) (lf 3482023)) (node (node (lf 1062946280693907620) (lf 8486340043499488362550) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 1130511267736879112) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 7969786163542802956324) (lf 679987) (lf 679987)) (lf 100063074762763))) (node (node (node (lf 112161730035853) (lf 1008911876090232856) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094124077) (lf 9150593969139103825978) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 1130507971483648042) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 1286173) (lf 837755300114546716) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 109958679707720) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005191888) (lf 7969669054559328321544) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591)) (node (node (lf 1026915284114751620) (lf 864785693569187884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 123152819290202) (lf 1663051) (lf 1663051)) (node (lf 59930564976683) (lf 828759097855049740) (lf 59930564976683) (lf 59930564976683)) (lf 3441021)) (node (node (lf 4362477613) (lf 8486403093894271664182) (lf 4362477613) (lf 4362477613)) (node (lf 101553901350691461298454544) (lf 1130512367516958732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023543) (lf 972878685722574886) (lf 2023543) (lf 2023543)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 155653) (lf 1116998268757737483) (lf 155653) (lf 155653)) (node (lf 7583834161) (lf 8265060179407863906358) (lf 7583834161) (lf 7583834161)) (node (lf 14027423944) (lf 1130534357749841932) (lf 14027423944) (lf 14027423944)) (node (lf 7986798647) (lf 828759099868315690) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961593097067841011718) (lf 1116998268757737496) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1564735) (lf 9150620990736868098106) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 1130522265135022122) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455)) (node (node (lf 10478020867438799962124) (lf 8486367050803601473564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125908377215173) (lf 1008916275210747976) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746396616225063072) (lf 6493974564656153624584) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3195211)) (node (node (lf 15503646887) (lf 8486403088396713525292) (lf 15503646887) (lf 15503646887)) (node (lf 99740291179273090748661770) (lf 1117018059967332442) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535475754) (lf 8191264172823892541452) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 123152416636939) (lf 2483101701) (lf 2483101701)) (node (lf 12416606373) (lf 1008906379606097974) (lf 12416606373) (lf 12416606373)) (node (lf 14564368595) (lf 1130494776270176282) (lf 14564368595) (lf 14564368595)) (node (lf 893021) (lf 936856486981271620) (lf 893021) (lf 893021))) (node (node (lf 1269907) (lf 1117004865827602456) (lf 1269907) (lf 1269907)) (node (lf 1441187618913386528) (lf 8412634137495366893632) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241820749) (lf 138001998348358) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 4228112411) (lf 954848888949997596) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 954875278705459276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 8781397851398063046664) (lf 125909316706469) (lf 125909316706469)) (lf 3359067)) (node (node (lf 10994736881380184383498) (lf 9150539918246993887276) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100344827939109294114947140) (lf 9150621013826612281444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 6494019610548032061466) (lf 15906676909) (lf 15906676909)) (lf 774704900767711243))) (node (node (node (lf 319495) (lf 1026906483658555416) (lf 319495) (lf 319495)) (node (lf 101717107859607) (lf 8486367067296275890234) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716375) (lf 1130507970812559392) (lf 16577716375) (lf 16577716375)) (node (lf 210014640652350) (lf 7969930296323065118788) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 30238650343447) (lf 1117015860944044056) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570617411) (lf 8486511185782886891584) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 1130522266879852612) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 123708011454621) (lf 1035913683316555804) (lf 123708011454621) (lf 123708011454621)) (node (lf 4899528713) (lf 9150621000632472748108) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720846502) (lf 7231979435594699227144) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506533)) (node (node (lf 90673421238057828838834188) (lf 1035922479812231212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 138004682154094) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194641) (lf 936849888300892192) (lf 7584194641) (lf 7584194641)) (lf 864785690750451723))) (node (node (node (lf 1155085) (lf 100061598367768) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 954865382698156090) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287234073) (lf 138001058676774) (lf 53332287234073) (lf 53332287234073)) (lf 3383707)) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 918844282663174216) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 1130534363252768862) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 12013887651) (lf 8264979109117012951084) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125705) (lf 1026937270790029396) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584129097) (lf 8191048000041778364428) (lf 7584129097) (lf 7584129097)) (lf 3252619)) (node (node (lf 1450151) (lf 7527136373262611120182) (lf 1450151) (lf 1450151)) (node (lf 7449862223) (lf 1130525561388253192) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 828755801064947750) (lf 2023603) (lf 2023603)) (lf 1035930175722176523)))) (node (node (node (node (lf 548883) (lf 112157300195339) (lf 548883) (lf 548883)) (node (lf 12886352044) (lf 8412670160794827784246) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1130496975025029142) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7453340383171314171946) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1026930672914726936) (lf 5435957261) (lf 5435957261)) (node (lf 4228341815) (lf 7527172407557188288576) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625001034) (lf 138001058758704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227927)) (node (node (lf 10478164998020239958028) (lf 7527172387765978988572) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125907840311429) (lf 1026930673720262728) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 6125057697579801018376) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 319525) (lf 7822338316140471222316) (lf 319525) (lf 319525)) (node (lf 13691871426) (lf 7517061210) (lf 13691871426) (lf 13691871426)) (node (lf 1941613) (lf 7969687076654419230742) (lf 1941613) (lf 1941613)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 125351439925259) (lf 9463472261) (lf 9463472261)) (node (lf 12349489316) (lf 1035927976967716918) (lf 12349489316) (lf 12349489316)) (node (lf 14967054547) (lf 1130507970409906202) (lf 14967054547) (lf 14967054547)) (node (lf 2105595) (lf 972886383511928902) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 116555346771992) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744801) (lf 8265096213702441074752) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305037) (lf 891817187676307518) (lf 15101305037) (lf 15101305037)) (lf 3178785)) (node (node (lf 6375858207) (lf 1008892084881145884) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 112157300310092) (lf 15503777987) (lf 15503777987)) (node (lf 125909249589412) (lf 7231916385199915925512) (lf 125909249589412) (lf 125909249589412)) (lf 3490139)) (node (node (lf 102815948431523) (lf 94565114265644) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114897932) (lf 126451354255462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929895) (lf 828759098794573850) (lf 62129856929895) (lf 62129856929895)) (lf 864776894657298443))) (node (node (node (lf 4899151881) (lf 1116978477548142616) (lf 4899151881) (lf 4899151881)) (node (lf 9076626847213796245654) (lf 900822186095870010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621060246) (lf 1130522264463933472) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17249018049)) (node (node (lf 12282159251) (lf 1117018059967332376) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130517868967493702) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 15033958561) (lf 1116978477548830748) (lf 15033958561) (lf 15033958561)) (node (lf 5973286981) (lf 1008922871206723668) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387)) (node (node (lf 130303739125925) (lf 1116987273641852972) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1130491476527284232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 828753601907441700) (lf 958563) (lf 958563)) (lf 94565516541963))) (node (node (node (lf 81000833945388945089052676) (lf 102260621656088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584825526706189451290) (lf 1035930175722438714) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987383320) (lf 1130514568285077542) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260681)) (node (node (lf 85232590957989897410068490) (lf 9150404801462079504412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128261) (lf 8486457146985404858440) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709890961617) (lf 5682272789415183171592) (lf 123709890961617) (lf 123709890961617)) (lf 3473729)) (node (node (lf 6778363941) (lf 9150422824656682041388) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013001) (lf 9150621005030519259220) (lf 119311039013001) (lf 119311039013001)) (node (lf 827465) (lf 6494001588452941152268) (lf 827465) (lf 827465)) (lf 3449251)) (node (node (lf 1564843) (lf 8412580088802280210486) (lf 1564843) (lf 1564843)) (node (lf 62128917192783) (lf 1130491476795719692) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795)) (lf 102262098051083)))) (node (node (node (node (lf 1335429) (lf 1117009263874179083) (lf 1335429) (lf 1335429)) (node (lf 1532083) (lf 1008906378532306998) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 1130512368188047382) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 7453340386469849055280) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 1117002666804314136) (lf 3288604689) (lf 3288604689)) (node (lf 12953575607) (lf 8412616123096857378880) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 1130512369932877872) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 10805813389) (lf 8486403079600620503068) (lf 10805813389) (lf 10805813389)) (node (lf 8412634141899923931268) (lf 9150620998433449492552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7969732104954111623176) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 3288637449) (lf 918828889097732140) (lf 3288637449) (lf 3288637449)) (node (lf 1663170) (lf 1026943867859796064) (lf 1663170) (lf 1663170)) (node (lf 7315742765) (lf 828753600967917590) (lf 7315742765) (lf 7315742765)) (lf 100059182202891))) (node (node (node (lf 1155205) (lf 126451354222603) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503578662) (lf 1116992771199942710) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716441) (lf 1130517866014703642) (lf 16577716441) (lf 16577716441)) (node (lf 2105565) (lf 1071975470918910040) (lf 2105565) (lf 2105565))) (node (node (lf 1745043) (lf 125351037190168) (lf 1745043) (lf 1745043)) (node (lf 1153027620231119024) (lf 9150539929242110165056) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832738461) (lf 1130517868430622782) (lf 14832738461) (lf 14832738461)) (lf 3326241)) (node (node (lf 53328528777241) (lf 1116978477548650524) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964805) (lf 1008918473831350348) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 855785093397463048) (lf 7449927751) (lf 7449927751)) (lf 3375457)) (node (node (lf 26941055131685) (lf 8486511174787770613804) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 137997837049864) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 6125057710773940551712) (lf 7584211023) (lf 7584211023)) (lf 1026906483658555403))) (node (node (node (lf 13422895236) (lf 94564040146968) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 900822187572265018) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 792723702222815268) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 48929945346057) (lf 7517061144) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161600707) (lf 1035933474928508992) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 1130517869235929162) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 3422904355) (lf 819749696221659180) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 116555749474388) (lf 48933703852041) (lf 48933703852041)) (node (lf 843877) (lf 7969885227341442498568) (lf 843877) (lf 843877)) (lf 3375473)) (node (node (lf 130304007577741) (lf 837769592289312822) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1130500272620437512) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7010528450110397169700) (lf 974899) (lf 974899)) (lf 864791188308672523))) (node (node (node (lf 94568470126724) (lf 1116994970222805016) (lf 94568470126724) (lf 94568470126724)) (node (lf 1126004372998013082) (lf 8412724206189379584058) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 1130534359494672422) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 12483526811) (lf 837755298638151708) (lf 12483526811) (lf 12483526811)) (node (lf 112713432342723) (lf 1026930672914874440) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709622460577) (lf 6493929528659879837704) (lf 123709622460577) (lf 123709622460577)) (lf 3178821)) (node (node (lf 11611185285) (lf 8265006130714777223212) (lf 11611185285) (lf 11611185285)) (node (lf 972888033719779464) (lf 1026943867054456922) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991305) (lf 7453250294686092181516) (lf 991305) (lf 991305)) (lf 3375485)) (node (node (lf 1958079) (lf 9150449851752004452406) (lf 1958079) (lf 1958079)) (node (lf 62128917192777) (lf 792710508083281932) (lf 62128917192777) (lf 62128917192777)) (node (lf 991349) (lf 891813892429758502) (lf 991349) (lf 991349)) (lf 105559156588551)))) (node (node (node (node (lf 1597603) (lf 7114276875) (lf 1597603) (lf 1597603)) (node (lf 12282388643) (lf 100063075057718) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1130525562327777302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315055288) (lf 972881985465417790) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812127763) (lf 1026932871938015256) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869853) (lf 1130522265537675312) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 2214846487) (lf 8265060165114212745244) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 954875277229064268) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7010510420318724866056) (lf 6778560549) (lf 6778560549)) (lf 3178841)) (node (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 123152819372128) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 972878684648833046) (lf 7315693645) (lf 7315693645)) (lf 126450682494987))) (node (node (node (lf 1613957) (lf 136347495776267) (lf 1613957) (lf 1613957)) (node (lf 101717107957911) (lf 7822284280641524072506) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667223) (lf 1130493677161185312) (lf 16577667223) (lf 16577667223)) (node (lf 7986864191) (lf 7969885257028256448574) (lf 7986864191) (lf 7986864191))) (node (node (lf 1745029) (lf 1026943867054456856) (lf 1745029) (lf 1745029)) (node (lf 1597507) (lf 105560230543424) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 1130534361105285182) (lf 53332690034719) (lf 53332690034719)) (lf 3195179)) (node (node (lf 87046200935750735069642768) (lf 1008892085954936860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416071) (lf 1026932872743518284) (lf 5436416071) (lf 5436416071)) (node (lf 61029808136231) (lf 936849886690279432) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 26941055082509) (lf 1026915280154820652) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 138000521404464) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 828753601639006240) (lf 62129856946225) (lf 62129856946225)) (lf 1116978477548142603))) (node (node (node (lf 106507) (lf 1116987273641295896) (lf 106507) (lf 106507)) (node (lf 34638710399003) (lf 9150503897146556252218) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 1261056276323049480) (lf 7084324429206577840156) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 8338874188302428700867) (lf 1116998268758130752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 1130522267685158992) (lf 123710025212121) (lf 123710025212121)) (lf 3506491)) (node (node (lf 12013838499) (lf 7084387488397454164012) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 1008922871877861460) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121016393) (lf 8781623031379431981064) (lf 8121016393) (lf 8121016393)) (lf 3506545)) (node (node (lf 1062946280693907596) (lf 837769593363054646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 1130512367248523272) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 8781442902787499622436) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116992771199516683))) (node (node (node (lf 918828892453707908) (lf 1026926274868150296) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094124061) (lf 1026922977138868282) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493385) (lf 1130511270018580522) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 18143888236557) (lf 9150422815860589019164) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1117002666804461640) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 828747002958528520) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227975)) (node (node (lf 3691307043) (lf 864785693971841068) (lf 3691307043) (lf 3691307043)) (node (lf 58829979623499) (lf 1117015860944044122) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076801099) (lf 7010555458514021908492) (lf 61030076801099) (lf 61030076801099)) (lf 3473789)) (node (node (lf 3288702993) (lf 900819988146356278) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 1130514566540247052) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 991351) (lf 999900283486847014) (lf 991351) (lf 991351)) (lf 1035933474257109003))))) (node (node (node (node (node (lf 548869) (lf 1035937872303685643) (lf 548869) (lf 548869)) (node (lf 62126769446929) (lf 9150503894947532996662) (lf 62126769446929) (lf 62126769446929)) (node (lf 15034097868) (lf 1130488178931875862) (lf 15034097868) (lf 15034097868)) (node (lf 16712130791) (lf 7010555475006696325162) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 918844280247222296) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 102262098444346) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 1130525563669954602) (lf 51133398212635) (lf 51133398212635)) (lf 3326223)) (node (node (lf 10478164998020239958042) (lf 864776897476165660) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111478853765) (lf 9150593976835685220424) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (lf 3375437)) (node (node (lf 126456052375714) (lf 900814490588217388) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 126450951569498) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535279146) (lf 8781559983183671934988) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 123152819290123) (lf 4630585349) (lf 4630585349)) (node (lf 1515699) (lf 9150593966940080570422) (lf 1515699) (lf 1515699)) (node (lf 14295916741) (lf 1130496975293464602) (lf 14295916741) (lf 14295916741)) (node (lf 892989) (lf 972885284000301124) (lf 892989) (lf 892989))) (node (node (lf 1466515) (lf 1008922871206674456) (lf 1466515) (lf 1466515)) (node (lf 106115691389105) (lf 918839884616663104) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 138003206307928) (lf 6241820701) (lf 6241820701)) (lf 3473693)) (node (node (lf 6375596059) (lf 8265096193911231774748) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 9150539935839179931724) (lf 13490512067) (lf 13490512067)) (node (lf 130307497435301) (lf 7969759126551875895304) (lf 130307497435301) (lf 130307497435301)) (lf 3391835)) (node (node (lf 10994736881380117200906) (lf 1008900880974168108) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827885064449117683724) (lf 125351842627684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 7010528444612839030810) (lf 15906480301) (lf 15906480301)) (lf 819740897712504843))) (node (node (node (lf 581639) (lf 1035913683047514136) (lf 581639) (lf 581639)) (node (lf 135802102669479) (lf 864793390150582330) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577519767) (lf 1130512368859136032) (lf 16577519767) (lf 16577519767)) (node (lf 210014640521278) (lf 7969930297422576746566) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256524826167014998022) (lf 1035953265466703896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5570650179) (lf 1008911876761583680) (lf 5570650179) (lf 5570650179)) (node (lf 1835231) (lf 1130525565414785092) (lf 1835231) (lf 1835231)) (lf 3457325)) (node (node (lf 12886220956) (lf 1035913683719208988) (lf 12886220956) (lf 12886220956)) (node (lf 48933703852101) (lf 112157703094348) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 7305766411889671651336) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)) (node (node (lf 90673421238059478307602444) (lf 9150620983040286703660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132676) (lf 1130480481410842632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7583965233) (lf 972878685319921696) (lf 7583965233) (lf 7583965233)) (lf 94564040146955))) (node (node (node (lf 24740152582149) (lf 100062672109592) (lf 24740152582149) (lf 24740152582149)) (node (lf 11584834534455804051498) (lf 954865383100809274) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769369) (lf 1130507971215212582) (lf 66526963769369) (lf 66526963769369)) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 7379517370382741323804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 6051162634893771505672) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 15235113123) (lf 8412553061706957799468) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 9150611997831264501844) (lf 119311039013061) (lf 119311039013061)) (node (lf 925797) (lf 8781343810401557757964) (lf 925797) (lf 925797)) (lf 3375481)) (node (node (lf 1564849) (lf 7822284278442500816950) (lf 1564849) (lf 1564849)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 828759099599880230) (lf 2056419) (lf 2056419)) (lf 102261695397895)))) (node (node (node (node (lf 548899) (lf 1035944469373550603) (lf 548899) (lf 548899)) (node (lf 1466419) (lf 954863183674900534) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1130500273559961622) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 855785096081817648) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1035937872303685656) (lf 2214731785) (lf 2214731785)) (node (lf 11732417495893935570974) (lf 7822320312737077985344) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12765570287955625000986) (lf 855780694075883568) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277079)) (node (node (lf 10805813403) (lf 900805693421453340) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182341) (lf 9150611991234194735176) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 6493992579054663139336) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 3288653833) (lf 918828888023990316) (lf 3288653833) (lf 3288653833)) (node (lf 13691871426) (lf 136347495776346) (lf 13691871426) (lf 13691871426)) (node (lf 7584194667) (lf 828750302432985110) (lf 7584194667) (lf 7584194667)) (lf 3539327))) (node (node (node (lf 1122437) (lf 125351842578443) (lf 1122437) (lf 1122437)) (node (lf 1499191) (lf 1035927977370370102) (lf 1499191) (lf 1499191)) (node (lf 14564352199) (lf 1130511268944838682) (lf 14564352199) (lf 14564352199)) (node (lf 2056429) (lf 1071965575314260038) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 116555749425176) (lf 14161240211) (lf 14161240211)) (node (lf 106115288670369) (lf 8412670166292385923136) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (lf 3211553)) (node (node (lf 1318945) (lf 1026906483659063324) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 112157702963276) (lf 126457260597442) (lf 126457260597442)) (node (lf 1062975421309026468) (lf 7305703361494888349704) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539291)) (node (node (lf 12550758563) (lf 94565516918828) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 1117019159479009382) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211051) (lf 909828290133966874) (lf 7584211051) (lf 7584211051)) (lf 954848888546885643))) (node (node (node (lf 79791760533807327459983364) (lf 819749693805658136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653868811560468630) (lf 8265042167208377647162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 1130525562998865952) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17248821441)) (node (node (lf 12215050386) (lf 126450951569432) (lf 12215050386) (lf 12215050386)) (node (lf 14161584323) (lf 1026926275271098432) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1130522267014070342) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 123158188531868) (lf 6863008545114027376684) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166948361) (lf 1026937269984641108) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584145509) (lf 7674728314962298044424) (lf 7584145509) (lf 7584145509)) (lf 3506539)) (node (node (lf 130303739125901) (lf 7379535399074901999670) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1130493675550572552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 7010510435711887654948) (lf 958547) (lf 958547)) (lf 1116987273641295883))) (node (node (node (lf 81000834017446539126980612) (lf 1026922976333217816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911211163) (lf 102261695660090) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 1130517866820010022) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326217)) (node (node (lf 102814874558611) (lf 7084387479601361141788) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042021381) (lf 954873079279550536) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890961569) (lf 6051207670890045292552) (lf 123709890961569) (lf 123709890961569)) (lf 3506497)) (node (node (lf 11611185315) (lf 7379562415175108132908) (lf 11611185315) (lf 11611185315)) (node (lf 972891882211819716) (lf 116555749605460) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121098313) (lf 828753600296828940) (lf 8121098313) (lf 8121098313)) (lf 3506553)) (node (node (lf 1958059) (lf 8486367065097252634678) (lf 1958059) (lf 1958059)) (node (lf 53331750395977) (lf 1130493675819008012) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 8781442903887011250214) (lf 1859763) (lf 1859763)) (lf 1116994970222805003)))) (node (node (node (node (lf 1597573) (lf 123151745499147) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 1026920777310224438) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1130514567211335702) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 7674701315354766327856) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5436088337) (lf 954875276826345496) (lf 5436088337) (lf 5436088337)) (node (lf 12819325111) (lf 8486403099391829803072) (lf 12819325111) (lf 12819325111)) (node (lf 6510321755) (lf 909823889604427824) (lf 6510321755) (lf 6510321755)) (lf 3490073)) (node (node (lf 14832378013) (lf 900805694897848348) (lf 14832378013) (lf 14832378013)) (node (lf 8412670170696942895236) (lf 109958679838792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1035953273856082082) (lf 8781388844198808289288) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424597)) (node (node (lf 401445) (lf 918828889500385324) (lf 401445) (lf 401445)) (node (lf 1679437) (lf 9150612004428334268512) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 7969786155846221561878) (lf 7584194661) (lf 7584194661)) (lf 105557411430411))) (node (node (node (lf 11074117765) (lf 1117019159478976523) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578646) (lf 1116992771199991862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054487) (lf 1130522264061280282) (lf 14967054487) (lf 14967054487)) (node (lf 1941725) (lf 7674728344649111994430) (lf 1941725) (lf 1941725))) (node (node (lf 1286277) (lf 7114276888) (lf 1286277) (lf 1286277)) (node (lf 1153027620231119008) (lf 1008911876090445888) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826911) (lf 972881980969123902) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 53330676293661) (lf 8412724189696705167388) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899528773) (lf 1008918474234003532) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 882806691161735176) (lf 7449927719) (lf 7449927719)) (lf 3408225)) (node (node (lf 33538393350187) (lf 1008900881645305900) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793849541) (lf 137998105485324) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960551) (lf 6493992592248802672672) (lf 7449960551) (lf 7449960551)) (lf 1035913683047514123))) (node (node (node (lf 13422895236) (lf 1026915279751708696) (lf 13422895236) (lf 13422895236)) (node (lf 16711688377) (lf 9150485882748046737466) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 1130500274499485732) (lf 53332287332425) (lf 53332287332425)) (lf 3252619)) (node (node (lf 48930482233353) (lf 136347495776280) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235342531) (lf 9150620994035402981440) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 1130522267282505802) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391803)) (node (node (lf 6644129827) (lf 8264961094718503436332) (lf 6644129827) (lf 6644129827)) (node (lf 5436416009) (lf 1117009263874228308) (lf 5436416009) (lf 5436416009)) (node (lf 8121098343) (lf 7969903241739952013320) (lf 8121098343) (lf 8121098343)) (lf 3408241)) (node (node (lf 130303739076749) (lf 8264979114614571089974) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 138001058430984) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 828759099465662500) (lf 811091) (lf 811091)) (lf 100061598367755))) (node (node (node (lf 112160656171140) (lf 900825483422728216) (lf 112160656171140) (lf 112160656171140)) (node (lf 1126002723126591642) (lf 1008908578226700346) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 1130500274902138922) (lf 15101272265) (lf 15101272265)) (lf 3260685)) (node (node (lf 102265051635858) (lf 8264979100320919928860) (lf 102265051635858) (lf 102265051635858)) (node (lf 117111478853827) (lf 1035937872303833160) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345441441) (lf 828744803935240200) (lf 141302345441441) (lf 141302345441441)) (lf 3195205)) (node (node (lf 15369347237) (lf 8412580083304722071596) (lf 15369347237) (lf 15369347237)) (node (lf 972891882211819656) (lf 1035951066443415642) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 61030211084363) (lf 7969759128750899150860) (lf 61030211084363) (lf 61030211084363)) (lf 3391869)) (node (node (lf 1071961176731369638) (lf 8265042165009354391606) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553310987325458780586000) (lf 1130500272888872972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 909828290939273254) (lf 958565) (lf 958565)) (lf 105559156588555)))) (node (node (node (node (lf 106663500726404) (lf 7516930059) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388627) (lf 1116992771199811638) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230546) (lf 1130534358420930582) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905708208312) (lf 999903583229689918) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 3422773267) (lf 1035940071326973976) (lf 3422773267) (lf 3422773267)) (node (lf 1441187619047702576) (lf 7822338327135587500096) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 1130525564072607792) (lf 6510321749) (lf 6510321749)) (lf 3277083)) (node (node (lf 4228128799) (lf 918820093004709916) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076771388835266596) (lf 7231871349203642138632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227993)) (node (node (lf 58827831877675) (lf 8412670155297269645356) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 1117015860944126048) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 7969849206241004863510) (lf 7315693613) (lf 7315693613)) (lf 7516389383))) (node (node (node (lf 13221798021) (lf 136347495825419) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 864793389076840506) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 1130494776672829472) (lf 14161600663) (lf 14161600663)) (node (lf 7986733119) (lf 7969930293024530235454) (lf 7986733119) (lf 7986733119))) (node (node (lf 116558702723204) (lf 1035951066443415576) (lf 116558702723204) (lf 116558702723204)) (node (lf 4765294659) (lf 105560633196608) (lf 4765294659) (lf 4765294659)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (lf 3260715)) (node (node (lf 87046201075363972919820304) (lf 9150593952646429409308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 9150611993433217990732) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 972878683709308936) (lf 127008828350631) (lf 127008828350631)) (lf 3539297)) (node (node (lf 90671650296583557193433100) (lf 1026915280557473836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 138001460928574) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211025) (lf 8781397864592202580000) (lf 7584211025) (lf 7584211025)) (lf 819749693805658123))) (node (node (node (lf 221195) (lf 837769590141796376) (lf 221195) (lf 221195)) (node (lf 33539064422427) (lf 954865381624414266) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972287513) (lf 1130534359360454692) (lf 48933972287513) (lf 48933972287513)) (lf 3449251)) (node (node (lf 1269787) (lf 7379472334386467536924) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 1130525566220091472) (lf 123710025212113) (lf 123710025212113)) (lf 3522875)) (node (node (lf 15235063971) (lf 7379535393577343860780) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 1008922872280514644) (lf 110514274869385) (lf 110514274869385)) (node (lf 991335) (lf 6272568601973985820684) (lf 991335) (lf 991335)) (lf 3539313)) (node (node (lf 1062944631225090188) (lf 837769593765707830) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 855785095276511268) (lf 2056439) (lf 2056439)) (lf 864793387331960839))) (node (node (node (lf 139275) (lf 1035933474257109016) (lf 139275) (lf 139275)) (node (lf 4362575917) (lf 9150611983537613340730) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 1130512369530224682) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 51129237069837) (lf 7379562406379015110684) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377182403) (lf 8412724213885960978504) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 7969687068957837836296) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743)) (node (node (lf 6912663591) (lf 9150449846254446313516) (lf 6912663591) (lf 6912663591)) (node (lf 58829979639883) (lf 1035953265466703962) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 909828289194442764) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 7583703085) (lf 900819988549009462) (lf 7583703085) (lf 7583703085)) (node (lf 123709085556937) (lf 1130517865075179532) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447)) (lf 105560230330379))))) (node (node (node (node (node (lf 155659) (lf 112156226453515) (lf 155659) (lf 155659)) (node (lf 11216124835161333661712) (lf 954863182601158710) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15034097864) (lf 1130491477466808342) (lf 15034097864) (lf 15034097864)) (node (lf 2040055) (lf 972878685991010346) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 954873077803057176) (lf 2214731789) (lf 2214731789)) (node (lf 4362592315) (lf 1116994970223198266) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 85837127663781805736280076) (lf 864776897878818844) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907571875973) (lf 8486529204579442917448) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 7010483398720960593928) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 3288653861) (lf 900814490990870572) (lf 3288653861) (lf 3288653861)) (node (lf 99740291233317385788735498) (lf 126451354222682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355929156955920744490) (lf 828747003898052630) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 1117015860944044043) (lf 2483134469) (lf 2483134469)) (node (lf 1466533) (lf 1026920778115612726) (lf 1466533) (lf 1466533)) (node (lf 14564368581) (lf 1130500273828397082) (lf 14564368581) (lf 14564368581)) (node (lf 761917) (lf 1071964475802632260) (lf 761917) (lf 761917))) (node (node (lf 1728659) (lf 1026937269984591896) (lf 1728659) (lf 1728659)) (node (lf 106115691389089) (lf 9150503900445091135552) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241755165) (lf 138004682702958) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 4228112407) (lf 954848890426392604) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 1008918473160212556) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757741859012) (lf 828759097586614280) (lf 129757741859012) (lf 129757741859012)) (lf 3440987)) (node (node (lf 11611234467) (lf 1026915279752085548) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 1117018059967381604) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307430383788) (lf 7674611231267590848538) (lf 130307430383788) (lf 130307430383788)) (lf 837755296490422283))) (node (node (node (lf 1122313) (lf 85769020735512) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 864793390553235514) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060294) (lf 1130514567882424352) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 210014103650366)) (node (node (lf 10256632915856673923078) (lf 125351439925272) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 6644392003) (lf 1008911877164236864) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (lf 3506477)) (node (node (lf 15033704604) (lf 9150620974244193681436) (lf 15033704604) (lf 15033704604)) (node (lf 5436416069) (lf 1117004865827848268) (lf 5436416069) (lf 5436416069)) (node (lf 1108012517094375590) (lf 7674701293364533772296) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851)) (node (node (lf 97318390292645) (lf 94565517049900) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1130485978969063432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 7969849211738563002400) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1008900880973791243))) (node (node (node (lf 42334217805837) (lf 1116992771199516696) (lf 42334217805837) (lf 42334217805837)) (node (lf 11584834534455804051482) (lf 9150539925943575281722) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426767385) (lf 1130511269750145062) (lf 66526426767385) (lf 66526426767385)) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 7527091322972686172188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 6124949611188743929864) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 8338730055520019054755) (lf 837764095804915756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 1035944469642133588) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121000009) (lf 6272613637970259607564) (lf 8121000009) (lf 8121000009)) (lf 3408249)) (node (node (lf 1958065) (lf 864791190053584950) (lf 1958065) (lf 1958065)) (node (lf 44535523156041) (lf 1130485979237498892) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 7010555472807673069606) (lf 2056403) (lf 2056403)) (lf 102261695397899)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116555346771979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959873587) (lf 954863184077553718) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 138001058545686) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 909828291610361904) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 109958276907032) (lf 3288473609) (lf 3288473609)) (node (lf 106115691405495) (lf 900825484630753344) (lf 106115691405495) (lf 106115691405495)) (node (lf 12765570287955624935450) (lf 1130507971886301232) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293463)) (node (node (lf 88521223397517) (lf 8265042150715703230492) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 1035937872572366920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 828752500516749320) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 401447) (lf 8265060173910305767468) (lf 401447) (lf 401447)) (node (lf 1671371) (lf 136347495825498) (lf 1671371) (lf 1671371)) (node (lf 7315742821) (lf 7010483406417541988374) (lf 7315742821) (lf 7315742821)) (lf 85763786211339))) (node (node (node (lf 11074084997) (lf 1117018059967332363) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 9150620988537844842550) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 1130512368456482842) (lf 14564352151) (lf 14564352151)) (node (lf 2056413) (lf 972891881070067792) (lf 2056413) (lf 2056413))) (node (node (lf 1286291) (lf 1117009263874179096) (lf 1286291) (lf 1286291)) (node (lf 141300197695665) (lf 954868681233039424) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832804045) (lf 1130514569895690302) (lf 14832804045) (lf 14832804045)) (lf 3244321)) (node (node (lf 53328528793625) (lf 1035913683048022044) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 1117004865827717196) (lf 1646665) (lf 1646665)) (node (lf 129757741613220) (lf 7969786148149640167432) (lf 129757741613220) (lf 129757741613220)) (lf 3277151)) (node (node (lf 102266125508770) (lf 1116987273641672748) (lf 102266125508770) (lf 102266125508770)) (node (lf 121510062301387) (lf 1117019159479058534) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856929871) (lf 972878684917268506) (lf 62129856929871) (lf 62129856929871)) (lf 85767946993675))) (node (node (node (lf 1122436) (lf 864785690750451736) (lf 1122436) (lf 1122436)) (node (lf 12953526455) (lf 8412616119798322495546) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568620961942) (lf 1130534359092019232) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 141303889002688)) (node (node (lf 18143619768329) (lf 126451354222616) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 1026926275673751616) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1130525565549002822) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 2885984291) (lf 7084369473998944649260) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 1035944469373599828) (lf 4899512329) (lf 4899512329)) (node (lf 8121016421) (lf 7969876220142187741192) (lf 8121016421) (lf 8121016421)) (lf 3539307)) (node (node (lf 97318390243469) (lf 7527109351664846848054) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7969741127546529169444) (lf 974947) (lf 974947)) (lf 837769590141796359))) (node (node (node (lf 112710479093893) (lf 102261695397912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004372998078634) (lf 102262098313274) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 1130522264866586662) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 102265051635858) (lf 7379535384781250838556) (lf 102265051635858) (lf 102265051635858)) (node (lf 97926090784102505085681668) (lf 954873079682203720) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 6124994647185017716744) (lf 123709890896033) (lf 123709890896033)) (lf 3522881)) (node (node (lf 125905692565667) (lf 7822284272944942678060) (lf 125905692565667) (lf 125905692565667)) (node (lf 7969930299079227113608) (lf 1117009263874359380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 991345) (lf 828755799320117260) (lf 991345) (lf 991345)) (lf 3187075)) (node (node (lf 1564839) (lf 864791191127326774) (lf 1564839) (lf 1564839)) (node (lf 62127843418185) (lf 1130494775330652172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691)) (lf 900825483422728203)))) (node (node (node (node (lf 1335443) (lf 125351037190155) (lf 1335443) (lf 1335443)) (node (lf 1466515) (lf 1035927976699183158) (lf 1466515) (lf 1466515)) (node (lf 1728659) (lf 1130517865746268182) (lf 1728659) (lf 1728659)) (node (lf 140754200477912) (lf 8781505959779352690736) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5436219409) (lf 112156226453528) (lf 5436219409) (lf 5436219409)) (node (lf 105565935583414) (lf 900825485704495168) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241869909) (lf 1130514568956166192) (lf 6241869909) (lf 6241869909)) (lf 3162395)) (node (node (lf 990879889489084556) (lf 9150485866255372320796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 1117002666804592712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 303113) (lf 9150503889449974857772) (lf 303113) (lf 303113)) (node (lf 44535388921925) (lf 1035951067114553440) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 855785094336987158) (lf 7584194637) (lf 7584194637)) (lf 123151744958475))) (node (node (node (lf 13221601413) (lf 7517061131) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503480342) (lf 7379562422871689527354) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577667271) (lf 1130525562596212762) (lf 16577667271) (lf 16577667271)) (node (lf 140754267504860) (lf 7969876249829001691198) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 14295474309) (lf 7516930072) (lf 14295474309) (lf 14295474309)) (node (lf 1153027620231053472) (lf 1026926274868363328) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690034767) (lf 1130522266477199422) (lf 53332690034767) (lf 53332690034767)) (lf 3227943)) (node (node (lf 53328528744465) (lf 8486511165991677591580) (lf 53328528744465) (lf 53328528744465)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 891813890416492552) (lf 6912794663) (lf 6912794663)) (lf 3440993)) (node (node (lf 26941055131661) (lf 1008900882047959084) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 137999716098084) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960527) (lf 7010501426313609642016) (lf 7449960527) (lf 7449960527)) (lf 85769020735499))) (node (node (node (lf 1638537) (lf 94565113888792) (lf 1638537) (lf 1638537)) (node (lf 136352328261814) (lf 918836584605384762) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 138001058660388) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 1261056276323049494) (lf 136347495825432) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 14161633475) (lf 105560633327680) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600452128) (lf 1130525565817438282) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3440955)) (node (node (lf 11208532131) (lf 819749697698054188) (lf 11208532131) (lf 11208532131)) (node (lf 5973286921) (lf 8412724220483030745172) (lf 5973286921) (lf 5973286921)) (node (lf 7584145481) (lf 7969930263337716285448) (lf 7584145481) (lf 7584145481)) (lf 3457393)) (node (node (lf 792728653582860428) (lf 8412553067204515938358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1130507969201946632) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 7010555471708161441828) (lf 811059) (lf 811059)) (lf 1008906378532012043))) (node (node (node (lf 112161729912964) (lf 105559156588568) (lf 112161729912964) (lf 112161729912964)) (node (lf 4362575931) (lf 1008908578629353530) (lf 4362575931) (lf 4362575931)) (node (lf 16711950553) (lf 138001058709546) (lf 16711950553) (lf 16711950553)) (lf 3293453)) (node (node (lf 12483518610) (lf 837755299711893532) (lf 12483518610) (lf 12483518610)) (node (lf 125907571876035) (lf 109958277054536) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345375905) (lf 7010438362724686807048) (lf 141302345375905) (lf 141302345375905)) (lf 3162439)) (node (node (lf 15369281669) (lf 8486367059599694495788) (lf 15369281669) (lf 15369281669)) (node (lf 972891882211803272) (lf 123152416637018) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030211084331) (lf 8191120057635816423436) (lf 61030211084331) (lf 61030211084331)) (lf 3416479)) (node (node (lf 1450033) (lf 8412616117599299239990) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 1130507969470382092) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958549) (lf 936849888703545382) (lf 958549) (lf 958549)) (lf 1008911876090232843)))) (node (node (node (node (lf 1089541) (lf 136347495645195) (lf 1089541) (lf 1089541)) (node (lf 12550824099) (lf 8412724203990356328502) (lf 12550824099) (lf 12550824099)) (node (lf 12544308438262509879364) (lf 1130491477735243802) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754200232120) (lf 1071961177267748926) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 5570256915) (lf 112157300195352) (lf 5570256915) (lf 5570256915)) (node (lf 1441187619047702560) (lf 918839883140268096) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321741) (lf 1130534360165761072) (lf 6510321741) (lf 6510321741)) (lf 3375389)) (node (node (lf 6375612447) (lf 918820093407363100) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 8412670172889455689804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681093) (lf 7305658325498614562824) (lf 130307497681093) (lf 130307497681093)) (lf 3277145)) (node (node (lf 10994520700901422022666) (lf 954857686116761644) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 42336231399437) (lf 1117015860944175200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 8781559988681230073878) (lf 7315497005) (lf 7315497005)) (lf 7516389387))) (node (node (node (lf 73735) (lf 900805692213133336) (lf 73735) (lf 73735)) (node (lf 105015777091735) (lf 8265006138411358617658) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 1130496975696117792) (lf 16577716423) (lf 16577716423)) (node (lf 7449862207) (lf 7674737355146901635140) (lf 7449862207) (lf 7449862207))) (node (node (lf 1237015) (lf 123152416636952) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1116998268757950528) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 1130514570298343492) (lf 6376087631) (lf 6376087631)) (lf 3309867)) (node (node (lf 87046201075363972919787536) (lf 1026906484464451612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5973286983) (lf 1035940071595622476) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 999900281473581064) (lf 135805189808295) (lf 135805189808295)) (lf 3375461)) (node (node (lf 90673421238059478307651620) (lf 9150611975841031946284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 138002266234954) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210993) (lf 828759099197227040) (lf 7584210993) (lf 7584210993)) (lf 837764092583575559))) (node (node (node (lf 352267) (lf 864791188308672536) (lf 352267) (lf 352267)) (node (lf 34638576115739) (lf 8265096210403906191418) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 1130496976098770982) (lf 66526426865689) (lf 66526426865689)) (lf 3482023)) (node (node (lf 50029725442067) (lf 774704903854850076) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412128323) (lf 8265060189303468556360) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179345) (lf 1130534362313244752) (lf 123710025179345) (lf 123710025179345)) (lf 3211583)) (node (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 9150593983432754987092) (lf 119311039013063) (lf 119311039013063)) (node (lf 843849) (lf 6272586616372495335436) (lf 843849) (lf 843849)) (lf 3359091)) (node (node (lf 1062946280693858444) (lf 9150422830154240180278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 1130517864806744072) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 972878685588357156) (lf 2023651) (lf 2023651)) (lf 864793387331960843))) (node (node (node (lf 253969) (lf 105560230330392) (lf 253969) (lf 253969)) (node (lf 4362575901) (lf 1035930175990972474) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 1130514568553513002) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 33537319477261) (lf 864776896402423836) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747322053) (lf 8486511190180933402696) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 6051252706886319079432) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342663)) (node (node (lf 10847144912192639614982) (lf 8265042159511796252716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979607107) (lf 125351439925338) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 7453340366678639755276) (lf 58830516477995) (lf 58830516477995)) (lf 3539325)) (node (node (lf 62126769446957) (lf 9150485880549023481910) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159329734856) (lf 1130522263121756172) (lf 123159329734856) (lf 123159329734856)) (node (lf 974951) (lf 7969849215037097885734) (lf 974951) (lf 974951)) (lf 105560632983563))))))
set_option maxRecDepth 524288 in
private def p29932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e641528c21032a309a7dcc2570c4209547dc4c2b9f3230aa7dfc7850e4b1ddc3924fbd9e862f227ddc20305393ee614b8fb798563ed605180f68ed31dac3b447138eee1c4a7d5cf9918511b4e14c86210da63eaa7d7c6211f5d3ece61c8c270c4218fc61b8e8318663ec62e08a849f5f1b4c5224fad984630ac2f485dd0c423014126822f0da6276a4f7c2a518511b4e145828713dd198e14e86630da53eae14489da9f53050c15b4fa78a6216e27d2ccaf07ba32ea7d1cf3b05713e86107828b04cd3e7e612857d18613e760f78f91031e318a744ce8917913e6e2f385dd08a13e1e1ef83db1f0d3e660518eee9f2307cc7c84f759eea301408c8c069f2307dc7c84f97834231460418f230d752fb66288bed17e13e561f083dd07ae3dec7b08bfb19a60d847c9c02b00a53e460c786549f1f31fc7578c7c9f1b0e3c7bd8395004201aa7c2c1510a7605fa5e6c187031a2f32628c1bb036e31427bec6af0cd31d8c3344f3397ba3abc5ed46558caa3cb611f8f148cab07bc7be8f851e22302432a811b024204a461e8c2318e23bbc7998e8303d600647968bef18da317c1c981b70b8231ac2be89c69efb017c0f58c5e8cab07bc6048f7d00823c447c48621010619fc32a868b0df63e3461e82a7052e08b432c4f8d80823e247c680cf01a22f3c637802d00aa0d8c1b48c6918ce0af429983229f1b3df47c5c04101893e261ee83e11f0f31ac7578c688cb3010432c4f85811e02245e78f0917dd3df604c809b1ef93e0e04b80829f031e0c3694f7f811e022479f8f0b17893df67778c229ef73abc1c78bf90766332a7bcc53317553dde049808f17953dd608d8121183d2fb60d98bec9cdb31ac29d8cc88ce31dc4338475f8126025c61e8e8318d9176e2ed86291cda1d7a7b9c7810c893dc62f98ee70f0318a473687809edf332c2208cdc9edb2fe42208c009ed700d40394f6982860ae27b3c67b0ede19ba7b2c6210b5a29fa7b1c02d00a13d861ee83e11991196e37f80830cb61a127afc6551ebb19fc0414f5b81060c7c33f8f598ec61bea7abc043008a31a27aacc931e9f14ec7a74f53822605127a8c62b0c4217a42ee824b05720a5a7a7c2c106453d36310822d052e0a9c6454f4b87ba0f847a4cc971d5e324a7a3c8cf0b6a234a7a2ceaf199d081e10383d717bd3d0e016804e8d971d8c3454659810619fc32a868b0191081e79f8bdf0106170434182070cb21b2a7a0c05d00be309279fc097011e2f7a79ecc270242303279dc1131df13ce63b786869e37010478d4f378c420a9411e82969e6b07bc1254f33821e3c7a798c18d193d3cbe3b886989e5b18b40f581da9d1f0e5475783b9076633446638cdf008a0f4c15e83311e52338c26284c71d1d3cae3b786f69e530f4c0228125010619fc32a8f278df60c72792c6991e471dc433e4f218d5604ea77ec0831dfa1aaa78fc62101e53c760f282b89e37026c78cc0830cfe195434580c49e2f06346394f1581420332789c6870ede1992788c1ef03ca3c3e6398c9f031a061c5f28c5d1e1b00bc0274f0b87660e3a784c02b009d3c1e3c28f058eee1d1a781c23f01993bfe3108efe9e030da402a4eff815203da77ec76f0cf53bee07c80fb18063be601980729def0f7c1ed875799a23abc66c465f8cbe1d5a77ac0311d013bce31785e71de30c0c2144eef8c4203da17fc2ff1ddb12bc214466188e6186a0b0c15f02c217c2309c41d0e32184c330876c9dd7128409984d49dd303840824ee78bf61912772c60904a2186a771c6090c96094c30d4ee18dda0a7a76fc13910a93b760ad801c8cc7198c3724edb8dca3b6633187811da53b5e10189bc9dab056401a81789da7180432246cd8dca1e0c3664ed189a63b3e38987770e693b362f986128ec31d842ed47158ed61c52391c7230f061a7a34ac0db0cc21a52765c72b0e761b6a764c7111d8f1e0c3914ec58286140a32ec65d0da208d2761c5f1002e006428a4ec18bca39ca75fc4af0b420c241e24ebd8c92185a75dc7690ed61cda75cc5271d6f18d42144eb58c020a241194eb3802200641884eb184e207ac13a438b85a20e2a757c2d107253ab6756854d0ac22d0a756cb490a9e2d02755c55d15013aa67548d570676354a30fc6490c3d3aa61a8833f1aa109d631082749d4f182c1964ea58dfa3a8e3a8868c9d43084c115415d8c521d043b5877882b7056c0ae85f09d3f181c30b4e9d89560f2a74dc5df0bd6112a74cc64b0c3d3a5e302861c89af12e426b4e95814202f2749c4ab079d3a462d286369d1f0c74746c3f51d171bdc227c76f0e15112622785e10891139627b84ef0c6d137627284dd0c6d3a265ee848717c53a1e22584490c163a1a73fc2cb1cfd3a1e1ac8e8585920cb2741c4e709893a061b380509cff0eb41c54e7d882a105c2f78e7b9cee08aa73cc629053a1dd43bb86e69cef05dc0b8801c9ceb17f423286129ce712cc31b4e7189320dec2c88e6f891618a43918e6d8f061dca735c59106f61612734c1bf1ccf18a436287590ef539962d28e63895618da730c49906f6124272fc495091939763c187809cb702b40784e598bd6178472bc5471cab07c42a04e538be617f43094e51956209f44d04e4f84fe0a044bd48e1920e09f447044138822104c00e4e4d841e0a14725c27704c939260ff8599037d391e1f783f3166d) (ReplayFast.packedGroup 6 0x32a68198ca91ebe331465c8f291fb133167ff805d024633127ffc08501224092662ccc5033232727f9c6210b8216d45424cc59d5e33146718ccf07c200fc041867f0ec61bec0f18ce3199e0f8401f8c710a760c82662ceaf199e0cdc19e8cc51cfe33727afd0331952338c66b8f5f011e32740f28cb903c232142be826103c618846718ff30b622a127f9c5e50bba18842a18a7e9fd7152c7e8c53b14fd3d7e6548cd71ebe32e47e88fd983de31c27e8cca91e5307947944f5fa06632a467183dd00ba00fc09180830cfa1dc434c86bb0e063d7c0f48c850afa09847ff81a5001203927afd0331952338c1ee805d024600fc041867d0ee21aec6388f5f190a15f4130815103493d7e6548c7103c23ca60c68c9c995340cc8238f2919523f647af8085012207bc7f54f5f9e5240cc8238ca91fb23bdc092805d007e020c33d867f0ede1d8c337870b0df63fcc0f78c8f201a3f447af8fea9fe7078c6544fd9824a01740f1904f03c618fc77b803f010619fc3b186fb0cf61dbc385866f1d5e334464f8fd120463d7e0db9003209132a682390331fe632a4047808501223fac0f29040995340cc8238ff319760e4c16582bb1d5e3bdc092805d007e020c33f87630df632a40f290311ebe14ec8104ca9a06632ec01f900d18ca3f646544ff387260b2c15d8eaf1dee049402e803f1fe6020c04280910c7e408a7f9c63f0cfe1d8c37d8ef7007e3fcc668504d866e0c72810c65518c53f4601f833d09720c741fa82bb072a0e42794cf291fa207a40f78c789fa33ca47e881eb03c2402e632818d191d250e2d685b11eca03844a14cbb9e2232ea7e8cf2918f2079481e4f29a08e40cc77b812500ba00fc316838f07260e5400d801505760b2c7e881e903c6402c63d8c751e52009419b808f2042020c031867b03b61dbc33786f300da0bc45f6851702f13f467e881e12099413e0478091208341047858c98a09b40cc31f904b9e6231ca7e8d0331fa14126010806ca08f121c8238caf03de07948165047890e40cc822c63f19b140ce81981e703e23274821c18d18e140fe01f833d063d40ce81981f103ce121c092805d20723abc1c78f0b075a0e4c15d90410b7214c48188f5f807e0f7c7af903ea083023c0428bf4a07f00fc37d831f066e319c0c68c90a07b31d481dc18d18bd40e60f881e7205940ce0f881e7090e40b47578393057640ca81bc70b07ed40ce819903598da063464c50339e5240c6634902f831a324a816cc97031a31aa815cbfb03b640a60db8fe8a04f002c18e4f2980ba024419e8f28a04b30047858cdca047300c7858cde9fd732e46598bf7090e3faa810cc8517e232042438f0b18fd407e60e8cbb01360984075501d99a231147b083d701f63dea80dcc11182a40667fb83869fbb18fc7ee4efb989e32ec77d8261036203ac004819ea00f401c63c50178c7e335a7ffc49b04c215f424384891fee068c0d28383178218ec1408ffea02b306c2438c14a027334431f8ccea02330741ee8c14a01f3e3c1ee8c86a01b32b465c8eaf090e32ba805cf8f090e3212804c5ad14dd401e7f88c86a00b109c2415003872a0e3a800c03f019e03127ffc15502a6167c2ed4ffd90ca3e7c61c43878afa0e1a7e5c4cf1f953fee334870c91df03ec4774ff98502176a7fbc26100160034075837f03493fd631f8c9c9fe70c7419b8cc69fe318fc6424fef9d5e335a7b0cf6119a20f6466c4fed8cf6020a7f5cf0b195d3fa614d826112b53f9e1308a689fcb3abc6564f459e8a335a7f1cc23031a309a610cfc3031230827ecc53b1fb13f862be8a6c9fa70f741f08fd298af31dc7e18c569fab0a247ea4a198c42279c1458a3c8b5f28642d78a1a851b09841464fdf990e3f0c62e4fdd8afa335a7edc03f004a0d3c0264fd9866e0c7a7ebc4cf07f13bde1f18ef69fab188414389d29fa7311c7578c449fa318fc6434c3b987e3f0c61d4fcf87b6020a791cc8f045e303235fc00f01063c8c32846838d06067c39886be9f9b3f3461c4fc382b23f0a7e6c261190d1bfe37186fe9ecf3d9c0414f2584c2020c79280e49f97020c1fc844f0cf53f2678f8f749f8f31d41308c8e9f8b312c1514fc38c42071c0d748f7980a23da7e0c6690ce5306660c80829f7b09f40fc82a29f7309dc143829c9f6718b47d7c1df03c207727d6c7850dab1ddc36a4fab8d961aba4f7cf35049121967cc8fbd10ca309c0c98fae90cb3d0c5e48fab13de3eac43285e90bba3eb412782489f5b3eac43285e90bba3ecc12782469f5721940f28fad1f6617a42ee8faa9f6721941218c289f5b07940f18fac8cf31c3c37186789f57091c61181891f5519de35f87310ced3ebe7d58c289ed7073c7b54efd8322308a625c7690dd121967cc886498573bf409e4c198ea21a02602cc05180e03545e34c0581a603445e548f79832312c0678be090cb23dc61586d31f5e3c5460288651f7a033c6148c1f055a309c0c98fab84523082432c28b10c923de47b8f991e2a301261ac32908a123de615862113b6180453686d31f5e0a0c315886f1f560ad412a8a870c26298c05c80b311ee03d460f80d1026630d42378a748c2717cc205845f092e184a7d5c6211f6a3eaa75dcebb09a93eae615862113b608bc3698faf1852308c15681f11f6530ae7d582291855195632a8c60985717a41158fb91856)) (q (ReplayFast.packedGroup 6 0x331c66dc3e11eca33561908e8b07f10e261f0831b0cf619fc3b787630e161bec1fa831d06420e5415d83891cd9330e19e80df0636079c65d83e10bba17942a58ca9098a131c02e803f05820c7437b86fb0ede1d8c385867f07f2330c663c0e30105330e2d8814e998306346344c7b8cfe1d8c37d833d007e0b0418e4a518a763fcc630414f8c423d7a06fcca90bd21774310828301be0234047808501222a1447c8261029e078c7bd8a511d06311c6228c3d0882079c1268c07189e319e117857d13b5294614184b50bd217743108cd31ede2ed4636824d045e079c4ed857d19bd053e65480df011a02140488c67011e2a1447c8261008e17942ee8621063613140f181e7029e408c2a58f0b071e312463683b909c614ec477836f14a1319e5fe8e8317d5053e18d85e50bba18840f3854b029e3a0c6238c4f187a15f47e8414f99a6337c2be814e950b31047418c9891f323e474181e1187d23e60f08c8083470784643407b8d321aec381807a829f0c6c2f285dd0c423fac63640df9952319c130814f06f23abc06f81a311f2078c4a181f11e5216dc3ab494387ae07c43ab48f999523abc63488f903ce40ba47cceaf06f2037431785e50bba18843ab854b07ae3dec66580631d06407408b894311f1068e06f8ca9029e319c13083e107a6068c0f8886f87260b2c262838f04c2066c141862b0c5a18840f390351e163a0c26f83fd03b60adc43788ef14a625740ff8a3691df0d0419b8cc290df18bc06e81170c4232445fa8c41066e23ba0d1cca907260b2c262838f00ba03743178621198e3a3c8118cdf066e3a0c1fe8c4f022e23ba06fcca9029e1314263839305960aec1c783951d5e319c091805d007e020c33d867f0ede1d8c337870b0df61a2c0d18cbd004a037c82381e3192619447bd81b700d919461a483f481bf053c654839305963abc262838f072a0aec633805d024600fc041867b0ede1c2c33f87630df6068c65e80250cfa1dc4328866f098e0544161800f1826037c21a8f8d199a0d4c1fa41a3807e31ec18e8341066e330c26f8cc0829f319c13081231952017401f814f098a131c73781a3199211042188c1519aa026c06980c50d0e1a343b787510d561af443781f119b20f5c6698e83188e04fc14d81e3192d21be6358151034a16dc0c68cd903ce325a0d1cca918ce053c73784c5098e0984091805d008e18841ee83d106fa21bc0f88f61177e337c22084310d0e1a34741876f0ea2313c47b8a850d561af40f1813f034607fc64f486f8c420a0c2f485dd10de079c7b0857718e61104117824d13b521be14184b50bd2177431586211e521104218824d0da6291415b8e8310de2ed40698cda9e530a0c31586211996324c7418c45056e3c8e14d8a449cdf0c6c1ec90391ec12ede7be813e829f319c0918ca900ba00fc041867d0cfe1dc43b186990d761c0c345814f176e01ec6648441182a026c21880c501a633525dbc14f00ba048c01f80830cfe1d8c3458ca9177e07c45db4bbf807e33442bb8431013603140698ce0976f32a402e8123007e020c33f87630d1606448234bb59ede305a2bbccd108823072161c12300ba3ca20a7cc6700ba048c01f80830cfe1d8c37d867d0ee21c0c35d869904c232a425a8f2300f62efc2628155029e0c720aac341067a335426f8cd2829f1aec34c805d0016003416180e5034a067c24d82810aee39ba03dc2610246017424484851fee15f41c181a503460e542cf8009029e05540a981b10c76039407c828100ce176c5da8bb7006a01ea7afcf6515013c8e7af8f2303e23362791cc6700ba048c01f80830cfe1d8c37d867d0ee21aec34c8ca91fee07c4262831d06820cf47914f5f9ebe3e3c81647478e8e1ddc7d3c7850c813e3e633805d024600fc041867f0ec61bec33e87710d761a640cd82831fee07d47d383229ebf3d7c0f38cd89ebf319c02e8123007e020c33f87630df619f43b886bb0d3232a47fb8c7b098a079c66f831d09be3cc61a08ce09e47337c26f8ce098f700fc81e4c67824632a402e8f231d5e319c63d81e903da078481883e1209531ee1c982cb098a0e3c1bc828301ba18bc3158f8f18f60f841e98337190e32047858e8307fa2fc408b81e7187e0adc07d8c75053623f2633c39305960aec757803f1e6207a40f681e1010619fc3b186fb209640c401f831d06460cdc29d8c669e630e4c15d8379007e3e3c32d8f5e9e4740347988f2307c20f7480781e91f1206340f08c969e47048c654805d007e020c33f87630df61a2c79181e918fe413c828cc7d0882302c04d8431018a034c641504f83d20b047afc03f098a0c741a0833d1ebd40f619e831c9e473cc46548fd903c240f4654812300ba00fc041867f0ec61a2c7919047807e31a42208c09013610c406280d318dd3c8e01f80830cfe1d8c3458283205e1104218818d018f00fc7918c9b181a034c063503d824640b402e803f010619fc3b186fb058240f4262831d06820cf4820cc6f09be31b281ec2c1007e020c33f876320671bec8194fd980ba048c01f80830cfe1d8c37d8c7f18be40f463e84411fb140f601f8f4ea06714ec1914f31a01a321c0f48c731fbe3cc2812c4df09893f7e64381e918e606247ef500d83e2079c0f6903c9fff048c02e844103da317c7eccf2918153d7e64084df19053ca604d822f0cb1) (ReplayFast.packedGroup 6 0xfc310812503ce32ec041867d0ee21a6435d8703013e32b47578caf03c231e40a8857d070e29b40d0838500160b14163826304ba18e42cf80e7094e176a04fccbb18ca17942ee831b013d027600680df0bd21774091809d01fa13140f384c7071214e47578441086209348088fd50c7a3e2411785ae8c7b011c66f8bbf19c23a0c3438c05189e1dbc78c4539898a037c06e862f1ec2332c1c78f0b1cfe3a0c26f83fd022e32f480e8ccd069a24321c4c4c501be0374310831b07c23d8466f838f1cfe137c1fe81e111de3f3452540fd83ce3bdc67183e107ba3fbc809409d8246003402e803f013a079c041867f0ec61bec34580fd02aa411c04e800d0246017401f80df03ce020c33f87630df61a2c07e81550cf61dbc35584c5098e12d402385e90bba0b0c5da8e8309be0e24220824d180e23dc7ea813e8713311466680d50276062407c80fb18b23dac5fc40fd898a00fc66f8bbf09be3cc41c4409f8a96027a04ec1e7196e048c02e803f03ce020c06f8621013a0c6c75780fd19b609847ee8a6c81fb048c02e803f010619f43b887030d761a6406f8fdf0eae09840a88ff7070203a40cf839500ce03e40d880791805027606f85e50bba152c809809d013f14ec5c285ad170d027633e87710d761a6409180df00ba18846718bc31fbe09840a88a6d01d203ac0cf8a6b0c7a3bec04f809d03620a042c985390bb603f4609cf3b180515fe0a88ff714da03a4075819f0af30e042bc857f0c7a129c04f809d1ff1003662b8c1318ca003406f805d007e13140f384c7197631ec2f285dd06360cf461d853b0a961bdc5c2876f0b5a1c2c1fc4c139826315e1e983d707a2079c3ab4c138246003406f805d007e079c041867d0cfe1dc43b186990d761c0c37d868b1876304c5df90471d5e1104161901b03c23f62609c1e700ba048c01f80830cfe1d8c37d8c3b0cfa1dc438186bb0d3219ec3b7870b098a131c6348cd10586304c21a8ccd06a60fd41ca8c57071e332262bc0df00ba328c1c381e118f930ee01f833d0711196681380ea801b196432a800d0d6f0644632465587aa0f447a2400d8cb2079c8098cb71d5e0174091803f010619f43b8870301be19541a9800d18ae3a3c091805d01be19f43b88699203e10e4670400d865e0174091803f010619fc3b186b70cfa1dc434c80df0576002c006832d198603aa32aceaf0cfa1dc438186990246037c02e8c3b18ae098407480f91d1e19546548ca698af336c7ef4c3b8cfa1dc434c867b0ede1c2c332812301be017401f80050016013407580e70312098407c8c571fbe32a461d4e8f870e405a66dc63f03c23212661c531051605fa65bcc710c7e31ca654c2ad028930ee1f2862f0c5613fc61d813316ee16b41fc4ca3824601747fb8c7d03123f0c62c465980ba00fc1e9833d03ce328c65c81250cb1328e0f3833d07a6017401f81230cb3020c33f87630df60e2232ac3e50c5618bc27f80df0c42338c6278fdf099e3f9a1c4c31b063a0c8415d82c1072639b466c414f83c231e206fcca901be053c046808f012229440f28a84829f0e240f78389029e037c6568eaf03e23e9465b43898712053c65484c501ba19642d48cc319b640d474184df194611047ba8f510caa3a3c0c68f4a9e331aac09f4e8f80ba00fc041867f0ec61a2c0c68a85181a3a2e04d9000994717742f3844d1e5a328a66dc1e5198719642d4814f01be32b465b8eaf1f49196606f8cbb03e632a406f84c50712053c263805d008e31946568cb319b62944757844103da3a0c6028119195e304463c8cb706fa026c0a890010d0e1a343b787510d561af409d80e103490e2606f838903e232ec1eb81ef196d0e261f2814f1952131406f862f0c560e2465d83d7196e079481884410862140c32c8cc3024206346044cc387ae017401f80830cfe1d8c345818d208d196602e80dd1e7a303404d8f4d0cb132de0a78ca901be017401f8c7b995a11042188c11196e026c09080d31e310e260f381f301be402a0a7cca9098a037c02e803f0712053c0f88cbb03de0f8466d8a510682046406a80830cf619fc3b787630cca1bec02680050639053e1c48cc301be32a402e803f18f632ec1f081550df61d8c33f80830232038c542814f1d06063461e414f8bba0c6c2f2854b18da14ec0a74c7b871232a426280df1d16330c1c48c7b07b232a426280df01ba18bc31681f303da32cc6478caf18f23c2c741838f17ee076c08b8c4307fa03ec0db88dc98f70e2465484c501be31ec745c34103e6336e65984df196d31ee1c48cc300ba00fc63d80830cfe1d8c37d831d05760b041c9902c98f7037c654811903e629466598e8318850e266618ca9098a131c06f805d007e0f4c19e838903e232ec0f78c8f0b820fe4386870f0ec61b8c37d86850642020c0718ff287130cf41e98cc31952131426380df00ba00fc66a8cbb14a2038c0418c7b071129462ee831b0bca152c5288cda99ab07cc8054cc383c6330a663c53119a9330e06f8ca900ba00fc0f38cbb07c2330c0aa86fb0ec619fc0418119198e07946214cc79d060794659415587c20c6c262803f198e0aec16083931cda05541904cc787c2131401f831d06460d0429d90409987037c0f38cbb198614ec0f28c64998700fc65484c5098e037c18d81e719760cf4661838907c217742f2854b00ba))) (q (q (ReplayFast.packedGroup 6 0x2fc2004c19f001205440758c6b090e31c2006c00d03de068a006c00d0c423edc095800d007e053c75781a303d207c42d7807f0102047402484c507260e3c16382bb05960e5477f8435184e30bc61c8c1f11de139c18e8c330dee113c31e45af9d5e003431085af0afe30ba2d7c6211f6a16ba31ec33d0c7317041fb45af801a00fc6138f411872023c1f080830cfe1d8c37d839305760b2c8268c2c8aff03dc12ec0190725053e12e81a303d23e640a740fd81fa307229ccc9718ea15f464f41a3825618847da81a2870f08bc064425d9f320972163c00d0bba179c093811d0092301c26282c589c6113212ec1f10256068e0068fe28257078c006812b072600647778efc8257079c7cc812a829f00347fe412b801a219461c8c2318423e7a07ec57d1815037e643853b18bd027e79586648093049c0958c1b1dfe30da006c00d011e012407e81e500930034048808f011a027c06f81e300921ada063cc65197617942ee854b195a14ec5c24049809200340478091013e023406380df950a23da063c14f001a023404888f9013e336c0d1409f83ce003404785af191e0126130800d01be1884024886a801b0034063809f04ba3c440f78155031a3e2212ec1f3013f031c00680df0c56188416282c71dee055412e809f04c229b42db8ce31d060adc6278385853628f204fc0c7058e3bdc04f8fa5197632e475783e10a710b1e0f882c70cb215fc1c382c7058a003406f85e90bba18ac31082610c723a0c15b8385147a093414d8441188918e631c9043058d18e606382c7031a3e1a2bfc387058e0b14063809f01be037431783d907be15fc65c8caf098a29447418f0b1cfe0e3c26f83fd022e2fdc47780fb121915fe06383df07b2027c00680df04c215fc4378e6e8aff066c316862119ae3c2c0ed8c01071306dc4b04387858a031c04f80df0bd217743108cb303e20984636838719963abc66983db176a3dbc117824d13a50e1e06381f1013e0f641ef8cd310de3372163c1f1001a323c04f8c99058a031c06f85e90bba18ac1638c931e920f6c64e8e8308820adc12683859faa2862163c0c7013e00341ec83df192e21bc64e42c5818e027c00680df0bd21774315900d1dee055412e82c507c20f7480781e91e8a3a0c29c82b71fa63abc220824d195e0a6c50c42c5990e07a478b425d818e3bdc04f8cdf19ba0f841ee85391d5e334a0aacf4b193d031e0cc800d01fa003406f805d007e323c09180c7193e020c33e867f0ee21d8c34c86bb0e061a2c0aa8c931e9209740f4901918e909766478c9f024629ac6304155801a323c091805d007e031c041867f0ec61bec33e87710e06027c64c815503d231d431e82c7068209748128c9a82ab327c0aa88f6818f07c40068c8f02462eec06f805d007e188463080830cfa19fc3b887630d321aec381868b058a324c7a481ed018e31d47e3857f19390b160068c8f0246037c02e81ed18ea3f1c31e80eb01d20d0419b809901f2326c648803b084e02f204fc00d01be17a42ee8621013e0f4c1eb83d10caa1d5c4a181f31e920e147578441195e31ac162900c870b0f4c66042c5849a3054131c261045e274a04fc00d0c72027c0f78263031a4082131c00d013e03f60f78384813f18e407e80df00ba00fc310809f0d0e07a41c48123010619fc3b1868b070e170431f8a6f04c6098416243878c721a1c0f4805d007e037c07e809f0712048c041867d0ee21aec34c80dd070d1a1e04f863901fa037c5258bbd02460484343809c977b027c32c805d007e020c33f87630d16027c07e8bbd0c7e06348238c70977b18e478b809e871332ec6568c790b823abc1c44387990e3f341c34a4b8bca1774668854b1495027e006863901fa037c02e803f191e324c64f809f024607a40418c610cfe1d8c3458a6b9fea031e2208431018d18e60f981f101fa18e40918121013a32b4343c441182118e635b805d007e1a1c041867d0ee21aec34c8bbf0c711a1e00681f1070b064463040fd801a037c2f285dd06361a1c07e81ef1e22152c525838518c214ec2d68b8481fb0034343833d01be00fc53581e9013e03f4091809d197613142e08a4b098e331a07ec68714d607a406f800d013e0cf402e803f010619ec33e876f0ee21c2c3818bbd197631e42e080fd07ee400c6574bbd8d0e29ac0f4805d007e020c33e87710d761a6433d876f0e16037c006809f067a2ef45dfc261070d2ef664385c107f218fc26384c5190929ae00686870636037c02e803f0bca17742a58a6b0106048c65d8a4b191d29ae33f87630df630ea525c5c1070923de6478ff5193d1a1e0f9800d03e21a1c0918cd48d0f0cf402e803f0c72020c33e87710d321aec31e838704c219660c68c648c7b017401f800d010619fc3b186fb0cfa1dc434c819b01be3f1c32c46398c7207b481d4639801a16be0f68c74871332bc2be8b8a870f037c02e862101d629bc00481fd033d027e3108fc7013e327a1c2cb8b0b6a2e1a163cc8f0c7e327a006c1e300190b1601f905084c718846678c8519c63abc1308fe119ad097606f805d19c632146628cd701fb0b041c3409fa01229b204ec123024a32e2006c1e501be027400681e71f4a027c7f2400d801a027406f805d007e03f465c8a510232079c04f8083195a19fc220876318221a2c74540fd813a2ef463280df00ba) (ReplayFast.packedGroup 6 0x174316862103b60dfc07181b7011225843df8967090e0df4638808302a21a0a1bfc00d0c423a241c48bc4858f0984741800d0c5a18845e98c9d090e3c340ec8c5512c206e479d8bf484c700347a18bd0818f031400f812300ba00343158621056e031c5e78c5f18c230f4130829b01261f745228a3d06f60df42438a39010631c433d84c50ede131c1fe86ab027a03ec7c98bee818f18ac00f82b7018a031c26284c704c60b1c130837f1e120e12227c3fd00a50e1626f800d0c422f2c5f08f770536291451e837b06fa28e416183c107fa2f1c5ec8a3708820ccc5ed437f803e0314063862b056e13142638263064700347848bd2858f00347848bd084c7010c091805d0c5e18b431081db022e0b1c13081510646098c1bf8beb036e02244b3819f06fa31421bfc37f04c2098c317862d0c420a6c7f48a4517da0dec0178a391d020f321bfc00d0c422f2c8148bc4864700347a18bd2858f048c02e8c7517e230fc07d80890536097e09e890511fe1ac41be8c1882ff1a0404140c78c56007c15b80c71e1218bc316862103b6045c0bf826104be098c2438c4d20523002131c621147a258414d81b717d5097e3108c4117ea327407d848711e505fe63a8bf1187e321407d829b090e23fa063c00d0c422f445e98bcb1d1209841c240c5803e031c0628c5f04c23c246308c5f18da18bc316862103b60f2c5f7839b036e257a062c01f018e03140a78f0902fd096e1e88f828347151c2dc417f898a138c26384b5008618bc316862103b60f2c0d1826102fe32645fe81b712ce25841bd895e82ff010c091805d07a2096c5fa8bff012e020c161867f17ce1d8c0bf8f6c84b70f44130804302460174310808b0736020c4af867b036e06e43b78c550e1600bc1fa832f00a1068e091805d18ea2fc46408c8301120f440418fff0cfe31f43b1817f85820ce4793414f9e1218bc316862103b60f2c0a7826101c605fc64c8cdd036e121c4b040e38c5a076c3108bf51802121c071896082ff18841cd895f14ae06dc2438c9c829f18b40ed8c7517e23214640848707362634071cf0d17d9031600f80c70c5e18ac15b80c50056038c26280fd8a06039623a805081c7010c091805d01c609840a880fd0cfa1dc435d819f0362039207ec0fd1932312466e80931f9d03f61e88083012e025462040e5805618bc2ee862d0bce01dc7b183c506d20d7422340e38c5618bc27f8c75187e3214640829b090e133c55a40c58c56007c15b862f0bd2177431683cb022e038c2628503086a093406240e38c5a076c317862b0c4213fc072826101c6121c4798a5714d228f44b08067026a2faa072c62b0c5e13fc63a8bf1187e3214640839b0536133c55040c7824601740068bcf17be2f445e98043012e0f441308151010619f434087710ea21aec370819f036206dc5e28f3b04c2048c006862f0c562f2c063829b098a0a34281822f086a2f1a06fccb3195e18bc3168bf70796045c1cd80fb12390316317862d0c420f2c08b80e504c2031407e822f18da30f406f8bee81fb18846038c1701be2f9a072cc81187e317c5f88c0b073603ec11788e681c718846008c4d19ba037e07d839b11e1031e315862f09fe00343108e8917c62f7c5e584cf14d1031631089db13a60dec4e7409d801a2f94036c63f17c5007e0f0801e80cb004c02740499ece01b200fc5e50bba188400f81e71ffa048c090809d195e319463c8cbb182211042be854b195a031c29d80e314fd007e7a0800d0092079c7fe80df034606942f485dd049a1884130801f18d6305466c804302a2026c11789db0b6a05fc35c87310d1e032200fc2610bd217741268621003e019453680fd0afa08bc639406584c2053c00f862100ca131421880e518e630247c48c6f0afa01ec020809b0da61dc46318a450d120ab406280d118790396130862f0c561884021822f183a03f48088c0f00f61b4c3b88a450cfa0ab40418503180e0d84043805300562f9a032c487202a08bc638401f84c218843e789d313b60df407e857d06fe026c639815105860324346868b0ea21d8c32b86bd0d36003c0cf80e5003e01940d880f900e6300a0d1c00d034606967a18bd6834717740f385e50a96037c7fe85e9009209343108261034631ac60a8cd91cda08bc4ec41a381be079c7fe82610bd21774024824d1f36053c2ee85e7098a113423a8056829f00343108bcf178e319c5f240df83ce3ff42f485dd009209340068bd118f231fc62f8c0b190e08bc1ee80df1fe20b0c0a78e8306c230fc0438f9317e1053e21884c5001a2f44317862b0c5a3204281808b17e200ac0a783c506ba014a0a7c02b022601d206fcc87177217942ee862118fa152c06f89d9142e28ac095c25f04b61224242863b0af615d42ed40e98bd21774126800d0c422f3c5e38bd71d12098a024c04903ce3ff47a1800d0bca17743108bcf17ae2f745f282610afa29b474484410a963f445ed40098e061aec34c8487001a2f3c5eb8bb302a209847fb81a5001203ac2bc80e880ff00345e5809517bd01267a0800d17a231fc62f804303ce321c1ee804900fe04ac63f407f8106401c741807f1901012663f81e7190e0f7462f8043001a2f447a08c3f0256020c04380488257321c1ee8c5f008619fc3b186fb200e110463e82c101be0c8a02cc03100b101fe04580499e12)) (q (ReplayFast.packedGroup 6 0xc7a034c05b00d10e0e0308382863b011418e4321808a0c82064c04101910e06030838080d7016c03544218bee108220fc5f7083d10762fb841c883717dc20d46839c9e2382340c27d1c9119fe3b587608cfb1dac368467b8ed61a4a330c76b0e810c8e3bb83228cb31ddc36146578eee1a82007c763001d19563b1871c8ca71dbc7f6463d8ede1c0231dc6f10ddd18a637886dc8bb71bc436445af8de21aa22bdc73b0e7115e639d872a8aef1cec38c45758e761a9a29cc7590e9512263ac8706890b1e0c3a2444f8dc61c821f3c6e30e1d0f763a8872e87131d4438f43878ea21ac21c2c7710de90dfe3bf862886fb1df431443238eea18a2163c7730c510a6e3bd8628851b1de4314400f8ca6003a139c6070cc109c6310827084df188413942638c4209ba12fc37900f500360068f3284b700345f24207801a2f82100c00d17bd07ee0068bda83eb00345ec41a5801a2f4a0d1c00d17a1067e0068bce82ab00345e54151801a2f1a0a7c00d178904ae0068bc881fb00345eb40e981aa04ea072c7590d89038e3268e6281bf11e474f40c78c9a399204ec01906590226271814680f70794004406d8ede1a5a004cf990011007e0068bd48013007c00481e903e23ff200fc01f001a069200fcf43003e01ec00481e903e200345e98bdd17ca01b474180e480f700240f4800d003e01ec5eb8caf18f207c465d857d01123d8c65d8c8f001a2f5c2f285dd06c2150465685bf1ef1022603d8caf001207a463c81f1197615f4621800d17ae3c2406f407b8c56007c15b800903d2188403d8c97188e31fc14d8261148a07c407e8cd88107055c0bc407b8012007c31582b71e8607a40068bd303e203a2032c32908990146018804e803f078c004c01f0012308c0c78c268013002400f8c65031e323a004c01f001231ac64b800d018e2f72021ca47051627c2004c01f0012022404e8e8300ca054403d812b07ba048c02e800d0c42038c0218bcf0ebe31b42e0814b005a131c028832f07f21c3c371868504b60a1c3f4404380ba048c00f800901120274741806502a201ec09580e31e86010c1ee8e83001a17a42ee86211e7e2f7c04185c10cfe1d8c37d814f049a2f1c117828713b9053e0068e8317be010c1ee844117b6052c160853b063e138c19c8be081c7038c0a7407b803e0024044809d00ca01ec74181511e8603920a8c12300ba327c6398cdf00860f4404b80830cfa1dc435d8151001a038c5f2415180ba321c7e68151033e06c40db8c1280cb3a0c091805d05323c3c0fa812b029e3c24786862d0c4201920a7c00d0c422f3c0218207036206bc0ac8bcc81cb00343108bd117be09842be8fb081c71884786814f009d027600f800d013a2f746358c97018f3c34063409d803e002407180e5013a18b4310806d1e1a01960ef8065035d01b6006806c81cb04ac0068be51e1a0392095c00d0c422f4c786812b029f004c0158fb3035d04ae006804f17a5038e004809d003e0224095800901c6401a095c00d17a631d4163814e81cb068c63940898c56007c15b800902460174006862f01122f746358c9719b2311c021829b0126411466b812b00c600ac26280e50a0607ec35887510d023e54041412b992e311c049805d0c5e2fec08b80fb120a13142db84c7185503f62d68a46811318ac00f82b700120554095808901fa00347848bca81fb048c02e800d0c5e18ac14d809301fa31cc5e78f8900561314072850303f61ac43a88681010601047ab8441181103f6049829b02460174317862b008608041ee80830cf61dbc355825f005613140fd80fc84bf048c02e809300860f74041867f0ec61bec00682c3178e11047a78bda8403010c049829b02460174006862f0c562f9401584c501ca140c0fd86af0d621d8c3a8868b0d02020c1ec857701360e1a0fdc4c7005604f407c844f00e9068e0c38c5c811312d4091805d0c5e045c26284c7034630f46278fd317d6010c0448083058619fc603876308821bec7a78c448347048c02e829b0126068c5f780fb0f52097a0d1c12300ba010c12f80fb18060f74161808317ce19fc7b68763058240ca095c01f001204ac04ecf09013904ae31582b70c5e045c0958c4f0c7e3132095c6210536068c31f8bc1180203ec47f88ed025624120d1cce31806121c07d88fe82ab31846208155193e18fc64e83230086048c02e8bf5010e020c33f87630df60b0c60684411ea903a6006862117ca2f445e5857d04c23c8a03dc5e90bba188429c8c6118ea3f1c0aa8c9f0fca29b4522863f051201ec3698c9d0ee2093435a84411f0a324a004c1ed0011031e0c38c5a818b00345e68bce8013007c091805d001a00245ee8c6b18fe010c0a88261018a3c2463f8c97001a2f74317862d0c42076c5fd81b7011225840cf86bb0ee219f404184bf19ae3a0c66983cb07a6257c66483e7074225741ae8cbe818b31fc130800d17ba325c317862b056e311c14d80c50056031c26280e50a06014c2f285dd06c2068a063c621147a00345ee862f0c56335c25c8a3f01ca13f2062cc7f192e18b4310902a8013007c06280c71d06098c16380e31e120984741812300ba00343108bcf01d23a245f1804302a20f6c00487710cfa1b7c04181fb040228f20fdc2610246017414c828d045a033404c80eb0d3a1d4435e81fb033d038e130801f0246) (ReplayFast.packedGroup 6 0x35ea5fccd69036e375a5fbc28d0ed221925fac37b0b012fc61bd848a97df11645f6c40b08392fae1bd858697cf02fc11a46d98a721b625f2c17503b92f8e0ce8be18fba160a5efc7810c852f4613c8bd097bb0a6c32f85c68cbb19743c34bdb8cba1b5a5ecc4b909192f5e010804d1f821a1233fc67f0f0d2f56205886b90d60a325e2cbc508352f4e2c985b506461e145e64bd18b2606741638f8104c9058e0b181650be12f3e392873509a92f362ff86429797159c2b08b10977f15542ad854f16152ee6283851c976b00f43784a6d94da095a5d9c27d03fe39e23a5c74b063929b6303814b089f11dc75e4237889e19b2118c2310ba608da4afc021073601aa1c0c4870701250e2bd837c923b00f400e48ef8a2220d630685f09067160c418c2830336098a414c5790f161ca429c85ad0b0220862e78640903311bc23a8310901b0a3c10c826290131354402c57b0f151ed638a87868eff12a43b14777895210a21d4c5ad0c850b963bb88210efe20d432483a901be0b923bbc81900ba018402f849511ee1ddc394477d885217ac29343a990320ea441084b908a61254030805d11ee1c9439a84d30efe20d423c894287531dfc23b8834863309dc5d942e58efe20d4172864910420c64406849d100a115447743a785a20cb218cc2e50c660c6435b42e5900a0174030805b05ca20841d484930efa203425784b110121ed440c83ed11ee1ca439684890b5e0e9c312810887530c643bf88350752203421485e10c2d1fee12a87c98c0e186a172c77f106a0b943e48a6d050209f43da87fb028609541d2c2b903ca0ad2172c80512be0c6417288290b4618dc1d485e708522032172c80512be018402d891d0c6e162c2d28809106620c417283a494db018402d805f106616640fe81c10d8212145da495f89521df4406491d8efe20d42ee861686330c641d4880d061220a45e588048eef14e45dc43a990320174030891d0ec10c6640483190752129c4af43a587de1ddc4ed83a487530b7402d8061101229b41d48705090a018402f8bb88633202416e806100b62034251831914da0ea218cc05d00c21c147638bbe861f0c3c00a83189797158c4194bc9806e0ee41658310978f17b42964bc58aee0df25e1c6490c6d247641987290a72018402f8bb48efb124c48e88210efa12ac393880910321c541718bc18816107a48ec05d00c224745dfc7611031247640c87250e6a115424984b9123a134a5dec4b9092a13525ddc58f0eed2ee64198bb5906229462c68a5097670a1c13445858b260b1c2428584950b183c2284a7f8c1e0922536c597106529ae144823491f30a6c29c858691c317ac2948527007a0b3418847e3890a1b023bfc77f10311e6e184852c8eff1dfc24d849714d51dfe02e805b0f3618943bf810914fd1dfe34f805d1032018476384910ec2203420488f910421df43bf88328f37206447c882114da2a1447087b504fe09ec3fd87e30c9a188431b84a90f352a1640c85f300ba018402d82c706fa3b1c2ba8761021229aa536c81911f220842f9805d00c218d44198a6d0f922a141638ec70ec2124440684090efd2a161408a7f91c21ed2536c5a30ac220a2470c81901721e6e406879b08be2382535c7b501722032528c5ad0b09292e38a86d6948b19340a182b494570a0c1384a198aea0df24edc4850e09274e39a84d291f323e4232879a92cf0c0c75c495f81721ed247cc8f91031250e402891d87e620ca486c50f003923e62fd805d00c212e43b8848e91ef12e424748ef91c22062473c5770eda3b32470c05d00c21d84437c40b0e4e21ae38a841c90cb17ec76647378e6a1cdc3898769083a174476647e987e2165c1d347e58a1e143400e477389421dca3eec485058d1f3e1f284d28f7f115c20e4761892e1d823d4cc4b053d1e0e0ff81c08eff15b42b08805105211ec778477d80ba018424984a910321d84406477b9f021a7a3bcc21304c51dde030805f0ed51dd60b581c28ee7017402d827f026a041a3b8c7270edf1da4766476b8a0e161a3b1c64d0c6d1d8620584908ebf00dc03a4759871e0e4c1658e928eaf19c437c4751804a0cdc18f874b813e0132015c02b00e914062d283cc89f7140431984fa8deb01a437a813a8e8b028c08680ee86d70dac02b47418a2a17c239dc2d505a617c239cc05f1e491cc615886368d6f103c21441d383a61ada397c67f0e4e122a395c2af0c6d1c86108822a86c70d8c029471f87aa194a38ec02106920e8438cc04d0e1f3f0403547078d9a0a72381c4af0c6d1c0605e80a504550bfe238840f05fd1bee26883f48def0af418e46f58ce21ab2378c69b06291bbe251837e8dc7126473c41a1804202140d046e1874201aa36fc4d102751b7679c8f8a8da7075431b46d19f020b1a364c2c906211b1600d83128d87056c0bc46bd899a04ec7d58f8a8d77194c79046b98ca640da35bc3c300ed1ad631d837e8d631654191415d82ba1472354c3010b423b0429346a7878201da33bc2c906290686034867703411a861bf869d8c760a7a34dc2cf059a17c234cc37d0af6134a064c09b01911a5e30782468d27049478d404980b60122328c0910ca11a3e1ea8fd68d1b1884758468b82364002343c3d3207d1a1602d9048809b00fc026451d8bea14720d0c05f0341039e02e80e681d70174075431f808a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2e2c78f4a9dc315d47704f8584323e0e14a82629db73b6c490849f12793b6e25384a1166d1ea676d829e89930a2472987a90eca132476c4f7b89721c9c3c388f71dce28ae06e8a2a9ef30a2473c4f7783f239e2794c5b51e523dd67838bcc924b266424a899a9247248c24a849b1249248e5a584a112453bf677e84469edf3ca47838f569edb16741914f61894a3d827b3c497093a2dda7b2c2e917893d8624b849d12553d7e3108e729eaf16d42ff86409eab102c5e24f5184fa0df27a7c497094612745934f4d81ba09ba7a5c59312e91dae0cd876a9e333c643a14f4983d2091a7a2c4a3053524362978529061624327a0cc611de1250e09c89429e7f17b43464f3d8c1a092a79dc63b1f792f162fb8bc49e67182c19484469e6316a47784f258b1e3c92794c5090b6a1602793c219051e09c259ccb390b3a166c4c94b399376167c59c4f258b2616444c841c39cce070a791c929094e2c92790c1350d413c6e144829e9e3315dc2104f1786da00c41ba469d8d3a1e32788c04f003d22ee09a81311175337e66f8900908f04d44234f0f8ac2158c58b47a985121ea2780c0dd022d3bf62f585409df7105400e4ef79f8a3b323b5c58f0ed53bc630082890c851efe3b387130f7d33762bb874291f323e42e585cd0b0e310c24848f9858e23e47638cdc82cb05940ac85289dd3006c1c947718bf6115c3b88e749d8317ac2ef84469d7b0c04616424984923ac605480f09d53311c1c94e9f81ba09c2745ce8b16d93a3e3038479088d3a2e2d88b669d1316b42da8b109d0716b42da8b969d0316b42da8b689ceb102c6134e6f803a0884736c4170be1393e20587611c933b2420d4a85882e032c5424e23973a12e45c647339d8e1cca473c8e70841388628586050a85162628485b50b1137561438a7c9af72c3c58a4d6987fa120427c4d41860214b2681ca510b5a33d629c87890c851ea63d48e5299c716541bf4ce18b1a2ea23eeca510b1a1f7266fc13310f530e62fa8c38999f04d40824cc98b1a163c5c94cbd85163e847d686429873163c61c4c55890a294261cc50711f130c65d88595174d1bd604386f48d7b047c35e473982461ce232dc3df0cb530860488c5497f3163c61041b383662fe2074c08d01d130be2c78cc897df09ec65e4bcb892e2fba3a3c5ad0e8d20a62c688288a9f153c5e546e181161b8247bc49511ed1c76045871c8d1f025434744d7892a135a5ffc4a917fd057e0af8cce879f12cc1e74bb98b1e2ee2612c2891da5308e05480cc8d0b0214342453b80ba01846188eaf185e017c61281e9184607b461c85e50bba14ea23bc5f31ce90eee3248476839b0eec0e68077002a0e3266ec5d50921152e2f782748a7714ec2a582e499b7017403084090922205261bc143186d336673381c099af08641234cd588fa186a669c4710851334632c81c0999f08e40c24ccd82ae0612536c2a714d9332e109827099930ba45dc4cc7998e33242cb8595167133266638ba50b362d12663c58d0b22163c59d45578ac6155c2b68ba2961f16c42d68b0e962715bc2ac8b1299033aa41a18c80998b15c42b78b0c998715342b1856116252efe5868bbf160d33060168e94997f05640bc4cbd89363ba265dc5f10d3632e6289801c996f02a47814cb38422311a11dc0a104760332657c60b0a81196e02e8045024a196c6274cad892e102c20d4ca9840604fa4a1c94309b1329e22685eb0a8d328e15184d9193f15ec3764c9d8b4239ca275c4f109d618da64dc1291f1532660ff827d054532461a78c90992f19c40344c93873e01aa2a4c5491a960d1c6a8454986761522648c3551c7d321e1aa8d36990b321469b834d1c4132161a083331a69320e068811b027d012601481b700912fb624b8bec99030d541ab8e44889f181c2274c7f8a1614a263ec5eb0bbe11322a4c3351a9915162a485df0a8931ee19b8e2298f317ec32043cf8b4a01c41e74c7598e234da639c49d09a91afe012804d05e20e1433340c3892a3dca060c0c301821afa638c33d069238823abc75700d5094e3048253181d31be2d1863698db181c12a8c0e8ff7192c3fd4c6b84060a8a3a8c2bd0ea131a60c381891a5d319e69e80d119e931961448ed318c30a7462fc63b0f19316e62d8d01031e340a62ecc5b1a02062c67f4c5b832206646dc4c59831a06246ea4bc78b4605d45e3822a98af142c2a34c558cd61bf419e831d000a0132628c21904e1313e15e8333063931360188f0098970ee4624c2cb0719032609080c8988f105416c85f0988b00ec1898317084e0dd2621c5390e511c8e39181069883188431b4c3f8b3e0e8a61ec40f1877183c2f84c37895a13fa3a3c58d097230dc2ea85d10e8e160261bc4b90b1a20a46134c33822e00cc03b4c2d8a16149a615c60f088d309e24a84b9091530862d68bb90a0e1cfc2428580983f169403881da983b0bdc183801c9837167413e816b03f2071260cce271a820cdc7164c178c0e303a60acd191be20cdc6f9457d9bc637d42be8dfc9827192c06f4c118c0a303e3258618980b12742fb8c04981b14a42f6822a9817250c26a447788ee1f22602c20f180930261fe8502980f39743214c0585162f421e5c4b30795300e3b38c018e2610725f2c5a317c92ffe23d842880cb182c0324bfd86fe16bc0844bfb8ede0a320d9c1b90366) (ReplayFast.packedGroup 6 0x17e6205821301722c74320864b04aa186474c85f90c0a1a3408684531d060ad420e8283180e1c42320c5f7200e02e458e82e30c822cd48138aa1131e09f473c828305121de45018c9583d218241288cd6966b17dc10980b5200e02e431087dd166a3ffc30380df0be218c42ac8417203e26ca59ac213016a02e4310827d0ab23ffc06f8ac3113b18c443746418bee2cd456389b704fa07e41638e791d8e0a0c773900a8a970b8c64a80b91ca22274728854b1da212e410984950e8e16b41bd88a308b230043c2901b0c82191c50285f9050620341278f489da32d2446b837b1cea39c63938715179539462a58c1305c5152e171854b192b0c048174c558a1a39da576c27d08b240fa500c27d027215b679d837e8a9702e42b6854b113b2c941bd874716e1152e2b684b9113a17dc2b68fd709721254171874706f62a9c4cb903b04fa114c2a59014913b102c2fb8adb139639c45a4456d85c602e425c856d113a2bb43a3845306f62a744c5820304fa31945008c3f8c0e094430e4aed897212545768fdf113b082c44e4aed953a262c44a813909aa327c7de489da0222ac472889a1164607e41bd9035071e32522b6c213016a3ffc2fb840b0836116425c86210ada1d1c1bd80df0c6221bc2ac889c90df18142f88417203d15b645088811ce2216220dc213092a1a3406e886f17b10b8e171841b208a106c17180b90ada15cc580456d8ede2bb42b68b6c88370b8c81c80b916de2c5c5c68b9d093a106c25c8ed085c70b8c61f85730ade2be261fc2e320722bec2b88b8e88ab10542f842e385c6059422a47338ade2bba22ac4550e6526e62b78b5c8e6715cc2b78b0288ab15cc05c876f207a2b72171c16505c5106e2d0902c85c740e410980b9163a3f5c20d8b3713722c145af82e30bee2e7c1bd83ef0b5a1f7480e8c3f0b8e1c140da8c5488373f5c10980b50172188420d8b2515e21a3406e80ed0e65106e7eb9049083611546008734883712e482484550836134c1f98b48a0932b947ef8b18a08f411c5ec4ee781ba332a3b7c4b9093a17ec22b876f0e4e1e1c5ec8ee7208f03741418ccaa05b115424e8213016a1a3406e8bd90e4e1c5465682dd20593b467688b469803102c600503b932e2a9c13e8c0b0272228a399c4b906f60fb47b7873308c240ec5b5504595ee15b45c5503b8a16182c2f884152075410e13e9042a07340e40b2c06f205e0bec0b250438b5a07fc5ee41658b420594109827501da39dc48650419d8e123281fc139181539c613e8e70a073084c05a80b90d1a03b47ff9039207540f61bd874715dd40ee1888e770a5540e620a86210c0e3ffc2f84ed185c60fb422a8ed1195940de393871519591d6e2bd875aa06b161c5a9503387e20fb457750318b5a3bc2817c06f0b4240b67ff8526a05707a411e8262a0530c1c295502783fa263a812c2190d19408e2518b34a04307e4632501f8a1630b429488e1183a0ca40ab8546a03b1d543a98f051cba29444188fc6a03716b430086409f4f0c8c7d35015940a0a245a385ad06461e143234caf865216a4657500f8a164052419c32906e9152e7eb837d0af22f6406e900f132e08647eb82c7090a20cc5a184c50a954066318852ea02f142c2955015865232ba79fc39b0b8d152e79f83290c16151c22381e90a9520ce5e985b50a1220ca7a7c13905452c767a78b1c8837102c1bd845505c60fb420d83a309121c5a809c1ff05454046808859f0b22267a808cb210b26262a807c37b1ce940362058e5ea017102c73050098026006c1884b1d963a127c24a8b1a963b2c7424c8b4a9d933b245ec48358a1620d23b8c37b0ee13f4e7e985910b2626325ecc40b17b1401e80385910b26263a803cb330b3e26d2801cfd9064540068008ff488b7115c22d845f111101be25985a1002a01bc1858fe4a003116422e8b049fff143c2868fee9d0f3c547434ffd893a125c5bd4ff983f20a727fbc49d092e2ad27fac8c3112611544574e4f892e393a0b2c1651fdd3fce24a8b548b5714242d5858297f717cc5fd4733892a134c399848e8b0f0dec2c34ff1843e09c27f7c21f1fdb00747f5c0ed0d19087e10f822100393fa628781669fcf2ec40ff89c89fcb0e4c1e64fe3936a2b140ff829c8dc72d145998b9b136a2ddc56281ff0dc531e62d68c789fc3188410f850f0be13f7e1bd8746968b2d142c885930b1a26527eec5090b6a20cc5e64fd99fb22e2c2c989ac9fb316342cc89aa9f833f042c9858d13953f5e7eb85910b26265a7ebc9c90b3e2d1a7a6c19b1e993f4e4d5859f1655318663086429fa3142c19647dd86f612643ee829b058e066c29c8e5d04c60a0c7e34fcf881e11cc2144fcd8b423af27c9cef1051231822c3c495058e3b1c14d8539097223dc61380dd0baa17442c38f7303363e4a7e3c5ad0b02173c3214fc586463f0e37382a29f832ec42cc89c89f6f127424a8b509977188400e821f19752d167db8b450b3e271a7dbc5970b32264a5d2cba50b3216544dd4ba5974a16744e34fb1893e12545954f7b8ede3dea667c4a1199d3eb624f849516513eae2848ba29f4b28741448abe9f3f183428985f09f373e6c5bd849b12793e6e24a84a112653e560f48262928709f44a14f93850609ba7c7c0dd04e93aee75d8ecc9f1b2b24250890897ef17cc5fb4f89835607727c3c60b0be1)) (q (ReplayFast.packedGroup 6 0x7b42a248c780c6306a44dcabf1316220a437c2571d411cfe39f8bb88b0f337461744c3874a161c0b284c3118e130c2c3816511362dcc4378ac09137130c2c38165143e226c463c0b916ad226e261858702ca26c45608b9116e607e444d486f8b0e05942618b91136209f42c985f7092e102c14687150c120944437489b84fa164c2fb84971ef1135e14485ad1e81130e1d280b909ae161c5cd89b5158a09f42ce85f516b63d9c19186e70c0e130c5108251112a0a0c7f144c3936a2b1413e82891fc50f760bf83dd0985225610c8f9519ad135e2c785f50b0e084c05c83a5112a135c4d28973136e266c2d68497058e158c72e848512fe3bc47ee847912aa26cc44bc2511d2d135e05c858f0bea225c2b28ac716ba125c14d80e502d607e426b882090df21bc30e48978aca2de244ac8950aca26da44ac27d0aca2b1a43dc5a71881208613e8f768b0f161c1d2c64b04aa215c08683a49013202432245f9953a3c1c323458782ca21ec2fc85868ebb20842c1458791a622744e389911f5a02e444a85870bee1d745b145878b0e225c463489591362c7c44a84b9027217dc6054991913a02e45908b8091a72334469827d132226ec7ef89bc91a72b344698aa2938f2b345518ab711a70dec3a38ace8bf315942fa816510f6227455285f9017212e45a789c711a62b5c2c349c7842617d444b827d138e22ac4d04897827212e424a85871816116444b4b4f914212542fa8139112a302c13e8994912b116444a4ad784fa21622fcc87b02ca22742b285f8954b159443d898d01722b5c1098aa51562227c22c8880931b159455e48ab88b2227a43dc165163a22ac43d8acf170226f425c849504fa02e44648b63027217dc4c6487b9156059458e80b9137221ec590875d0bee2d3c4dd88c715db12e45764b4f897216b459a827d169e215259ac4b90bee0c8c59a878510411d76303899d114e2d840ff827d097204e42d6875d0b8e0fcc57484790c3a09446328a0a964326e44d388b3169a09f409c85f7164121ee4ba8ab710f62ab425c84590ae22a4c23c820b03fa131470c48ab82ca2c742b285f9097202e4455885912f62d3c4d048ab82ca2c7405c85650bf212e424a85f511562b5c4698aed16d9263622c8c0a9157059458e80b9042615942fc84950bea22ac4298579131a2f6458dc0dd0d19263650088ac915705942598b1d017215942fc88811562263458d84791102116425c84950e6a1e1426a84d31eae04b41f28ad306520db41ba82dd1e123c0445545f98172274c2fc4b4f827211646398b4b8e6a2c6e3898bca8ebb09f458d875c967311e430e4b358972125419182c70f0a3b1c242864717b2160c1418f4c965709f47a74b2186461b9c8094b1d974a16342c9858f13792c6e31d9012957712744924aa199ea2a762838582940707fc66c49d3893a12545a949b9893a12545a6498f85ce3d524c6cacf0ad62a624c5c4591155225e7db889692871b9c32c81be919b2adc13e89a6916b1d846218580915740dc80643a386f60e8a44fc37b05d232b4727871701ba14e43b58274913b3c9459c473f9d8e1cfa44bcb61155e267c44b88aa912b225454e898b163e225e2fa8a0090df114c20e485784261a32429c5931ea11d4e2318af08dc707e41bf8e790bb6135e14184d7037d190620a8e768bf317e42fb8b528aab0a0c26bc19b0ef1106e101896c85c71b9c7de416585c6059420d856f16f1106e1718165017226e40b285fb05c615bc30988c085c7106c2d082e31d7a059405c84d70c822e2c2aa8b848c831dbc5b6855516cd135e2d08ebd0c82135c5a98555169d135e7ec849d09ad19062d08ebd0ede15bc2a5c55d16d1106e0b280b90836152c2b78b8a8a971dbc2b78b6c883702e458e8165168a106c26bc56f042602d43108b5308ae17ec7ff8ecd0ece1d943898f051cba3f744298b86883702e40b282130ede15bc2fd8b23115a0dec2328f7a82cb0b8c05c854b08362e745ad85f702ca304c4da8ac504fa1b8c14182890ef23254510441b82ca152c20d8b8d097202e45b78b471f6e2ec41f888d508b230044e9441b81723edc171841b16a226ac7e98b2b0bee22d45c5845907e2250c6098aba88372d1417180b90c82106c4cf8b2111560fc426b8c13155d135e09c8fbd193e135a20dc2131f6e102c20d82551d321a3422980dd1d92107220dc5f7042602d47ff8fb70c42106c22c8857113e21fc1f880df0eb618c42d8886f119919065b688d308b2106a2a5c2e30172152c32089a516f62d2c2c985f702ca2de458e81fd0ea6304c55a4753934a09f473c828305121de464a8a128c8305942a580b9163a3f4c3208b2f135e2d5405a8fff171e084c31085ad07e222e40fe84590b8e1d543a987131e0a39747ee8b8910a7182c2f8840908391d6e0ff827d17b9190617180b9163a084c05a8fd30c4219044cc8b1b16a607f47ff83f10b5a171c3aa87531e0a39747ee80df113a2d3a320cc130bee3f4c2fc864107e2263444b8a01153d19062d685f71fa619044b888530406116409c85c70eb61362320c5ad042602d47e9862103fa171c3aa87531e0a0c8c72e827d1fba037c55c86311ffe21ba2fcc9ad116e280455e454b82ca152c17185f9016a3ffc5cf85591732182c1948e568bf30b8c05c8621042602d42fc8fff16ba15645ac889d01bd) (ReplayFast.packedGroup 6 0x4bc4d385f50b5a2d4409684fb07ca325424b875a89f709f409789a7043217d440084fb096a2c6c4ac4b5183fe09f42fa82a30dce0c8c24b880090a72a6c22e88828eb31d6474e456d88a604bc1fe89a7043217d425686210c1e262c2b28adb171e102c24b88530aee2d4413e856c974b15dc31d901316a304b4173841f0c620b7475483c4934f1924772489f8ad2227a1d8c3b10c6d256620584971771227e4ac8c0718062c7405c8c07131617d444f8b8d14662ec456c8497134d2b5e58c845d11ad227e6038257113d250e3058542913f084c0da80b912b2227c603898b025e02d422984ad04561a340bc811101ba006c4a18315096a3f9431884fc931f2dbc46a845d162d256605c8213036a114c09783fd113e301c27d898b096a1a344ac89c914662b647f3827d18c9256606e894312fa26bc4e58497081616b44ac49438bea250c24b840b091a15e43c5885315b6406c4f94943974a2afa44fc213113d1ade310812f095a193431b81430a060efc35b48d3819a1132463c3751e2e013a453c51502c63e0a44fc10d0d191cfe39f8e60913b188456b47dd8a0e16020dac0b903691c9e2a88bae8e2f0ca423a8372836b15a410981b489870ba445342e788ea30220dac12f095a18840da889d17ba0b9c39389c9171a102c38b88cd09851c9e09781b517ba2334173887b025e22742fa88c70fba0f94393889f132e2a9c8218b48918f2274393889f132e2a9c4c78ae48fbb17d423a8727113e265c553827d06460b1c7aa8785090a0b747ee894316851c9e2fa8991165e0a3438a88d285cf06d45ee812f113a12b431089a316de2c9417387178c9a3002173cab304fa2d542fa87dd16e106d660388c7025e06d45b78bb105ce0ff478742e7971a102c24b812f0c9a050c2568c370a0612d423a868d162e03745a841b5918e22540978bc517aa0b9c0da83fd180506d609789c7112a2f5420584970bea0b9c1f283fd083a1c5c2bb85390cbe0df42b58b190b5a171c0da8a9c85cf102c24b812f0c9a050c2568c370a0612d423a868d01ba123439385790e2a1e2c65682e71632306e80d89fe97ab2e3c5ea83fd18f12f563268143095a140c23a8c78978b2dc45ea83fd17892f563268143095a140c23a8bc58ac62bc2463c9c70bea262c46389c915b22e3413e849717a9043e2058497095a03742468761096a0de427d810f078d231e4c588c70aca272a4acc0dd12b23bc43c28725091a043425a84fa918f271c2fa812f118e0f941fe8c1b04fa325424b840b178a0b9c8218b18992b2e3c63cc56315f5306e56d85631535231e4e385f5025e12b460d827d1002125c2058853178a0a6c2bc82dd01ca1a3406e876106f2231c1e34ba584fa3e9450e8b8f0c022e9260dc56515b5304e13e860105122e92603c44f025d300e4e58563131121ee32684ad10f530062d3863697bb04bc25686210b4e2f0a5dcd041058d2e962d681ff18c12dfe12b822a8fc71f8c0e04b7b98be190a34ec62705121a747784b678c0a2bb25a8c2e71c9212324c7c27d131d2bb632484810c2d269e1448bb2919b233424b8499164923365aa84a3165d229e1738ae489872dbc56c8b4704fa3d920b2cc431cc104be576812f02ca130c5ca876f8ade2e4a097c0b902ca130c576812f174e2d843b78b7e825f084c09744c98a12160a097c0b915da05944dc84c9112a04bc576816516f6229c5a684571199229e3b784b9114e11dc3b28e5d18f22d8a466c4c51fd60594576812f16a21d9c4d385931e0a1d9472e8fdd16fa182c06684c3119a102422584510652120a466c16515da2d340978c0316a11326109812f15da059431088cd0c4e188c24a8b67081e2adc45980b70bf611942648ecd142a1d9c3b28f051cba3f7456b8b7c96cf2bb40b289b8919b02e40978aed02ca23344d3859317ee115c23288a6934f26743b789a6919b2d9c466827d0ede26725bdca0b0ede28525b3caad0ede2ada5a8ca1508ee22ca5a7c83105392cce24c8b329697182c2f88b358a2232e2590c2831d3e123258fcf9f00392bb62b4812f817204ba56bc8ef1f3e3fba552c27d2041264655f827d135d04be0b284c3025e2d945ca8aa515a22e0c44a88cb132228a2552cb65174e26fc2c9849d04fa2e0c59a85ad1751250e194836c825f130c0978565173d22ae4a1829c825f04bc44a88aa932326443888bca9157130c4558aa38aca2ec24c8c4b9093a397476390471da522ae2618991115612e424e885701ba2f6439385790e2a1e2c5e588672036235a455c4c31001226e20a85111f0d20062b28b8e89ab0ba478c8c2e825f264424e84c3025e25f442d8459027226bc25c8b4b09a904be24e84c3138e17d40978ad9171a2bb446a412f893a130c4e385f5025e09f4429857910022f6406e8ccb05063dda400c49d140222e22dbc41511dd04be24e82130986271c4018801157e220c25c8459115616dc665877901ba066c5ec889b0e521c9417385390e6a04bc54e45b78426130c55f88831156116425c880110061274141885701ba2f6444d85790e4a0b9c3c587350c8e04be26a84d30b5a16dc09781370d71271e2ce858f139126ee76c8710912b0a3c127860f112926d62d6901b1e0e160a4d9c5ad16e12646261898b8aca2dc233cc67907e9255631e866e91a70ba421045458a9a158c4e289890652))) (q (q (ReplayFast.packedGroup 6 0x290c14589ec8d5b163435685390b023f1c2e587808d5b1e2414d85c90c85198e72682850cc515862fb84a5064504fe09f81b98aba15a42b78ba0827f04045d48559174504062a980ff8aca2eba018c56b1751008e011804c804f00c4213813f020201a4013856080d3319c06a80cf1b35009e2638299006203fc213813f02021ab4013806903721e6406780d103c234923ccc19703c233c2034c08700d2079433a8387027a047408d8cf701aa3672356c101027e109c01882c10d5a06540a046ad825a193431bc22905711586114814085830b0406a80cf1b290b061608cf28283050406a8d908583034469741419a2603446764101827e04b407f808700620a6426381410d5e1ab43658671058202e4080864d0952109c2818403072a01ac00186371f923e2c0a84101858204b4254864d084e0404281446d804201a218fc09b1f150b0618f8299098e03fc04381410d5e19a409f812d0c9a12a421385030062016c197830306b2362c20c84c7053205043578655065e3d6435582c10f3a23242b0856908d90b0620c84c7065e0b043cc85610ade11b22b0ccf91aa6355408d83d90ca50b062b0854d08da354c1608d54863f12a4326812d084e39fc28140e78136039a09fc12d027e028412780cc827f193415a864d1e3903c605180f081ff03e432684a91fa603fc197803101f604fc11bcf1f025504fe31b8101877e100a07fc0fb01f200c4096864d0532131c20c8427016603fc15a82b7049e0404066831f010e04fc6418ceb1b12362c08e8bb682033e6407940ff8952109c0598cfd01f200c420c80f1025a03ec0438299098e03fc080813f190633ac06a8d8b046e11b2080c64d1e063c7207fc64d025a13f4141858b096a03fc0808f709907021c0688c8299fb12a432680fb01f200c462080f3025618da641cc830d5e1954234431f99fa04fa160c2c107b20c7a6c5c021009933f606a80d119d504fe0438cfd1b16008408d80cf1d7604fa7e9c12d0c9a12a423785029f5b019c42d4f9d841e099a7ccc1e10ef1240e02f805d1abd00c6096864d095200c477a805306d2140a422c937108a04e448146df812a1b7a37dc3390df53e0e22f84a517f5302e2508c0a9673181c59c4f7b894a10824cac9970ade265233fc67f0c893dde13f8f1a9edb105c2264f6584f60c8a7b0c24f0e413d5e1d984049eab3b2c246465d8c0219747694f51835204ba31cc0970c713d3608880f082c305840c24f4987be313a7a0c3d3189d1c661ec82c1063913361a6839f0e3103a6266811f01d10aae15586369b23033c6c84f3b841e08ca75dcf7d009935a624e84571d75333e13f8cce986f12ac6b44c2187a63082453c071114d1f762c787dc953b163c54e49238c9a30da3cdcf6112451a4e2d0879a82df168c0b740c1808203021e4c05d0d250f1e1e48635078d1d2e1a4802500991a2e0678c21067a3a8c345800b00061d2a402c5f51ed9134e26988050c893c9624c828c9e3300ec75980bc9e2f080c73c4f0f80760c42783c58b18813c067808bb10b2e2d1a780c58d0b222d22773c4b91da53b661438c609da3032c196844c9d93032c1254c098d4e302275ec50d05fa149a75ac4971ea92176143885c9d5318342a3416f8a1e05bc2944e9f843a03da73ac01d01da3fc222ac60f08a939b681b8e7491df084447741bf833a06fa6e9cf9d0349295e52b8a690932296252bc495093e295a6b8c60b1cd906ee0dd8b5f093e2c920ddc49d09462cda0d9c1b31c0a35c40dd8dd2929b0a24143894c9d3b0a1c1334e99834a3e740044e97833a099272bc03d0a4d1b8601486e09ca305640d742a7854e332a727cec711ed392e7cc81169c930b2c00e4e1987221434165852c9bbf0e4c0044cf585ae0e3266ecc3b0c8330243204cb984fa3fe264fc277050e0a7a64ac2110d2d321e13b8fa09877084461d4c7984f23e82632c0af1ced27ce30686a70be1269e4d389f2939b0a1c4e64c598b3e0712615c2c918012d465a88d0f18b2372a60dcab3050e299a19dc33b190d30263078e6c980f14a4286850f180702bc00e4c01842a085c00e46a78436300a01bc0370d4d10ee21d842f0be12d466008b509807087400e48879806221c2328ae69807117c22b888893e7292414589f2831337e46ef81891a791d4e8008ff50ea62d7a600c193030e34625eec60f082e08742f84bd582ea077a1e5c07107952f166158bb98c1e17bc1234ba5850e392a5a8cde518b2349a4c7c03b131e0c4256bca3b051627924d3c289050e277a4c7c2110d351e1e33e8786931712b45e14959814a39b22a2c5451bca064469348a78966140244fcb131622157458c489d841e05f475a48538406319235bc0ab089915b62518e788a8b063c27dc1991a310e962568762836b13ec44a8569025e12b40da845309f619340a1850307fa1adc2a283a5131d151609784ad036a114c27d864d028613f428184b507fa1adc10983a50d1a2f1406e8bd515ae102c24b848d0af21e2c2b18c1a89f706d4229889f09f6086409784ad0c42103c3078c3d016e10a444e82f9114d13ee2b4889f163a06d4229812f134e13ec4e5812f134e0a543bc81e90a8913ee229812f134e08642fa84ad0c4213ec5b78bb115b223545c6827d08ba102c24b8b1706fa0dfc1fe860f174913ee229812f134e15b44c5885315ae) (ReplayFast.packedGroup 6 0x17b44f74939973e11645b8448b89162b1449c8131117d3e7e4608881026a212276ec8fd0272243a76ac28b1da531d608c8c749d6b009481d49ed8b1a27b20dfc593037d05fe02f817e820315a4080463987ae18e20dac51703693a363268e8c989f0f4c6274e9d83923b526c5c0851b1530de3248c369c83044c03a4e3f821a03c2481c05b1205320e2078c829aa717742f285b90a8e3abc0f980088c8308443204cb38c1e32ca550c58f154117e62c785f8936b16344da475b8b321d6a26ac4a309a9354613b8e9c85cf12ac17347e9893e1fa255dc4c71575352e2868fd097b3125c5ec421b84363e7a651c0391db931d60438fd2863f048418f446d836e11b235ec0d10d79118663a846106820ce41998d4c98eb31d4651834d068a3542651ce3f06a6352a63acd531c81241663a8e2890ff02dc0588b34908f12ac2d083fd06020f12245c48b026604e4482448b908e21fa1cec37d1d6a15e41ce848a84e704d4651423b88e608ec1394ced8c0e11cc30b472b825e16947af46038c0633b21dec3bd0e55134e25c84d2896312c43cc4e45826a391272ac50b1caa315a639c13908b231ca435c5f710d53c763268f1d14893b162568ec49dfb182c1948efc9d3f17dc74f505f8652182c20784469d1b12b4746505d8b4a310278bc27f1e2d3a1e74387769c8b309462f8f769aa7354c722505b880613e27cac1ef1f2916c62d88baf0b6a2ec22d8c5ad0b622eb27f5cfeb1a654166305844c9ccf1a5c06649798b1e16744bc41c58502019c2538e670389415e2fa85f715d13e5e02f8f969f9300ec7e44d0589323412743ce8709f141562858f86a0a7113405088d2a0a336ec6c980cf1a31413e0f481ef0ef1413614b8e0ca0970944390504988fa187a0b2c37b02ca1602189c255077508ee207842900760c4c00c82cf05960b242268f03019a08ec0048c3c99bb084466e50478d9a08ca06cc041007e0362432c46510c913262da84c8a08b08a4125468b87a61a2a476c11b0275236e180879c91b323b446d827711b123b613e827911d9004e00980170179410e05a80af166940fe01d86f0a07b0e4c1e34a9d8c9a310234cc5ad15390e761cb839d0d3140ee1a68f7d81d23df47e5438187b60e0277dc19d0b552f3e0538efa8db3160c36c8264963f0844477c8ef163d1c9e3f281752021159e13d8a1917dd01d601980748ab730046ef85f08aaf2cbc2cf89ae891b125425c8bcf0919153e2a785570e4e159c2ad8ba08e4f155c5d485170aae1c9a81cc017002205e2017c02f00a940de3f2852a9a03340469181971ba140a62859028a06b00e47b0502f842208ac53f817301960072816c131053e18ec253837ea04f174474f50218652315a80fc2cb0725407613f827711e53a7e252886a91530ca423a844888af115c4544e9387fa3a4a6adc2191d3d35666ac8d5b0c7e35226a9c4610692354a80ac5a5080534161bd8829091d01a60348d04a027103c25741c38502167c03384a7038516ae2c685aaa023168c2964ffd833a083c145827904c93fce1448cb89f1309f44024f4d82da3e22661cffd1fe62d7a1e5c5a5079521a60518f4c90bb2174144828b10d10d8e01683628e3f025438f4bbf9d5e0f1a2a7cbbf0a9e330c58c453f8a7a14fc2f848a5823e2292803c3d71eb93f2e04680d5009937561f383f4989f0cc437b466384ee198a1c1c2bf070524761e9870d1eb2313a452c3d51f95221e34d891c812f025c2e283f886430f84190475386ba0162233c1cf006d0b16162845088c311846a7833d1c85118619883371aad116e3a9888708b6119c23088a49b9308ac6c6c039017927ae22f846516ad27666ea8ad093af275c4f5828b1481275e144828713ad1e063c08289050e27624a7c437085a17c24a6c94d129e0a2c4ad4d059b8a34140698d8c9ad727a41458a3e876b0ed43954d0f8d4e29fa674cb9d08b22dba5ebc08517ad328e13f84a11945339e67381910316343a673cdcb032e346242fc85f19d2063c673485f832206646b5485d90ba217a680c18b0322345267fcd011b66064467f4d01832e062c6804d0d850e0a244ea4d0ba00e372468590071b9234324e6c2891399401e0ca81970316345a685c18f1a15237613e827f11b91ed63da8caca0030a1c6aa4fff881e3e1a7fcc3030f313fd61bf863b193d304612a8c109fdf169473945418bc617b42a04bb38b322eca1d5c06707553fae6e080cf1b2d32461a18c909b9306440cc81971b913f9e7ac87189fc7103c237844c9fa703ec09d4fc9884e0c52486c5a112193ec62f1822a96ef168429348f5893e129c47a4b339f622ccc5bb4fc780ea07725bdc28716f6327a7b8c28109420c8a79dc8c307e2228a04fc09f0e313aee1d984029d1b050c27e46f39e561bca726ce8d0e31366e1e0875e8eaf022c38c839b0ead1d2e048874a91532d6423288a888af115c22f88bc9b2b115c22f88c09b2318341264d89850a355613b8e788d6f1adc4694d2592b200720dfc279037d34260d582748d8b004c3624cfd842a08aa67cc20b19e7168c0ba8c7e99e3168c29444af895e0c242144c0998120072676c17d1e75023e0478093012e34220bfc03f011e05fa675c03500ed334e6ef82cb0011320e254846f18cf00ec2144a438516083c13249ed8b5a160a3cec5a10a5d1e662078cd28f03)) (q (ReplayFast.packedGroup 6 0x168c0b78cf12132177c050824c848b03640398f610a5e168c0afc20b1a1501ce77b8b1301b2057c0ab81ef00e6148c60e8cd317b901ce5408ef7048a03640af81ef18aa2c4c308837706e205d40bb824f0c9e0c942168ddf0ab614843b8903d1ce601ca540cef702be055c0f78b1301b23ccc77b81ef18aa2c4c1bb8371042210e453f415f9dee07a484e8b1301b2236c390823d02be0c1c12787791502168c8328c070ebd2a0658988db168a2fdc2b7855d150209dc56948d983c607620afc721047a3bdc0af80d9162631540f4909d06e214ac29783250a1e162c2d18263049e300c46c8bf68ee315bc2ae8bab16822da45cb8771170d3cce18382f70d4e30740658a7e98ab31541148f32a13b15bc2ae8b69093a2e5a799cef71626427406c4c559dee2c4c06c8c550602101262acef71626036484e840516ee3ccc0658c5501b1427e5d585931385427646d8404962715cc3088b130aba2c4277bc0d91dee426e30683291ca942462188e549def036467980d90a1618441088ef71ffe18b429390631d7a0c24848839104163a6277bc50b0906116c4c7802f1ded263e285860d0a52405c31685a1131d1cc639884fea0fb41f475e85270bd617942ef8ca29b8b37140045099983a1f942935097849e425605089ee9da3183c76848bd908a04c409a88bca1233d840598e769e6717b4799507d8a5e14a418687e4a0c700bc02c852e9fc7028473b4f338bbe27ba793ce770a1a337277bc20719b93bae2878736963f14348314a4189462fea4adc97504f229020e1c19b0385236646c8b1f04f60a044ad44578aba115a6e2c07b1ba535a609c8ef698fb09f44b1473781761cda58fc27f11b129ee83e8afc94d3125c24e8a6890cb319c7b1801f13e503662b480d881eb028c07a40d98c2204fc30880310ade183c06c832911922e042fd861316c612a43cc8c831fc60bd4065801d166a1a523b7cdc90026032c63e476d9aa6150a0e2c59f03891cde059801c884707e47dc40d98ede184409f856f01b21844018832903722d8c2118acf049e1cdc7a1801e8847108c4644737842202d48218f870d2b06047544423827217ec6b484b9170106e62078471098a3cca06cc76f01b218442b7893f006206e4211824f159e232409a827f08ca17ec4328ef70eda066434a4423927e1884750803914f62b3c09a88c9029a11946e287370166108c58f47379192119449f84a116c602f439b83291dd612d45424a7b8c1a086414782491e4d03663b790910ade29ec25088c901b22e02849c59903fe4002848c56f127d423e13f85609f0f2f3c7c3508d882a2d2a845c0a301792b9e22f889095bb2b9c56e44bb84f60a2c77384b901c212ec3c2402788de009c8304e87881e12a4743508988de4182743c46f1d0d009e08280270211421e2558502818712e40614fa98c9a3ea278ec1431e39420e8408d9da1062c2a4e6c9cd13c227341458a36819f36746a480cf1b8d42162ce8a008e471c8c24842218442234a56fc40f1695239647284a113e9242e48584a709422b7a485c90f093e242a841d08120f316345844af1833a198a4aecaf1146e09f44ae42a384fe04c4151502d84fe40b2261cb1915ca130c83c8b04a103163c2ca8b1491bb237447e828112d941fe82e81b4a0fb04e4445507b87aa0fd283cc3f11c85292e0708bed14963e72819c5a500e2077274bc2791d2d2b9e8198ae695e309e413b896c89872bc42618b0ca0ef04d444442d7835612cc0389077059a0b5c2805077814e0072776c10d02890be617c8eec980702d46015075857a0bba606c1750b4630327b4c5a101c5343e3268f6897eb16445fa4cef9d46308262ec60105162022160c27b1a1d050662e82c101aa03440a0818719dd41ce03885a503bd3c4e789831e9ecb126c7b2477d832634822a0c5ed0bc6151c0f8854088ff0c0c23f86170c6218cc3be45e18bbe178423f8966998b33140c24fe18c423f847374cc58a1e055c2944031806215a46628573161500c68398031163141ce2b28cc4a0e32e0c25c8b9486230c5418885a118fd356e6ad80f784c603da356c5ad0d5931f6307844d18fa179c837c5ef181141b60fc8203139541ae2fa85f716c941a61458a46a0cf165c6aa4c0988aa30227adcb9517522e9c3a38b82876301141f08f5a875f0ebc1d8504783b618c4281504184a22ce259dc56916753e5e2b2856916913d762d28e92992f325c37c4f2383d207ac1234ee19e46129425189209d970a5c10f868c9d4b3a9418f4e29868638a272fc05f1eb9286666784a11431271e12e8eee932f265c59e859f137d265e2ce859b132d22764e389bf0b262e9a39ec597058d1c1e820869e8c8b17fc25c86448d73411c14f45c38bea16547b24567850a1c1c44e44d988e6404a25dc6d50e4a099c2ec8e5e896f3b2c47b43999dc22fba06cc13308ca17cc0708bef0ace1a8c34f85af0ed219ec763873d1d9a036406d8eeb09b217442e18355012212ec25b849100c20e6435c409381263e5a832c1e903c6075a831c32d18f9343e25280e10816343a7aad0630d5d343e7aa8f9c8f531a9c68743dd85121ea21edc05d090e0f6c1ee50638d960c7a687c60f1e6a343a830c40f0eed13f60a284fc9e431284790503b850a1a8252cc287058e3dcc7c085d31aa123c652c84a111e13f4e09a8f769fa3) (ReplayFast.packedGroup 6 0x5962c881648d07047c38f462587a61bea2fecc65159917ee4808843027224d22b9c2f31d2515a634d803b062d15762f8869b084a3c3a2a5c40f190602cc5a5447794461274507445f98562d2a22bc01906562e5a16dc92505b63d9c0ce8a6885b70b6c0ce8a5d092a297a210c9b916ad0b6e7db8b5a839f0bd439b40ad8ae6073c21080ad08ae168c0ba852f05ba0c0c2b78a2d0a9632b42fe845f08ed02b60568421039e18942b9845705b60a0413c89450ade28b44248cad0bfa3aac109812f0c9a02e4354854b0aba117c76687670eca1c947828e5d1fba1a3406e900b170d115e49f842085b715bc22b40ad884201cc3088257181a073c34180730c2210842b9856f12d2084c437868d016a319405787e5015a270413e8456815b2a0417b80ad064e0e3c16d44778c4e239a232c1e104c51086232856f0ae6073c3138e2900e6184409f85fb08ea0ca43058bdd1b2e117c76687670e261074210840905ba234c38b8011009d1196232856f144d1196308813f0ae615bc7148d8d08ca11dc3b3856900e62f745b18b810c6f1c4c5f641cf8ade073a28cc30317fe0dc405984111ced073e28c80b9039d148641b8bbb1059073e0e78d97144e38a42908d8d093a11dc2b487bf08162e02290ce2908be184409f857308ea0ca429083fd118d148651385fd198e290459d41cf8a3215cc3b68fcd0c6e0364290876919e604bc5fd857300e617cc2e785fd1462255c4ee88ad201d01de0e780768c6f01cc2b9876d0a1614643088d951ad218dc5bf8171015e42643168f868c6f14640a1864d0ae61db431b860b0ee11db62a58a2d195a17f422f85190ae61da45fd84a30aba0c045bb88db0a1a3192056c0ad0eda39da31bc143045218dc0f28a448edb0b4c72c455d8aba2d0228cc5190eda15cc4b3c30306e205c40bb8413882611c44b3850d0e6d21262ae8baa8edb14643b485730bf61db44248927128a117c7e68b2317f51db62fd85190ed21db47288f830a95394628c893f994e15ca3b6c5190ae6329c65647698ae624fc3b4876d02ea236a49fcfcd19e62d1228cc5190c2204fc2b9807317b9184e238905e8a3324fc6cb8e2908be289c2fe8e530c261d9c389842117f614645c04e298ad2232249fc93f094a365e2b48b629b2b05dc8144d8d8ad22e4a6b4c541064e30024a2c56f128932b62ae88ce927f15a449f4bd5892a246a591cbd51645329e80781f1162525162ae8944945b01cc5164a2780e615a45134a2d8aba28b2648cd9701a634ca591cb23094e249a4b2cf510ef1256e4b2895a97e3102c5f84c5584f228fa5f1c30505ea30025eec60b065211c4510c40f20a52836510849d14192e5e20a88d28d6f17bc35b4acd845602d4600497992f23d2c5664b3f967e08aa153c0f1054d2cfe81c8d8c8bab182c1948ca68a3b175428e4b138c1640822b9c573162522b62d48be28ae718442b9873399e600c22b9c57301721cca2b9c7330ae6184401888ad167e15bc57184a712292cfe2b98733172e2f742fe8bf7167e2fea5cbc56f130e0a0448a4b3f8c2200c42858453081e3ae41868059167e3ffc3168b9718fd2f762b98bdc962b1694381491f962a247c24c8930962b129c24d8b2c95cf142c305840f08de320c83082fd1fc122b628588ac948f0bf44bdc2150e6d1526648854886770cec7148d3a8e672da4679897b0ae61cca4bdc56f00e615cc4fe8b690bfa142c5738987162a2fdc76687670e261c944bd8ae309462fec13c8a5304261a3406e900b15f125ee5bb82dd195a2be24b4c97b04ee09f44b4497b92f609e45234bf797ee2c542c9898697bb01cc5ee4bf78b1a16644c24bdd8ade27f25eac4a50946247a5b4c6110061259613b827d12c92cfe2a0832b18012aee2d181750a5d249655d8925092e2692540c2fb16ed23660f488d892b3256405e476d8aba1db24f9c01d0fca11523b6c76d213d27062b7855d15a51da62ae8769175616445a0498f882e3b42456c30916ed21962d187628edb16342cc89c08ed316342cb8b3e8a4314845ae849f1645148624e902281b336545ae8465115901ce0398521095203643078ff9081e11bc6418b13095e1ddc28582fd13e631240048865047a1db2290c0d90ed2168c2d0858b131e14847b0856f0aba2da446789c316822b4c2fd845f04fa2902290c62d0a4233723b4c98f1626084403980d90be6183c23a856f0aba2da446785fb08be3b343b387690e262f540ba817102ee270c84c909717562b4c2c98a81170e09f47928b4097ab14bc16e8cad170d263e06c8bd50c5a426c2858cdd131d2f5606c909b01b231fc2858cf320c633745cbc6211ca2068c2b78573162a294c0ce898695030c041fe88471d5e0db23b8d0170ee20d9427fcc7f0c6a18c4281909109fd1dc663f86350c62405c28183591ca901ce06c8ef716262a043b88f0d00e51dc677b8b1301b2236c3b8455b8b462f5222bc55d138501ce77b8b1301b201cc22984570606156c295852f0bd63ada341c56f0d0501ce06c80731dee2c4c540c30306e2156e2388ef301663c9a1b8c52b02bf143477540739dee0364039815f02ea15bc2ae8b97138617ec1b8824f119e2b4c0fc827d1ad10dc606c8b1302ee05c4108860f0496032c793862d2131057e039815f048b0794685415f81b23bdc5898245060e01cc7b0815f0422))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c44f8407190108060cf807f04ba08ac01c80130401097630586b68403182c5e7848320a5067e0c480b30eda00c20c4c18904a606243078211033e1cec196807f03123d8481a819f0402183c108895916462a02100c2110c1e1cec20780b31945067e1ff819f0402227a0cfc189206a01fc0cf82110a2230f20c4c07f182e062210ac701002a0cb2100c5490a5632020c4c2150312080412e8039056e027604e80bc856f0ffc2418f1908c2227a0c4c2b70a16062401c822702e23e1a0c4c21500fe078c100848308b6062215bccad04030adc03f80bb016600c43f28201044e291c6424201881e08ac73b82fd1d72253c10042b7842a0974113894484bb01fc0f18ce6842b085403f825d002606142a2425d8c160854241845b1e32130c28589590072365a10ac25d044e08542f180b30e6e0a9415b82c9198d0ade059840f11a6109c642854e854b0cac2a0425d816602ec03f822b15be28c2100c3ff0a9e39dc17e8c7c833f0844241876e82a300ec615407f849e0adc1da84370286097421582a5001203f41bc800d0a06248c100807f086a271c1e9815103c604ac161819e8a073abc31785dd0bce137c78584511846045a215c42b1f5110ce08c811b02563bfc0a8425d8bba179c12e8432886f0ed415b8255040e02e424142078172116c103443380120a94215cf9103490ed636283b5056e02bc3b643b5856e10dc15682af0d8a0ed42568503080610aa1dac255056e0ed41ff80af017202d411290051e1e4234364442b924610ac21980af016a08943f285f08ecb05d447345038806140a21bc2b70d8a0ed421b8fa9074a07bc2928d0a886f0ed43628255086e088c0bb81710a463e1c293c89f015a147e2b8855f175d10de12a82b70d8a02e4241824f076a116c05c90091d6602d411287e51f0e06143be43b5856e1b1405780b5045240da15bc255056e0a941da80090062407c2f28526877b0cd40fa425d9d5e097446943b5856e095412784370a3e0ef41da86c51d7e16847b484830452344a1dac3b707691c0e2dc8d00877b0efc1de451f886e0adc15782550d8a1d947b4870316ee120c285832d098a3b0221bc51f086e14ae2138f18886f1b1428f852b044605dc0b88d4f1a6a10dc39d832c9a6b1b142958171044605dc6a78255080631f2295c6c5056e14ac80b84030a1a078c19685491142079c6804c698bea0fca28fc2550d8a31a4201851f044605dc0b88d4f1d0a34d228fcc690d8a0adc1278d130a3e089478c82fd03c61cdc0f081669a27344c2944c69880631a412786c51b2e088c0b881771a9e095444f4d979a2614aa62cc28100ce316215bc229056d36360c7819e9af70b247534d4d9a5e063c69046c9913e32043648c6998d20d5c1a583511a99355e0b88d4f8a163e1a656c48308b6130e1ff84c2928b251401844c3861e130a15bc2b70d8a32b47b485a10bca14b480f8e98995b1b1415b824f1a9e11bc0098f19202e32b26a7c2250d8a0adc12a824f1e2a210c295852908063c6431682fd0a960cb469acc81113d0ade12a82b70d8a1a4c24180130b421e7417d830b003a028442185289a273c5442146c584aa00c215bc6c5028e0ada66fc4290c6a14b2362c22504aa093c318862b0c661b1424190050166331e05d903700611b161ff86c508b63c6429784c398d2130a362c40f016602ec2148b4b0d8a1f9429446c58d8a32b215bc2b703de342a449c8910ade224a261cb6907fe130a634cc69068e0d3c6ab4b0596322b941f88b04910b224444283f1111132b60c28d0a990b02ec81b43f382d607121f7c3f311820fbc44c4c7198e2346263ec549113d149e316852698f73dac7d14a4185fa1cda450ce891af50fce1f683f3114114de6fc80d31b2514d66428a408a6714cc29a85371c5914ce6f985331bf931c66f9833d1bed0ae612a864b057131a672183551a9d303e12a8fb1181d1df63be8c691a2606346ec477d9bd61df46e74c558076256218ac03b0629303601c815b0be2328c286817897ff078c0f782b297f7006400a80bc97ab1db41ff4bab9ba60aca59dc20103ea0cc40fd4905920a2cec63d8d3a972f0c241ff47038b421c0a288c5110a261cda520ca411c492e460ce89a296eb129424b893296830fb45a44b3b98e20cc469a4b2384562c7e01c8e94950314f41254a69832637b2525c27b149524062d88900948334f419b8e2a946333342a24a2d96a6126c4934a27893e1264253892a9237126c24c891a926f24dc24d8b74937316545c8497392e609dc63e4421884226e424b8b72850b0a147dd430782ea2f1c11582f7060e3002507c0f104e9270617d8c008edb1d9473b876c92e731544b94969983a4042393c3030e4d255e0ba8692928b142c7ff493f904a1dcc3dc4935826221ba486c32b0906234a35bc4830d6d02de83981e1206502c605b80b10fc9241e2f186b6920316e471948e78b4622ee05a8c068d27057c34948ad97aa2462437c907027224ea393c0b301761c9a424c5a31d7a05bc39b45fb8bf622ec66f8ac0899b021426646418bce1902421c50b163d1efe259907e88db02142364625812a1892345c08d0d151db63b2890c8ed3193476247678c5e392a3b2c50d150117ce2f9906a8e3f0a447cc47178c4239ba11dc60704751bee2e490268d5308446e444cd80521332320c5eb0c81) (ReplayFast.packedGroup 6 0x24d649a8ac689133c0c66543a39a7e121c67d41658a0e163473081650e5212242de83a297e701e45f94e1b88ea3a326f6c5f71e89350663d85a11a81378614b80089baf216c0ce887299d70ca4305905283ab33ac0ea84dc9a53181c30e48819102213c10181f910b125be694820303fa25ba694c9a103f22ac249cceed0d1922060fe81f91101033e49c80ce828305043be4d119a2234a40cb8dd69a8b351419c8d46915707e44554d11832a06646884ddd899e22226ecc1e504c5374e2b8855f0ad62e826a4cde1032e35226e7c5a11cc5372676e813302622a421e3c609078d365e10e8ec29b1f25d476f89b087bf37cc1ef8dfa9a1b00e40b88d0d19b935ae0fc8ed69a9f2efc7ad4d3582ea1c82689cf3b11ad34362868cfd8c1e1a9c84a801c82c7056c0b14bbd977a2fb67678bec8b0f183c2c34cf78c12192430c4cdf88de404a48dc5b11235289e3048a2699ab14245f04b4189722bca246cb9f093a2dc21e7c40b09190f2e1e783cb05ba0de47364a278c923352456cac7093a2ac22c3c21d1d91120e2c3841e8823120c5cf8b411631058e0b18fc6874f289c4568411074d2b167fb8cde955f2abc24e8ac48de71bcc83a4ce18c1e0844115816d17f62c8c79a902e99af0a3c66b4cdf95521254555476780e2193473281430ecd331e0708bd88ed70de43b54a5985fe01fa49dca59092a126c49d4a5996f21284498498f80ea3eba20fc2e9083d246e25a8fa687e707f41f948ad944e22b2483c211120d178600c898e8823125448d42f988220be223fc5e108fd1cc63268730873309ec1cc4a1984ee2962391c27f14310f6e24d8722824b04941ed48a5812a229245ec299117932b60fe81c4818b03140d24c91865211d482c471f85221c7a642c59f1659122e2da848a9867050c2568c3298fb0c0c80b444d8c161c5a0c3cddd1bde061c706423f8c1e17c4226823f00111c7e38f8fa898f714342878c028ed311d43b448f5964a019c4d148f191ea23c261ac1911bd530c634d86aa985733245cd4c178b4214a2606c8b906f6228a5ffc27f1e412eae8368adb20da2eaa5dfcb3d17060dec5d348ab84fa22aa3a0c213141d1aae0ad874080ef3c1419185f70b962dbc3558582806b00d403b4bab83fa25f25c8ca890aca29f2490cb91126612644904b91894e126c5974b75830a333467e4b05845605b439b4adf87fa0e32532cb5f05d22cda520ca65121209ec524479d8f3a290256bcc310b1e3382566cb6f094a25221e6cc4707992b264a384a7168505762fa815c842b08545a446d18da22e9a39fc2e90e7d2a065b284591729299613f827711f509ce1f882728abb08942ae4885803a2f3c050844a86ef10141bb43ef87de2212523c033017928b651684a5092e24c2520cb930b3226c251dca77093a299251cca3f093a28ea4e9c9d316f2125c5ae4a31826204124eec59b06fd24f66868d6a886f10dc4ee81391279278e078868c93bb220c21b8908939f0a1c14489dc938f308c34649c180e20bcc7ae4945894e019c66c4939927203540688cf69273341c0698d8e921b109c42148e795b209fc4a448c391aa16b446b487d91ae2ecc441442b8856212a35bc6c90d6d210e5fd83148f3b16742ca89b68edf1dbc145828914711dbe4e7828713c51b4653e819d137d0c2e18589c08d9309e413e8a488d8b220c13b88728d6f25ac13b897c8d572dbc5c88a668c373a0474545818b2e1654570454995b609dc544443388662ea4288c5950b362d22281cb7516aa126c49444c395ae0a1c14489d08907391c58244619922386a21bc13302622b22219c5970b2a2cf2215c8c3026a220a1e3c6490c350ed671e8d49067a38ea1d3c4a1164d0cae2f685ef148e337a162d07710e90b0e45e887c856f27241408948856b272c140894a85631f747d5858084bb17d42fb8b62846f24e446b421585d22dc208bc6330562045a103c9cb17622a245cf8a35180a2dc20a8c5e30bde30d204ec73b089901fe7b1807f013a054410382931489081e0a8809d017208541298206842f10bc125421582a2084404e807f1ec208540ba82010b6e094c2a74215813a05440578f611e4e054481a82110c1e027403f80af1ec2303404185eb049610ec771803082a302740a8807f1e39081e241820684032b340c4c16d1805054603f8c17013a01fc0a885fd003239f43b6801917aa005404e80b909061b2400c860b1219054603f8c17006104f613c86d118f1027603f8151077602742f4822b033e01fc04e85e9045600e40a8864d077631ec0a78bab006205c40c4813d03f73abc03d413d9e3e14ec11b85dd0bce193426381fb027a3a54162413d808a0a640aa82b50866021c07d81f3027a096c35583e10ca5033610b80cc833f05d401841899482422204ec1890072089c0a8807f033e3da46ab8403013a14943bf8f18813b0eec844809d18f9067e1dd8030831301fc0a8864d17fe339a0a8c07f003e01fc60b81510c1e084403f819f164627ba0a8c201033e09740a8807f146208520a8c2010312054401c82271aae00c212ec189033e0804203825d074e08547b58e85078d085603f821484bb08040cf818900fe182c20381511ed600e4113825d02ea1bc45df425d844e182c12e415180fe08ac0a8879d0061097659f82271cfa30342f880a10906210a100c19f0402)) (q (ReplayFast.packedGroup 6 0x82c2cc81bf02d21a4c5b585610dce097a0dfc07915aa07e40f8894704fe06fc54182af191208a462942af8b322ecc2aa8e6885531d9409741f1827e1d9403c8ad5037e2a0c310813f175e084c05a89c50b3207c45a182a903360abc0b4817111560a0c1448e75145e143422a42af8b4222ea154c1f1168606fc541813f042609d4076876c83e306fc5418baf0b3201e456a82a903361de414181f085532ebc2cc807915aa0aa40f8c0b903e22dac2fb8820855306fc5418baf0506332c5c480dd055217dc2b342a98932166403c8ad504fa3c941bf82c70e2a176c76380b90f062dac1b88bc085230dec35641f189322e220dfc07915aa0a1c0df816903e2251c14889c502d62e8c05c8c7b16d617dc5d78bb30946305c5a14291827e07c43b2894683e303e40f88ac905521b9c15789c5175e0a442e18ba2855f0aa4373865903e22d0c03c8ad504ee07e42cf8067038206745d642a980f22b5414382771f762eba0f8c13f03e20a444e241f1837e05a403c8ad504ee108c0b586e717461a4c5b585610b262eb20dfc1bf03e2251c09f829180f22b541438277175e3eec373884916d6134c2b041f183e206fe4e2807915aa07e421186e70cb206fc5d6422f991a3552071c37f0c76097a03cc07901c6168c2cd40e38b360a44541807f00f20c1c39380e305520abc665855b0146044452340e397120ef403c82911506084c0ba807f0e4e2eb45d783791f2a251c2dc85b111a23c545b58a2f0c021884507819b07ee2e640718b431c320dec7008d9f045e340a1fbc1330d990de61488a830c423d7c1d2837917110a461488bae86e30e7c3b0429180f204fc1f98371128e0fdc13d83bd145e0a44269c58d17590fce2fb884916d50dc603c81f18eca04fa068c49509a501e65d780d117321df45a189c503e2251c033861900fe234409983f317460c0c1b88079028e2fa21b8ccad02d20dc21f9c5f507e51df62cd86190ef70c242d080b320f918660f8894701a22e644e283bd145e2dac2fb8baf0b323dc43c28bad203612e45c4459b975e15945d142918c020a2c2d88bde81a301fc07f8ba30a322dac4e281f1128e193406886211b9e2d0c033859f094a17dc140829101ba2ff2148c0d10522332a068c07f01fe2e8c28c8b6b077a28bc30081f1128e2714541820f051623445c48a4b01c2166c63c80d117b5166e0708bef0ef631e20f8c9c50b3607c413c871f150507c64e2859b03e22d0c1de80b916d6128c2fb859f145e180430c891b1d1918662cd85bf88ea01fa2cdcb99138a0ef45178bad025e2a0c602856781722daa280c7b51dcd0fde24d8b88877b16c47b0824f07022eb444a8a83076a27140ce85b91c110ed60ba813e87030844127860f1e450de65cc8fdf1685097e15188d083eb0a1c45541f182861934173807e82570ed40958d448347084c6ec414f857e0e7c1c0895500d504ae1a983411c7101ee2de83f68093183c66b400d8a02005402980190036012403d825f1c920ef40064049802a014c0248d8d03490126280801500a6006400d81e903c607bc0d181a501fa00240f88f7f06f23abc7248eef071e096c0068b3b03ea04ac1ca804507c23aec0918049029d140600a8053030e17942ee85011aa6096c2a18b0e8a03078c0d281f10b7e096a24fc2a51f0d061e0c380ad1631061e24f891500fe2a6422781871605127e05c807f1532113c581849f122a061e30c8187161617d48408bfe893f181c2278b0315de127403f877d0c562a6424f84b3030e166c2b3827d14a6261c10980b500e21e1c378850104a2311c100459b889e2c0c448807f153204e424e8619030e2c2c2fa859a8efb113c5818891153204e424f8619030e2c2c2fa87bf14a6159c2cdd0810d41127e03f818716162b8c2cd88910c3217d454c849f205a245224fc44f1606224454c813915c6127c0c38b0b0b3618642fa86a10ace294c3c38251052a1df23c3c891089e2c0c05c8aef08b22a6409c861913fa1804716456784ee159a30cc61913fa0a242b346198506186452982510efb1df4239877d08a60864448825315320eec581813915de09c406e83cf15f11df6304861c8c330a1c2b34187830e22422b3c07f153108c63028618830f08c403f81871d423d8c8278175041615120c3c77d13fa01fc54c8a53052e09dc0c381f70416159c0ba85a318fe2c420c3c07f15321df44fe8289046238340fc898702ea168c63f8b75030d1df603f8a99046234d44c3820b03f238a45818139029636fa374c60104661e1c76946cd88b22ef2150c29f18be2f32118c2510c0e38cc318862b0c2a08c42858c7f185a088c0b88d71110d08c67b189fd162208a40be8cc500fe2a644fe828911221ba42d182a1046237fc0f28dea854307dc1508d1b03263732150c2970426271c49c814084631df411881e51a3508c606980d504621b34150477d83b207ac6f346e99532261c10581f919721df468b86e901a619f41184e3384a227f4300807f15320a2430388910c2e33b4227845315de2c0c09c849d1c5b202425c8af89c5309441dd46038516180a6b5c28b0db125d66b5897482cb12640b24975959e07f44ba4de983f226b2696ca9b050e295268fcd2d0332063c68f4d2d9a5a06446f4493580fe095a45ecb391ec5211642288bd02662b0a437c86f026624d2712c22918fd) (ReplayFast.packedGroup 6 0xd266dd8331863e38fc6d04321801637e40548df706720494177c0491111053e627802907421bca092c00b01520bfc0928303029e20cc694813e829f002c05482ff00a204966fc8df7009237c41b6838b1bea0e5c44c84d11b7612c40a3400b88e202a46fb800b072a0492005c0a91bee109c6f881270832012444480571a3200943a586650cce3ce41c2907505de37cc0058431087237ec25e8f8b1b25049e19883491be60d8c68c4125884e37c41d08d6d017201d2054c0a90809048e06a8d1881df0c7c6d040d58682027e04f8d8a81530bfc2034049815237dc092840701aa36ec7a18d19024614dc6fc80a11e2a01246d081250c1e049c6b68021010a02a46fb8c6309ce13dc6fd842f01f213940778721044e3c9c5da8df1029e196c6fa8df3075e0e2a077c4ef09ee139c84483bf20b50126776810d009203ba092c0d51b763d0c68c81230a6e3c540508321024a043414a80ee824b03546dd8f431a32048c29b80a91bee0ec42738dfb098e3c540938d6d010a00fc6318da1024a37d46598ade864302a46fb80d51b760ec42738dfb07fa0c821d8cf431a32048c29b8f15192a03546dd8f431a32048c29b814b05263c52190c4c71e86346409185371e2a02840938d6d010a00fc7338bc50d9a0e2c6d082cf824a37d2091c0a91bee03546dd84f3028e03546dd80a91bee13cc20380a91bee0d946f8835f1be60af419780d51b763d0c68c81991bca048c11bc10d1b41048e6f981271ada3d0c68c808500b607946f781e7024637f429983b0824f03546dd8113015237dc06a8dbb028e39041fe8144815302a47848126828b01fc7a94127815203546dd81130a8a3dac67340a9859e364c11b80a91be235b40a285371a323d8c197835d024e07946f741279be60104045805b024e079c6fe85330642401a0e8c39b1c99051611b82cf1b2601046b6808b01aa36ec0f28def03a205140a58eed01f2138c6d08dfb013619620e8c0d51b7602a46f8823707ca0794213803b18c61b6427684e3148a1cc405e87010a4a074481c46d9846e03546dd82cf1b2607946f780411ada022c0a380f9021a368404d86d91bf619661ea86588db3022c2188df307a6196639c81e11bc50b3e1678f14859b318c16642cf815237c411b8c63037e0b3616682cf187506fe01d81e5037d18e66318cb3059237d43ab8df289f7318c32c442f80fe051211bc0a91be201442a240d981b208da210c0571a3102a66b68f43084207946f783f31a3200fc045805b085e03e4370866f03c2194c09381231b2636840548d5b184510be06a8dbb03ca37bc1f98d19007e0e84045805b085e1c2c32981270246364c21dceb11b4110be32884c7028d10867a184fa836f0e84339870d0d0a18e40db84211bf90fce1eb81e71bf9035606a82db9e86346206ac12d008e03548288df908721db4023812d01aa37e41f983df0db237ec08f90510142023401f8c6305b6183c217843b0efa35b401987e51be6318c115815b1d3a221c6f18df1182a1d1472f477d98c6028421d842f0c1e36846fd808d004203ec6d0822b18c6056c651888705b237c40a78df48edb011c09680d51bf20fcc1ef86d920a202344348d6d0eda03e4758476d885e308c05080470042183c6f98c630456056c01c8f27110e1b0c6f88c150362325c37b47459eb21bda36cc047025a1b62393c03f023e133c1ea805f02fe22941c38ca88db3084416d4679874219e437046cd8a6e308c10c87448b8710c42e18df28d5b134406a8bb71f951a9e1e88df48cb3328c5a84619989237d22e1c4350b371a2c6c9407b87ae01ea190cf590641159e21c8df8800300fc386870b0cd21a0c000804c8ac30e541cd855b871637d227dc4fb1bc9134e07c80fb091b03c46d0447797ae11560db842183da378a1f9c43520a10de62188dfa85b73c5482841bb8bea1654163407985b606ec03c88ac85b70b6c1bc83f3033a10840fc866287e706ec2ad42db83761e6c1bc81b1025e28ea0ddc79b06f206c4097842100f206ec51c8c130ac106ee210879b06f206c409781bb03fe0b6c33141bb8842083c3cd8379036204bc03c845507e606ea210c48d0f360de40d8812f09a610841438079052e082c23b81ff141a06742d68e0503da385a210c48d00f21082246c07906f206c4105837900f22b140fc81b10f3604bc16d80ad1986182410882511e46380a22acaaf00f302b403c41bb833a099203ccc6d0376123403f855900f23f342b2845484cb16b4311862704ca1b6431485cf0f1a0ea22b0c79b06f206c40978a63093a29d22adcb6d093a2e6a269c9d1093a275222acb65093a2e52210c9e5093a27a21f9c28b051228e21dec1ed0a850de649289d30f361d942b2842086e3141c31186271542174c36c42c384a23c42158c6050c2d097e4378f9e83e3211416141bf8d4e1a5a07fc5e502ea33c2071c1f1128e03fc5b584a50bee01e456a827f175e080c5d6858d01c503fe09f81bf12ae03fa0dfc0ff037e17d41f98ba2837f2eb45a180ff175e07c4564807915aa251c13f873d10922ebc2d684851686165c158837b171103fe0f8894701fe12945b58ac90ef604fa07fc9c500f22b540f8894704fe07e407f8b4300ce167c10581bf0dce2fcc19141bf80f22b540fc81f104be251a07fc9c501fe2e8c03c8ad503f207c44a3827f175e))) (q (q (ReplayFast.packedGroup 6 0x27a016c00b005a02847a18087013f035405e4087811237c47a18d19004a37d4054832f009203e40438d6d1b1602141cf870e810f00b40438df9086a37ec6fa800101520d7c6f983d91e8634640448df10092044c0888dbb1b42023424387510ab222da043c0871ada002c016809f005a3d0c044845301520dcc0438d6d1a3237c407c81131b763ad4077c4411bf5027e0198e94810f002c0168f43011202a468c8df11bea0afc1978049099a02141cf80f90d7e146c58f8dca805b364c6fa809f1bf2021c01680d58072339a04fc00101520cbc024836b06be34646f9809f0e3235b437e854519ce3a8c06a8f6a810f364c6fa80891be20004054832f009203bc1b08df30e321be437e86711d460c7c6d0811b01f204340888dbb1ada00a40438c9282370124054832f00020d846f987190dfa3a8c18f8da10016422a077cd931bea02a4197800b0092346407781150cca3ce418f908b1b41045668c80491b1615146738f6b1ad903be0448df1004a02a4197804901f213346b68113022236ec6d08f131f95022600080a906ca0d9c1ac808881ab044407740899a3237cc6fc80d50809000600084c51bf5000e04a80490042362c333867100d6257c1ca8618800302246fc8df70152000407c8f431a32000c0928dba8007002c0018d93014200040448df91bee132c08d8df100760124631810d022a3c546d082110e420b347938697029622c418b82ab090e0edc6fa412589960cbc02480e90d5e1acc32a83e708d615bc3474003800203e46fb80891bf202a4197804902520b1468c81251e72049c7c58dbb00063df2162c089017e12d408d8df1058a02a2000cdf7011237e425a811b1be200ec054800b000236ec74a8d93024e049468c82c586ba1122092c32f00920492093c0491e720cc2092c09107aa132c385871b07f215bc23540019bee02541ea80891bf2132c08d8df101520cbc0248f431a3200fc00083f5072a1d7c6b6805b1b161a0c3324001812a0124000411b811237e46fb8049023637ec26583d5024a36ec7a18d190e963ad433680f907ce08dc3284125824e37da08dcf43023636ec6fb81251a31046e16e80890152046c6c98f4308820dba08dc2db023637dc0448df909a20254054832f009200943a586ad0cd619b41c383e711da03e411b865107f60f5c10181499bfa079c6f24005863634640248f590cd2013400285450d0e079c29940899bee02240a482da829f3a946274149829237c46dd809501520cbc024874b0cda0f9c0a782370b8637ec267907a846f0e541d080751ad9053e02481491be21d2c33583871b76025407c871d1ada04446d081190276133c2e18dfa829336ec04a80a900920da41ad8d191be6052407c814f1b2610d46fd811f099e04ec1c38c20829f02a41ad8df306d21a2c68c414981520d6c6f983691a3200ec6dd800b017a02842cd40899bee02a4197800b0092049c6f8803b06d20d6c68c8df30292022405e8e951bf602646c98cef193505266fb8d190122012407c81131ada00846c586670ce201ac4af83951bea0b2c2fe8c44824f0b6c092c147009203e4089814e815301240548df1024a015c68c81271b76101c6fb874b0cca3cac79c8c4f1be610e46c9831f1b4204340a3412782920124093807f058a20fa093c12500ae34640548df1009203e42038df7024e053e38e8d6c824f049c07c80330222368402e8119030e014c04a80491a3200fc3a586650cd60e1c09d83eb0ca5052609280a91be2049c0a741259bf2002c22d81250c2237e40548df100921f2432584071bee0d1402b8d190e9619943358f2b1e720e24627846b1be613442208dbb1b260c7c11b8148824b10846fd8df9024a132c0a7c4071bed04960248df9015237c41a688888153049462680a900920ffc1f78df68153053c6f980491a3202a46fb83c1075a35b46fa8343013d02a6092814f1be6012419e80a91b76170c6ee8dfa815301240a78df318423a8c048833d07a602a2092c14f1be601246fc80591a320d04190839505de3a8c06a8df707a60d240488dbb0153049437f866d1b1635b408980a8824b0e540a78df30076002c0248719063a37d40028bc9009a35b433381250ce23684035831f01f20db674a8d9286930f4c1a086250e1a3d64334831d000a3f2a06ac04907820eb46b680d51be90c860a78df30682002c0248f0f059637d406a87191ada1bf4720875f02220e1c6dd80f91b42046436f84011bed0bbe3358049068230846c58df7078235b20a7c03b0016318c052c677028a0294742850b1ae1051601d86770592300473d4125821a02a603f8148801701240548df7001637e409282ef111205146f98349059210940548df7064234640058df9024a053c6c982ef009213446dd832d1d4e0db46d0831f1d4619ac6c58d6d0226051a1b6c03b021a028c65d80f286930c8468c80a91bee002c6fc8125029e364c1778419009237c43a586651e720db4268834886db01243a5866b071211a2190c12500ad0bbe1a283531be206fe02c8d18829f002c6fc80a91bee0d440058df9015237dc09281451be611046fd84cb05dd0516092800b1bf202a46fb84190672103c1b680a1064213442658dbb1bf63d8c0a28f15088634646b68147029e008407c8df10c7206fc27d436d815237dc0928d9308420124610868b1d46) (ReplayFast.packedGroup 6 0x37d40288122805b008473f8df68043002c6f980051bf2000c024833900421c34334802d1bea00d46b68d8b05b500d61dc80748043002c6f98021006a00146fc833907a60f9400084c71e86346404883f5072a0dd4787403580062fea016c0051bf20ce47f340219be600146fc833907a6000c00084c700420b2c17c8df50ebe35b404581d0804310646f980051bf20ce41e98001098e0124234871b0caa3cac38687191bea0e3462583951ada022c1fa400b806a002c0028001004237dc1ac83bb028a109404084af006100860108d6d0ac2008e02480051bf20d4c6c5866d07ce021400084c707ea0f5c6fe847707e63792010c0051bf2000c0248d9b1bee1d4c68c809106a600b438686690046372c7b585448017000c00084c70092026405080a31b263684020805d0242002c6b680751b3637dc0108f8b0d220f9c0df802d8006366c6fb8075000a37e400084c701220d4c0164021877237d41e8832f06ba3464048802d0ca61c2a005c0a11b26028c6d0804900160cbc1ae8d191e26362a005c0a11b26028c6d08121013200146fc80491f163a8c3358f631a320d5c6c5400598c60014023800b1be200ec21380a4801700040058df709be37ec7a18d1900d637f41f1834f0002137c6fd84f31b76047c7a18d19008a35b4010808500b600fc024804d0ca61992035c1e70a89002e0028f431a32002c1ea8378808f000c7a18d19008a35b40108085000a0124197835f06b601346fb8df10cda19a411b83e7036e01ec0a440458002000c6318ef900ea169402284eb1bed0116000846f0002000c03a84ab1df23d0c68c8c63008a37c400583d51bf613847484045808a00cc00282c906b60c4474240458002000c03a84ab1df216947a18d190092318c7b581c9010e1b4c6f28de309d637ec27a808f1bee36ec1aa8726800b00047a18d19098e37cc02280471bee31c41e98091001637c4213806b072a0fd4002870c810f136c27086d280d7002c6f880910006000426380490ebe3c3c6b682cb1b1637d4336839b1ba9011e02280471be2000c6cd8d6d084e00ec00084df1bf613cc6dd80490a56422c1d68da11bea03ec2438840808f00042798dbb09be3d0c68c808d07be37cc0248337004a01343328f2b0ded01166f980011e86346402480451bee13cc1b284df1b7637c41ef808d0ea214c42dc8532808b00041978f431a32131c1e98091000a1c341fc80970b7a0522005c0030002131c02482370e963fec32840038002131c02480f9000635b40198113022236ec6d08119001637c40228df7012a04ec35786690e96013c68c4045801637c40018d6d022636ec0888da10232000407c84c70092318c7a18d19004a023409d86af0cd20134197834d1bf2100c1e184ea8017000c6b681131b7604446d08119006603e4000800b078202040228ef51a3101166f984c70092318c046813b0d5e0e1c33480451b96008c0c983411bca37e40e984ea808b00dc1e08c6308ce07240ea8de51bc60f7c0bf400b800635b40898dbb0222368408c805d01f2000426380491bee02540058df3008a0f4c35d400b801600d63a98d188017000c6b681131b7604446d081190002131c02480f91bee025409d86b307ce1abc33480470016008c6e5802d006a1512016c39507721a9c1fa400b86aa37da001c0f9001637c47a18d19005a36ec0358df700060cbc6388353059237e42fe8fc880d700b46dd8f431a32002c6f8800118c601ac6fc842706ca13ac1df830f0a4a339a035c08501f2131c024806b010237cc1a08d8b0cce19ac3388387027604746f781eb03ca378c2368de481030d64201406b804202146318395077e01ac26e86751bf60e1c074402d9e863464010800b1be200ec07c8001009204346d0802d1b263c540408df7059a021c04f839507360e446fa40879bee34641a9856718e10206042803f098e139c73f82cf1bf500b60248121005a139c6fd831f0d123cbc07384871cfe37d2016c09b0242012436e8df71a32008404280490cde19944af806b1b1637d41ca8353059620646fc400b8016021416d400b81f20004263800b1bf202046c9802d06d60d8c02b8df71be60cbc1e98678805b03e426380491a321c746fb84f31b7600b44764081801637e400080f9098e012421a8dfb1e86346438e8df709e636ec08f813b005b1abc3348fda801703e40058d93005a0b6c014cda108a600a400084c700920d3404f871d099a362c1ca8df71bea19ac1c38c751b76139c78a860f19ea0e2c223402d81f200b46f9833301020e541cf838f1be90206014804901a900b60868dbb0016364c01480f90002131c024802d072a01ac33a83870276047c077402d821a36ec01480f90002131c024808700d619bc33a863d070e04ec040811d1bde0e2c0f581f31bea15f41c1400b800200a407c802d0dfa19d4005806b1be60e54043c39f0ab500b607c8001098e01247518387063e23b46d0810d1b75002e15e83330052131c0248f411e920c746fb8dfb01020f842738dfd1b761bd40f384551bc90006054800100920cbc00580f9010e0e5401683b31ada02246f8802901ab0b6c04fcd8b010a1c3a043c4050001002e016800100160ecc03a400b85b635b400580a31b4202a419780491b16199c3388085011237c40148001080a0e5403580fb028e36ea005c0470016)) (q (ReplayFast.packedGroup 6 0x27a023c251008d0756231845d0089074e24c8bf0807f180401f41d1999a41920dfc4a3083d064e253819282a309f40a841b78a261a520d6c50b19e1067e24b8bc0813b105404e41938b3e0eaa0bfc239205505be13f8a3082a316643c1414f93d62a020a4c2270655051e310850b0b4605bc052849f089905163198cec824f182410882511dca412c7b180b50106007c092c2170d850486092812713ee0a240908afd028a391476989110f1602e42bd8ae918e6222a0a2c12116822bf2090c12716d22c344fb8289024218840c381451222051c5749057094a3c5c2c580510b01051e0908621030e084c2ac854b160d051605c812104262ba40938b69161a19244fb8121030e05144c08c13161105164fb82890c0218847328b0915c22bcc818837b0f0a340c392819b1f1e1d82093c1451c52048410c818715fa29ec093891104fe31ac37386571636333a093c0b911162ba422c8bbd15e504860a38145028e049c0a38a4f050e0a640c38a7b04a2080c090814d1b8207946df4147949e09dc143818713ee00c4300820f1b3a051c0a48afd017201e482b828d06fe35543508bdf1ee619f43148205027216cc11a83c91f3905262278030828f27dc4888147089e2bf20a3cb411c8904860c39079024205160398b0c824338a40c380b900f20482093c073024d04ee2ac8186824f113c586412580fe2a4a091c5ad030d048682b80bc823f14245fa411b8b92318208cc59117d5045617b8c2c822732e413e8cd10dcd03ee2d29073148e077a074c0fb126a08a47b180e9042640ac68540fb9ec603a4827854481d301fc10580e9033e3a82074c213126a0a5423240e781d2039c6368a3e81032dd404040e781ce03a408f8963022a07e414c89730232044c4ea811b01f5047e07d811d8b4605d43b288db131d046e23f80450bee3de208cc0fb00f202e417f88f08227044c0398a78822b166453b4113a08203ee53b8571149903ce2398c3e81df0944304821100b2007c81f40e781ce29ca074c0ad14f1039e2b28a7681ab0a1c56d40bd84064002054cc0d11a9029672b8528813f06740fa409b8bfe318204cc50d0a59025e4518fad109502564b5828712f902460d68f84811f01fc254847b1de61d8a046c3290c1611440a885e70bd63e1a045c4731a5100b634680a3005902260ce826517a1021e1418c50810b06741b8408182fa000203dc73b088d01ae0f081a280a312ac5e14047967208443908173058605b45e780470b6e2d2c81781ef0b0d011e390816d02e608441618c091a6a182481f802f19c23f4467e861d0872311c45385b90c360ffc60c8add1c6101165ae8045133615945ab85a302ea31fc023404d838e068a022c045015a2d7a022cb5d008a2aac60880478ab22d62022cb5d008a28246098b5a808b011452f804716ba01e4024c25100810116022804780e62d7a022cb5d03fe0a640d8807904a2082c6449092808307fc13e829903623a84105816919120aba01fc27d03f20a2463040398b2606741078d6a806b00cc7a1801f1a1900ce65380330042002a019cf43006616e401440339e86079c0f18d00805300a40cc81951a2900a669881971bb500962d88702804702b4071402181be18c40108f0d00a214ba010c02108f2113c1b98301080a0dd2010c02101be18c423c8d2900463a6c1148528804711e406f86311a5210f401185ed044614a2011c0df08f2181c3158d290be202842878c1d04524062010c44f0989002e05685b0800b24a42b78926800702b420840018002000c0058df10066364c05080051bee08dc8448cc11a32008c5238d6c800b002c0008021211200cc6c9800b1be200146fc8003198234641a68029007236ea010c0211be600cc6c980a10016000c0008c63004a00d47539089087a330401f4035804237cc005800500060004169877717f500963338385004237cc0058df1000a000c000832f06c20ff468c80750c3e00946b6803505760b441938df5073e3ab41784035804237cc1b080331b26028463180350bde178c01fcca319cd00d60108df3000600041fe80751ada19ac1c380331b2600142638049006a36ec63a843a806b3c5427384ef09ee13f42228293048d00ce00180490066028c6d080351e863c4c08a4035801637c4002834b1bf100ce0058df1000a37e4019832f069a1082019c0351b4200fc16d8dbb001637c40028df9000600042638049005219ac1c38c751ada00cc77c8075017a0be44bd8b04807f00d46d08049063e3a8c33582db0073002c6f8800300020124631874b1b1637dc6b684f71df2399403a40358016001400180011cb603cc3bb802d817a00e47504029804a3f2a010c0010042002c8444021800600846b6803306da001405f802d000600846b68ef90b4a0c6c0058df100020124631844910d213746d0814f1bed0086002831b000600042638049004237dc0148d93006a1122016c00300ea35b40108df70636000426380490052364c01683df006b139c6dd848d1eaa31d2014c0211bee00146fc800b1be20ccc00180010092330468c8d8b0cca3cac7a48dfb09ce3ac46dd84d3005100b60028df9001637c41998001098e012437b86fd071202b42354021800a37e40058df10666000c00084c707a608dc045891d07e9002e0028df9000601240058df3004237dc6cd8d6d005a) (ReplayFast.packedGroup 6 0x59a079c0f3000e023c02e80610ec200ac40940f3800e03ca095c27d00b6017c095418982a220f2003c08f089e001a095c59914050446144805d00c223dc7df8ee680fb0a243ea4007800e04bc095825100fa0174030805b1afa04446d6412b80fa001c030805f052e04ac0c487c10fa20a2470587eb03fe07847094189800e01f4095829700ba018402d82871b6204446bf412b80ba01843e187df0fee1f4c13c8fa10db615e447b87f480fb15fc003807d1dd206ba03ec07d00be01746d48903000e3d5c1058da71b4617043e581f90ffd01f602e805f12063d5c6d381f31b4a079c0c485c51b45001e030800700b604ac02f8d7300fa07b46c2407d8256018402d800700be35cc0f58d7f098a071a003c007025601f47da890280fb001c0f681eb0afe1314095805d00b6358c03e8d64800f1314095805d00b6017c00381a91abd01f631f8d60800f06b4395812b01f201f4003805b00be25941368d771ade052c65b86151ace357435e8d74835b0e3c0d641c78c7e360a0d6c12b00c2016c02f81a91ae506263ff82870fd5058e0c481dc825704440d6807100ba018402f812b102a058c411412b80c204ac4038747101506b602e8061104a1ffc40e81c711ee12e439485790a721e2c61287d90432314413a82830392148432281ad05c9071e02e806100be1ffc3f5881d096e0c620d3c05d00c223da095c05d00c2016c3f4812b0e0a393c40d416394a21d342bc876102b702e4022408f82b60c4c047415f9e3e14ea047c06100be20ec41e808f1026057c3a68a50811f056c0b1882f039e023a0b1c1cf1076058c3dd815b17761d3c3a68629038e1f340d3815f0fda204c310877e838f2eec3a785db0b1e071a0e7c6350c5a162c41d81630f76056c030805b00be073c41788650f9a20f41408a5103fa1f8a0e7c5651079071e02d805f05021dd20d3c1630f76056c326805d00b6017c12c827b04d209ac141820f0fb6093c39080f505663dac0e38d5e82bf0174030815e82cf294441e41638172204c41d805d00c2017c41e8a510e9a057e2bc8761103d056e63687a102b631b440f849500ba018402d807f11ee1cb42d7815f1026009405c87cd0f760a04099810682bf056c636881f00ba018473888f682b731b4413412b80c2016c02f87e913b62942079c06100be02e44098079107a17dc41d82cb14a214e414d8565105e1d943e6812f04f21fb2065ca51107502a613b828480a70ff4843402ba11211bc0128011081e00ac78a80ca805712a4054801108de404c84480251892055463782fd0b46320c05c840f096a137427480f100560cb421f850b02c63492015c0ad12423c0401580f31fe229044d3815b00a604ac65a405386463dcc3c286010c8e014c519412b99620ce4655402b815a00ac7658ff1134e04ac0adca5515ca2bec0c38917162e038468241558c423782079c40303d6079482340cb889235ec22540a9804a00c203dc8d50152294446b4075962a0094637823a804b11c406580250652231a029c5ad15123b5451a4025804a01ec17a830300a6103c5f180f30d55009605c82ff00ea00445ee80b3017201ec181847105fe103c056815506ba009430386170c62263a012c1d10049055646980f38c0e04fa065c0b900f60bd42388011081e0d646cd8907019602cc5ee88d303a2177c39b81a702cd032e0b681cf00f70bfc84484711e860dda032c01d043e3422029c4710022188417f862f0f32312400482970ff6103c7798ceb027d004610880530022057c17f807b05ea01941c880090c1e07bc822803d0196013c0aa406580220844029815f00f6183c207815b08e230c403280cb110d01ee238860f081e42243cc862f037201ec3554019815a0062008c0b902be11c417f8211081e08742148c67048a004407942458c5a263a079c0f300a604fa10ec15f05fe18d44c7407b898a01ea0afc05301e600c2008c40f187a23bc43f801082ab407c00f8f030011014e10880ff02be30f200bc053003d004600b80cb0c1e00440aa844f082e019410e8245006604fa0aac0cb0c1e08740aa8245845227ba0aac15520963d84039801882ab005c065860f00223db41ae841700ca3d84019814d02aa365a00cc4370855004600b860f082e032c166801100660da410e8245049a00640c18ddf1b2d091611e82448023032c00c80110f510b360658019002208a43d440178032005c059831483f7105c10e8587003e14fa00bc011019600643d4801100aa105c065821d0032183c00b8f6d0bc220d41c981fb1d31005e00c80170e6e3acc128801100aa401480f8dc5082e087400c90551b9e13841968a84844317bc11042cb95ae1d947e042c58c16115a15fc2bf0aa6156446442bf918a159446740299a02078c01441d583aa2bfc22c8aea815702ac6b8400d801a377a15ecc891cf10aee0c381fd08350aae0ba822a852b304467c429384ee40ea132c27f0d6a0a8a0cac21313c5062e132818b032a36e2132cdb5031e36ca123c5f50d6108de11b886d0aca21c211bc871046e15c40108122846f21c42b788728247223c11b88510246091c430807f007e21d2123c893030e08dc42881fd0ab21594129888d0242082c28582510e42322c66e423982ea412a11bc187040a1564446422399e6085e2b28120840b07d4679812083eb15940c3409f8b26)))) (q (q (q (ReplayFast.packedGroup 6 0x4ae0fe820312e101862cc81351ee20182089cc891b7e0c8c0a68107817201e2081c199186901260e58cbe808f040c63680791552011c52e802116a62d342fa85950179011e6368aa9020601e4023899900922d4a081c64909023b92065c5bf1d19025e3008cbc811f13142244075929616b44a440618dce3262020c8d700ea22bc46a808f0082018436288830406135c008886680eb23540308883008208dc2fb807511ae163405e4075811e1294425876500e9023e020823700c2220c143885b08461b9c36a8f0511aa375c74b85d713da235a03ec5f70ddd018603a88d702be235c03088a3011e216c2cf807f008201f463e88af11aa230c081407d80fe023c42d88d703fa010403088a30b3e05a40b88097115e17dc251807d11a9025e6ca8412811f33cc071855911ad018646b807f00c2059c465407b98860462020c8d7020e084c461807b1106010412b8867055600fc42d40418426235c03d88830ab2038c285812b114618843068cf310b630f445785f7094621f4020828320560ef43bc407b912a01fc46188d50256044c46b88670c0215640718cf310b607f403d87550f0a171c1d4901b07ca344c14184b50a321de449188af0336212c04b8ee10bee0a0466c407b91ae01fc2ac80e319e6216c0fe8867118604ac451811300f61e2432f85c71a26146445785f709460c8c140884b0196023a03dcf050c02235409588d707520a0c3bc819b00f504ae46b812b00fe059e7e6815f8ab2038a095c88302be04ac13e885a82bf220c095885b11ae080c0af80b9019622bc45c85f7092e0aba0afc8830256216c2d088d71096057c457901308e203a20afc2030bee1294157855902d231fc071412b82ea236c074411391ae163446a41118c6e0f2c39a87ce820f15944654103894617dc11b885b1bae07f413c80e599b237b42c2865f1e7d032e42d80e902d205ac01988ca811f228c05c88af094617dc46a88d710b607f42cf871f00fb216c11b8dd704f239a203ac8cb00c3159446b405f8bba17946a980ad0a8616c412d405d8b26132202dc58d0645001e0568007011e059a003c00700ea01f413f805d00b61e44098805f0f7a3ddc37386570205017e03a80070196094402f83bb0f8d017e03a800700fa017403087730d3e3b1c47b87c4800f01f413f805d00b6017c0fc800701ca070431181070aea1bb47de4007800e01f4098879303f2016c02f879f0512166408940e581ca1bac7de400780fa09fc03a80cb000e023c02e805b00be182408881ff02a2082c07286eb053a0a0c1288211049236aa088c11102d2412c065411180fa09fc065800700b6017c0fc81bd0d8e15d4714893e80fb023c00387ab00ea1e8c02d805f03f201f43d2828902be188c089407d8222023c00387ab00ea1e8c0fc807d0f5a17dc065806100b6017c12887b9041616640958d791c1e380c0898079039a0a1c3248c410f4d044604780070f5601f43d685f700ea1e8c249811082bf001c04787ab00ea1e8c03e87ad0bee044609587b880fb001c3dc800700fa1ec404787ab00ea1e8c0fc827d00b6017c0a880e50dd63d3c3c7407d811e001c3d580750f4607e4065805b00be1924254847d1dca1e94144866302263c1c3d3407580fa032c047805d00c2044403a87f7102a126c0c4804502be1a8c34f867d1d8e123c2488cdb096a17442ec860708e6004422587d7017e29aa0afc07d00ea044440a849b011e1fdc13f805d00b6057c0834189902a023c3fb827f00ba018402d840b07b6057e098879680eb032c324811100ba018402f81af0e9e1d343148579037606240e3849b0ec201d413f88f918721634416407581961924003815f011e01d43f841c7811e0174030805f0fea205c13f831918721f8424984a720ba201a0c4c111019619240d7874f0b5e001c0af808f038e1fd40c48dcf100d071e08880cb0c9206bc3a6857903761214003815f011e0174030849b0ec212442e680750fe2204413f858d058d06be065864900ba018402f81af037629442c482e50562207423e8761102106ee02e80611036126c3b0848f101e12d40088e86835f018402f8ec7035e06ec52885208377023c3fe881b105609fc24d81bb106d06be39686291d8e032c324800702be023c02e805f0b4606bc3fe881b106e09fc18c849b0fce31046e784a91016203c2fb873c835f018402f8589035d044603e800700c2017c3d881110e5214e43db8a510f7104460658649000e1ebc0af805d00c21d843d68075895201d203ec007011e0174030807d0f561ebc47b81110e521e9429c80cb000e08e43d98bbb0f6d01f6047805d00c201f413f87f511ee1ca429c87fd011e018402f8bbb0b121fe40d7ccf305c901f6250808f00ba018402d807d0fea23dc39685af020e04cc3ca407d8942032c02e806100be1dcc09a869f0aea3b1c37688f700fa08e440b8c39103501f603e829e835b17d44ee41a78bea338a0c4c05d00b609fc253810882cf1ffc065808f0ae21fbc01085650ff103ce1018f788197001c3dd808f1006017402d881f093609fc065883d011e200c02e806100b6017c352869f01ca3b1c0a887610f9a204c0d3802b104d032e08381310f41001e07986c1090a001c030805f019620f2079c00701e61f34047880300b6017c0c440f3800e207c07987290a7220ec003806100be) (ReplayFast.packedGroup 6 0x2cbc0e2817182d200ca093c02100a30144093813b123d049e028807f002e01642b8820b135a2cb44988a1b157a37a4093806705122fcc4104051815a01440b88f9b19be140a0b8c051027624ec0de8a2c827715c402c405180fe016402880618ae22af2028c07f0416005c056805100c22eac09d89351911018602c857109b22d4a028c5a100fe005c05685f7027605c47ea8289143623a44a9806100a2284a0b8c5f702e2237c4d68fd91e2d05c62fb8fd9104104ee4d78b8f1f4a2eca093cc851359048609d8121024e02b45c1413b815a2004093c1271262048409385651259049e636812104fe048e4c68ab68243048480e8123015a05d4093827b11fe303c4994127947a303c53841238246237c13d8960824709e414088f2824304846798121015a048c13f812701c615645c7412784260aac12a8abd0ab22ae2091c13b125d048605681230242049c09dc5591261049e140827f135e31b44b8412382460a0413f89af182225c2091c8df126609f460888fe824326a4140892e80e73d840ba8c6d00e62b5a088c967002d029622c80a4820f09dc7fa407b80f62f62061c04100b2005c7b1804b134e0a5c6994059824e113c00b8058814b12e4088405980fe06040838a91018623f44f08059146e12ec547405982ee016463f850b014a18846798171042605e2061c107017203bc08389e11522016409089cd040a17dc300896d12ba061c2cc80c3151d048602c81770c42084c0fa812118fe142c0528d56822731ac31d81a6820f048c083890f04fe044c0c3820309ae2c02083c18700b2048c08981830276041c1448821044625fa0c1c5f702b5048e089812302720a240c1829f0dca39741ee8187206212e457b41838532060c46e812f12b9060e10280588227061c02c82230532082c0c3895103fe09f44fa813b024604e459586e7022601640c181771f123894090413b97ee0164679908280b301640909081027627e457f8059024201fc54a81cf051217d45ff80b91225073e03c813b13f201fc54a828915fe18040e78122820717d42ce882080b3049c30381d10c660164239840f1f9e0bf40814059827627e4093864b152a0a240c3817700f22bac2fb8bb31306072c0ba81270c961d947b1805883a301fc0938ced02762a54091813b00f227e4144860115fe073e09c81d5101212e457a41cd8c42262c09741b78c422f0a07ecf6301f906960ff8ed8830701e405c88e482ef061c10b818302ee01fc00b904f0c6a18c4316812718de2a5c4fd8985007e16a471088a0830705dc03f80170426413c31a86310c5a049c2b2812118de15640c18a9513f2304c4c141838c6218b415886050a16253c62b417782ee168c0c0417782ee06060fa812082ef01fc4ae85a104160aec0bb801700fe0ffc0c3858b139a0a5c6468e15030239e454583f115210606083890a82ef113c093c0ad002e01fc54d8187024e09f413b898914aa084c5bf8175042d049e00b89ff030e01fc54d820309ae2c5a092c19b19a9040e196905281f71a6c1e640ef81de2a342b88ab081df02b45598021155a1594558408f8c0a08844e3808e8183040c6a6408b895603fc432402f9f9a005a003c0070181003e003800e802f005c017807f0012061c2b2812102ea082c15d81a502e205dc108808b04a205e444f408b802e00bc03f8009030e1594090817504160aec0d28d0c80bf16542fa820304c90166091814d1b9233fa00bc009002e412c44f4017802e412c39940179ec6412c390800900fe03a41058d0b047a34440398d2c8013005c02c805f039a002202fc50b030501660e880088077183c1088083024900260048017007614d4482801f00b2101c27590150806002400b803b0a6a2414278801f0422373c59f8a27006101660048017007624142038009002e00ec29a8905003e13ac80a84030012005c01d8535120a13c400f8c9d024e00c201dc02f0e410026004801700b200ec306805f0116090c62b408b8a161834108801f106a084434d84250bfa315202fc03104a2022c077403b9ba601640048181002e094467b833b01422f52004c01703c2017c0e78059042207ec679803b001224344218c81016610946cd8fb311dd002601d8cf3036e183410880b9015e410c378830f1c923aa40048f3701f507ee03981e10c1a017c0e7825100b201fc018820b175631fc28581a50b4215720f0c1cf03a309440c0405f8c1e073c12880590422074429181e1047a017c32081d083c307442918cd319b9017e02f85f083a307440e782510a9d077620786c283a3073c12880310a46005c0c1c1831d51073e1088a7f042207bc307824a830301cc28f40a3815a010202ac0a30d19005e0c0801b04220054168801700120b54604401783020b5400a801b042201540e780171811073e16882110482371439d41cd84a200c20c0c18104a208441968057039e07440c18d91087a07320e8c1e5030208a40c0823d00ae342a0bccf870a1605e20e7c3931b89073641a8030830307341968057003e07ec10881810a7a00747ff80b50d510736307832d00ae007c0fd82111e7a10f4651822a8397333446c41bd861206f20e4c415064a3a3a0e3cf0d181d07064a08b95097629f20dec47d20c106ee118863118fd06be0d7813302622ad20d7c877026a22c20c4cde91579059e5be8b6716e5)) (q (ReplayFast.packedGroup 6 0x2e9c5df808f0b5a0374007900b116a1ca42bc85cf0a721e2c52886430426066c14180f6820b2ea42568a9d15a22cf424c8433020a2ecc4df8621174e2efc79480e30426019605780b511360192082c0b90be503f607e894116ca040e1fb800e81fb03f453e889d16ca12742f989bf04b209e414d82c70a72397444e8ba9098e2e9c36885ad20e21d7207ec4c7025d03ee263907081b7102c24e839c81af131c6a740c9801e131c03c8b6507ee02944a040b18272232a04dcba7050e09dc5d48ad70b5a080c7dd8c610dce172402d8f65092e2504047c0b916c901de0d4826280df04e4020406194660a2c543405f8bea4212023c5eb20dd00e601281dc801f00e402c800f00c201fc01cc03908f21fec007809b0245003e023800f01622d340378531007201dc0b38b6700be2854144829908f20ca404788b3052e04e422c814b1b8d01de02c8047024e003e0378cf30136016400785711359003e0078039017201dc144829900de113c03c8cf3023a0a54285860504fa00fc7f985a90dce150c0f78c8d2005026e010803880ef017c01c806f089e284c50d8cf312a6166450380790bee2804431406f80be01bc50d8559142d01be037800f00ee026c3b289a88137032403bc55900ee26b401f85b5171501de0378765001d01be02380da80bf00e4027d041002d011e02385651715011e0078039009e182428b821100ee412c0b982c30172005c128805f0ad2011c037816904a2005c10886090a2e128c1748c2f09aa120c3a18453081215ec44b83c70d5616e40e48e27096a16b47a38c731d05013e027809a80ef013c03b809b8aca286a03bc00f0072145c14c86090172412c12880b50586026c105811d0d86020c01d83bb1772225c03c8283057a09f44d68559135101be2b28b2c80bf12cc2d2807101f60802027c05f009e026c01c8289045a145c14c800f0b4e073414b820b023a323c4c5807700de26b42d689aa80df17d40b5882111562ccc0ce806e80bf013c02f85f50072013c00780b901360a245528821096a01e461b80ea80ef013c01f805f8aca26b2027c00f01ae159459685a500e2013c3108213016a02bc2a98b8711362d2c16b8162809f15940078039053208b414480d7165a01dc5bc8071036218042fa80f914de0a5c13b820f01d602e403c8b5308f202d445b813908b2017c1498b7b0d720f746c086d50b1e16a40bd84b5174a013c0d08d5881d715ac02c40778b4a12cc3248077036e03aa079c56300b103ae14b80fd1d21035e0078289045a0a642b2856b01ae016405c8b5305d200e43028aed16f20e5428b8b5301be0ca423c862b0a82023c45b8569052e116471b409b8b3a16544d6407780e216941fe875880df04bc52b406d849e00d201cc0ad02ee00e45c78cf302bd00260ba8c7b015e168c1098ea1001233cc4b481ab1fd205fc0e54039807226bc0378a71171a06745c785ad04f201b42ab8b2f03fa02c446680770b0a33643aa8f3e80732e3c5c685ad135e01bc53882790bee172c5aa803902222872037cb8f135e01b40078b8d025e16b403780eb112a2afc4c881ff0136318407185c917662b9c46640eb80de003c0978b8f171a16b40368557143a18040588b55119a17dc5ef871f132102c605c800e80df084c007828300de04bc00784651f5101be1418b8f171a16b44d7806d0aae2cbc55f89911f4a07fc10c8263033604445aa88cd0bee161466c839b0eb501b65c78801170601b4180813a80db2e342d6800f10022e0c0378765135e16642d084b300da14142f285ed0a1a143c28580b11fca3fb40718b5500c629c477d85f704f206743a78be10bb601e40a883a5157d01b64008b771705002602c807f00122dfa02fc6e71e350146174851d037d003e0bc8c6d025604a40368bdd0242003c02f812902f204ac0368b6700a203ac03c80f3131a01e41448103134a04d408989ac81e7254c4f38a1303f2201409a8fc281d7042c50a40c9970e304c5c2405f80a224b42b28930801f05e409580c916ce3044094800f1262286c55e810516f1003e095802501d605e40648c1102562d9c02f83950362048407981af00f2165408980ef0fe62ad4007887681e705e409580c916ce01e40758595182204a42fa812111fe03cc47440c982f231b4036c0eb00da03ac06480eb0a9a03ac2ca81290bea017c0bc812b024224bc50b82030512214c7bc8bff096a30dc49b412982f2094459c812a81d705e40958051125a4104094405f82f204ac028805f125a2ca40758129942a036c085c5311822059c55b81059fa6391437284b51cba11e47988efc81d731b455b8b810406036c298889702ce114c13940db970215645be405f80be035e2b280c98aa62e1a036c5531571017e0bc812b16ce0e9c608812100be246454f8b2d164e04d4089405f825605e45b3812100da06b431d80c912562de402f88b0819305e4036856502f204ac4988fd32082286a036cc111319003e2fa837f0b5e0a3438a867d0cf604cc22c810518163dec74f80db01ae1bec085812905da0b842ec840d0d0a19cc33786cb001e01b4064817b01d60a2c1194179815a01440bbc801170504ae02c80510ad6049e2b88b80823b04ac0c44051823a0164093805119e6157c5c341278276047608e8051815a014409389af12662e3c4b381fd16aa17dc2ac80e31f9a) (ReplayFast.packedGroup 6 0x141c0cd8118805b0184019802d00560144019802d02ee05440e4815f02f2391404c406182be05e40a981a70256044c030415f817200ca0a9c03305fe0186095802d02ee058c0ff801701d2082c49a80612099044e019802d02ee259c01381f918d10266088815e81270a8c0514033801e059c0168177006605440e480a3042e2fb46394033812607140168177012604ac13e8167092e17dc19186e71fe6108c0af8113002e1b8c0b4816b0066009a049c09302c6070467980978ab2008a049c0930226059c24b85f7005a05dc04b8179040e0dfc2d780990506053e35080ad8262028a04cc179005a05dc66580dd02de028a04bc00900a1024e0b384970bee00b40bb809302f208ec05e8162812700b40bb82770362059c07080930132057c64380970daa058c37385bb1f7102660b381b10126031400b81c102ea02641c98846812703840168177050e09dc24b85f7029e286484782c7098212fc3738f810632099c0a98e790126327a047c0ad011d02060568080824f02b40934027815a009a037c0ad00dd01860568060818702b40614075815a01d211dc0ad0595035605680d4812b02b404a4239815a23d211ac0ad120108ce056906c845b02b45c84223815a2992110c0ad124108760568a40842b02b410a4217815a33a2104c0ad0a21081e05688e6840b02b42a441fb815a26ca0fac0ad1f190786056850283bb02b410341d5815a0ad20e9c0ad0d6d074605686c8839f02b45d541cd815a269a0e5c0ad183507260568e22838b02b47e041c3815a3b6a0e0c0ad15ad06f60568a48836f02b456d41af815a2c920d6c0ad1409069e0568b46834302b45534189815a2d220c3c0ad166d060e056894a830302b44714179815a25220bbc0ad15b1059e0568b6e82c702b45d8415f815a28ca0a8c0ad1739053e0568838828702b45084141815a268a09ec0ad139504d6056897c825702b44e44129815a2e7a091c0ad1449044e0568a86821f02b452d410b815a25aa082c0ad151103f605689de81f702b453340f7815a28d207ac0ad1211038e05688fa81b702b447540d7815a2dc2062c0ad1e0102367638e5d16423b4a020c4b5011900b605680c5005a33cc0568040819302b41748765004d00b605689c900fe00b44a4805112ce2dbc2fb80c9168e2ec40b88cac805b02b402880c91fae00b2064c0ad00fe3f34020c15f176100b6056807f008201444b38b6f019227240168a8704f233a45a380ad0bee2e740078e2301b5032e0568565004d0326028807f0ed202b47e080b916de17dc03f89c9005a2a1c1fe8b471866128c06e813d00da28ca028c0ad018900b605680c9173a1c7c05689491392032c013816b0bea01fc01682ff0e82070c5a3402d815a032c01389c9056e2b340648b9d113a17d414687150cc22dbc0b5821300fe19340168051168e0a9c17340cb815a084c03f80c9173a18844e489671ed22dbc5d88fc1168e17dc0fe80cb12920adc65689450ab205a40cd80e304ea40a484540cb815a032438f8b9c8193131c0978194818b2a8c01340bf815a272c2d689c88133168417d8098816302c44e1820312ed02c60fc81fd15a5006e12b8e0c802b0bcc4538f0d04520b6400a801b0422007c604409b8b4a12ac1fe83c50ed63e12047ca3514663f7c5024053809218b410481df1e120124316820903b207a406240499e1a08a400f40399e8608247d480cb00fe050c01c8d0f1e5a014c05680410092137c0f7814080a708241148d0e80931da403f403989021fea013c00f00922b4403f808f14fa01040298941093609ec070809b08ea00e451486010516083c7ce86d70db619f42ba8603046a009c07180bf16ca0ca422484b5058100e603f860f0422093c7b0903501ea36bc7868c2919f600e40698b231b0d026e0478a7d001e014c4a080e100922b4403f8b9503820fdc5148b650c1e093c7b09035007203d4614405380922b44029811320e1014e007804915a201fc05c8b65092e17cc0478a7d0162093c51486010516026c32684750216050c02989bf132e09e47b9409b811e29f4145800f16ca026c5ca40b1801e012456880b916ca125c78e8b9501fa029407d409b93762f2a040c22d0102038a047c04100922b440ca871f01722e5407e80c901ad012605881231282023c04d8ba9015e0a6408280490b4a01c407b409b8136003a058c1230162250204dc09b14f9023e4df81f904fa048c4a0800f017201045b285f301fa125c2058b950252227443582c7051a39e42298ec70e2a0a0c0cf8ccb05ba023c08783fd01d104a609189410172003c5b284970be626fc0fc829914fa276444e8d54824f09f444e86e28247010409880f9032a003c14c8a7d13b20e62078c0f11995048609f8d691695045e06e819b022e307a08ec5e91e4631da085c10b022701fc25a8e1a821702e43b380fb96ca003c5d38b3d177e074c4148ba8816303ec08580b9016217cc03c82cb0d4102c60588b9481f7232c05c8b65172a03ec313810b027231cc0a7873510121c4c2e8841c82170a0c14c89d9051228a410c827101ba003c5ca88cb027202e45b2814f079d041604785a500e22ea407680f78c42084c05a8f4d003a156444d80e2809303dc8128213016a2dfc024827481ef003c2568a9d15a2023c0828283051209c410c8a28811f03b45d48b3d0866))) (q (q (ReplayFast.packedGroup 6 0x84c1558257005a00247c28cf30146066c011800b01220a0c0508f750b5502860c181b704fe04c41504091801203c2041c0cd138d01260198194806f00ac06b813d03aa17dc012c023005a07140058bd30aaa335200cc21317fe28ac3914003804a000c013804901d5004678a8fea80071dec05c80250146020c024840f044e000c17e8427045200dc7f1809102be329482a823480070094024801121120ffc001807f0031020e3498025015e02e4024801101060ffc0018018810702bc012846f0106012407480a08033095c0a680191b8502be024807e8143009405180490022095c14b81cd1ec61182048cd991c5e034c7b18d3a8107004478a404988e200442078ceb004a259c09f40258092181c23987fb0022103c05d8a21012202bc17f80250106082c361816101420d7468540af812211cc008860714423a140504091812202860a28fce812311cc008860714420b1420780b301761fec65d829719a6117a024c4d908fe181c23987fb0022103c51080831a9605242f840118222183c008840f01760244013840f0022183c1088017017602cc024847101220bfc0808329166a0e3c11f872080930124361409185861b0c825407b804601ec016408f808a0fc406b4087814604c41cc4033810e40940438213006602d431080ed012227ca043c009025e1c7c109800904162dfc82782571e1a151203dc00b19a901960ff863b0bb6021a019c03300ca002403d4087969e1a02032c00f004e0024030859d0bea21ec03281a104fa05ac371849701850196004887b005a0dec24c8027001201842d3806502d6021a032c2dd05d2422403240878a0e16740ae8bf904fa06da030c00900c2265409e81b50ab2009c0118fcd01d10186004813d04261a3400480870142084c5bf8169011e008c31080dd001e03b405c889b028239dc01380610059028604380090416165c09a8203011e008c1ca86210432005c01680bf0d1a03740078d0506f612d4309889b02820e4445a8e0f0a0e05fc072408f8012156409e40878e3e00ca032c0d7012e03a43108033074a03bc0048141001e021c0d7849900ca04546328c7e810f00247e6807b836a009a032c0270be605ac0934033825e00260168009004e159442b803303d6079460f81ef03e60024013858f050603b4007818906f63ca401180b5166a250a019c0b910ae003c06e80330012009c1098263005a07040cd850700f602bc032874d0af239847cb407b881603ca032c58302320282019c00f0012009c01680b70412059c04380330c4204a40c484b906f63dbc011807b01ee0864032407b83120dec25c8009004e141c2fa860100f617641068c2704e215e4141878b1dcd021e05b80330012009c01685ad010e061c1bd87dd0e9202e438a8223033e0112043c02d0b5a002401385070bea12e47ef80b9035e102c047819b136a17e404381ac811f12e413782750506083410c867f0c02023a019c0dd006600240138129016e061c05c8223008a102c0b2802c80f706241bd872f081602e406b40338066037405b84b9005a023c03d87850e4a403409080c280f700240138507042612e480d8ee703120a0c131819b017201ec06b403389720374004802702aa056c39487250a721cd401980b9014600b468281b718e6035a019c0331019056e0aa80dd024200b20aac0b904320374004802702aa1cac327828f00ed055610c84b9035e403439485790a721e2c016818901421a64418864682430dec47b900b02b5030e05c81ae816f25940f581e5183d01be3b280270bea06dc0828205016e04a4037800f193e070424a86b4816f02dc0b680710b4a030a057c0710b4a02bc05a8f4d003a15cc07440c3980608a42b980c2808f014c12980311ec205b481a80af008e0482045c13f0b460ed401c808b131d03ce2b280d6806700cc01640e59626009a055cc2301561222050c5ad0311020e1c5815480cf17ec079825e806f00dc18280e4806f00dc181807f002e05dc12b80a0806f009c2b28031004a0bfc0c48367004e0f9416e8037027a05ac03380b90305019e0c980670e12176c62c81f70332217c0418ce482ef069c01881b902ed028623780a082ef06940bb81a702f205440758ba0834f0c0c5cb41a5827605e60bb82ff080905de0bb830302f204fa0c0c559159505e632480de82ef113c29340e5861a00c2050cef5003e412405180e51a7a058c71582c91d0a3a9c641840f02ee01a4050845e81cb3bd400f9049014603940a98d3705923a147538c83081e05dc0348441110a39fc10d800f1a72308c1d14177881e320c27384f71d0e086c442416f8c1a13fa0b3c4950932061a02cc35500b1058e1a1805882bf0d4402c4153867e0162025c04b00b105462af805882570d1c02c4123866a0162089c34f00b103961ab805881b7126414840478bce011a044c4a301c902160d282870b92174c0444075a11e1b9c049402b8226078406d846f1906088417c802b0c42087c2a5402b83c2036c007849b0246009c071802d025600ac07a8181050e01d4042412b83c22964110412383c2036c84483090441044e11081e105fe016401180db19be154401340db825600b42d681c300f20bfc03f8017022607d434e80db024504ae0c184a10251036e25080da822701fc00c409987da0162030c40b0e7d014625c8c5c8067) (ReplayFast.packedGroup 6 0x413c00d81a3041606ac601832d028e019c67f401b802a3d8c8278d0a80330014227821300fe1a34086814c802b08a400282130c4208ac3038d290e7610b402a8ca2802700146df825105720a5c827800b83163c3462d4009800a11e42ea4007829a33fc014848b03e10016001800500fe001c0118009194e009a003c559000d00262b2800781ae001c0c180a30012040c094400981ae001c0c180050012004c0ea827b020a01cc07b82130c4201fc313802b0036022c0058189004e06fc0078711011a12d423a832911523b040554013800a002400381d5030609ec082807301ee1804109801300fe189c06b8ea1010205cc00a801d01462c8c84580a719960a0c00c8c910251006622c81330082202200ac009000e07540c1827b020a01cc07b80810426188444d4007800a002403f8033020a09e409e8053000e0804183804701ee0204152889a800f001406b80090c4e00cc0828279027a00e409480150312093c05180d901ee083c1458601001e12e402880d10a021ba432e813707d20bac16f817b000d005605180a5001d0026024802f025201e406b85f7003204140048183058e3b1c663800e8013041401780790012035c2fb800500320dfc314802500a601c47f7801501ee290c08b8fa0802b01fc7b0824f002a0802012c02f004a041403c80d70bee001400c813d005a07740ce807b0c1a3d8412790350702036408e803b1c0d00963b2802f00f2035c2fb8019053614e4004800500fe3f34012402f801200ae25580050c9a035c03f83fd00160b9c024800f08ea1da40968105092e13e40c18bef096a0384383401b99e6022a005c40b001d00260c480d70012009c00c85f7094608541be8577015d002606b85f70032062425180050036002c09e800900fe05c4734400b805a006406b85f70312128c14d853919e6008c005811f001d006e0fb802d0032035c2fb818909460dfc314800500fe00bc09e801b030600cc0828ffd00da03da00dc0d70bee0624251802f003600b2004c02d03360674082821304c60a0c0044025827a00b40118025005500be01680190b4633cc0ba8023001604940ec401b81f2006406b85f70312128c14d8539027a006c0118037005701740ce810480370014653807e8013001403f802d01ae062425185f700320c8c3c2800919e6142c09e8caf01ae062425185f7000a00645ef85cf0ba618045f08bd101ee066c40681048013008c0058bcc800b006400d802b000a035c0db81830bee00bc0048087020900be00c801b000a035c0c181b7046601d2002c02f000a068404b856502763f34013402f805e17dc00d802b0032012401880bd01c500c6002802f009200b42fb85ad003600ac10e805b0f0a3bc4018810f01fa01bc00b4031803600ac00c837f0c520a1c5ef85d31aa20384007402f800a00b407781af03f60184004814101e600fc0138143005e025a002c02d006203bc0fd8061001205040ff801b000a0e5411c802b0032082c079803f004e050c5f9875b006a023a030c0ef0036001413f802b003203ec0e58203023602f2018c02d003600ac2fb803100c2012410e80e300b61b9c101809280c300c402481bc806300b400c801b0bee00ac12c821d00fa16bc01880f500c201940cd819d04c2025408480630aca2f9401340659bda14e42d685f70d3216ac013802319e604d40e7808880c3036c0074031803600ac00c80bc803700c400d806101360194042801b00c2027c00c8141132a02540e785f70ad9021600d813500cb0244018401b8066006c077809f034200c400c81d1037a37b429c802d0b5a0674735800e803709f4018809f005a16b4042801b009203ec251810e803700cc00d4035843216b413e837f06460a6c3ad863b00ca1e1429c83e5193205a47ee812d02de008a00dc01b005a09f4018809f0b5a02140d880a10b4e006407d810f002e17dc03e8035014618ec2ac8a011932008c073812d0c1a08a43b840a18062006c00b8565004e00d405a8229180d027e018801b012e005c7e680ca80df08b42ac8fcd004500c606b81b70036006400b8033020a00c40c4806f027a027c0b4816b1a82009a04fc09f005900c6019810501aa08140db85f70946355411985f709460df42bb80c9015d006e00d8031006603f4082802d182602440854031803600cc0de401b84b2073414b8031036e02440e7820b0035026e0e980918eca032a018c019006203dc0a185f7014202f2018c0310122026c0d780a1892e003a04dc499001d0246107827704b20a5c0e680190146095c65083230d421b3c0968f430c022f9c7f5403184b20a5c0e68019006202440e7820b045d024613b82590eca009c03782470dce02a2018c07901221d9412b8201138200c2048c1cf012204f4578802c812309dc26b802c810f02b4083401980320312039c895001100660e0823b0122006400781b70306065408280d5010d0066048823b00fe3f3401181c501fe031c0ba807300260c1c09485b900163d0c0c28019014502462c6802c80333d840c180f7026605f46de8dd11a460ab453440098012024406540098122070401385f5001200ac0c181b704fe0a6c14685390e2a02840168003002e00240c185f5003204a405982dd01360852059c0d7015f067c00740a181220704004802b004e17d40db818304fe03dc144814e8123)) (q (ReplayFast.packedGroup 5 0xc01d80790032159401a845900da00fc011800f0652013c82990430812151c435904f00a100060058019000215942fb8065002601844d8801788b2003a009c00300f2166413e8f7900e63f12000c00300f200b400c800b00c6011409c8565133a005c0008012801f2ef4007400b8016008409d40338006236c5a2899f00fa264a005c019003e01fc827802d055200cc026800a80ff00e4017802d00f73d0c038c0271a2100be4e7802e80cf01c4615402f80ce00ba03ac0271a1501ce09c8a1e800329b40004071999226e2037c2250001016602c812b0226351a02cce3500b2350a00bc27d002e282c5b182890b323234350401d8aca00d2003c01d000d01b600e818080d300740584067803a41a2002c29500090086010800480cb00744ba4063803a25ba030c01d1b1d017600e888080b700740a54055803a25e2029c01d1279014600e895a809f00742fd404d803a097a025c01d13ad012600e8780808f007442e4043803a130a020c0df000900fe3028004807b0074561403b803a03ba01cc01d052d00de00e8ace806b00745604033803a0532018c01d15a500be00e89f0805b0074105402b803a213a014c01d158d009e1148000804b00140ac86210c0e008404e80090a2a1c5a011c4790009007e22780048037016c2e483a88033013c0024017900a0b8a008c13b01d62322000c005002e003c00f800100220014636801b003212e44608879040638340f38e1f0b5a22fa00fc1ef003a0a5c7508f0d03ca1512000c019098a006c70e81e503de3844000801f000a006c70e81ef0002079470882b9052e3a8478680228023001463680190296004414b8ea1002a3c3423c808300d1004600d8f430021007e0a5801f0047063469f401f838e001200dc00518da006a00ecc6d0009006e00d8005002f2ce400b401b800a22f4002801d10ba008c00f801b00960c1c23f820b0a8a2dd430282310376142c6ca863102ae256408a8c028037008c00d8bc7060e0aac185802480370074105894d0036349a012c01d003224f41ff8d3b01321dba011c01d13ae03ac59c8004803b001459c8014803707f40fc804280330eec002401580d600647b182130172005482785451a16347c00e8005089e181c31081630246054c690801b1a39007600280191ec6413c6858545089e181c00a8d1f042602e4310818f0322048c0a98d2f1a56006e30a8bb50a4a1a6c01e872b0a4623847f04019800a00642278f6300fe413c00d804d0415006e0a68c5b0276097a00cc005002a01fc8278f631a16181c22781a3029a33fc0338c5703da001a00ac0050032005410986210c0e1cec2278f6300fe) (q (ReplayFast.packedGroup 4 0x3d0c0f28003209e01d2001c0030276002a001c01f0006003401d800f08b2006401c800b0002004c00c85650ab2012c67980488027008c0138f431a91003e00580010ab200f4679801c801b006400680e700a6000c000800b008a17dc03c82030ab2003c8338cf315760c04598400f800601142fb807900ce02f2006c00300f200640058139001a010c0108003001e09dc64f86e70dca091c72e801b16c1003e001856514c1003622c8139001d002e005904f1e8601ac03a400b803200e4017807b1e8607dc005800d003e016a006c019005e00e40008013003e0032009cd07004e065c6db400d800601e400c804d02721d9451180e704ba019c6c4400b8006000400c801f0016016c0f28013005e0054011805702a2101c006803100b201bc002889b062900567a18f15019d004e0d481a28017000c01d801f00521164000801900160054109904f0046010478a80c10c623c240ef81db02e60092005c019007200bc03d40018016004c0328019000200548278f150012154c03440018032000403f401380060004005825d003e01e40098037172626f458e8a008027002c000801f003203ac2a9807f209e3c5400980090061004e00180790026000c09c805f002e2682009c00300f209744db8a230f3a09f47bc4001803e0004005813b00aa) (ReplayFast.packedGroup 2 0xc0008019000a413c0f48237008e00e40f180071e123d8c78681d70366017442c802b109a159413b829d1f2616b442a863b0065001e00281e30032413c01c8001008e01c2002c00b000a000415f8009002100160168175000a1d947a181e7003e001a005cf4300e9000e00c8f148003000c000821300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29932 : (runProg 6 (evenMask 217) (s29932,get4 s29932 0) p29932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h87 h90 h94 h107 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u10 := (R u74 Z440 74)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4461,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1199 20),Z5454,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6092,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7622,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4835 u76 76) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 Z1520 62),(R Z5578 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2285,Z6476,Z2285,Z2285⟩,Z3386⟩,⟨⟨Z667,Z4985,Z667,Z667⟩,⟨Z1750,(R Z5689 u117 117),Z1750,Z1750⟩,⟨Z2505,Z6780,Z2505,Z2505⟩,Z3661⟩,⟨⟨Z958,Z5252,Z958,Z958⟩,⟨Z1893,(R (R Z5825 u109 109) u120 120),Z1893,Z1893⟩,⟨(R Z2740 u61 61),Z7005,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4655,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1280 121),(R Z5490 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u10 10),Z6240,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7741 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4856 u76 76) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5601,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),(R Z6533 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),(R Z5713 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2593,Z6814,Z2593,Z2593⟩,Z3732⟩,⟨⟨(R Z1046 u23 23),(R Z5274 u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1937,(R Z5854 u120 120),Z1937,Z1937⟩,⟨(R u126 Z2815 126),(R Z7322 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4743 u76 76) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1374,Z5515,Z1374,Z1374⟩,⟨(R u107 Z2233 107),Z6308,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7799,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4886 u76 76) u120 120),Z496,Z496⟩,⟨(R u1 Z1672 1),Z5632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2417 63),Z6612,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3527⟩,⟨⟨Z784,Z5045,Z784,Z784⟩,⟨Z1827,(R Z5744 u120 120),Z1827,Z1827⟩,⟨(R Z2660 u116 116),(R Z6847 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3778⟩,⟨⟨Z1100,(R Z5303 u117 117),Z1100,Z1100⟩,⟨Z1963,Z5942,Z1963,Z1963⟩,⟨Z2888,(R Z7444 u28 28),Z2888,Z2888⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4801 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,Z5545,Z1461,Z1461⟩,⟨Z2259,Z6408,Z2259,Z2259⟩,Z3337⟩,⟨⟨Z609,(R Z4934 u120 120),Z609,Z609⟩,⟨Z1720,Z5657,Z1720,Z1720⟩,⟨Z2486,Z6700,Z2486,Z2486⟩,Z3610⟩,⟨⟨(R u65 Z853 65),(R Z5227 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5775 u117 117),Z1851,Z1851⟩,⟨(R u52 Z2677 52),Z6923,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3837⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5431,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u7 Z1996 7),Z6016,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7535,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4391 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4535,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1210 87),Z5466,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z7651 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4842 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1560 63),(R Z5584 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2313,(R Z6493 u28 28),Z2313,Z2313⟩,Z3424⟩,⟨⟨(R Z677 u10 10),Z4989,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1755,(R Z5694 u117 117),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6788,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3679⟩,⟨⟨(R u20 Z973 20),Z5256,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z5830 u109 109),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R Z2745 u61 61),Z7179,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5497,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2183 u122 122),(R Z6256 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7749 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4863 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1639,(R Z5609 u109 109),Z1639,Z1639⟩,⟨(R u126 Z2386 126),Z6572,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),(R Z5726 u109 109),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6830,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3738⟩,⟨⟨(R u87 Z1051 87),(R Z5287 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1949,(R Z5860 u120 120),Z1949,Z1949⟩,⟨Z2825,Z7342,Z2825,Z2825⟩,Z4069⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4748 u76 76) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1390,Z5519,Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z6332,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z519 u43 43),(R (R Z4891 u76 76) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2458,Z6632,Z2458,Z2458⟩,Z3534⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5052 u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1831,(R Z5750 u120 120),Z1831,Z1831⟩,⟨(R Z2664 u116 116),Z6852,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3805⟩,⟨⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨Z1973,Z5968,Z1973,Z1973⟩,⟨(R u57 Z2933 57),Z7490,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4235⟩⟩,⟨⟨⟨Z268,(R Z4813 u76 76),Z268,Z268⟩,⟨(R Z1471 u61 61),(R Z5559 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2264 u43 43),Z6424,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3353⟩,⟨⟨Z623,(R Z4958 u109 109),Z623,Z623⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨Z2490,Z6720,Z2490,Z2490⟩,Z3616⟩,⟨⟨Z864,(R Z5232 u120 120),Z864,Z864⟩,⟨Z1859,(R Z5780 u120 120),Z1859,Z1859⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6950,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3860⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5436,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2032,Z6041,Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z7581,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4409 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4579 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5471,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7694 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4846 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u87 Z1581 87),Z5591,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R Z2320 u61 61),Z6504,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3430⟩,⟨⟨(R u74 Z683 74),Z4996,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1760,(R Z5699 u120 120),Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6797,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5262,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5839 u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z2780 62),Z7211,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4695 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1362 u28 28),(R (R Z5503 u117 117) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2220 107),Z6272,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4876 u76 76) u109 109),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1652,(R Z5614 u120 120),Z1652,Z1652⟩,⟨(R u126 Z2393 126),Z6581,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3472⟩,⟨⟨Z770,(R (R Z5033 u109 109) u120 120),Z770,Z770⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨Z2613,Z6838,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z1076,Z5292,Z1076,Z1076⟩,⟨Z1953,(R (R Z5869 u117 117) u120 120),Z1953,Z1953⟩,⟨(R u63 Z2830 63),Z7364,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4095⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4772 u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u90 Z1424 90),Z5527,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2241 107),Z6356,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩,⟨⟨Z553,(R Z4896 u76 76),Z553,Z553⟩,⟨(R u65 Z1698 65),Z5641,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6652,Z2472,Z2472⟩,Z3575⟩,⟨⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1835 52),(R (R Z5764 u109 109) u117 117),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2669 52),Z6864,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3823⟩,⟨⟨Z1115,Z5421,Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z5984,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z7500,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4315⟩⟩,⟨⟨⟨Z293,(R (R Z4823 u76 76) u120 120),Z293,Z293⟩,⟨(R Z1496 u94 94),(R Z5564 u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2270 107),Z6440,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3373⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4968,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨Z2497,Z6752,Z2497,Z2497⟩,Z3620⟩,⟨⟨(R u90 Z899 90),(R Z5239 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1867 u116 116),(R Z5786 u120 120),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6973,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3868⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z5440 u120 120),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2044,Z6056,Z2044,Z2044⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7589 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4631 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1274 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨(R (R Z3119 u116 116) u122 122),Z7727,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4852 u76 76),Z387,Z387⟩,⟨Z1606,(R Z5595 u120 120),Z1606,Z1606⟩,⟨(R u62 Z2356 62),Z6516,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R Z5004 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,(R Z5705 u120 120),Z1764,Z1764⟩,⟨(R u52 Z2572 52),(R Z6808 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3713⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5269 u109 109),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1927,Z5845,Z1927,Z1927⟩,⟨(R u62 Z2787 62),(R Z7252 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4713 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1369,Z5510,Z1369,Z1369⟩,⟨(R u107 Z2224 107),Z6292,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u63 Z3228 63),Z7777,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4881 u76 76) u109 109),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1658 u94 94),(R Z5627 u109 109),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2404 63),Z6592,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3505⟩,⟨⟨Z777,(R Z5038 u117 117),Z777,Z777⟩,⟨Z1823,(R Z5739 u117 117),Z1823,Z1823⟩,⟨Z2629,(R Z6842 u28 28),Z2629,Z2629⟩,Z3762⟩,⟨⟨Z1082,Z5296,Z1082,Z1082⟩,⟨Z1957,Z5906,Z1957,Z1957⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z7412,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4781 u76 76) u120 120),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨Z2255,Z6376,Z2255,Z2255⟩,Z3326⟩,⟨⟨(R Z571 u28 28),Z4923,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1704 65),(R Z5648 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z6672,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3594⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z5769,Z1845,Z1845⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6878,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3830⟩,⟨⟨(R Z1124 u94 94),Z5426,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),Z6000,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7518,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4359 u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z4831 u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u62 Z1509 62),Z5570,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2276 107),Z6460,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3380⟩,⟨⟨Z652,(R Z4976 u120 120),Z652,Z652⟩,⟨Z1743,(R (R Z5684 u109 109) u120 120),Z1743,Z1743⟩,⟨Z2501,Z6760,Z2501,Z2501⟩,Z3644⟩,⟨⟨(R Z913 u84 84),(R Z5243 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R (R Z5820 u109 109) u120 120),Z1871,Z1871⟩,⟨Z2729,(R Z6982 u28 28),Z2729,Z2729⟩,Z3876⟩,⟨⟨(R u20 Z1193 20),Z5449,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨Z3018,(R Z7593 u28 28),Z3018,Z3018⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1200 20),Z5457,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6100,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z3033 57),(R Z7633 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4836 u76 76),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨(R Z2294 u76 76),Z6480,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3388⟩,⟨⟨(R Z673 u10 10),Z4986,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1752,(R Z5690 u120 120),Z1752,Z1752⟩,⟨Z2506,Z6782,Z2506,Z2506⟩,Z3663⟩,⟨⟨(R u87 Z961 87),Z5253,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1894,(R Z5826 u109 109),Z1894,Z1894⟩,⟨(R Z2741 u61 61),Z7024,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4659 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1316 90),(R Z5491 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u74 Z2166 74),Z6244,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u62 Z3191 62),(R Z7743 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4857 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5602,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),(R Z6544 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),(R Z5013 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z5714 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2596,Z6817,Z2596,Z2596⟩,Z3733⟩,⟨⟨(R Z1047 u23 23),Z5275,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1945,Z5855,Z1945,Z1945⟩,⟨(R u126 Z2816 126),Z7332,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨(R u107 Z2234 107),Z6316,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7808,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R Z4887 u76 76),Z499,Z499⟩,⟨(R u1 Z1674 1),Z5633,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u43 43),Z6616,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨Z800,(R Z5047 u117 117),Z800,Z800⟩,⟨(R u52 Z1828 52),Z5745,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2661 u116 116),Z6848,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3782⟩,⟨⟨Z1101,(R Z5304 u120 120),Z1101,Z1101⟩,⟨Z1966,Z5950,Z1966,Z1966⟩,⟨(R u52 Z2890 52),(R Z7448 u28 28),(R u52 Z2890 52),(R u52 Z2890 52)⟩,Z4203⟩⟩,⟨⟨⟨Z247,(R (R Z4805 u76 76) u109 109),Z247,Z247⟩,⟨Z1464,(R Z5547 u117 117),Z1464,Z1464⟩,⟨Z2260,(R Z6412 u28 28),Z2260,Z2260⟩,Z3341⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨Z1723,(R Z5660 u120 120),Z1723,Z1723⟩,⟨Z2487,Z6708,Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u65 Z854 65),Z5228,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1853,(R Z5776 u120 120),Z1853,Z1853⟩,⟨(R u52 Z2678 52),Z6929,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3854⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5432,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u7 Z1997 7),Z6020,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7568 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4539 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5467,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7654,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1566 63),Z5587,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2316 u61 61),(R Z6496 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3425⟩,⟨⟨(R Z678 u10 10),Z4991,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1757,(R Z5695 u120 120),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6793,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z5258,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2772,Z7184,Z2772,Z2772⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4679 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5499 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u107 Z2216 107),Z6260,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3195 126),(R Z7750 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4864 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1642,Z5610,Z1642,Z1642⟩,⟨(R u126 Z2388 126),Z6573,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z5029 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),(R (R Z5728 u109 109) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6831,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3739⟩,⟨⟨Z1054,(R (R Z5288 u109 109) u117 117),Z1054,Z1054⟩,⟨Z1950,(R (R Z5863 u117 117) u120 120),Z1950,Z1950⟩,⟨Z2826,(R Z7343 u28 28),Z2826,Z2826⟩,Z4071⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4749 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1391,(R Z5524 u109 109),Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z6336,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u107 Z535 107),(R Z4892 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6636,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5054 u120 120),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u52 Z1832 52),(R Z5761 u109 109),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3806⟩,⟨⟨Z1109,(R Z5310 u120 120),Z1109,Z1109⟩,⟨Z1974,Z5972,Z1974,Z1974⟩,⟨(R u57 Z2935 57),(R Z7491 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z4818 u76 76) u109 109),Z269,Z269⟩,⟨(R Z1472 u61 61),(R Z5561 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2267 u43 43),Z6428,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3355⟩,⟨⟨Z625,Z4964,Z625,Z625⟩,⟨Z1730,Z5667,Z1730,Z1730⟩,⟨Z2491,Z6748,Z2491,Z2491⟩,Z3617⟩,⟨⟨(R u20 Z877 20),Z5233,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1862,Z5781,Z1862,Z1862⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6960,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3861⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5437,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2038,Z6044,Z2038,Z2038⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4411 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4583,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5481 u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2119 121),Z6208,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7699,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4847 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u87 Z1584 87),Z5592,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2348,Z6508,Z2348,Z2348⟩,Z3434⟩,⟨⟨(R u74 Z689 74),Z4997,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1761,Z5700,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6802,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u20 Z982 20),(R Z5264 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5840 u120 120),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u62 Z2781 62),(R Z7217 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4699 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1363 u28 28),(R Z5504 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2221 107),Z6276,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3202 126),(R Z7765 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4877 u76 76) u109 109),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1654 u94 94),Z5615,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2394 126),Z6584,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3475⟩,⟨⟨Z771,(R Z5034 u109 109),Z771,Z771⟩,⟨Z1820,(R Z5734 u117 117),Z1820,Z1820⟩,⟨(R u52 Z2619 52),(R Z6839 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3758⟩,⟨⟨Z1077,Z5293,Z1077,Z1077⟩,⟨Z1954,Z5874,Z1954,Z1954⟩,⟨(R u63 Z2833 63),Z7398,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4099⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4776 u76 76) u109 109),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1427,(R Z5529 u120 120),Z1427,Z1427⟩,⟨Z2242,Z6357,Z2242,Z2242⟩,Z3321⟩,⟨⟨Z555,(R (R (R Z4898 u76 76) u117 117) u120 120),Z555,Z555⟩,⟨(R u65 Z1700 65),(R Z5644 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),Z6656,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3589⟩,⟨⟨(R u1 Z828 1),(R Z5214 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R (R Z5765 u109 109) u120 120),Z1836,Z1836⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6865,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3826⟩,⟨⟨Z1118,(R Z5423 u109 109),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5988,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z7503,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4319⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4824 u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1497 u94 94),Z5566,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2271 107),Z6448,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3375⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z4971 u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1739,(R Z5681 u109 109),Z1739,Z1739⟩,⟨Z2498,Z6753,Z2498,Z2498⟩,Z3632⟩,⟨⟨(R u90 Z907 90),Z5240,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1868 u116 116),(R Z5817 u109 109),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6976,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3873⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5441,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2047,Z6057,Z2047,Z2047⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4437 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4635 u109 109) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1276 121),(R (R Z5485 u109 109) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z6224,Z2157,Z2157⟩,⟨(R Z3120 u122 122),(R Z7737 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4853 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨(R u62 Z2358 62),Z6520,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3445⟩,⟨⟨(R u7 Z710 7),Z5005,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z5709 u109 109),Z1765,Z1765⟩,⟨(R u52 Z2576 52),Z6809,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3725⟩,⟨⟨Z1023,Z5270,Z1023,Z1023⟩,⟨Z1928,(R (R Z5847 u117 117) u120 120),Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z7253 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4715 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1370,Z5511,Z1370,Z1370⟩,⟨(R u107 Z2225 107),Z6296,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u63 Z3229 63),Z7778,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4883 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1659,(R (R Z5628 u109 109) u117 117),Z1659,Z1659⟩,⟨Z2405,Z6600,Z2405,Z2405⟩,Z3519⟩,⟨⟨Z780,(R Z5039 u120 120),Z780,Z780⟩,⟨(R u52 Z1824 52),(R Z5740 u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2632,(R Z6843 u28 28),Z2632,Z2632⟩,Z3763⟩,⟨⟨Z1088,(R Z5299 u117 117),Z1088,Z1088⟩,⟨Z1960,Z5910,Z1960,Z1960⟩,⟨Z2882,(R Z7413 u28 28),Z2882,Z2882⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1450,Z5540,Z1450,Z1450⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,Z3328⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4924,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1706,(R Z5650 u120 120),Z1706,Z1706⟩,⟨Z2481,Z6676,Z2481,Z2481⟩,Z3595⟩,⟨⟨(R u65 Z845 65),Z5222,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,(R Z5770 u117 117),Z1846,Z1846⟩,⟨(R u52 Z2674 52),Z6880,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3831⟩,⟨⟨(R Z1126 u94 94),(R Z5427 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z6004,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7521,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4363⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4832 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u62 Z1510 62),(R Z5574 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2279,Z6464,Z2279,Z2279⟩,Z3382⟩,⟨⟨Z654,Z4977,Z654,Z654⟩,⟨Z1744,(R Z5685 u109 109),Z1744,Z1744⟩,⟨Z2502,(R Z6769 u28 28),Z2502,Z2502⟩,Z3645⟩,⟨⟨(R u20 Z919 20),(R Z5244 u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1879,(R Z5821 u109 109),Z1879,Z1879⟩,⟨Z2731,Z6983,Z2731,Z2731⟩,Z3877⟩,⟨⟨(R u20 Z1194 20),(R Z5450 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2056,Z6080,Z2056,Z2056⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7594 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,Z5462,Z1202,Z1202⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6172,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3046 121),Z7634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4838 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,(R (R Z5581 u117 117) u120 120),Z1554,Z1554⟩,⟨Z2304,Z6484,Z2304,Z2304⟩,Z3390⟩,⟨⟨(R Z675 u10 10),(R Z4987 u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1753,Z5691,Z1753,Z1753⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,Z3671⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5254 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1895,(R (R Z5828 u109 109) u117 117),Z1895,Z1895⟩,⟨(R Z2743 u61 61),Z7026,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4663 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5492,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u74 Z2171 74),Z6248,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u62 Z3192 62),(R Z7744 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4861 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1637,(R Z5605 u120 120),Z1637,Z1637⟩,⟨(R u62 Z2367 62),(R Z6556 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3455⟩,⟨⟨(R u7 Z720 7),Z5014,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),Z5715,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2605,Z6825,Z2605,Z2605⟩,Z3735⟩,⟨⟨(R Z1049 u23 23),(R Z5285 u109 109),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1947,(R (R Z5857 u117 117) u120 120),Z1947,Z1947⟩,⟨(R u126 Z2818 126),Z7334,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1376,(R Z5517 u117 117),Z1376,Z1376⟩,⟨(R u107 Z2235 107),Z6324,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7823,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4889 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1677 1),(R Z5634 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6620,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5048 u120 120),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1829,(R (R Z5747 u117 117) u120 120),Z1829,Z1829⟩,⟨(R Z2662 u116 116),Z6849,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3801⟩,⟨⟨Z1102,Z5305,Z1102,Z1102⟩,⟨Z1971,Z5956,Z1971,Z1971⟩,⟨(R u52 Z2897 52),(R Z7449 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨Z259,(R (R Z4809 u76 76) u117 117),Z259,Z259⟩,⟨(R Z1469 u61 61),(R Z5548 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,Z3351⟩,⟨⟨Z620,Z4954,Z620,Z620⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨Z2488,Z6717,Z2488,Z2488⟩,Z3614⟩,⟨⟨(R u65 Z856 65),Z5229,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,Z5777,Z1855,Z1855⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6931,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3858⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5433,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨(R u121 Z2958 121),(R Z7578 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4571,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1235,(R Z5469 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2093 57),Z6192,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R Z7688 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4844 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1574 u23 23),Z5588,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2318 u61 61),Z6497,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3427⟩,⟨⟨(R u74 Z679 74),(R Z4994 u109 109),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1758,Z5696,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨(R u20 Z976 20),(R Z5260 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5833 u109 109) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u62 Z2774 62),(R Z7192 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4683 u120 120),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1341,(R Z5500 u120 120),Z1341,Z1341⟩,⟨(R u107 Z2217 107),Z6264,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3197 126),(R Z7753 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4865 u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1649,Z5611,Z1649,Z1649⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470⟩,⟨⟨Z758,(R Z5030 u109 109),Z758,Z758⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5729 u109 109) u120 120),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2611 u122 122),Z6832,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3741⟩,⟨⟨(R u87 Z1060 87),(R (R Z5289 u109 109) u120 120),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1951,(R Z5864 u117 117),Z1951,Z1951⟩,⟨(R u63 Z2827 63),(R Z7356 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4083⟩⟩,⟨⟨⟨Z163,(R Z4769 u76 76),Z163,Z163⟩,⟨Z1393,Z5525,Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z6340,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4894 u76 76) u117 117),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5639 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6640,Z2461,Z2461⟩,Z3572⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5208,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1833,(R Z5762 u109 109),Z1833,Z1833⟩,⟨(R u52 Z2667 52),Z6858,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3808⟩,⟨⟨Z1112,Z5419,Z1112,Z1112⟩,⟨Z1975,Z5976,Z1975,Z1975⟩,⟨(R u57 Z2936 57),Z7492,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4247⟩⟩,⟨⟨⟨Z270,(R Z4820 u76 76),Z270,Z270⟩,⟨Z1487,(R (R Z5562 u109 109) u117 117),Z1487,Z1487⟩,⟨Z2268,Z6432,Z2268,Z2268⟩,Z3359⟩,⟨⟨Z631,Z4966,Z631,Z631⟩,⟨Z1732,(R Z5668 u117 117),Z1732,Z1732⟩,⟨Z2493,Z6750,Z2493,Z2493⟩,Z3618⟩,⟨⟨(R u90 Z895 90),Z5235,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1865 u116 116),(R (R Z5783 u117 117) u120 120),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2683 52),(R Z6961 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3863⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5438,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2041,Z6048,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z7587,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4623 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5482 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6212,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3116,Z7700,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z343 7),(R Z4849 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u87 Z1590 87),Z5593,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u62 Z2351 62),Z6509,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3437⟩,⟨⟨(R u74 Z691 74),(R Z4999 u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1762,(R (R Z5702 u117 117) u120 120),Z1762,Z1762⟩,⟨(R Z2556 u117 117),Z6805,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3710⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5265 u120 120),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R u62 Z2783 62),Z7244,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1364 u28 28),(R Z5506 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2222 107),Z6280,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3207 126),Z7771,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1655 u94 94),(R Z5625 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2401,Z6585,Z2401,Z2401⟩,Z3500⟩,⟨⟨Z774,Z5036,Z774,Z774⟩,⟨(R u52 Z1821 52),(R Z5735 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2620 52),(R Z6840 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3759⟩,⟨⟨Z1078,(R Z5294 u117 117),Z1078,Z1078⟩,⟨Z1955,Z5878,Z1955,Z1955⟩,⟨(R u63 Z2836 63),Z7400,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4103⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4778 u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u90 Z1433 90),Z5530,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,Z3322⟩,⟨⟨Z564,(R (R Z4899 u76 76) u117 117),Z564,Z564⟩,⟨(R u65 Z1701 65),Z5645,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6660,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3591⟩,⟨⟨(R u1 Z830 1),Z5215,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u52 Z1837 52),(R Z5766 u109 109),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2671 52),Z6870,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3827⟩,⟨⟨Z1121,Z5424,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z5992 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7512 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4826 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1498 u94 94),(R Z5568 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2273 107),Z6452,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3376⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4972,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1740,(R Z5682 u109 109),Z1740,Z1740⟩,⟨Z2499,(R Z6754 u28 28),Z2499,Z2499⟩,Z3633⟩,⟨⟨(R u90 Z908 90),Z5241,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1869 u116 116),(R Z5818 u109 109),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2722,Z6978,Z2722,Z2722⟩,Z3874⟩,⟨⟨(R u87 Z1177 87),Z5447,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2052,Z6060,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4639 u109 109) u120 120),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1277 121),(R Z5486 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u10 10),Z6232,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7738 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4854 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5598,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z6524,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),(R Z5008 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z5710,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2585,Z6810,Z2585,Z2585⟩,Z3727⟩,⟨⟨Z1032,Z5271,Z1032,Z1032⟩,⟨Z1930,(R Z5848 u117 117),Z1930,Z1930⟩,⟨(R u62 Z2790 62),Z7261,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4037 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4723 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1372,(R Z5513 u109 109),Z1372,Z1372⟩,⟨(R u107 Z2230 107),Z6300,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 Z3230 63),Z7787,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4884 u76 76),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5629 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2411 63),Z6604,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3522⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨Z1825,Z5741,Z1825,Z1825⟩,⟨Z2655,(R Z6844 u28 28),Z2655,Z2655⟩,Z3764⟩,⟨⟨Z1097,(R Z5300 u120 120),Z1097,Z1097⟩,⟨Z1961,Z5918,Z1961,Z1961⟩,⟨(R u52 Z2884 52),Z7422,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1455,(R Z5543 u109 109),Z1455,Z1455⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,Z3333⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨Z2482,Z6680,Z2482,Z2482⟩,Z3596⟩,⟨⟨(R u65 Z847 65),Z5223,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z5771 u120 120),Z1848,Z1848⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6905,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3832⟩,⟨⟨(R Z1127 u94 94),(R Z5428 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),(R Z7522 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4369⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4833 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u62 Z1515 62),Z5575,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z6468,Z2280,Z2280⟩,Z3384⟩,⟨⟨Z661,Z4979,Z661,Z661⟩,⟨Z1746,Z5687,Z1746,Z1746⟩,⟨Z2503,Z6775,Z2503,Z2503⟩,Z3647⟩,⟨⟨(R u20 Z926 20),Z5245,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1885,(R Z5823 u109 109),Z1885,Z1885⟩,⟨Z2735,(R Z6995 u28 28),Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u20 Z1195 20),(R Z5451 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4523 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1206 u23 23),(R Z5465 u109 109),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6176,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7648 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4839 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u63 Z1557 63),(R Z5582 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,Z3422⟩,⟨⟨Z676,(R Z4988 u120 120),Z676,Z676⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z6784,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨(R u20 Z971 20),(R Z5255 u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1897,(R (R Z5829 u109 109) u120 120),Z1897,Z1897⟩,⟨(R Z2744 u61 61),(R Z7178 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4667,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5496 u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u74 Z2177 74),Z6252,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u62 Z3193 62),(R Z7747 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4862 u76 76),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1638,Z5606,Z1638,Z1638⟩,⟨(R u62 Z2368 62),(R Z6568 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z5018 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R Z5725 u109 109),Z1794,Z1794⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6829 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3737⟩,⟨⟨(R u87 Z1050 87),(R Z5286 u109 109),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1948,(R Z5858 u117 117),Z1948,Z1948⟩,⟨(R (R Z2821 u117 117) u120 120),Z7338,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4067⟩⟩,⟨⟨⟨Z141,(R (R Z4747 u76 76) u117 117),Z141,Z141⟩,⟨Z1389,(R Z5518 u120 120),Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z6328,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z518 u43 43),(R (R Z4890 u76 76) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u1 Z1678 1),(R Z5635 u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,Z6628,Z2454,Z2454⟩,Z3533⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5049,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u52 Z1830 52),(R Z5748 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2663 u116 116),Z6851,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3803⟩,⟨⟨Z1103,(R (R Z5307 u117 117) u120 120),Z1103,Z1103⟩,⟨Z1972,Z5964,Z1972,Z1972⟩,⟨(R Z2902 u64 64),Z7457,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4227⟩⟩,⟨⟨⟨Z267,(R Z4811 u76 76),Z267,Z267⟩,⟨(R Z1470 u61 61),Z5549,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2262,Z6420,Z2262,Z2262⟩,Z3352⟩,⟨⟨Z621,Z4955,Z621,Z621⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨Z2489,Z6718,Z2489,Z2489⟩,Z3615⟩,⟨⟨Z859,(R Z5231 u117 117),Z859,Z859⟩,⟨Z1857,(R Z5779 u117 117),Z1857,Z1857⟩,⟨(R u52 Z2680 52),Z6934,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3859⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z5435 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2031,Z6036,Z2031,Z2031⟩,⟨(R u121 Z2959 121),Z7579,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4575 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1248 57),(R Z5470 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7691 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4845 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1580,(R Z5590 u109 109),Z1580,Z1580⟩,⟨(R Z2319 u61 61),Z6500,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3428⟩,⟨⟨Z680,Z4995,Z680,Z680⟩,⟨Z1759,(R Z5698 u117 117),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z6796 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z5261,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5835 u109 109) u120 120),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u62 Z2777 62),Z7193,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4687,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R u107 Z2219 107),Z6268,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3198 126),(R Z7759 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4866 u76 76),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1650,(R Z5613 u117 117),Z1650,Z1650⟩,⟨(R u126 Z2391 126),Z6580,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3471⟩,⟨⟨Z765,(R Z5031 u109 109),Z765,Z765⟩,⟨Z1818,(R Z5730 u109 109),Z1818,Z1818⟩,⟨(R (R Z2612 u116 116) u122 122),Z6835,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3754⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5290 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1952,(R Z5866 u120 120),Z1952,Z1952⟩,⟨Z2828,(R Z7358 u28 28),Z2828,Z2828⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4771 u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1421 90),Z5526,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2240 107),Z6348,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z551,(R (R Z4895 u76 76) u120 120),Z551,Z551⟩,⟨(R u65 Z1695 65),(R Z5640 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6644,Z2463,Z2463⟩,Z3574⟩,⟨⟨(R u1 Z817 1),Z5209,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),(R Z5763 u109 109),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2668 52),Z6859,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3809⟩,⟨⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨(R u57 Z2939 57),Z7497,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4313⟩⟩,⟨⟨⟨Z291,(R (R Z4822 u76 76) u117 117),Z291,Z291⟩,⟨(R Z1495 u94 94),(R (R Z5563 u109 109) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 Z2269 107),Z6436,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3372⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4967,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1734,(R Z5669 u120 120),Z1734,Z1734⟩,⟨Z2495,Z6751,Z2495,Z2495⟩,Z3619⟩,⟨⟨Z897,Z5237,Z897,Z897⟩,⟨Z1866,(R Z5784 u117 117),Z1866,Z1866⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6972 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3866⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z5439 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2042,Z6052,Z2042,Z2042⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4627 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5483 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6216,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7704,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4851 u76 76) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5594 u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u62 Z2354 62),Z6512,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3441⟩,⟨⟨(R Z702 u94 94),Z5000,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,(R Z5703 u117 117),Z1763,Z1763⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,Z3712⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5266,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1925,(R Z5844 u120 120),Z1925,Z1925⟩,⟨(R u62 Z2786 62),(R Z7248 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4711 u117 117) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1366 u28 28),Z5509,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2223 107),Z6284,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7772,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u74 Z484 74),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1656 u94 94),(R Z5626 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2403,Z6588,Z2403,Z2403⟩,Z3501⟩,⟨⟨Z776,Z5037,Z776,Z776⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R u52 Z2623 52),(R Z6841 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3760⟩,⟨⟨Z1079,(R Z5295 u120 120),Z1079,Z1079⟩,⟨Z1956,Z5898,Z1956,Z1956⟩,⟨(R u63 Z2839 63),Z7402,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4780 u76 76) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5534 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,(R Z6364 u28 28),Z2254,Z2254⟩,Z3323⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4901 u76 76) u120 120),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u65 Z1703 65),(R (R Z5647 u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2478 u64 64),Z6664,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3593⟩,⟨⟨(R u65 Z840 65),(R Z5219 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1838 52),Z5768,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2672 52),Z6874,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3829⟩,⟨⟨(R Z1123 u94 94),Z5425,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z5996,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7513,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4343⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4830 u76 76) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u62 Z1504 62),(R Z5569 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2274 107),(R Z6456 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3378⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z4975 u117 117),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1741,(R (R Z5683 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2500,Z6755,Z2500,Z2500⟩,Z3642⟩,⟨⟨(R u90 Z910 90),Z5242,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1870 u116 116),(R (R Z5819 u109 109) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2723,Z6979,Z2723,Z2723⟩,Z3875⟩,⟨⟨Z1182,Z5448,Z1182,Z1182⟩,⟨Z2053,Z6068,Z2053,Z2053⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4643 u109 109),Z35,Z35⟩,⟨(R u121 Z1279 121),Z5488,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u10 10),Z6236,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7740 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4855 u76 76) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5600 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),Z6532,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),(R Z5009 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨Z2592,Z6811,Z2592,Z2592⟩,Z3729⟩,⟨⟨(R Z1044 u23 23),(R Z5273 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1931,(R Z5850 u120 120),Z1931,Z1931⟩,⟨(R u62 Z2792 62),Z7282,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1373,Z5514,Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z6304,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 Z3231 63),Z7798,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z493,(R (R Z4885 u76 76) u117 117),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5630 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2415 63),Z6608,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3524⟩,⟨⟨Z783,(R Z5044 u120 120),Z783,Z783⟩,⟨(R u52 Z1826 52),(R Z5743 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2659,(R Z6845 u28 28),Z2659,Z2659⟩,Z3775⟩,⟨⟨Z1098,Z5301,Z1098,Z1098⟩,⟨Z1962,Z5930,Z1962,Z1962⟩,⟨(R u52 Z2885 52),(R Z7434 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1459,Z5544,Z1459,Z1459⟩,⟨Z2258,Z6404,Z2258,Z2258⟩,Z3335⟩,⟨⟨Z606,(R Z4929 u109 109),Z606,Z606⟩,⟨Z1717,Z5656,Z1717,Z1717⟩,⟨Z2485,Z6688,Z2485,Z2485⟩,Z3608⟩,⟨⟨(R u65 Z851 65),Z5224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,Z5772,Z1849,Z1849⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6920,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3833⟩,⟨⟨(R Z1128 u94 94),Z5429,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z6012,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z7527 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4834 u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1516 62),(R Z5577 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,Z6472,Z2282,Z2282⟩,Z3385⟩,⟨⟨Z666,(R Z4983 u109 109),Z666,Z666⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨Z2504,Z6779,Z2504,Z2504⟩,Z3651⟩,⟨⟨(R Z943 u23 23),Z5251,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1888,(R (R Z5824 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2738,Z7003,Z2738,Z2738⟩,Z3879⟩,⟨⟨Z1197,Z5452,Z1197,Z1197⟩,⟨(R (R Z2077 u103 103) u120 120),Z6088,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7601,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4459 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29932 ok29932)
