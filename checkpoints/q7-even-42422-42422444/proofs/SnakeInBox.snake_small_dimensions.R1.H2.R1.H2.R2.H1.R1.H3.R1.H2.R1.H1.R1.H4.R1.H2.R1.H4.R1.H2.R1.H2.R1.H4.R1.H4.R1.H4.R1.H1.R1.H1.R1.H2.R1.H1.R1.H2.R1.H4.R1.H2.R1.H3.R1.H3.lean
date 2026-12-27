import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s33675 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8486457122796149047324) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 9150639019429028773972) (lf 14564270217) (lf 14564270217)) (node (lf 16040911047) (lf 972881985465417790) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 864776894657298443) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 126450683035688) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 7674593206973476683784) (lf 14966972615) (lf 14966972615)) (lf 1958125)) (node (node (lf 14161240211) (lf 105562176700480) (lf 14161240211) (lf 14161240211)) (node (lf 12953575607) (lf 7896071254737473241142) (lf 12953575607) (lf 12953575607)) (node (lf 122609976631447) (lf 891813890684928012) (lf 122609976631447) (lf 122609976631447)) (lf 892989)) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8486529200181396406336) (lf 125908377182403) (lf 125908377182403)) (node (lf 778327) (lf 909828290536620064) (lf 778327) (lf 778327)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 9150620974244193681436) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 8634112179761805312100) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711983305) (lf 1071975470918910040) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046280383705464964) (lf 109955994943495) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 9150404810258172526636) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 999900281473581064) (lf 14027432081) (lf 14027432081)) (lf 974965)) (node (node (lf 118209782210711) (lf 1026930675263766600) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187618913386528) (lf 8633995060882726027318) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 729175) (lf 7969732112650693017622) (lf 729175) (lf 729175)) (lf 3187075)) (node (node (lf 270365) (lf 1053928081825529884) (lf 270365) (lf 270365)) (node (lf 8412670172896167501956) (lf 8634031099575349706824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6241853473) (lf 8191327234213792120864) (lf 6241853473) (lf 6241853473)) (lf 3277117))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 1053942375476805672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 6493884492663606050824) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 8191327255104513048646) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695919) (lf 900814492802809900) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 8633977040986658373676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 8191291192222633558024) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 10404368998033136959498) (lf 116557292978260) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 136903762026697) (lf 7969876227838769135638) (lf 136903762026697) (lf 136903762026697)) (lf 3260685)) (node (node (lf 11208532131) (lf 7822239228152575868956) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 954875277229064268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789635) (lf 7969786164642314584102) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 3288719403) (lf 1053952271081603112) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (lf 1941677)) (node (node (lf 14026940557) (lf 963870384875814966) (lf 14026940557) (lf 14026940557)) (node (lf 1556650) (lf 8412679162496524402732) (lf 1556650) (lf 1556650)) (node (lf 52232775721031) (lf 7453205258689818394636) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 10537361549) (lf 125351037190155) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9150503900445091135552) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 7969732118148251156512) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 15369347237) (lf 7896107269240841109532) (lf 15369347237) (lf 15369347237)) (node (lf 12101460473106039078920) (lf 8634112166567665778764) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15369789605) (lf 8191327237512327004198) (lf 15369789605) (lf 15369789605)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 8412679153700431380508) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 58829979639883) (lf 1117010363385856086) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 972885284000301124) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1053967664244621352) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8191120055436793167880) (lf 1712209) (lf 1712209)) (lf 1958065)) (node (node (lf 1286277) (lf 1035933476472012864) (lf 1286277) (lf 1286277)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 8191327264458147414166) (lf 7674728317161321299980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105565)) (node (node (lf 10805829783) (lf 1117021359509012586) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 9150620994035402981440) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 1071957877122252832) (lf 6376087631) (lf 6376087631)) (lf 3440941))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 900814488306286632) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 720650715021967368) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 7969885257028256448574) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1187975) (lf 116557292929064) (lf 1187975) (lf 1187975)) (node (lf 1515685) (lf 7896071249239915102252) (lf 1515685) (lf 1515685)) (node (lf 5839167571) (lf 7969849198544423469064) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 963870386419851398) (lf 1035937872303685643) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691323553) (lf 8486457137089800208438) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120901717) (lf 8191102048734865047574) (lf 8120901717) (lf 8120901717)) (lf 3449251)) (node (node (lf 4362346513) (lf 7379472334386467536924) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 8486466154184659615816) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585318752055590944) (lf 7969741127546529169444) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 954868679756480552) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 5903633718300100444168) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742821) (lf 8781650096957661364312) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 94564040146955) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 918828888023990316) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711230532) (lf 8781650052977196253192) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8121147447)) (node (node (lf 711654513434574986) (lf 1035944469373550603) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570617411) (lf 7896107289032050409536) (lf 5570617411) (lf 5570617411)) (node (lf 1117012018962530504) (lf 8191327228716233981974) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211535)) (node (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 9150539935839179931724) (lf 1646665) (lf 1646665)) (node (lf 15504007331) (lf 909828290939273254) (lf 15504007331) (lf 15504007331)) (lf 3457353))) (node (node (node (lf 900799099506311300) (lf 100064618266635) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1026932871938015272) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7305631303900850290696) (lf 5302214727) (lf 5302214727)) (lf 1957999)) (node (node (lf 11879587985) (lf 1035927978913873974) (lf 11879587985) (lf 11879587985)) (node (lf 12752076954) (lf 1026915279752085548) (lf 12752076954) (lf 12752076954)) (node (lf 103367511432038939215151174) (lf 8781370831999322030092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 206716307161204)) (node (node (lf 14832378013) (lf 128651921014874) (lf 14832378013) (lf 14832378013)) (node (lf 55530505183301) (lf 8486457142587358347328) (lf 55530505183301) (lf 55530505183301)) (node (lf 761933) (lf 7010510433512864399392) (lf 761933) (lf 761933)) (lf 3522845)) (node (node (lf 1368103) (lf 8633977032190565351452) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 8412679184486756958292) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 882806693846089776) (lf 15369543845) (lf 15369543845)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1026906483659063324) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 9150621006130030886998) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 972886383511928902) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479126669) (lf 1026906483658555403) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 7084369473998944649260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5436448785) (lf 7969786148149640167432) (lf 5436448785) (lf 5436448785)) (lf 1941713)) (node (node (lf 116558702723204) (lf 1116998268757737483) (lf 116558702723204) (lf 116558702723204)) (node (lf 1581121) (lf 900819987072614454) (lf 1581121) (lf 1581121)) (node (lf 9076798001593970114710) (lf 7969903243938975268876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210014640652382)) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 8412634141893413404744) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966964382) (lf 8781532972581023940640) (lf 14966964382) (lf 14966964382)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 94564040146984) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 101165808132128) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355929156955920744490) (lf 7969903274725300846660) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302667) (lf 6040125451) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 8633941012189639344172) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 7969876220142187741192) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842)) (node (node (lf 5972877321) (lf 112159514902604) (lf 5972877321) (lf 5972877321)) (node (lf 141300197695649) (lf 8486466144289054965814) (lf 141300197695649) (lf 141300197695649)) (node (lf 8120901717) (lf 855785094336987158) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 88521290514576) (lf 774704903854850076) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768159698950) (lf 1035937872303833160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7674728330355460833316) (lf 6913040483) (lf 6913040483)) (lf 3506497))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1053947873035026472) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 7231799291609604079624) (lf 121509793800333) (lf 121509793800333)) (lf 7315693613)) (node (node (lf 3288473609) (lf 1053936877918584843) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685179542) (lf 9150503889449974857772) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804051) (lf 7969669056758351577100) (lf 14832804051) (lf 14832804051)) (lf 7986798679)) (node (node (lf 51129505521677) (lf 1117009263874179083) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 8633977051981774651456) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 909828290133966874) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 55528088969251) (lf 7896071240443822080028) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852103) (lf 9150548943038434689100) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1071957877524906022) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 106507) (lf 126452897726475) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1026937269984591912) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (lf 7449927759)) (node (node (lf 1204243) (lf 918839882200645639) (lf 1204243) (lf 1204243)) (node (lf 1423172670715166748) (lf 8486529189186280128556) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 119311441748119) (lf 828753600296828940) (lf 119311441748119) (lf 119311441748119)) (lf 16712130777)) (node (node (lf 1302559) (lf 136348770959450) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 8412679173491640680512) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241755165) (lf 7969741125347505913888) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 88859811120685952419553286) (lf 918820091930968092) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013061) (lf 1035944469373599828) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808136231) (lf 7969849220534656024624) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 8486529180390187106332) (lf 11611234467) (lf 11611234467)) (node (lf 1053955576194228362) (lf 1117018059967332442) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2040039) (lf 999910180299456586) (lf 2040039) (lf 2040039))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 819749696221659180) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448525) (lf 891813890416492552) (lf 14027448525) (lf 14027448525)) (lf 2105521)) (node (node (lf 5838725143) (lf 963880280480464968) (lf 5838725143) (lf 5838725143)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426882133) (lf 8191075027137100775446) (lf 66526426882133) (lf 66526426882133)) (lf 2105593)) (node (node (lf 14966841503) (lf 963856087935942684) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 7896161336625625464904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376103969) (lf 7674755349754201849888) (lf 6376103969) (lf 6376103969)) (lf 3359031))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 33538124849165) (lf 900819985864507432) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 5534653800828964536328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411765419) (lf 7674755370644922777670) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433735) (lf 126450682626059) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 16510632146)) (node (node (lf 153937533730824) (lf 1053954472319729740) (lf 153937533730824) (lf 153937533730824)) (node (lf 1153027620231119008) (lf 1053942375477100598) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8120901705) (lf 972878684648833046) (lf 8120901705) (lf 8120901705)) (lf 3326217)) (node (node (lf 105563922071696) (lf 9150359765465805717532) (lf 105563922071696) (lf 105563922071696)) (node (lf 127008023060679) (lf 8634103157169387765832) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913024067) (lf 7969930278730879074340) (lf 6913024067) (lf 6913024067)) (lf 3195205))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 963880277192015912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 5903651732698609958920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726093)) (node (node (lf 5436219409) (lf 864791193073483830) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184567) (lf 8486457131592242069548) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368581) (lf 7453178237092054122508) (lf 14564368581) (lf 14564368581)) (lf 16712130775)) (node (node (lf 10478164998020239958028) (lf 1117010364392734806) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 15235342531) (lf 918839883140268096) (lf 15235342531) (lf 15235342531)) (node (lf 12765561280206010400794) (lf 6493992592248802672672) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3522841)) (node (node (lf 10773348921001831055364) (lf 8633941003393546321948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 1117004865827717196) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604253569890156580) (lf 7969876236634862157862) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457357))) (node (node (node (lf 1155211) (lf 774704900767711243) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 117653784674344) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 7969732104954111623176) (lf 14966989007) (lf 14966989007)) (lf 16040943823)) (node (node (lf 1269907) (lf 954868683179196480) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 9150638997438796218412) (lf 4362592287) (lf 4362592287)) (node (lf 135804250415303) (lf 7969759128750899150860) (lf 135804250415303) (lf 135804250415303)) (lf 141303956054201)) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 1026926274868363328) (lf 117111478853827) (lf 117111478853827)) (node (lf 121510263619740) (lf 8191147090228696973344) (lf 121510263619740) (lf 121510263619740)) (lf 3408169)) (node (node (lf 1035923583015338118) (lf 9150503880653881835548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 8634103163766457532500) (lf 13490495625) (lf 13490495625)) (node (lf 16040911075) (lf 7969885249331675054128) (lf 16040911075) (lf 16040911075)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8634031075386093895708) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1026938369496268886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 891820490707484740) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 900805696441352220) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452263) (lf 128649974726696) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7969741112153366380552) (lf 16040714439) (lf 16040714439)) (lf 16040960177)) (node (node (lf 1286291) (lf 105559156588555) (lf 1286291) (lf 1286291)) (node (lf 12953575599) (lf 864791190053584950) (lf 12953575599) (lf 12953575599)) (node (lf 118211661586583) (lf 909828289194442764) (lf 118211661586583) (lf 118211661586583)) (lf 761917)) (node (node (lf 6375596055) (lf 1117019159478976523) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8634103152771341254720) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 936849888300892192) (lf 778319) (lf 778319)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 15771984035) (lf 9150638988642703196188) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921869) (lf 9150621013826612281444) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040009) (lf 1071978769453793374) (lf 2040009) (lf 2040009))) (node (node (lf 7527046286980775231620) (lf 109960223064104) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 7379562415175108132908) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1071957875511640072) (lf 14027399313) (lf 14027399313)) (lf 958563)) (node (node (lf 819742003734659206) (lf 1026930672914726923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 9150503894947532996662) (lf 106115691389105) (lf 106115691389105)) (node (lf 66526426882121) (lf 828753600967917590) (lf 66526426882121) (lf 66526426882121)) (lf 3195139)) (node (node (lf 4362346525) (lf 1116978477548240924) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 5973352481) (lf 8781623044573571514400) (lf 5973352481) (lf 5973352481)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307602444) (lf 1116992771199516712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 828739306377019400) (lf 121509793849541) (lf 121509793849541)) (node (lf 1062978719843958954) (lf 8781623065464292442182) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7600842271574581133446) (lf 954857684640038923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 9150485875051465343020) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632900) (lf 8781587002582412951560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 991351)) (node (node (lf 10671595675) (lf 116554273030155) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 9150639002936354357302) (lf 5033730115) (lf 5033730115)) (node (lf 1117012018962530504) (lf 7674737329858134196246) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293453)) (node (node (lf 11476967587) (lf 819740900128636956) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 8412670172889455689804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789603) (lf 855785095410728998) (lf 15369789603) (lf 15369789603)) (lf 3293511))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (lf 15906676941)) (node (node (lf 10805715081) (lf 100064618561590) (lf 10805715081) (lf 10805715081)) (node (lf 1556634) (lf 8486466138791496826924) (lf 1556634) (lf 1556634)) (node (lf 52232775720983) (lf 7674566187574735667212) (lf 52232775720983) (lf 52232775720983)) (lf 1117028512710705334)) (node (node (lf 14832345243) (lf 126452897726554) (lf 14832345243) (lf 14832345243)) (node (lf 55530236715075) (lf 7896161332227578953792) (lf 55530236715075) (lf 55530236715075)) (node (lf 6241869901) (lf 8191093047033168429088) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 125905692565637) (lf 900805693421453340) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 9150621000632472748108) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 7969786166841337839658) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 1333088032240467976) (lf 8486466129995403804700) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99739700883462732043010058) (lf 8486529212276024311894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 999906881764573252) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 85767946993675) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465229) (lf 828759097586614280) (lf 5436465229) (lf 5436465229)) (lf 17248936145)) (node (node (lf 14295474309) (lf 1035933474257109003) (lf 14295474309) (lf 14295474309)) (node (lf 12819292335) (lf 7527172402059630149686) (lf 12819292335) (lf 12819292335)) (node (lf 9076798002144061571222) (lf 7969876222341210996748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1941725)) (node (node (lf 12819112095) (lf 1117021359777448042) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 9150639008433912496192) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967029966) (lf 7305793446681575456800) (lf 14967029966) (lf 14967029966)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 918828887084204072) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 936823497136144392) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076604459) (lf 7969930293024530235454) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302673) (lf 116553870016523) (lf 1302673) (lf 1302673)) (node (lf 1507492) (lf 864785692495446060) (lf 1507492) (lf 1507492)) (node (lf 6107603027) (lf 8191210127429340741640) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 7896026205551422750854) (lf 1053952273028038728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197744801) (lf 8634031089679745056822) (lf 141300197744801) (lf 141300197744801)) (node (lf 729173) (lf 6494019608349008805910) (lf 729173) (lf 729173)) (lf 3514795)) (node (node (lf 106113677910173) (lf 7527046286976412385308) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 8634040106774604464200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585318751787155488) (lf 7969759141945038684196) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 6051207670890045292552) (lf 130306155323589) (lf 130306155323589)) (lf 7315742797)) (node (node (lf 3288473613) (lf 1026915279751708683) (lf 3288473613) (lf 3288473613)) (node (lf 855785096552431766) (lf 8412634126500250615852) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510599237843) (lf 6051207673089068548108) (lf 121510599237843) (lf 121510599237843)) (lf 974951)) (node (node (lf 1286173) (lf 1053958868151468039) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 900825484630753344) (lf 6644359235) (lf 6644359235)) (node (lf 136354006221000) (lf 8781623039076013375510) (lf 136354006221000) (lf 136354006221000)) (lf 3244303)) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 8412679180088710447180) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 936849888703545382) (lf 15772442819) (lf 15772442819)) (lf 3490121))) (node (node (node (lf 109960357789828) (lf 105562176487435) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 1053954470104891432) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 7674566185375712411656) (lf 6375989323) (lf 6375989323)) (lf 7449960551)) (node (node (lf 14027071633) (lf 1035927976698888203) (lf 14027071633) (lf 14027071633)) (node (lf 4362575917) (lf 1035922479141044268) (lf 4362575917) (lf 4362575917)) (node (lf 103367511432038939215151126) (lf 6125057699778824273932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264583256)) (node (node (lf 121506840682637) (lf 128649974726667) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042054213) (lf 8634031095177303195712) (lf 55531042054213) (lf 55531042054213)) (node (lf 761885) (lf 7231871362397781671968) (lf 761885) (lf 761885)) (lf 3178789)) (node (node (lf 56628540153895) (lf 9150485866255372320796) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 8486466160781729382484) (lf 14027399367) (lf 14027399367)) (node (lf 130307497435301) (lf 891813893100847152) (lf 130307497435301) (lf 130307497435301)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1035913683048022044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509461699) (lf 9150639020528540401750) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892581) (lf 999907981276201030) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 1035913683047514123) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436416017) (lf 8191147077034557440008) (lf 5436416017) (lf 5436416017)) (lf 1941681)) (node (node (lf 1237015) (lf 918844284206678088) (lf 1237015) (lf 1237015)) (node (lf 35738356260913) (lf 8412616117599299239990) (lf 35738356260913) (lf 35738356260913)) (node (lf 1777753) (lf 8191327223218675843084) (lf 1777753) (lf 1777753)) (lf 210014640652350)) (node (node (lf 14966579355) (lf 900805692213231644) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 8486421118188385828936) (lf 125907840311429) (lf 125907840311429)) (node (lf 122609909481630) (lf 7674737335355692335136) (lf 122609909481630) (lf 122609909481630)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1026915279751708712) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1071944680097038368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164155175485482) (lf 7969930296323065118788) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 125353386082344) (lf 1433739) (lf 1433739)) (node (lf 65424633159703) (lf 9150449846254446313516) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586627) (lf 8191237149027105013768) (lf 6107586627) (lf 6107586627)) (lf 2023651)) (node (node (lf 5972959241) (lf 1035940071326973963) (lf 5972959241) (lf 5972959241)) (node (lf 141300197630113) (lf 9150548930943806783542) (lf 141300197630113) (lf 141300197630113)) (node (lf 8120901705) (lf 882806692101259286) (lf 8120901705) (lf 8120901705)) (lf 3211529)) (node (node (lf 105563922088092) (lf 8412490002516081475612) (lf 105563922088092) (lf 105563922088092)) (node (lf 113812943986883) (lf 1053952271081750600) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181475939) (lf 7969876235535350530084) (lf 7181475939) (lf 7181475939)) (lf 3522881))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1116998268757737512) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7674521149379438624776) (lf 130305886822541) (lf 130305886822541)) (lf 7315497005)) (node (node (lf 5435957257) (lf 1053936880133685292) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 7896161321232462676012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14295916741) (lf 8191029985643268849676) (lf 14295916741) (lf 14295916741)) (lf 7986798647)) (node (node (lf 10478164998020239958042) (lf 117656804606038) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625001034) (lf 999900282681540634) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3227927)) (node (node (lf 55528357437477) (lf 864776896402423836) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 1026932871938129996) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930162274341) (lf 7231979452087373643814) (lf 59930162274341) (lf 59930162274341)) (lf 3342667))) (node (node (node (lf 221195) (lf 136348502523915) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1035944469373550632) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 6493992579054663139336) (lf 7449862223) (lf 7449862223)) (lf 7449927727)) (node (node (lf 1812127763) (lf 918839886160166976) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8634103141776224976940) (lf 1564735) (lf 1564735)) (node (lf 122610110881991) (lf 7453232280287582666764) (lf 122610110881991) (lf 122610110881991)) (lf 16712130745)) (node (node (lf 2214846491) (lf 1035953267681312868) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 8486466149786613104704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 8191102054232423186464) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 1053958868151517268) (lf 14027399365) (lf 14027399365)) (node (lf 13208400242012121219142) (lf 7674728336952530599984) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 8634103132980131954716) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053954476615417994) (lf 1053968763756265562) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892553) (lf 972891881070067792) (lf 1892553) (lf 1892553))) (node (node (lf 112711552966797) (lf 100064618266664) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 8412535047308448284716) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 909828288926007304) (lf 14027448521) (lf 14027448521)) (lf 1712305)) (node (node (lf 5838921751) (lf 963880280748900424) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702560) (lf 7822338321638029361206) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 5973401685) (lf 6125057705276382412822) (lf 5973401685) (lf 5973401685)) (lf 17249018049)) (node (node (lf 1318945) (lf 85767947091996) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 954873078205808712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376071249) (lf 8191264183819008819232) (lf 6376071249) (lf 6376071249)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 918834384642424872) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114897932) (lf 5903588682303826657288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 129207851638955) (lf 7969930297422576746566) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695879) (lf 136348502523944) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 900814489514475564) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 7969903241739952013320) (lf 14430134467) (lf 14430134467)) (lf 991349)) (node (node (lf 1269787) (lf 1117004866834595916) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 1116992771199811638) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 119311441764553) (lf 999900282413105174) (lf 119311441764553) (lf 119311441764553)) (lf 3178765)) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 9150611991234194735176) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913024035) (lf 8191327236412815376420) (lf 6913024035) (lf 6913024035)) (lf 3227973))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 109957203165224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 7969687068957837836296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726061)) (node (node (lf 9731940489) (lf 900819990092513334) (lf 9731940489) (lf 9731940489)) (node (lf 16711688377) (lf 8634031084182186917932) (lf 16711688377) (lf 16711688377)) (node (lf 14832804037) (lf 6272613637970259607564) (lf 14832804037) (lf 14832804037)) (lf 16712130743)) (node (node (lf 10805813403) (lf 1117010363385823243) (lf 10805813403) (lf 10805813403)) (node (lf 14161633475) (lf 8412634137495366893632) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 7231862355198526914592) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162395)) (node (node (lf 11611185315) (lf 9150449837458353291292) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 8486529206778466173004) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076771388835266596) (lf 7674737338654227218470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539277))) (node (node (node (lf 1269899) (lf 819740903148535836) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1035945568885194792) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 828753600028393480) (lf 13893198023) (lf 13893198023)) (lf 16040943791)) (node (node (lf 1728659) (lf 954868679756480523) (lf 1728659) (lf 1728659)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 119311441649815) (lf 7674638245168773726220) (lf 119311441649815) (lf 119311441649815)) (lf 16711884985)) (node (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 1035933474257322048) (lf 125907571876035) (lf 125907571876035)) (node (lf 1826911) (lf 855785095008075808) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 1035927981061849222) (lf 7896161312436369653788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 9150611997831264501844) (lf 14564335817) (lf 14564335817)) (node (lf 15504007367) (lf 7969930285327948841008) (lf 15504007367) (lf 15504007367)) (lf 3440987))))) (node (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 9150539909450900865052) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1035945568885227606) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 909834889216999492) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 954848888546885643) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 136347495645224) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8191102041038283653128) (lf 16040845519) (lf 16040845519)) (lf 2105583)) (node (node (lf 14295474323) (lf 1026926277217255488) (lf 14295474323) (lf 14295474323)) (node (lf 12953575583) (lf 8412580088802280210486) (lf 12953575583) (lf 12953575583)) (node (lf 122609976533143) (lf 936849886958714892) (lf 122609976533143) (lf 122609976533143)) (lf 1711431637323710524)) (node (node (lf 6375858207) (lf 1117019160754192486) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 9150611986836148224064) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 972878685319921696) (lf 778271) (lf 778271)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 819749693805658152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132458688581) (lf 9150639028225121796196) (lf 51132458688581) (lf 51132458688581)) (node (lf 136354878750920) (lf 7305793463174249873470) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 81605370723245044590002182) (lf 109955994943499) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 7527136367765052981292) (lf 12953460881) (lf 12953460881)) (node (lf 941365585509941392) (lf 7231979435594699227144) (lf 941365585509941392) (lf 941365585509941392)) (lf 958547)) (node (node (lf 963857191810515078) (lf 1026930675532202056) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691389089) (lf 954863182601158710) (lf 106115691389089) (lf 106115691389089)) (node (lf 8120901719) (lf 7231871356900223533078) (lf 8120901719) (lf 8120901719)) (lf 3227907)) (node (node (lf 270353) (lf 6715389547731715719196) (lf 270353) (lf 270353)) (node (lf 56629748359235) (lf 963880277460566088) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585318752055656528) (lf 8781650066171335786528) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3277119))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 900825483422728232) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 7969624018563054534664) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071985919098699946) (lf 8191291228506517274698) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187857) (lf 94564040146951) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 7822338316140471222316) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262711230546) (lf 8191327221019652587528) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8121147495)) (node (node (lf 10537361555) (lf 1026937269984591883) (lf 10537361555) (lf 10537361555)) (node (lf 5570601027) (lf 7527172407557188288576) (lf 5570601027) (lf 5570601027)) (node (lf 119311374647496) (lf 7969885235038023893014) (lf 119311374647496) (lf 119311374647496)) (lf 3326221)) (node (node (lf 15235063971) (lf 8412535038512355262492) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093574) (lf 8486457149184428113996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772475619) (lf 882806693175001126) (lf 15772475619) (lf 15772475619)) (lf 3342663))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 954875276826345512) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 828750301493461000) (lf 6376005711) (lf 6376005711)) (lf 15906676909)) (node (node (lf 11879456905) (lf 100061598367755) (lf 11879456905) (lf 11879456905)) (node (lf 12752076954) (lf 8634040091381441675308) (lf 12752076954) (lf 12752076954)) (node (lf 48934106488855) (lf 7969714092754625363980) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 121506572230797) (lf 126450683035659) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505150531) (lf 954868680159297600) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241869853) (lf 6494001599448057430048) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 15369281669) (lf 8412616103305648078876) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 9150639015030982262860) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676933) (lf 999900283755282474) (lf 15906676933) (lf 15906676933)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508168) (lf 8634040082585348653084) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 1071964475802632260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95117487743109) (lf 85771235835932) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465225) (lf 7231916385199915925512) (lf 5436465225) (lf 5436465225)) (lf 17248936113)) (node (node (lf 1745053) (lf 1053947873035026443) (lf 1745053) (lf 1745053)) (node (lf 12819292319) (lf 7822320307239519846454) (lf 12819292319) (lf 12819292319)) (node (lf 9076770979996205891734) (lf 7674737324360576057356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17181802716)) (node (node (lf 14966595743) (lf 774704900767809564) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 7822338331533634011208) (lf 125907571875973) (lf 125907571875973)) (node (lf 122609909481630) (lf 7674728328156437577760) (lf 122609909481630) (lf 122609909481630)) (lf 3522861))) (node (node (node (lf 2483101701) (lf 3506539) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 954857684640038952) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 720652914045222924) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475786) (lf 7674737355146901635140) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433745) (lf 117656804573224) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 8412580083304722071596) (lf 1499191) (lf 1499191)) (node (lf 5704933443) (lf 7305793433487435923464) (lf 5704933443) (lf 5704933443)) (lf 811091)) (node (node (lf 2214780937) (lf 1117002667811340360) (lf 2214780937) (lf 2214780937)) (node (lf 106115288670369) (lf 9150539923744552026166) (lf 106115288670369) (lf 106115288670369)) (node (lf 66526426865737) (lf 7305703369191469744150) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 106113677893777) (lf 7822194192156302082076) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217785703672605851654) (lf 9150548940839411433544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585317652275527712) (lf 828759099465662500) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3440961))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 105559156588584) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 6493929528659879837704) (lf 114912724033677) (lf 114912724033677)) (lf 7315742765)) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287311014) (lf 8486421102795223040044) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368595) (lf 6272568601973985820684) (lf 14564368595) (lf 14564368595)) (lf 974935)) (node (node (lf 18143888236557) (lf 1053958868151468043) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 136354006204616) (lf 7453205266386399789082) (lf 136354006204616) (lf 136354006204616)) (lf 3260687)) (node (node (lf 1017906985415508131) (lf 7527136358968959959068) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 48933166964805) (lf 8486466156383682871372) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 972878685722574886) (lf 15772442787) (lf 15772442787)) (lf 3162443))) (node (node (node (lf 109960827576454) (lf 116557292929035) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 1117004865827602472) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (lf 7449960527)) (node (node (lf 14027202705) (lf 1116992772206690358) (lf 14027202705) (lf 14027202705)) (node (lf 4362575901) (lf 1053936877918961708) (lf 4362575901) (lf 4362575901)) (node (lf 122610110882003) (lf 7969732107153134878732) (lf 122610110882003) (lf 122610110882003)) (lf 206716307144792)) (node (node (lf 14832345229) (lf 136348502523994) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 7305658338692754096160) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 88858040197222780681601030) (lf 7822338307344378200092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 9150548947436481200212) (lf 14564270279) (lf 14564270279)) (node (lf 1062975421309026468) (lf 972878686393663536) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 1053928081825939484) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 927853687049044106) (lf 1035953265466703962) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999717) (lf 1071965575314260038) (lf 16711999717) (lf 16711999717))) (node (node (lf 95118293049477) (lf 1053928081825431563) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 7527091331768779194412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396576851988690042896) (lf 855785093397463048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 15906513073)) (node (node (lf 3691175955) (lf 918844284475113544) (lf 3691175955) (lf 3691175955)) (node (lf 35738356260897) (lf 8486403093894271664182) (lf 35738356260897) (lf 35738356260897)) (node (lf 5973401685) (lf 828750302432985110) (lf 5973401685) (lf 5973401685)) (lf 210014640521278)) (node (node (lf 12819095703) (lf 918820090991149084) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 8633995070778330677320) (lf 125908377182341) (lf 125908377182341)) (node (lf 122609909481630) (lf 7969885240535582031904) (lf 122609909481630) (lf 122609909481630)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 1053936877918584872) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 972874284387729456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900137643) (lf 8191327254005001420868) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695883) (lf 125351036780555) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430150867) (lf 7674737322161552801800) (lf 14430150867) (lf 14430150867)) (lf 2023635)) (node (node (lf 153937533730838) (lf 1053954470104891399) (lf 153937533730838) (lf 153937533730838)) (node (lf 869299194036617376) (lf 1026920777310224438) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 729161) (lf 891813891356016662) (lf 729161) (lf 729161)) (lf 3227913)) (node (node (lf 864779649745649808) (lf 8486276978811053899804) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 118210990497987) (lf 1117002666804461640) (lf 118210990497987) (lf 118210990497987)) (node (lf 6778806339) (lf 7674737337554715590692) (lf 6778806339) (lf 6778806339)) (lf 3547567))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 918844280247222312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132676) (lf 7969669054559328321544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941739)) (node (node (lf 3288604689) (lf 1116987273641295883) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 954857685043019820) (lf 12953526455) (lf 12953526455)) (node (lf 121510599237829) (lf 5903651734897633214476) (lf 121510599237829) (lf 121510599237829)) (lf 7986667575)) (node (node (lf 85837127663781805736280076) (lf 1035945571099918422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 7822338327135587500096) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955625000986) (lf 7305793443383040573466) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424537)) (node (node (lf 55528088969221) (lf 8412580074508629049372) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 1035940071327088716) (lf 48933166964745) (lf 48933166964745)) (node (lf 13134604257418382426180) (lf 7305793449980110340134) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375437))) (node (node (node (lf 352267) (lf 85770966990876) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 1053958868151468072) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 828752500516749320) (lf 14027448523) (lf 14027448523)) (lf 13503516619794991923246)) (node (node (lf 5570224147) (lf 918839882200645643) (lf 5570224147) (lf 5570224147)) (node (lf 4362592311) (lf 9150611975841031946284) (lf 4362592311) (lf 4362592311)) (node (lf 135804653084887) (lf 7969741114352389636108) (lf 135804653084887) (lf 135804653084887)) (lf 17249018073)) (node (node (lf 2214846487) (lf 1035953265466703883) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 8634040102376557953088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 828759099197227040) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 127005875298467) (lf 8486421093999130017820) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1117009263874228308) (lf 14564270277) (lf 14564270277)) (node (lf 13208400242012121219110) (lf 7969876242132420296752) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 9150611967044938924060) (lf 15772000427) (lf 15772000427)) (node (lf 1053955576127045770) (lf 1117019159478976602) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040037) (lf 999913478834339920) (lf 2040037) (lf 2040037))) (node (node (lf 6346382602072256233604) (lf 100059182333963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 14027432137) (lf 936849886690279432) (lf 14027432137) (lf 14027432137)) (lf 17248690353)) (node (node (lf 84023517546408279781031942) (lf 109960223211592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11806208975238779502624) (lf 918834385582129206) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 5973401673) (lf 6272631657866327261206) (lf 5973401673) (lf 5973401673)) (lf 2105537)) (node (node (lf 2214846493) (lf 1026906483658653724) (lf 2214846493) (lf 2214846493)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376071201) (lf 7969930276531855818784) (lf 6376071201) (lf 6376071201)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 100061598367784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 6051162634893771505672) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469458690250) (lf 8191291226307494019142) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433759) (lf 864785690750451723) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 8412616112101741101100) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 8191264170624869285896) (lf 14430134419) (lf 14430134419)) (lf 958565)) (node (node (lf 10404098780955983101962) (lf 1117004867103031372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027619828400288) (lf 8634103147273783115830) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136903762043093) (lf 7305793441184017317910) (lf 136903762043093) (lf 136903762043093)) (lf 3195149)) (node (node (lf 2617548835) (lf 7379517370382741323804) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 9150620998433449492552) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023779) (lf 828755801064947750) (lf 15504023779) (lf 15504023779)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1026930672914726952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 8191047997842755108872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941733)) (node (node (lf 10805715085) (lf 954863185621057590) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 9150539918246993887276) (lf 136352328261814) (lf 136352328261814)) (node (lf 990910679573217476) (lf 828750301761896460) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577781975)) (node (node (lf 88521223397517) (lf 125351037190151) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8486421113790339317824) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 7305649331493499338784) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 15369281699) (lf 7527172387765978988572) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 8634103159368411021388) (lf 48933703852041) (lf 48933703852041)) (node (lf 13134604257418382180388) (lf 7969885243834116915238) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3178833))) (node (node (node (lf 1400971) (lf 819740897712504843) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1117010363385823272) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7231871349203642138632) (lf 14966972619) (lf 14966972619)) (lf 131407411994831)) (node (node (lf 10403111059) (lf 963875882433953856) (lf 10403111059) (lf 10403111059)) (node (lf 4228309023) (lf 7527136373262611120182) (lf 4228309023) (lf 4228309023)) (node (lf 135804250415255) (lf 7969786150348663422988) (lf 135804250415255) (lf 135804250415255)) (lf 1153058410315055288)) (node (node (lf 4228112411) (lf 1053968763756265483) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 1053947873035239488) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087639) (lf 882806692772347936) (lf 6376087639) (lf 6376087639)) (lf 3457321)) (node (node (lf 1035927981531652230) (lf 954848888949997596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013001) (lf 8634112170965712289876) (lf 119311039013001) (lf 119311039013001)) (node (lf 15504007335) (lf 8191327243009885143088) (lf 15504007335) (lf 15504007335)) (lf 3473755))))) (node (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 963856088204754972) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 1053959967663145046) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 936856486981271620) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 963856091224653852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1035953265466703912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 6494019600652427411464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1958097)) (node (node (lf 1745043) (lf 1026926274868150283) (lf 1745043) (lf 1745043)) (node (lf 106115691372719) (lf 8633941017687197483062) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076798002144061571270) (lf 999900281742016524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105581)) (node (node (lf 10805829787) (lf 1117021358502264839) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 8634112159970596012096) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087639) (lf 999900283084193824) (lf 6376087639) (lf 6376087639)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 864785690750451752) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9150639029324633423974) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 7969876249829001691198) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 112159246352424) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 7822284272944942678060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 7305766411889671651336) (lf 1728595) (lf 1728595)) (lf 958515)) (node (node (lf 963870385950048390) (lf 1035937874518523976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197744825) (lf 8412670160794827784246) (lf 141300197744825) (lf 141300197744825)) (node (lf 5973385289) (lf 7969741119849947774998) (lf 5973385289) (lf 5973385289)) (lf 3318163)) (node (node (lf 532513) (lf 7084324429206577840156) (lf 532513) (lf 532513)) (node (lf 56630687899719) (lf 8412679177889687191624) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585318752055656480) (lf 828753601907441700) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3350935))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 918839882200645672) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 5682272789415183171592) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8191327260602071187536) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 94567060422700) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 7896125292435443646508) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262509879364) (lf 8781623031379431981064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8121147479)) (node (node (lf 10671579283) (lf 1035944471588290644) (lf 10671579283) (lf 10671579283)) (node (lf 5033746499) (lf 7822320312737077985344) (lf 5033746499) (lf 5033746499)) (node (lf 136354006221012) (lf 7969930271034297679894) (lf 136354006221012) (lf 136354006221012)) (lf 3162383)) (node (node (lf 11476983971) (lf 8633895967397272535068) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 8634031101774372962380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 891813892429758502) (lf 15504007363) (lf 15504007363)) (lf 3408201))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 112156226453544) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 7231844327605877866504) (lf 7449747535) (lf 7449747535)) (lf 15906480301)) (node (node (lf 14026940553) (lf 1026920779659116598) (lf 14026940553) (lf 14026940553)) (node (lf 1392794) (lf 9150548925446248644652) (lf 1392794) (lf 1392794)) (node (lf 52232641372183) (lf 8191075021639542636556) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264583256)) (node (node (lf 10805813389) (lf 128649974726663) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 8412670166292385923136) (lf 46734412161093) (lf 46734412161093)) (node (lf 761941) (lf 828753601639006240) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 1026915284114751620) (lf 8486403079600620503068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 963886874530332756) (lf 13490512069) (lf 13490512069)) (node (lf 15906676901) (lf 7674737340853250474026) (lf 15906676901) (lf 15906676901)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 9150548916650155622428) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129206509478091) (lf 8634112172065223917654) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941383) (lf 936857586492899398) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 1026906483658555399) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 1117021358502264872) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436448841) (lf 7674638242969750470664) (lf 5436448841) (lf 5436448841)) (lf 16040730801)) (node (node (lf 1745029) (lf 1116998269764829248) (lf 1745029) (lf 1745029)) (node (lf 864796144030826654) (lf 7896107283534492270646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076798002144061472918) (lf 7969885229540465754124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7449862207)) (node (node (lf 10671579287) (lf 819740897712603164) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 7896125307828606435400) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967029918) (lf 7969876233336327274528) (lf 14967029918) (lf 14967029918)) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3539307) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 963864884028997672) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 972859990736568342) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535475754) (lf 7969885260326791331908) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695889) (lf 9060433960) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 8486367059599694495788) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933395) (lf 7674728314962298044424) (lf 5704933395) (lf 5704933395)) (lf 679987)) (node (node (lf 5972959255) (lf 112156226453515) (lf 5972959255) (lf 5972959255)) (node (lf 141300197695665) (lf 8412679167994082541622) (lf 141300197695665) (lf 141300197695665)) (node (lf 5973385289) (lf 7969786155846221561878) (lf 5973385289) (lf 5973385289)) (lf 3383707)) (node (node (lf 864779649745649808) (lf 7895981168451274506268) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768226848774) (lf 1026930672914874440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 7969786163542802956324) (lf 1859683) (lf 1859683)) (lf 3473729))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1026926274868150312) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 828744803935240200) (lf 121510062301325) (lf 121510062301325)) (lf 7315693645)) (node (node (lf 2214731785) (lf 1035922479140667403) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974287310998) (lf 8633995055385167888428) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510330785989) (lf 6493929530858903093260) (lf 121510330785989) (lf 121510330785989)) (lf 974903)) (node (node (lf 33537319477275) (lf 1117009264881107028) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 8486403099391829803072) (lf 13624713411) (lf 13624713411)) (node (lf 52232909905995) (lf 828753601236353050) (lf 52232909905995) (lf 52232909905995)) (lf 3293455)) (node (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8634040108973627719756) (lf 40136939708425) (lf 40136939708425)) (node (lf 8634112179769926238370) (lf 999900283486847014) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195211))) (node (node (node (lf 1138699) (lf 117656804573195) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 116554273030184) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8191075019440519381000) (lf 6375989319) (lf 6375989319)) (lf 7449960495)) (node (node (lf 7674638256168252833928) (lf 900825487650652224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 1116987273641672748) (lf 4094009373) (lf 4094009373)) (node (lf 119311441748167) (lf 8191093036038052151308) (lf 119311441748167) (lf 119311441748167)) (lf 17249018103)) (node (node (lf 990879889489084556) (lf 136347495645195) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505150469) (lf 963875879414054976) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820701) (lf 7674593220167616217120) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 88859811084653856798556166) (lf 7896125283639350624284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 1026937269984641108) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 999900284157935664) (lf 1892455) (lf 1892455)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1116978477548650524) (lf 11745468587) (lf 11745468587)) (node (lf 8634004080183119200394) (lf 1053967664244621402) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15504023753) (lf 936859785516154954) (lf 15504023753) (lf 15504023753))) (node (node (lf 112710479093893) (lf 1116978477548142603) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681310224) (lf 7822239236948668891180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912858317001) (lf 882806691161735176) (lf 114912858317001) (lf 114912858317001)) (lf 2105553)) (node (node (lf 3691241495) (lf 954873081225707592) (lf 3691241495) (lf 3691241495)) (node (lf 35738356162593) (lf 8633977046484216512566) (lf 35738356162593) (lf 35738356162593)) (node (lf 48934106603593) (lf 7969714098252183502870) (lf 48934106603593) (lf 48934106603593)) (lf 210014103650366)) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 9150503904843137646664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376104025) (lf 8191246169420499304480) (lf 6376104025) (lf 6376104025)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 1116987273641295912) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1071953476190060592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407411962027) (lf 8781623064364780814404) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302663) (lf 126452897726504) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 7822320301741961707564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 7969885227341442498568) (lf 14295916739) (lf 14295916739)) (lf 1859795)) (node (node (lf 1261056276323024904) (lf 1053954470104891403) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1153027620231119024) (lf 1035927976699183158) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 991321) (lf 936849887629803542) (lf 991321) (lf 991321)) (lf 3293449)) (node (node (lf 105563922088080) (lf 8633850931400998748188) (lf 105563922088080) (lf 105563922088080)) (node (lf 118211393167559) (lf 8486529204579442917448) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181492323) (lf 7969885242734605287460) (lf 7181492323) (lf 7181492323)) (lf 3178821))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 954873077803057192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8117504253868195217548) (lf 8191029983444245594120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726117)) (node (node (lf 5436088337) (lf 1116987274916986924) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 8412670155297269645356) (lf 16711622839) (lf 16711622839)) (node (lf 14832836821) (lf 828747003226963980) (lf 14832836821) (lf 14832836821)) (lf 16712130791)) (node (node (lf 10478164998020038606860) (lf 1035945568885194763) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161600707) (lf 7896125303430559924288) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955624935450) (lf 6125057710773940551712) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490073)) (node (node (lf 10773096719422698307588) (lf 8486367050803601473564) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 1053954470105006156) (lf 48933703852101) (lf 48933703852101)) (node (lf 13134604257418382426148) (lf 7674728331454972461094) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391821))) (node (node (node (lf 614411) (lf 85764591550475) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1117009263874179112) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 7674584199774221926408) (lf 14027448519) (lf 14027448519)) (lf 16040943847)) (node (node (lf 1237139) (lf 954868679756480519) (lf 1237139) (lf 1237139)) (node (lf 4362592303) (lf 9150620983040286703660) (lf 4362592303) (lf 4362592303)) (node (lf 122610110881943) (lf 828755799320117260) (lf 122610110881943) (lf 122610110881943)) (lf 17249018041)) (node (node (lf 4228128799) (lf 1053967664244621323) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 9150548936441364922432) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832738461) (lf 7969786161343779700768) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 819750800901554310) (lf 8633995046589074866204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 8486529211176512684116) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400238163494748198) (lf 7674737344151785357360) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 8634112140179386712092) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1117021358502264922) (lf 1679437) (lf 1679437)) (node (lf 1876169) (lf 999917876880851032) (lf 1876169) (lf 1876169))) (node (node (lf 7526974222789667537028) (lf 105562176487464) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 8633895976193365557292) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 972878683709308936) (lf 114912724066449) (lf 114912724066449)) (lf 1153052362329948336)) (node (node (lf 118209782145171) (lf 1026930672914726919) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 8412634131997808754742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8120901719) (lf 6493992586751244533782) (lf 8120901719) (lf 8120901719)) (lf 3162371)) (node (node (lf 4362346525) (lf 1035913683047612444) (lf 4362346525) (lf 4362346525)) (node (lf 8412670172895966150788) (lf 8486457146985404858440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376005665) (lf 8191291205416773091360) (lf 6376005665) (lf 6376005665)) (lf 3244349))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 1026920777309929512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323595) (lf 6272523563778688778248) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071986469458690218) (lf 8781587036667273412678) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695903) (lf 900814492534374444) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 8486403088396713525292) (lf 101717107859607) (lf 101717107859607)) (node (lf 963886882651390098) (lf 7969930263337716285448) (lf 963886882651390098) (lf 963886882651390098)) (lf 958549)) (node (node (lf 85232590831888008332066826) (lf 963886877550231636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 9150611981338590085174) (lf 1597507) (lf 1597507)) (node (lf 136903762043081) (lf 7674728322658879438870) (lf 136903762043081) (lf 136903762043081)) (lf 3244301)) (node (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 9150639012831959007304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772459235) (lf 828759099599880230) (lf 15772459235) (lf 15772459235)) (lf 3211591))) (node (node (node (lf 4899020805) (lf 3408255) (lf 4899020805) (lf 4899020805)) (node (lf 1433647) (lf 1035937872303685672) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 6051252706886319079432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941709)) (node (node (lf 11879456909) (lf 954863182198259723) (lf 11879456909) (lf 11879456909)) (node (lf 12819194011) (lf 963864884297777196) (lf 12819194011) (lf 12819194011)) (node (lf 1761367) (lf 7010483400919983849484) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 121506840682651) (lf 125353386082394) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 8633995066380284166208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 761947) (lf 7674584212968361459744) (lf 761947) (lf 761947)) (lf 3277083)) (node (node (lf 11611185285) (lf 7822320292945868685340) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039095364) (lf 9150611993433217990732) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789637) (lf 7969930279830390702118) (lf 15369789637) (lf 15369789637)) (lf 3211601))) (node (node (node (lf 1663115) (lf 864776899422322716) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 125351037190184) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (lf 1076488969238724782)) (node (node (lf 14161207443) (lf 963875882702389312) (lf 14161207443) (lf 14161207443)) (node (lf 11732417495893667069982) (lf 7822284278442500816950) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609976631495) (lf 882806691430170636) (lf 122609976631495) (lf 122609976631495)) (lf 893021)) (node (node (lf 6375596059) (lf 1117019159478976519) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1116998268757950528) (lf 125907840311491) (lf 125907840311491)) (node (lf 778331) (lf 891813892027105312) (lf 778331) (lf 778331)) (lf 3522857)) (node (node (lf 8486322024707295297670) (lf 8412670146501176623132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 9150621005030519259220) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 8781623053369664536624) (lf 16577847527) (lf 16577847527)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p33675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ea0fcc05903f107f602c81fc844b01f411243c180b60f02091c057024504a602b81288257015c095406d80aa01b204fc079013d027603c809c824f015c093412580ae0492034c05500d1396e03d8e5a829301ec0a443c380b60f0a1e2c05b07890efe02d83be9d370d5474d4e8580763a120ffc05903fd3cc60c4880380ae3cc23c8c5cb00511e2e41a878a8f071a14386478180ae0624091421384261e043c1884b10061e443a18291010e0c447c04f958cce11521e3c05b078d1e8e32d82588ee71dcc41c87a29f27160456f47d38f4e1f4a7c8c49d08a91d6e424875a9f1f01c406582330062021a7c6c1c103cd3e2e1dc850c8e9b09fc33f40a58e9a0292032c03700aa0192745c03b1d153af601d8ebc9f1303b423b80c29f0f11e40614f858e4e022a7c1c40714b51f763de87308e8f02943ee87469f03052c0d74749814a1f3c3a44e638d76398a3b7c76f01493dfe3df87cf90961f3a20cc07f08313df615180c29ef703a40d8441d80fe10727bcc17d00e63de2413c82710a2217c3884f7981e60ac408e4f778056022a3a5c74b01491f7642487dd09291d2e3a5873500c51d463a880a49eeb13642a64f738e8e0292793cf2703dd1e963d280a49d673acc14b4f358e6a1e4a3b7c76f03e11e963a688310f491c8e00480a51e6a1c8a7b8c057032e13dc09247bb90721eea7b7c0f71e511f163d387c48e4f1c9c052475d8e92029209ec0a50eba04f27b6cf5f06413dae39a873e9ed3157c258857d0aa93d9e60a840717b53d967a982091ec71df44214f538d763d4a7b0c2eb051a0c82394c7290ef51d163f187a70e893d7e41f87ac9ebb09d40fb4f5b8dd23d66382883d10a2213a3bec8350ef93d2605580b71e913d5e1dc85109e1f1aec25585310ac23c3a395c72b0fd93d5676485a69ea71b0c3744f5190be1fe642887f89dff3bfc733483f908220fa3a7c74f01491bae35d86c30dd612ac2b0883d098a1f9e42887e69e8b1b342c087149e4303747904f3d890a1642794c057032a3ca275dc03b1d751d4e41c87728e6b20e439a406581b6019208ec04f014a1d4c08e4e7181d606da39ec84b0e79216e79182928f871c543828e7110b51cbe408872f10b61c523bac84b0f011dbe7a287728e4f1d1c424873a8e431dbc3ba87210e4e1cc43e18f3c9e9f1d2c0524f3d9e7a018a7a6c0a5075a1d2c3e0c8390f813d2e04382910e7a212c3c84f49807201927a3c07f08ea030a3a9c7531e8b20e43a54f4381a23d06052874f052a1e5639387949e7f3a0434f4f3d80060eb2790c07902ce3c823afc8310ebd3cee1f1839a9e730a041684f3790921dba3dec8490f791d763ae8f3590961d22799c0ab054d3cc607b81229e5f1c9c3ba4f2d90be3cae42888269e530aec0914f278eea0294393874e87ef0fdc0354f2585223c8e052878f10921d1a790c03f01393c7e02c8281038207da035c05500d53c7602c8281038207e278dc061146d3c6636187131cc21b9a78bc48908a9398e3618e629e2b0e0c3cec57309b91cb6396879c9e2714f437e41c983921ae2788c11b03d6349a787c4c50fda1bac395c72b10893c362b581a10b4d3c2e048845e9e1320ec397885b1e0f1b0c38a4f0585120c62773c7050b523b9c4274f038db60b5c37e4f018db61c6c16c86fc9dff1aac38a4efd90161cac3d8831a9df7069c2d34ef99d3a00a277bc5a70d7e12a440487e909893bd63d48ef38e5e216c7774ef1838601040f34eef8d9e1c52776c7a90f3321743cc4eeb8b4a3ba63f38ee790a2201a394c7290f5939de35d8e769dcb15dc771c65f0e191fa642087e88eaf1cac3ab4ee1808a079a76fc7e50fef21743fb4edd8fee217441d4edb81d20a9a3f8c85d0fe13b66152829d01853b5e340870c9dab008c01285ce9da71b542908ed1823613aa767c27b04493b363738ecb8b4a3b2641f884110113b1e36782f50569145e35f85170952130a762c00f004a0e62761cd0b046637d2760c1c305cd3afe17182e700fa070c13e82249d7b015407280649d770154200806a9d731c240d981b103160cda287c3550a1d3ade03f847b06aa107275ac5fb0d713ace3b788490f1d3ac605580af0b213abe05780bf0361019e02a80e300cd3ab602d847b1d570f04754c5fb0c0a1ae2753c07d05cd3a960c685909d4702d405d80289d431af42ee8e9f8e0a205442088529d3b071435c4e9b80b611ec1df4e998db2162a74bc6fb0a993a5624280c29d2703ec25f4e918d661adc2854e8f8afe16a2746c18903613a2e0718e8980aa01920dcc0f7022106ce0dc80ab03653a1e02a83ff00d13a1602a80e500d10fe602a83f900d1143e03f847b0829142628786b50a113a0e0c681b08b1f11dc02d83e3069a0f022c5c58f017e162a740c18d1cff11e42c84e7d897612f473c82aa9cf71c1418c884f10a21eaa73cc1e503ba00a273bc6c90a6e1baa73ac5770e1939ce38287f71ce321744264e6f8d761ba42eb8e6d907a204e42888129cd71c143c5883510a939a62b184070ab1399e2af85549ccb1aec36186110cd2398e37487131cc320ec72fc85d10b5397635d86c70a4a1baa72dc1010291396635d85330dd9395e35d86c90dd5395625b84b9005107fe0e3827b03fd394e2af8e518afa12c42a94e4f8a3e14cc5a44e4d96ee14745a94e4b83d60822373c6bb0dcd) (ReplayFast.packedGroup 6 0x10e6494906d087225223c2c6610e1910d626e90510ffa1e2c3c243a18742114c4a484db086a233c333870d20621c644c14453925210e64b2807300ee417c7f9443592520e8421c8949086a4184818898300ee01c43ea82eb12161c6c386852f08a510d683084348fab0d8449486bf0ace149c83184c8887340c44c184db071e41b44ba86bd0ca2043444984390e36242c2b59039200110e632884390f0b19440388075117110e63c28825200d0e8649983a1087215c4819443992660e8468884db06c201dc03884390faa1f6c412876920d20e044ba900512fa412c467865b20d61c32825c07300e2412a834c04720d20e6a825d04b20db0bbc819506ba062260c38d890b200240ca825c1572065344626d8435a062260c3239066874324cc1b0892900ee01c44a4856d0742123c21a43a180e601dc3ea87f720950e5e1cb80130741114e22284531a2141a6818861d1305419e38c870ca0cb010c223834f0731418e3f6884ea00f401c386505fa062260c82f856109561fec3f4852f098541860398077209625943fd87e90a4e157481889830956130c82fc36b0c3a25d282ec57f20b7157c2d35031a062416641e8f52a0af192480250558fce204c2ea86ad0985414e2b6836d087141460398077094e12d44b289570ab7161c2ad504f8cba1c32826c1a102a940c63fc9030a0973fcc4b2503180e601dc818855f12c941263708510a08f1b8416750458f4220ac3185043907a1bb2820c38f0bd940fe10e82e6a07b16fc31e503b85e60b8a81cc767109d40de3f38581206b201c2d25033821a224a818c965205f15fc2ab502d9fee2022815c7ed20532114373502780e601dc7f984ab204b1fec811c7e90989408641e86e6a03f1c74386501d900e20243f3901b907e131435586e6a033069c2d650178b86170401450018ad6400280ac4890b49404e29484c49efb0a6c7be4ff38ac23fca808cf5f0635403e10e863ea01b3d64373500b843a0b82804c1c30449401e32c866312fa25d4802c07700ea3fd245cc24103a622e2801c83f1051400603980711fff0bb47fec1a302a93fee7b48ff70ff53fe60cd83389fef20fc3734ff58b6618c27f9c4ab0ab13fc603c80dd01850f961a683e5077d3fbe021809e9fdb1cf43df4cfb81a6031c0688cfa9fd70eb43eec7dd00c53e1e0c680eb1f0d3fa62e2863c9fcf032c214803301153f9601b809e9fc7199c22e43f9807a0fe27f0c18f02451e460668033085a022a341c6830e19183e2e687908c17009407d83c70c16183c35c4fdf8b9e1ae27eec5750e1909ae1ac83570d7109467908167007e09447ee413d80ea09ac09e4fdd9f4206cc199870c9fb711dc1e04fd9865e1c327ebc4ab0aa53f5638e83389fa719543204fd187ce0f027e7c4650f993f3602b819501853f2e0cb81229f931a643864fc78cb2190a7d7c6551f5d3f162af879e9f87119c3a346958d3a1a543864fc1818212927dfc5730e193ef6330825a9f770c140614e9583323a527dcc5c50c853c5629d84b51e293ede1a083aa9f6b19e40614fb3824a00941df4fb19d5a0e72163c2c70d713a561428e949f5f16fc3214fad8caa190a7d5cfa11f4516560cc85949f5310b40444e8781ce3a1a7d3c477077d3e9623b84a49f471a5c348870c9f4303840b6844f013d3e7e1a683989f3b009c1cd4f978f9a1d4439887c51f2d3e6e2f081e69f333a740f34f9780c6000c1d5421381a2098403a822b0056084a7c4c4831f0b0d341e04f8180763a227bcc19510053dde3d987049ee70d341f3839c9e9717a41ce4f2781d606c275cc7050f660c6a756c35306a21ae2755c285061d3a9e01c8e889c9f213c40585a490af098c10080cb006208cc42b4e4d81d6129242ec12510b31b84166485780e23d2a42ac0711f09214e0288f268edf01443b7485180b63aaa390c0530e4121361aa8eac909709b47bc48498aee3ae2420c5751d7120e603d8ea6906b393c726483380b63e22418c0711eed018e02680628bb31af42ec45db8d7a176a0f6c05103d9022e038808a827f01cc09f414180e605021d6c0530759021e0388086881b01dc20643ab80a60eaa1d8c05307610ebe02983ae83e701440f941ef80a207ba0f8c05103e1102e03b840a811301c404444c98d7e1322263c6bf098d131635f84c4842b01d410a46e98d761ba2376c6bb0dd9130e35f84c28bbb1af42ee45d58d7a17522ebc6bd0bad208642088208fe721043f9479b90821e6a3bdc8410ef51d564208754902b210440a480d90a221323ebc8510fad1e1e42887868ecb21443b24009907200223e6c8491ee51c7e424871e8f6b21243e647b38f6a1eca3c6c7b50f191dfe3da877e8ed31ed43b447598f6a1d62405c80d10151ffe40687fe8feb20343fa47ed901a1fb23e5c80d0f951d9e4068766905720d44154823906a208a3ecc8350fb11f2641a87c8902f20d440b46b190ba1ac2412c85d1049207642e881c8f4f1e9c41947e38f4e1f8a178c83105e11ee642587b88edb212c3b6470590b21c12427c8570e0921364278704906f213438247a190aa1c123cfc8530e091ac641b86b085e31e8417847258f3e0bc2004c72500111c7e38f80089ebb01647ae4f138db23c4a767c07d1d9d105603f8414814701e405140a180f202820fbc05903ed105e03f8416883701fc20d41fb80b2)) (q (ReplayFast.packedGroup 6 0x454629085351231453602d8057096a14328a5c52b0a6a245a8a4c94703d6237269bc0bb016e1b642c944e5a2920b6c69b914d00ae35248a584e5016e02a40db914f825a36828a6c5212295139602d805700aa331462b84e51971452e02b8d3700b614248a4805522964534662914f11fa02dc0548055034e06dc637514f80ae015462b82d911c204bc655832518dd453669b91492296015c02d8509229a0b644aac8ad11c207ac30c8954a29b015c69b805b0a1223f48a680b70152015c0d381b71a31453602b8d3700b6142447e80b7015206dc0d381311b41452e02b805900aa378464281311a51452602a913d194234dc89e805700b6142470f8e131a760f5427286231231451605d80b70152015c8a2914b026204cc69d91491a29452e8a280bb016e02a402b8e1f1a7204b46c29149836e1c6c8588592a28b02ec05b80a900aa45140db871b2162164c6505145a28a015c02a9147993e04bc6274d37a27a34da8a2c05518c944f605d80b70b2134de37d8d37227a02ec0548e1d094a37bc38c8fbea28704b46c34def817602a432f84a49a6f44f437d8d371c3a364605480bb094a1a6c4248fa29a6f44f42a286d90df61bd402b805b0a22016435b913f1a6e1a1c34d86110c3a0cf46c89143040a37ba8a1c055194144f605d80b70a7e164c89e4cab80ae015462b82b1195545060d3889ea27f02dc054805900ae01546428d29025a373c6b982db036d44f637d83fb1c3944ee17a8eef22730c6489bc7b310cd44d60b182e2a267069c477513188921c32897c245054d34d602d805700aa34d464c812d1afd44b6456811b113536b610282031b5944ae0f082aaa253016402b82d09b23006c005839d00b6016445188a9116622dc44f836b034e36446b585f11b1534de02b80551a6e32740968d828eeb100403642158eea18ac10a485384c6214a390c72103dd449e35b81cca24b13ec092512386820f341d54069837a09bc0f74037806e01a21fbc03d07ed44862308421223f102c1b987bb0fa1447675183c0a237120c1e051198c12426a88bc0bf015e06da88ac0af015a19fa223c44722270d3c20a511184ce032c7a7510f809e060c3a7510d864a0b82885c4bb04d30d7435c41f384d207ca884c275048e071c112406981b601a2883c1a7220b404437651038fd21eb2880c7a1105618b287fc82b0ff943f609282d2a1f720f440985d4a1f312d487bc6e10d7143ce32790f2807300e403550f58b661752879c3690ba943c60c59068904f209c31650ef86d64152467c567119d43b63708506a1d7157c2bf8552871b199c04d825886f70dec1c68028a1d3194417581d3051a090a873c2f52101439602180a29f7301fc03e8fb89c2b383465183cf1c29438e63d8dc5079e371a870c66b0be9437e0e985dca1bb14fc85850dba0d6169a86cc6230a89435e3f684c2a1ab15dc22d48d38cd21c4a466c07f00fa193c32588cd1f5e234a396c07900fa199439650d380f201f415090baa1a31c2c12c4f8b8dba3e2a867c1d3219b16cc2eb501b8ace406a865c79f219320fc376501b8d7614a4427879f0fda406a863c4070aa5431625584c4a18700740068110a18312ac29584c4a17f101c31850bd8bf21ae285dc66104b142e63d088170ba942de415862e8e5b078412d42b78d920adc373872d108d42d62bf8554a1671cac26250b18db21bf2811d0230f3d418e83184c2a15f1aec80650ad84f6071c0fc50ab84ea426a854ca7114ca0da452b50a789022142852c64d0cd6203442f9096a147072c35c50a18d72072c173509f9ca6147c2be909d8ff2201c2d3509b838207e27e8c34d1fa1426623683470be20ec261dc0cb01aa30ea2cec59d0b4633020ebc203037a075a84bc6cb0e25425607490938316030a848c0e9211f0634061508d9c120f6470d508b89060f12844c273044a421e32a863ca10b00948258e550221420e73686e8a1030bac18d507580ae41d283fc5b30bb541f60248fb0a0f741a4061807b05cd3d6672b82eb1eb141e67a88554a0ef191432c8414a0eb016c28447dd88c60f4c3ee83aea0e700ac2118088a0e31544205506f87ba0f646a0506d8ebe1d04044506b9016213a834c07d04fa030a830c6590c7d417e14081f6a0a30124014504b8b8e40ce36f86b8853f0a7c333903181260962095c18f01fa04aa1d0c47b0741409e2b3901d0b49401e317900585e63fe610882e09def1aa43884d11867205a4386466d86020b822c4c5890cda1c424c1ce610e2925f672f871092cb1c0c2c088cf12ca0bcc7fc497583d6370a4b2c7030a2a3bda4abc19b0b4d25262d885d6926712a428a84c49253207440848cf8952233a485c5a711d7202c43248cf8a2a3d1426288b98fd22182449c71b0e191f6e3618f0e8fab0a8419e443981f205220abc43902ae40c4311898288732594818898300e601dc289843912161c6c2af857f205e1fec3ff87f90fe6219440385a703361f544a4853d12ae12c47a28ed305e623ac16c83388fab144c229c55f204d10e6289807300ee157c2bf902f0ff2201c77d443784fa0c3a21ac6550e19055e81889830e32055a1d0c3550781055e494807300ee01c41d0855d20c225242b985751266224c4b2848f205e1ff440087d90ed210dc380815687430e843c288ce874310e41d08453129210d4386865d12e9) (ReplayFast.packedGroup 6 0x350c6fb84e31c350abe02d82b300ae37e46a282a9055e0d248b0405f9a1e15ec83a805900ae11bc1ea83d31bbe351c6fd82a90306139c06882051b7221bc02f81bd10a60e943a74e1b840a22b26f7c3c922a1343e02d8d0f1bde0f541e98e1a9bdf38441ee8e0e9b6b0154636859f197d16762bd805b00aa31a42ce8cb69aab3c247a94d0f80b6015464c8c9f07a2327263fc4d91aaa13648a24c778ac2431262ec2a91b6925f60968d9290af362c1e98d8c8d6319847e4434b8dce25f441d4349816e02a402d81b1036e052c0b3831110ae343a159c05b00b2377463f8dda855f36dc1ee8db4800b17c41378f4f0f820ec4002834b0692047415982af0dce1ac441d43318b2214220dfc53522c606fc62e8331079201546f782a918ed37be05d80a9094a37bc34b9130a2c7045c0df8c5d0792015464e9027193d45362d986490bad45262b98d5499831adc359850c86630f2462e8cc1022e409c19851319aaa38f62b98fa29aab005c0058e7502210cc662e8cc10d3606fc08b8d55066214cc293894e8663016402a8c83192208041984d55879202ec05484a50ae61a5c6f7870c998301540df913d198132ce3498fc88e9f098c025874f1e5e04540f64c5d837e0f2408b805718ba32cc7ba854d09ae355471e83cf22623e8c0968d3ea263045c2a684d71eea3e8c684c0b7015201646c68dd7195606c419681670622052c6f988571a1138f605d80b700b644c42c88e3ca263045c813c54d09ae3e8a6aaccb3079231740df8d55079e0aa408b854d09ae016c7d18db49aab32cc1e481170a9a135c7ba81bf1aaa0aa462e4d559f4636c2659c1bf19660f546aa86ed108a202c2d585a50aba3e8c81350998b621752813c057025a351a6aaccb307aa31740df811700b20aa445d8cc99992080c1038ddf0d363702664cda91b72081434d8dae996714d40df811700b6016471d8ddd0d3637e410288bb00b632cc71d4cbd8dba453265cd01f195532ce3768845101616942ae8fa2995702dc05481b698bb06fc62e8cab037e0f2405d80a900b632cc7088e1b079e12946f78e090d2e44c2659c05b017602dc1ea85911c2532ae1e4811700b6153426c8d9109a931761e4811700ae14d469a83cf18ba153426c8d33191304b46be4c5d9a72315e0968d8489ab383c249c3cf1c0d123600d800b1e950cc645d9027115106fe1e4811700b601540df833119320f748b48f751c210cc619884d507ba0f2408b80bb016e152c2c99164866313541ec83dd037e123424983c9022e016c02b84df0662458c7ba8d3d025a362a198c0b70152016c02c80570036002c0d881b702b605a41988325209e1c3432f839b1a7a3754425ce2510963552474c6c30e2113560df805500b644f465c42158cce026c22f41f3864a06da0dfc493091a0f441e984d50e3a1a141e48707022e02ec05b805900ae0154025801b0b2233146428c57199209bc2f881bf18ba01cc0bd87510f8a1e9c33a8627083a32f484c84df0a9506fe05d80b70b22045c2a5805500b2321466485f100b6015c0df8cab03e6144437086dd11d107ce02d805900ae1ad435b861105a623a20dfc0b700aa01646428cc90be209bc05d80b900b6015c00d82df061e322415686e1037e07cc28887710d6e085431f841d197913561e583d3017602dc02a84d50b2232ca86fc0bb0036437a89fc347081513561e484d5227e045c2a6513f87a2459a26ac3d122ce0f2426a801b0016197c2f2839aa1bf197c32a841689ab135438650d9a2d232627f5c7e7100e34662b385a692ab001c0008fea91cf194486f41179a6e045a272c55f0f85045e68c86fb09ca045c473895507a60f6402d84d91c05255668c81170a8214f437d88db1232046c08680b70152015c0d8888303423452473cd190df6016402a8c7b1a32045c2a0853d12aa236c473891892ab346408b853d0df6016c02a895511ce186447483a71931239e08d8d190df6015c02a8c4e822f44fc08b8d190c46006c00584e50c3a0e7437d88e71146015445490d91165239e30e86190036002c1ce805b00aa1c8c473914903d6325c64c83cb124d452602a88db21b30dac64b41179a32045c86c4723a29222a208bc4e5227e187468c86fb0036002c29f839d22da236c45181eb0c32249a08ac117022a1c8a8b6c05b22d30f4c1ec8e02a27f346437d84e5227e137c29f916922da016400d800b1b8a18741ce516d81a602dc054805b00b2015c1ec802f1a46371c09684630682359c1d581b102ce1efc0a58cf10e7a3ea28b5c7310f7a0eaa8b4c05900aa31ea8accfed0111451600d800b0bca0e7289fd13f017602dc2c64d19a28a34628a7c203040a45641968dae9a3344f405b80a9036e45a468c8057229e35228b4cd1900aa44f46625167a27a459602d8055198a0f4c720516380b6015c1e98d4522c304b46ca515f8952130a68ccd19228b0b6c8a24d19a2be04cc0988d189a6f1b6c16b91289a3302dc05481b700ae34dc68c515f89ca02dc054805700aa06dc8af85a31891457e05b80a9036e01540978c6f1a6f34dc311914a98ff016c02c805507a20f7463f49738a2a149c48c48e791ce07ac4b9515d8402080c6484f359e6a0a4a8a5d151229a452a272d13d09c9456e17982d2a2b3015c02a91579a4231e40968d60a2ab016402b80551906454e693812d1ae1))) (q (q (ReplayFast.packedGroup 6 0xbd4389519b8d521b9a809c83d0fce404a767c7ed10311a8e76786a30d4a18c487f85589d9f20dc82287f71d9d39ce7398ff2a297452c4305199859e465e0c780fd0291388e3618e231051465609d82e2a32740e40ac4e899d12100a5f3c57f0b022f9a8c8c51f0a662e628c7c4ab21d53b7625590eb0d863b728c6c029231712f435c4edf89563b7c7f951899cbe3d1276fcedf0985461e335853306954616335834aa30715fc6aa51819f46117a8bfc57f183d45f606c8746a11b423464f517b8fee201276ecedd0dd145e629484c8a2ef02f40db51759d921bb2784cf090dcd18ce2db866b0c6545ce2c085a6a2e3070c2f6516f9e8a23ac68c516d8092117a8b3c38708bd459641588630e25458e0d19161a022395a730ce611cad078e1c981e30bd9452e41f8f52a293061c0615145854232e2898c39308bd448e4069058a24316cc88751118a4e14a45df510f8d8639ba441c0051105245e0028916a1bf1af486f51078346054a87dc5270a5214545d650df8c9216cc822417d8a6e441a09ec17d027943161a19120a18301c4888509581b20a5a3eec0d30fb9182e241860a9b6b19246da4c53830e314a615c65b185541fe289914a909700c442550778ac243020ebc02d03ad3ea60668fa8a0d709dc84a455b8962156a81ec55f205d3a3e2af8e8e98ff064c63f42158aee08523eac71d0fa940a60c48124a04f192483f4c3b81a230ea7f2c2f51ddd3f862b389329f5703f47f04831818e20c27d0c657207925f62fe897c919b194c4664f2f807e3e82390c5f10e413b3e35685589d2f121413f80c29c7f120427983e49c730b7c19d4e23907e1ba270dc8150bad380e8768f309bf314ec26e4df783a619444a4427584ea07f23bcc1d30ca2082c4a488130ef137be0e081fa9bcf09ac7ed4de5a0ee18fa6edc0d10e4125560cd85aa8e4325543904dd5890a06642c84db18ac236c26dac36d20fd36c62b7856d13e1364637086df0785350e17382451d7d34fe1b6836b14a934f65ff836d17c534ce06d8fe49a1f26ac4d9836d135934360e181e69a131ae47568cf38b9200a21a5c6c30695330e1a68fa699731c7434f4cb38c02446a644c1c71d9d31fe23e859098bb19642e584110c79314e0af814898a303a40db4c4f832a0c3a615c21d04ad25f635986b7039209d40fc4973808602723dcc3d7085a00cc23183410a42448c3df87b90a560dca49fc34108c610b4019879110aa1cfc08c87c107551dd6072877490e301b403580af00260efa437c64f0ba91fd636285b121f61ba2395c64f1cdd1be6309839c8c57158425584c28b3b41ac2d644e980e201dc6794331817602dc02d80570661135640587b0891b198c73a43499c4638643158de484271b1c27487f5205106fe39e808680bf113c7d1400580be0014395800504260d240df805b00b2015c02a804b0016326463d8c4f192e11bc0c184e706821a1c34d8e15191617c41d887c509aa3eac621400584260d2402d8055000a326464b83cb193900161a48213037e016c02a86f910de00142cf8cb4800b0d24109805f0df60f2442981bf0af6016c02b854b0a9a133428886dd127e1be443784df0b3a144c237848d0b3e016402a804b190230ac66185f1130221c40d28004927f02ec05c867f0caa1e0a437c05b00aa1d3e6338c6b079631a237cc05f016e02a40d883c9021a3a5a26ac07104c6032c3a8448d80ae015462883cb18a5084e02f83c900b60164246874f07b2084c6e386f91bb5084e109805f0792135437c848d0792016c6c88d7e89ab084c1e4848d00be066c37c8d348427084c3a783d9091a1352429c4d70a99135602b805b1a8604b46c981f383e632e2109c74f07b2123402d84d5042606f43488c5c89ab1d3c1ec834900b61a4426a42138e9e0f64246805b0d261a446fb8853040a084a429c05b00ae25f46a1484b8466022a109c0b9016e02a402d800b00321a4432a865f0cc21a0486f8225014238e471f8de7042634323a7c48d0692017c0df805b1c061d3c42542138c56084a425c05b1c5a1bec23280d300ae34f41e4854b09be212c09688569097016c02c8dd500ae34f405b80a9036e06c4192815b10951d3e02d8349091a380c02f872b87921be2246c3d3079e0d2402f83c900ae1cac246812d0df234fa246c6f909191cae1e4805b00ae13546998d9119111be637d9026891b34241548db08693017c1e4801b00160d2426c839886930f241a4848d00bd167602b805502f2060c62444e38e561bb2270c05b00ae1adc3598510891b3dd437c8c7e8693017c26c83c906910e9638686f50a990d2624682aa85670acc64c83db1c050ace1ea83cd192d0abe36386e680bf017c38583c9055e02ec05484a50e124522157c05f037e15ec83a805b1a1e07cc157859d056638ec2cf8d9485670f2402d805712e60f6c1ee8e2d1a86136c271893e855f15ec0f9907507920154157897307aa0f4427083cd127e136c65742af8af641d402c80571b6a0f4c6ef8d470552139c6dc8203115907ce05b80a902d206c202fc1bf0af641d402c805700aa32cc7d18d0f00be0abc23782b3192232fc62a8c8301b2098c273886f0552443c63c8f2f037a08040f682b1195202dc05481f31b690ace2bd90751bdd0abe02d8055196a166c65b405f9a1e15ec83a805b00ae017c15982af07ba) (ReplayFast.packedGroup 6 0x145e08692c30c3a4bb494c86bf02124864293851716b22f6490b8ac88a2f149c1b3848f0a2e418c97ac6ed107a1f9c26450638d7e4ad4577896d16fe302417592bf106e418c41284a7200e1ae436e8c1ca5db0434961861d25d94bbe75f82aaa5db1afc2bf92ed0a4e4b6c979883d0dda4a6c97752f389564bc63f384c4a5df2b445b082eb206d4bb69768b97168a2ad436185290c9a0bac85752ed8afe101c3258edd245a4bae3098bbca5d32fd45b28bc115aa1aec17592d4a5cf2d1c5c68ab71746101c17586bb24a94b9641e883b25c73cac970ce5f2539486635f8bb5157648645a552df8fee155281bc1a721b5145e29390370a2d4b765b782eb15bd4b6e1b3848f0a4e4b66775862aa5af1fec3f4862a9da712c42be8ed2a5ab2e6c902c48f24094b4e1b0862aa5a30ae4170443785ce10dc17152cf8d962ea289dc28d2275105e23e8416a2e30b9c171827d22e14a8642188230be942960e192a08e3f1c7c3db8374a00f429433585b7200d4b360d38320a587159c96152cb8afe40d681a90eaa59319a465c47d98956101c2938367091e130c21987d90fd540ae364902b0c554b1e96386530c962b6a963cbc70c9a2b12962c4ab1ccd39a62558e68a2e345c41128011004e0e62961c5690abe2f02960c5bd20654a6694c864b0c9a2b2285ac4ab21694afe2e185c1255144c62bb8663012e44c23b9c77305fd4af636e859109fe121430852bb8a4e2c62959c28d063146462998b46a1f743ec8c892b2a573159c8bc4edf8ac23b7a10fc019039a087c06152b78abe2fd295ac07b003e498a62bcd3918ae327a959cbed0a3a2e8a958cbdd0602050c09282ca9c8b101c72252af880e4952956c52115cd0b9603d807d05c94aae2908c08a55300a4953c14524c54a96057858ca547170c0e651b7a36e1172950c27304494a7e2e186b8a40b14d4902529d8b6e19ac8039096a5374a6c325864d15a14a6e57c865317c9484e10892129c8b123c7224e0b9c32382c2148d06a5332bb43298bd6a27316045b74713a2721c4a94bc58711d14a5625a853d09b94a4e0cc82e2a4ab157c41b87f70f4220ac2bf903d21d604ec35686ab0c621f0c1089254a523160428f834a8ab304ec2ac50fd85c20b8c6448143028a43f2947c80d0f560c827f5c5151fd54a362b3855f17e547fe336830123fd4a2e2c08f0ca51315ac2b489f6a50f068486d47f38ff61fcc76952858fe61fea941c15b02914a0601f809ca4ff15ac2af8a14a20f15ac883527d8ca21fd28d8c57f236149ee2b4855f17a549e617a8f44a4ef157c2b48bd8a4eb2cec17a8b7ea4e71b7c2e486b8a4e3157c60c526f807e037c04e526d8abe15ac50b526b80c204e2934cc8905c1495e35b86b524ad484690880f905cd0e462b98390a4cf0bd43e1526585d648121c8c0970722117a931c2e705c609f411252618cbe497e2b9901ea4bb123c2d2525b8abe15a45ac52598abe266a92bc1f50c21495617982e4a4a739b43735251869e493e023839aa49b1aec865524b8dba1ae2924c30b05c116862b5856913f1165e17a85990b42165c77acef50635166617a8e57235220ec2cc8ef2a48f15a42b589f2a48b15a42b589cca48715fc3fd8861207a4906783923f827640ea91ec2f51cf548ee1468e7aa3eb19ac8fa8f2d212d48e636d86b8a2e345c411252378abe2c9291ac55f15a908b6324822d219545163309144a467157c2b589fc9d973b2c37650838c92420c87a523183364202917c36923c148b68fa8f2d244148ae328880ca4530dac86bd0f521ae2062785c5771e15489e0b2825aa37b46f437351718b8645c2912c52706d6130a911c0490739483e3fc8f2b1fe6483c31952218cd61b2c388521f8956418a90ec36d20a908b62d986ed107a204c79585d7045a3fd290dc1d31cdd486629492178d860bac806521585d6213a907c211241d484e09d82e4a4230b9c8e48148a41f04ec173520d84223fd28eed1dd1031482e40e883aa41316c43628e6ea40f0bcc7825205834e1672901c6df05a148063d98f60a2df16048b750638d7e418a8ffcc89059947f604081588eb31fbc3ac8138a3f70bcc17051f98d8a1ba28fbc4890cd21a7a134c35b04d12ede30c8623176d47c632491f0a3eb16dc335862ca3e703b41534bdd86020b8a567cbdd0ca2193c5674bdd95e6194c5ee51f18c9a192c56551ef8bda187c1cc51ed800a236a8f5cdb10ad615a44f651e98082027a8f3c1a31d713ff617a831a863b1da43d981a305da0b9c170813b05e63ff418e8081051209628f2c64b0c922f7a8f1c0e1013d478643791df9cda1bb28eec7ed0991476e82a9042a3b30d742e751d788ea11fc34f51d5810209728e9c64f0fe93fae2c08feb1fc147462c090daa39f052417351cd8c9220328e5c2f51649472618682e0a38f1b0c3658c22a38b0b9c8e1c2e1032205228e0c5b30c9246fe74f85d6a20316cc32491009c07380c28451bd907a1fe472946d78dae18428ddc6dd0c2146e636685870f8546de20e847508bd46d60d089d4a36702fc187502da05a169a8d8c581180546be0cf91a8a35b20a440a90f4a357001449648ef800a23ba8d4c2f522c124ae002892aa06b1fe481a51a78cd630528d2c2f305690e161c28214a347127c06151a185e61c528cfc4bb00513db67b686e69feb19247fa519d8d9e)) (q (ReplayFast.packedGroup 6 0x2f2296ec7cb15ba2db456d86bd17ea157c96e53199d9e18aa98bc7b50e754c568669313839e4a9a988c5290ace42ce85986eca35b46b497e4e6d9cda1bb2987c0d904ce216a73dcad516ca0bac73d828d14dd4b765cd8a76a5ab074c11e4adb8ca2192456d50cd8dce39b673690cc9eef0bac7bb9080a037159c29486e7107a1f9c7f084c509564b7480d52a785ba0aaa94ccecf1b6949a617a8318a4b749a416650798d9a12c42c390790e2939462038e50a3e30bd48dc506380464a9a796c6f305552e0e0e991f09217242c38a412b8256049c01192628f971f2c38d82db2532058c0ad870d0d260cf2565d2fd1e5a1c5a3e5c51724261f2c5658acf17064b5493d810d20c6496c35f86a517f2101c31181a721d62e743fc848f100e3a3a831cbc320c615fc0d386bf21b54b5693d8acf17a604345f786bf0c4648145d74b8397062de2565d27b159e4bac5c182eb15962bcc0868ad70fb2188c55e4b83821a2d9c3118b82a5973d1418a85a6a3e30a3411e50358abe20dc3fb880d10be3d1491f8f688f97145c9098acf0f9640d4086857f23e215fc2af86bd24b60bac9658adb0c464b6c56052cb8afe101c9168edf0c322b6292dc1a70afe157c95790db0a5629d28f8c55f0d7a069c83190db0b4e0bac4038ac50fce188c25584c306d62ad2831c52b259540d6909810d25861f2c35e8517159e40d45768b9b150540d69098517159e1af408692c320c61f2c311903524261f2c086862323e22b5281ac6bd05d6485496a87ed06da14ac26447cba426145c92d87cb021a15fc81a8b5f16d6188c96d8b50a06b15fc5679035080e48b476f861916d140d65aa862320694c360228f8c8f97484c28b8acf16b22df42d987cb0c462d2a985c57f0abe0b8417382f302761f0c984c6ab1ccd4c1e2ba9294a60b3ba43154edf8a563b7a909c57725fd3bee2bf8efa9def15fc35f880d2426217c77b52138afe157c406883710be1fdc4128717216a18bc1799212a59b0bac96652378ace48da981c56724693e4e2bf8f92a27315fc89c530183160b8a8b2d16525f94bfe32f9066a5fb16cc31750a1a142498a97dce9f21e94be612092f78f1a206a979c5670abe2fba977c5c7255142de3d085b3216d29d69468a74a5db07ac2fa43b387660d7a975cb7905d62ba2974c47f04d210728d1c497234548a696b92c4a41b1d543d64b838ace2d6c5a687d917051f2e2478369258e293429a85db00c220643e583e0a3e3159c35e8517159e47c41b690f51032205c40587a105d62aec293848f203147c62b386bd20c53b7e203836d0c563b7c3f5813b1056483417350358d7e157c56791f125d21f645a68abd206a29728f8c4ab0d7e157c8f8922921af14ac86b52e98abe2d6c5348b9b159548a62af8b45156a2e6c52a51f18a4e48a2567d1f1159d4b9e593811b17d11fce25887f2a58f2aac0e98a4c8fe715f43f98f68a3831af48e050d786da435a53acbf916d62b6c9638a74a5cb2fbc56a8b65258e29ba965cb55158a29945e192c78d7a2e6a95fc50b0a1a12042c8529985b64bba718c3671c6638c42118d0aa4cb14d42908b98a207440c26452158c9a485292ac5351745486635f856721953fee3638ffa9e2f0d8478b5217817e1292900c28d0e0a39ec3c6918785e63fe411e5185851a392a8b8c4bb1cf1448e35f852b24c940d61469034a22312ec1da835e918f231c35d92171201418e5338ac917362d6281ac6bf05d640d281bc2d7059940d641b8e7b0fee0bcc8ca8e68a00f157c81a4efb85d614ac81b4b9b85d6069c90087048a2f187c28b44d589aa3d8228bc5171736043438e865d0e1a058c8b84c9389761ae261bc47508312e6e38e848c8a2f18740868c930a2e4a345f98ba116d630042bf85330d861b9c422880b1df5145e649861d0a2e043461b8bf517362b54299864d0c261bb49728bf0986f157c086857f186e184c831864d200e46448c28b68a0c72adc8c38ad8a00f1aec8038533156e0bac89150078d760d2c865866b05d62b6261bc48d16da2b7432682eb20c61a1434c866b244229dc42f828d186e2032649c61d0a2e401c8888c93183e2df457686ed1506211c3d9920f834e3d82649c4ab2222159c246857702124ad42bf87db13122efc57c8b8b257e184c34b8699184e2a3c365828d192618ac3f28e5f0fee1c548c0d23f2169324e2bf866306c2460422a85ed006e101475f92cb18fe0f6464950078c3a145c246920f02120434803864d1576149c309868515d628c4335854d00d601846635007a41e159c35f92190a4e401c30986ed219620f441d8f2b1cbe4a745bd82eb15d5401e5778b7f05d620dc3098825200e3072907c663091a15dc2bf87db24aa193456185270c261a5c57b922110be1f9c90792d30c553fde2b386c30a523fdc3fd8861248242d292ac57f0cc612342bb92990a4e184c34b92c715ee49541758b88a4ab159c35f9255243e4b4e202836108a94b1e910922d10be10143f392d308a94a662bf85670d7e2d4c56182eb106e397c91092ea8a2f0434961861d0a2e4b1c974929915b62e845b592ed18014a669739299080e2d545e48ac525db1aec2999216a53315fc91690630a661bb441f9242a0c7184c5ff4517821a4b0c30e86bf0a2e44448318c1f25322df490b8aeca0c744442bf92f3107a1bb45df92db17c9) (q (ReplayFast.packedGroup 6 0x3c261088f0898231b2c6084f09880a18c2768c0ad01560c3a316c5b30c593b0e3668f0892bf161c4af48c78d86231a733c5610ada2c72532c7a714cd257e2588ed083970db40e548619d8636ca3e5d2df106d1f0e97b82428a2f1b343678b32845b08b42b08563179108b65fa856d17b1072e1b58b96825712ac2588bec81230bac146923c8013043428b87cb001202446128bf90fb6305a048c10d045a002428b80910ace15a40e54091845a43fc11680910012145c81a87c317de14a409547c38fb639dc41f9243080e072e98d8bc28257145c0048091025640d4866864d17de1f0c41e883b0fce3cac72f929d182a1b74430814312be15ec2c8848509023bbc06082f305c2322411281cb2375257e8318517025600245f780910f8620f43f390cd0c9a3cac41d8e5f253a305436e88610286048c3e5895f094e142c28883b90a99257e831822d0a2e04ac0048bef01221f0c41e87e7219a1934795883b1cbe4a7460a86dd10c2050c09187cb0986257c991850892bf0ee45d7836726362f4a430d0a10b33129c262412b845a43fc2c585170012024486487cb206a151c09591b11a9216647778861107e39da2ccc2f305620b846448de0845b02440048517256a299473387030dfe157c89d84b516f2257c08586c30a6e16643738b35107a20ec7958e5f253a08b460a4e67821a024400485171cce43343268f598a6e4932532c0910012145c7ac8a650dfe157c60186c30a3e1b9c41e883b1e56397c94e8f45182a0bcc36f90fca277002428b92f294cb043404880090a2e432489d864d15ae2b8457484a90d863e4c532513b8d76432c733ce6725d60bac3ed8ad69eb3043404880090a2e43247ac87030ace2d9c2cc8b269eb3145c00480911eb21934866cad7201b1f6c5744f598a2e002404890c90d76399c81a86c90dce40347ac883b25d6460456b50c98a52147c5f45035964e1f6c59a4e6796ce1f6c5bc47c39cee2cd2048c10d01211a962bf86cf1fca0bd442f87c30ff21a94733501b8dba1ae4679c5c719e53e4632f83831f213fee17991950aa93c5e93980289e131fc472f84b10b0e13ac38a811322b53bde0e78e6e9cf7161c47b4e618d921e9a53ac02703cd299647b86e6929712ac47bc83d10761fe472f92410aa9231e32481d321991e9e2d9864924351e963618f088e4b477c2eb46758ace29ba17fcf4521922182116d04b24e64aa2004c7cb021a024411682ff0fb643fc0048aed167239dc41e86510a52159c82a836d26362f5a337c2eb2275162632490cc895b147c7fd4371a04e101c40887f70aad0c9e5bf82eb15dd002618885670a521f6c361814b0c92486486686e7107a4c447959055095a12bc82b836d06e20c9c4628a310e4a0744004432783a64c6c53342ff8a521f6c17f8aed16fa1944175921885ff159c29487db0d864ad432482ff24324334373883d10764c447958e5f0212129c94e901b258e231c37082eb0d722bac2e492ee85ff192429486c3262908b60488adb05fe43fc1168bf3129625349468b2b0afe14dc73b883d1076211441f87f91cbe202c9218f0711d2169c2d282f305f60bf423380d705c61d743a8813b0f9e1e9c2aa84b3081a10843fa8674845b0bfc56d80910d8614dc11690cd0abe48d40e98a6e845b16cc36186e7107a211441f8813101617541168ad50afe490c2d2842126362b12116c6c3219a1aec11681d314de101c98d8a6485ff2b6c28b8a7515b602443618517064e0bfc2af923516ca069c29b86e7108e1ecc7b08a6e85ff14dc1568adb0d861aec37390cb107a20ec4228f2b1cbe202c82b92e50afe16241a58f070b4e1694337831502ee035c17f88f70f490c9e29b85b30d861aec73d83270afe398485786e7045a0bac41e8845080a101c409880b16aa17542d285770cbe3c5a730caa7152e39847f24e7b8e06157c91b859916c90c9e35d8b65239639ea10fd0031fe9024628b87cb064e2fec0488b85183243fc98f8b3e81232fec35f8c2515ea19342b3897b05d6485440688370ffe217c412929d184630642bf92af1dee4c2c85a8fe517be40d43348c8902762cfc2bb8c0d05c63afc93186df061a197c0088027039618441de8f73043e02448db4efb8cbe117a76fc7870f550c9e3e583271df643fc76f8aa115de4c7e8c087e520ed43fe83190fe9dbf0c9c77d87cb1dbe307c5a1852b23021f94315836d26362f928c0c57f0ace397c3fb91811ddd3b7e3e583271df64c7c2b38edf027642d4992c7fb0fd241da76fc2e305e615fc76f90770fca397c777931b16454c7e3e583271df6159c295931ea647186c2a653218976171c925531f950a074c98d8bd906da47746da50cf919e2eb277dc3270ace1f2c77d8ab30a56069c577857f0b4e201c3f390769df7159c3e592b10d7a433c5c58efb183d433e2b387cb25621af486792150fda41dc2b38b9b15094c7625d904aa19f1f2c8678b7ea5bb06943a350cf8f964ac483b87eb14a6205c86752b18ca2192457c525b8ace15fc85a8f511ddd3bce77987e4864f4b743e5906317ea0c9c59690ff8cda0c0416a8c8924b61b84958432798020c9c09d931d05e60b84108931b1792101c81e90ff1fe94c7609d857f1dde217c3fc903d080e2f2498dc71d1dc90c9e2bf8c0105c60b9c75f82f304220aac777832710be3cac7fa8ee5080e) (ReplayFast.packedGroup 6 0x42467c85e90a9a3e849a8810304423e841d090ad00fa1bb442387b31076397c73c8413056e31fc627855905e60b7c783816f246244e2627c5bf091a313a63fc59118fe4a4a627c509189e15661548e00856f3e841d084050dda20fc15b858b0ab2490c9a745599c5e38d471b857f1bb217c457542b7a3be4b0c376883b1cbe20f43fc85bf091a4d048c08fe50af614240898c4f056e0b8c6e986af0ab133e632e934323dd33b66768de319fa08bc6d74ced99da08a41198cf899db33b41158daaa07736ec68982331bf911e623c85929d0b159c2d64e31922e0014315891c986b38d43878e36927703049ab47d98aea1f6483d893b25de066c92a8f53108e1ecc89d85311ec214cc52b47d99d0a24ec0af907b0aee15d42ae870920d240ec94d923d0fb245c41468e310a9a30d281dc19b0cba475c3098e4d0d3e19a491e917120764c4489b90809d0b3a140045069927641ec0748f33036d3b6e0f58b7a9d0b24ec0af907b0e12197417182e705e6062c1108edb036e03ac9aa869e807b00f40354e318aea15dc2ae8b9b2479315e055921692773a1483d85770aea1c2401b80090b7e475c9ac8109055601ac0b181030a9a0b8c173807d0442456c186859112761294054848d21f6049462b493b80fa0bcc8eb865d0d3e03bc2f486690c7241a47e6805b20ea4d1478c90cf129e38c449d515b8a9a19747688c4f094a1a7c3348c5725de456c92a536185e6398a9afc18f02494d6600485bf0cba4d6415492b58aee15d42f692b502c64d7615e82e2a6b341ec16e4dd3a6822bac518934f03d6374a8add15b1b593cce05e8f329d0b41ec2bb80090b7e4d64742913504ee0a9c05380a901563b4424682a9020604942ba9065a1f641929adc12d1a7146068ef934123023f929acc5bf0cba17b43448fa10c7e0d3c139841526af02bc153507b8e3a19747ee907a9f5300cc7d4507b8e3a1974386816920f5475e32e867923ae3e8299fc32505c5433e8678ba2a1db1644876507ba67e078483d5353998a37841028dfca0f7002499f871d20f63e841548689067941ee2bb871d0552040c19c833d06060c14152907b26a3006c05d8414a0f701fc73c841320f54d3e56a8abb06ce2b2299fc71d0cba4cfc386534d869e00a299fc65d006e4b6c99f5343869e17b299fc5770cba184c155800902120b542df91ef0a9a058c2f68ead069e0d3417186e31f423dbc96fcdd50a114b6e150825c806f00dc32e816d203d486e88a8cb8a2e32b445778add25be4b6a3ecca770fb22a3a18bc35b082900de086803680870b441668195024900de32e8043021201e401b831703c217b435985c10b86040c83f8028862f00dc92a865d008600242df85ed006e43ec08480791ea620f43c38317014202a4055848d02c210da6d6c533268512368b890f6862f07740e7865d001216fc084807901021234342863f042236b49a8403782121974021861300f200dc90d81e10bda4d342e085c3048e085c081816700523a8c2a6892b000a46ac47789270cfe19ac18b403782c200da6d6d063266223bc175933e806f059c32e8043001216fc2f682e3006e4d3c8d58dad26a545c698f9170a5b74b6c561534f8cba010c00485bf0bda0b8c17980370dda211c3d9934f26a64d563348e62a6a707742df810900f23e849a880a11da2153408182a91cf2315c1ad82c6a6a3317499c534fa0c64cc447792b385d64aca9a6c25705ce1a640b2870ca5531c5477792a89bdb327c6f682051b994a9605592a498231b34608534b850207e29a4c2850cfd4d1e24083c0a68b144c28490faa3bf2a9c76e8aaa90bb217416550658a9a315a710c54d0a1138067008e1f0e1e388218bcda31bfe0c5c73147d9950a298c3ec8a6c8087043483280430012477c7d048cf919e295a9a1cb0d0a522c628c0d2df0dda20ec9a082f5154e46045555341952e1f6c54c51df8cba36b60b687828087010c04d83990bd20aac756816105c60af416e4c75a3be31d46d68da6a67f0a3411d533d851a082299dc2d101ff03fc35c5339820600a24c1c6c30dda0bcc4c15337817e0f0299ac4fd09e21ae289dd13b24a94b7e2bf8aeea3bf477c96f533388f21292998c00511454cbe14181f8a65b069c995c569091e16b2994c5811811495629592548fb3192c3ec5327891e2d62991cf451811477e103820118f5472e8ef91caa63f1b848c54105820a00a291ed2c324794c560f0825ca6231c5c84b857f18394c2e2bf9228a5ef026c86a52bba5762cb2977d19116a6149c5b651918a524642954c6cb168148f6954923ca5cb38046f683171b094996295926494f316042bf8a78a5bf36fc6d68c8aa56b011c7568398a55f05ac38652a98afe2dfa942c0fb0d71145e36185169fc715dc7f152418d56154a91ecb6116fe2db496d8b52a46f15fc5fa8bb5246a2f62803c57f200d48d62479234a437486c90c523586ce149c719521b8b7e196c10e863f091a1a341c652198b7e196c10e863f0c8611fc20a834f03c217b28a5d14b11d1485617a8f189f770c0c7dd51cba3962db28efc5310a4a2d8a8e5c51b16ed456e17a8e62a27714c429c8ab6a1ff14c42928ad2887f10fc38650fd895615843e550cda0120b82864cadd0a362b9a36ac6d50962101c2b1858712be4a142a94fcb8a1a3f2c28350a18b6643ca831c005117d))))) (q (q (q (ReplayFast.packedGroup 6 0xe7a3e7c4950fbe1f3c20647458e8a12529f8cd671a4604b463d53ef85ce064417053ed8ca6203231bc63705cd409625590250aa54fae0d381a113214fa6073806ca7cf194c120415182a243a2967c6cd259d4f963278ab4a7c70bac17689a8917322e431553e18afe2472446c4b524950e66254851909890e3e331838e802b005403c8021001a007c2ae856b0732157c446438f8ae60e3c8ad49318ad2157c4984fbd80f201f47de528f80f201f43d151018d7a440285dc6671ce934c66bd812d1a6131ce03c807d217531062588554987f068c9474c3d987e31cc61e8229188131ce115822f18e54f7e03f807d1f59321e26c839c98e31f149cc4c3f987e31c41198c86a7bb198483353db8c9615c440653d99a2e1bec68a52538d8e494a9ebc56b10fd494e92990409c7338e412c53d588fe10529e9c07d00fe3eba9e8c21d18564f3e12d80df013d4f3615593cb808a4bb29e4c2ef0ad620329e3c36d20814f1675e833ca78708743364093812609723dbc7bd0f6d11362268feea2b303349ac842322b14bee32492fa9e471b24808477381b23c8a0f8c26d05621dcc0f853c18dbe0b4a9dfc65b0b8a18fa976c21d0446079a369c6d325d94ef6047825ca77710147f453b99e3e0aaa9dbc1d322994ed62798e9aa7670b341688195267643e409253b1839e0aaa7cec0111f394ebe01f80a2a75b0f646fa53aba63e00a213cc48504f14ea61b3856d0c9e476a949c19325254e9e06880d501b231aa624c17b02e631229d2c57f11d14e8e363857d1d9940ae294902aa743011c26e47d98b8a1f626fcc4b51bf14e7e33b8fe8a73b1ad4166472188e21c829cdc0c700c54e660bb80d70ea14c262bf8e5f0fee4c243885397a33a44dc87353958d7e15bc406535b85520cf29aac2051a4d451e8a3813326b531366268133025a34ba626d3951899312e625813326a94e560978c90989731e40978c4a9a5b34bc62683d51a590dc62b18370998705dc3d243e387c6330a9c9c025001e196432b839aa72300940a44f2384ce3c8c84a530f88ce08cc987538f834e275a4f1c57f13c54e360cb8e7e84f7071c13d81f69e9303dc7a48122a6bf03f49af538b81c606da1e3c47b06aa0f1a20bc34f082d4e2623984670b494d5e32b9356a70f1c1c12b53858cc2095a9c1c0f7024d0a0e14181fca703065409452fd8a624bf279ac0d11e6a018a82dc57d20b5436e2b590da85ff147c17f50b389521464859537f8d8a19ac38847598eb213229bec47d08293ff61768ffca1ff14ac56e50c9a1fe43229bdc57308bd4de617981e905994dde4118862a6eb19a48a25373897a14329b8c2d505553c9606c84651e4948f62d98817105648f42eb536f85424db638e833aa1971aec2b882ed219542de35e90b6a6d7198480f52338a3248cc376536980ae0b8c07e80289bb7098c6ed5367984a193c5f24f879f0e11dc28353658442085c004536381b2125244cc16102911d2e026874a8f2f01f403c825511310a4e06c8293092a1f8c3cb535988d20d1c1d5432b86561c329abc5bf0c7d4d560968d20a6a3171480751438ad2203269dcd3b228632829a7c4050c7903d607a84c4a69b16c439553458b0215fc4a953438b02238274fce9f10dd4d062b3852920594ca62bf894aa623016402b86b305a14bf62b790aea5af31ec2f88c98a5770344067831ea56b48ac731529b8c92204c7958949247b43d40e7821104ad48de26686b8a46720f43f3915ea4631b7c894522b85e6402a90fc2d50595403e32d900ea20f0bb4883509f8abe427a84ac26721291f6632a87d89fc7026c7f1462d8c9218b287ac64925f93e462b98f90a10b159c91941e38cce078a820c64921e9212e33190408197032c425502981ee40a249fc02721091166027893e822b013c08a445788b21c2c22b521780763be28efc6bd245523ae2d288eb0e29475e35e880ca317158c3cf4ec5808e3b1408850919b3e108c6cd4d459b2a32dc0968d44a0234044374427984f242428c0c1a30ad6169a8bbc57f1ddd45c624391bb0b15456e03c807f08b944c608f90cf8a1a4d1c285507b823e0b4267eccfd16b215b45b250698ac2487a7f5cb4f0cd62d42608c6c3182136b623a84a4856f36b495d4037856e00dc32e81e104ba096c396907b021a0aac10c81090d32040c386854d05ba058c17192b5061a0af415d86b70b824afc0148917000a44cc7f589189c8f02b48bb4e378afe4ca271ac029028a0b8a649c6e1192538c688a869e9c0315fc47b4de382b6374e171818b086d36ae96b918e873305bc0818398856f043415b92550a6e0ada67ec5610ac62d5215bc10d056d33e61e085910a21313e72f86a10e291f6633b863e8f071b748c5439980f600a215bc009056e46ac3098839006e41ec3ec8c4f0a9a0424081865d0e1a1e0c1cc8fa30d321a1422f8fa1247a0e842098c7f246e38d47238dfd1c820a341e58a6287330dfc1cc834f0d0a3e82627c10311ae33e4627878299f32b742b3865d1f46117c8b84c4f86fe313a3c1c1090b7e197401482230f0618fa627cadd0ace45c261acc351c4d1676329848f0ad2167215bc0090c260ada2acc07f26990ade376883d0fce1f6432e870d0b7e00dc7d186850c7e01f415b845f226231741b08e310206088c01442b78b7e19743ec870d0d0a18fc7d0907b006e) (ReplayFast.packedGroup 6 0x3e40b18148996b09fc31c9008995f1ad41684cad995a4ffc1ea83d1079a32ba656ccb7195a0f6c1eb8cb4995b38b41ee8cac996f32dc7174e0fa1b2383a79dc34d1e7542be0d081a713b141a629b91751e1934fe35d879f215e205435490f2901314cc69f88071012204c41f919b21e5109e42790690ffe109c2a94f5f9ebe3d4aa46c5a50aa6122420293f686a714f41a948eb8b0223aa38fc6611fb916ee2d885bb0e3d522e1f68cb29eab3d541574f698aea37e20a7cf69029e416aa44c1eb0419521e36385290ace1b9c41e87e707315216334914aa907068c89b4955a28a4dbc2448954a90300dc312547f834e14ac68c547d83ea0732811c6bf204548762b6921ca8631afca18547387721b7425a8506a84f16c436953a98ade42ca89bcfe5226e3ff271dc52d275132de65b8e3a9a631c74a13493390261f9c2eb86ff126532566988c94a1c316dc8704cc382f2330a735c2ef010a15c47358242a4971af435f8b9c9a3b194c9e44ccd8c3e00da643c047190d08a668e822919993cb62de924a9a4f143407b8fca9a43088c0e64781a3e21e02460c2cf05a20a040e447819e5a2a4c155803914522adc37d8619157e07ac3c08ab92706146c08d8d2118aa349c10382751a5d1e0630e8abd0c322afc5498f2d145207ac15586fb00722adc46080110046009ca30839d0f02349613d81fd05020b823c0d213156a0db463e8dd9026204cc692878128e5230630c82ab0df61bcc46088bf03f651f408181090052467c1358fcaa8fb3cb41558a931452186455f81eb0df60b6c5518ab71352067c0d994738a5635c2983c27b05c20b9c1408191061d47c616b82aa9e5b3cb4a3c8aa29e5b3cb4323810d135251cc9f1819f23e2144c29e8ab90ad647428f8cf2d0e0e3c0c08693e30c8e26a432e865f157a4c1c8f88ab8a8f70e6c3798eaca3e32a4c55a857128e647c455d547985b60aaaa3bc4d720cd3cb608689a90ad63cb455e947305560b6c55193e328da51249f2547589a21c32796c107021e230445f90170bda0e0426980291e5a4a7aa39c6bd157a1aec30e8ac2a8e316c4a20546f8afe3c32983cf130a7a0b6c9838aa2a8db068ca35c7050f660c6c179876928d346548834353896a1374023839b004a0d4c1a685070a1a065c87c8122a60f4c1c2d88619157d4c1ea3586d928da2ad432786bd096a0c4446088bf28d21c143d08769102e17541b0930713520b5c083810f034605647e5901b036610a41d0826b1fb63662a36d46d156951a655a946928db158c55d5469834e2ad4327946b062251a2a35c10d27c551a655a946906c210b498381b313524ebc61654698d7a3a7a776ceed0569519e32c8e74a817195ca0554658e360b6c86e516f8a2a45ba469c5af0d52234c31f536d809e013409b525d9db24db2854c60f1f5934fe2b4925c8d1b1c7421a4683825a04bc62246038d1a1a0a141c603050534ae69f90a914d1347604082291a3a08cc695546384d60efaa30c01100460442854d0a91a7e0d9c52e545f8212040c679545d808e3ec269fcd3f2151516e23784e70761393e23a8414884f10842138e4ea0e311ac838516ba81a118c8b5519f81f6467aa2cc74d26920b82a2bc65b11253c5e8258f16a8ab1c647895453a02e0784a105451807e478aa27c0dd22f700fc04f509d84d60f0a836c6530c9e2ba26b2c5a722f6154a6acc55f0afe42742aa4d578c86096c23f844698c714a48574c5f98be355c63182031ac9355e103820118c1317e6ac8c5f040a355a09fc03301920534836813e80d7008c00781e6807700ec03547c38f86175aa26c65b043a096aa25c35d083551262b992fea88f1bf428984c8a88b193c3248bd6a16f192485b51a7a34e305aa21c67726a13ed633d8fb4a8830db4437543f808a4dc2a1ec2ab208e077c08f8028a877067c18d87b30ae21c12a1cc19f220950de3559430a86b1bb4a19c1350eae2112a18c56f204550be29b942ea11f01fc23e908ea85f14842958beca85b1604602542b8d6a0b3aa14d32f0c7d07e605e81f8a84f0a8419b5425998a331c3878ca8996f4ffc1ec8cb6a847172c6494c2d985a464aa0ac0592829333e8a38ccea84319942f64e7b896239eaa0fc6590c79507617a92b2a8370bac8ef54198cb6087432152f78cb2199c00452b78ace4ada22ec7090e0e115422e928381c2027287ec18701f24a0a849c6bf21f9226633392f685d30b2c16682e90dc24d7a3e9c465030a1f323b0c28521251d7e07c88988e83119406684230aa204fc3b0875f0fa61d04205800301113f3e06b8fcea82f103c32c8fe883db0ac40f6541583824142a09c34d077d504601783d900c53e5e300908a8e9701347a7874b1f2e1d4c000811b03d944be139912ea81f42ac309930ca81b0f4c03141c9839207e2a05c5bf0bd950061a69400a4af495c939540987963eda206c46106861032a03c2851966120c01080c2a0a33ab48285405832e0492628c18b18a1018e0698062a8070364137820507a61c8285ec5ff217950061f38cb2a7ff4ffc65883d31c654ffe1e583cf197d495629b9254a7fb0aac9fdc04502214fe68fc920b045d347e27c84ef0d71333e6c28ccb98ca04c468a422f8b6217da114cccb045e08a46674ccb999608ac68f50ff8a6e43fa9fbc57708a94fd62958c00a7e711cc3e647df8092)) (q (ReplayFast.packedGroup 6 0x14fc28986c528661b9a29fc8bb266221ac29f8541228202dc05481b710d6144c06980570a8e0b5c89693d8910f19447bb487fa66221ac00b800b10fe14ec088487f802e002c088886b2662150428988ad228222ec43a856b0b023d52435c86b116e21ce30d933090d721ac45d8623266121ae43593310c3e22ca435d1f9108a202c435486f8af641d2435c86b00b601549988403091212748a088a70a6e15a42d6486b8b6247e441e88130fce0d843fa886f0dfe4cc4453838322f222a2434c05900aa081c1008c828fdf147c7aa474b8136199c12e44f585ea45ba08ec64f0b623a7a069c01b017202dc02c805700aa221c6558ccf27e234d428984f501a6047443f88dc823b016402b82cb24620bcc451894681a732ac02a805701a613d4667851300361e9402c805705e60b2c3ed82f511c5034e02b80551956333c069888710d6151a069c57b01a603d602d805900ae32bc82440d380aa32ac00d8057199e069c63285670a2613d480e85ad01a634540c184df1a6a11bc02c93f1017202dc1878c9504da0ac443486ed023a20f43f380f489eb32ac02b8055199e144c69a805927e2221c44f83c910d6006c05c80b7129e151c2b381a71a2a319427a857b08de060c270874b21ee23b418782b119291d2e439805900ae129c65784c511da1fbc15887b3063e4aec13182050e9513d602b8055199e34eca3f84f5100a44a472f8fe511d9221e05b80a9036e227c435801b017602dc02b8055199e34d429d810d034e3454443895909ce164c69d488780ae069c68a8055199e144c69a805927e202ec45f88d9059644a417986c10dce16544238d3b0f66139c18d82ed110d2366a5586e7108a202c470887b09ce3c3245fc11b0562221c1769160913f21ac00d805900ae015400291ab195622fc086888305da067c9f88d151996227c46d82b122c122fe48b91ab000a14c4376883d0fce31dc48e48a38be23c6244fc00500b2015c16582f3220a1c0417588bf24620aac0f08927039e4824490487f861e0bd464a486b9a6e006c05c80b70c460c3c435861905ea001402c892712ea228a435c62323d906d697682e0803723bc00d861b1211006e0da801b055506d6477861f120a21ac0e781b5113e23ca0dac8d900160064477861f03ce19840e789050b6221fc43586c5003602ec05b80a900ae015424e869f0e12240447c83831e2a085447e8593036a160469d49018a521b9c41e88130bb20d8422a8901080a3b7246cc00b003223bc30f81e70cc2073c43586c50d321c3446c88f30ae6240478788f8921f1f9c63b48d991de187c482886b113f1b149a6487f90d6015c00d805910fe0bcc16588d90cd21b14477861f113e24140f591f90b624a8243fc87f11b2006c988805700b232bc334886b21ee23f428f8f1890ff0ab405c80b7061e006c02c8975113d21ae4778623121d16ee02c805526a516e62dc85ba834b081c641417780b60164a4291ba8037006c2bf8900803723bc311890f0d8621fc9eb88fd0662144c3738845101620f43f3853b11f2159c002886b017602dc02587a506964d047668271271205dc0d287470b22107c47c801b0016138415484c921b20db448253d7a90e043447c487f90fe52bc47e93d711de188c48786c300b6015c19885130a761b9c47c883d03421f9c9a084c50af6129c82482dca95f52bc31188eea95f0b74a5782d7121d52bea578845101621fc292928aa95f0b5c72e890ea95b088c17354ab8d8e1b2447054a98b0240b2a53c4231061452603d91488ee7119c3b954a58afe3062a51c47b062d3366038807719b152866608c92a93f1af435f8bfaa7571b94a174f4d86823d32649cc9327553d3602984711e9910fe21e843e9fdf0d6c82547bf85ea0bb475c41bf837e1efa228c4511fdd3166a0c847f201d312672d86b8988f312462c8175188d527632d85cd043618fa3d1c21d0f453d6e35d8f5aa9374aac7f687909d2f01f474b549997262f141b58bda9ee73dcc748517d88ce45f27eac19503123f547994f7f80ea09847a7446988d23dfc9ac5039a20e15ac81c47c385d6194414681d30f8547762b6836d23ba5102a4bc5370a6a2eb24b9c45b12e611528dbc09b0cce46daa4ad49517be194c57a54958ca2193c56852b1a5622bd43268c24a927518c30854918d9615fc38a4eed9dda0c6a97dc6bd25f549ae29a926aa91f14a463b52258052173487c4d3f8c9e34fa271c4e3244911860668460a68f3d7c18d4f73a68e330279cc0490bd23dca77ac2f51de921563708f39208d1186211846110a9479e2b591e6a7f31b149fc544f83463ff2a11ce5f212d50265b4866b16d54ffe0029132a73f069c4e5539b8ae63b8a90ec64f2439438636590e083db09b40f652258ace4892812c56120494e16362822ea6c706340db513f88ce4d8a7ffc56b1ffd11a6234913ea5b7108420652ab88c65022778c24b1de14aa61509384a42f00ac9cd51ef8cc24b6a8d6c167289d0ff61fe93e8a33719549cf444d81c2113249fc021127d442e370910aa2cb015490b46a58abe1a9222cc3cb08b131fe23e8c7e9e0f3c1c95450f38c924592565c6491595436632e91ee92bf1b344af50b58a6e4aaa77cc649235938be2b090b4974b16045d24e2d808a3be265bc05700fa070c07b8045005209f40ca90091006508c09241938326) (q (ReplayFast.packedGroup 6 0x6448c90750af6169c0cd8137228d012e002800b002e236c35d80011cee20f402c906300961c7480f8fbf0aea244c68e888280b3198400080050016005c46d8e77108a202c29b871d1fba2474a37888280970014005801711b6418c002865d0caa2484730892a802f002c00b800512321494000805900ae487c00282f30f4a161c48e40178016005c02d8057096a1b8428690490a2615ec4c180570002016490f40178002016402b8917002e487c298800105e61e942bd82d501e9005e48b8531000a2464157883d0fce3f82005c00b002d006602b811b1a72034c0254017802e137c0bb8019017602dc02b88ed0a42046c4b6858d0afa352426b8546802f002c05d80b70b22256483a853b02ee0cc2005c17700321574270853f0a6e3d4c3d2884505e6202c2d3819b0a6e002c2ba84d7026e0762005c017001644d4088453f82ee14fc9a244e182ee006427085ab0a7f15ec2bf90750a2614ec29f88e28b5700642ae8709000214dc7a987a5108a0bcc4058957067113862ae80bb016e015c02a85930a6e3d4c422880b268a255c69d41778002016402b82d506020b2a05ccdbb198a080c6f04019800205dc38e8785086a02e400c822509c116661778f5a89c302dc00b810d239d05de0bb8017001604420ecc1a110f505de0ec8177017602dc2c884e10b32237447687db11c51666000805900ae0b5465790f682ef05dc05d80b7285e151c2c99345000216ec1968e1e83b305dc0cd86cf03b2253c2b3852b12da15fc25581f3921648fc6ac41d982ee066c3678e770a6e20ec42287f11016417489e81f3268a07644a941f382ee066c00085371cee2114405905d1086208c41e87e700b6015c4a085670b32144436e896303d643843468968826f034c09b41ed886a00220bbc1ed03e6151c289913d06623d4c41e87e702ee237463b88e282ef3d4c422880b107a1f9c270853f02ee1cc482e85ab20ee1c8a2d5c05900ae01542d547318d86016402b80551282258c9a081eb0b5734a40968c848a7f3d4c41d87991086208c41e87e70d8615fc4a085670c36258c0f584c50d5a1abc36984eb8e1e0ad2198c94f066215fc4b6433191da1b3c4b690770fca397c3fb8715247e4b12153c65f203d07ce1988001017602dc02a942f0b2607cc154813722aa034c8a79343198907ce02b8055199d07b6000805700aa0b5489486e111c2333a0ecc11b09d612c42548940826f016402b80550552317c62688691895034e000805700aa0cb419191550552453c62a82b11951012e02b80550096315200dc3cf1b25000e28d915e8003034c00186fb0002006c30d91aa8037000c28980050dda211440588a30036417448e401b8c36000600d81a703e60764069800100061bec16e851300b2015c1538979130216c436581ed05a61b844ac82e1042208744c4866b21ea20a441588150eaa2084431914d0bea17cc910820309ce04da223c66b21e507b615380d300061bec4c081d912f216c400082dd003602dc054805900aa0bcc15e844710221ea418f831b05121c042eb81cf03d9111e06980030df6260436581f305ba144c02c8e5f0e2a425c2bd86690cd6262480784e112b23b0c4b642a781a6000c28986ed108e1ecc0f986610df60b7400d805900ae0a9c14486991f920c7c17982d30dc2111c7ee8546888f000c00b800b09ae0442153c00101a602dc054805900aa06dc1548c5e84531c2434f41f38002076405c80b70152016402a800b00320a9c0f388a303db06dc62f41d981a6000400186fb0a26001400d861f125a1bb442387b303b2418c9ff8f6083b3034c00186fb0c3e1974000805900aa07840f993ff18be214c7e4400383b2000400d80b70152016c02c8055036e069c0f685370a56000c62f86930d36188c201894f09b63f220f6c01b034e02dc05481b7000201540f641d98002001405b80a900aa06dc89981d903db31b48aa8003040635820ecd07f0a6e454436c91aa8097016402b93551a5d001e61e8ced026208a2001c2a901a50006998886b07f614fc372887f10d62384025801b034e02dc05481b7266221ac02a800107ea319a000c4df0096006c0d380b7015206dc00280bb00b600043b5876d0f7a1ccc90b80031b2636346719359088e3662001c4df01a6001402d8063000600b400382a91ab9001e23183aa8003137c025801b034e02dc05481b7117e034c00281ed03b2001c00081bd22d60aa46af41d9816e02a40db801b034e012c06981d905524cc443583f51ab5076645f80b7015206dc00d81a7009621ac998853b03da137c29f8873005a075c0ec865124fa1f744a38567224507b6998886b00b60fd46c5404b8036069c05b80a9036e22fc44f853f10d6144c069805b00aa1bb442387b3009631a46c994110e621ccc79b876d055235740de81d703da4202025c86b0a26006c29f86ed108a1d5c0d381390a7e1b9443f886b11c200bc1a0886b0a26006c29f933100aa1bb442387b3108a202c0d380b7015206dc45f889f000a012c26f853b22d616ac2d6818308de1c0c2b38fb706360c8443687c504da4e9c3a848bf8a7e1b9443f886b000a006c05b80a900b6016402a81b7034e35b463088bf1ade23646b5802f068245ac26f88e1821a151a46cd33107ea21aa45fd33107f621aa44fc873113e22da451c1a70035227e00d81a710d6) (ReplayFast.packedGroup 6 0x27fa8d1c1a7026a046c5f48c771805395e35d8e5725f9467e3359214a33314eca394f6d8dce3db441e82890eca47f412e518d8aca2f028b7d16f140615b44fb516f8ade15c45e35163963e15c44e24f35834216b2755c2631e6906460c88eaaa2bf0b849f7830ea2ab0b8c170814326ca030a8a0c1df011a09720a3c2e105c6085c0a380c29d87450476151518afe50b2863c4ab218d42e650c82ef15e13b0e76189fe9e6f3cdc85c89d4a29f453c4da82eb13ad453e17682ef155d2ca62948b28a293263c1778a2492eb25d415551478332065428441ab83560cea4dfc56b137d165e3818596a28715a42b58994a28315bc2b689f2967b2cf454d8649153d2cf63268651167944ce89982aaa27b02f41129130a26701ac9fd5131860a0b824dfc569137d2b6e56d8ad70c9a2fe2896c1a31ec144a641b885f104a4a727c3cf8704ad448e1ca8381005143c68788ab50c962b02878c64d0ca62e520ecc1d9157a19345dc50d98cce3efa866c0e123d142e61778aaca1530bd4847c53322c52c6e59285631635420605e8305219941fe8bb8a5aa0eb03dca02506b81be45ea831d2850221414625e8fbaa087199498a4f778b823dda810c94714a940762de83951ced406e2b2857117a93f2629d8fc90a15405e2df931ea01f42b4a144ff195560bbc4e94fc983324afa7ddc6e122613ed60cf938e9f0f47a412c4f83a73e272c4d48f6113253df643985c109193dde2e18d8a9ee716048c04f678b823dca7aac4a10932030a7a3c3a11fb6115a79bc2eb05da26ca78bc5670ad22f12610cf6718413c36327864917c13bf629b86e7108e1ecc422880b107a1d940d3856b05da3c342d68f6d0636119406c818504ca216c3a3808502b13bb632791429db3009c00981e69d8715c45e14e9fa8560722701d0290595163e29d84b51bf2163c7014e9785aa4dc498682cc9d2b0b546984e7da6e250fc0f34e7980160b4273bc86d206539b624d84a3018523a65f388e89cd70c2c18680c29cc3198412e489f8026227a72ad35f05c5362e0878d8a8b7739542dd8bb88f7b1ef41714e5785da50da4fed3db231627f272ac5bb0c962e4271ac6c30abe15fc7664e2d860246645ee4e17a7fa5184703c11f123938163298e6a9b33159473d4d8b820e00a26b7c4a9286135b618083389ad715bc2b08a109abf0b8c9af82d29abb0bcc17f47d384ca1f4a6adc0f705a134de99d80429a6b0c240614d2f834616043f74d29897623ba684c0f902211176208845c91a70bcc4694d05915a0b82681c66926c133ce1758f5899c7042481f81450e65332e8bb8aba997b0bbc8ef4caf8ae610d2655c64f1eb13256324923c974b15fc5d24c93813615dc0b744e58afe1392642c57f1de91c8e3918fe898c3465c1694c3d8d7a42e24c4c26b10a1260e0e9920892f31c7c4bc49818ad63d6a4bcc57503d925d621c8ebe92db204441290f492d312d447749638a6e2eea4afd3b11cd925662b5856913b9255e05780bf035d254e098812d1aee081c6b04947928e253e4a78423084233fa4a7ce05085a340a4a3cd051c2e10a47034941989a35da49fd337100524b600282d292571adca494927846628a23bfc1d31bee0a3440d877f1c9500060008e96924300048a4491d8002528248cc0011925245e0009224922700047164909800242a2482c00128a52406000908e91fb0004a1e48f98002467a479c00119e523be000901a91db0004a2f48e380023c5a470c00124b923760008fb491b70004a0348d980023d1a45fc00120a11d8600087609177000480b48b780024632459c0011f0d09e60008278915f000471a455980021562246c001091922b60008fba820b000408248a98002468a453c0011a110dee000837a91470004878489f800224fa44dc00120d5220e0008f7c90ff00047f8487b80023a5243ac0011db121ce0008e7890df000473e40c38002030a014c001005121b60008e5490d7207c369486985da067c19047dd9f0629823ded35f059d1dae176943a8e67034c8074731a7c6272c1778aa28e473a6c308460f8ca24f922ddc64f0c922e522d5c1cf2299163615d93808a7f487481041378a6204da270c1eb1dd90cc64a48a5e855f10148cd41d98ca2192456041cb880a115a0bbc6670136096a09bd21d2085045e11182e081ff2e8c0e58bba81eb1ae4069c0010c1d02ee1b68b46816f1484a4b40a99dfa16b202dc18702b606ba02cc2b904f5015e1be879c80ab0ca4628404b8002042499c400b81ee0492002c0ff02490006000800b05b60014005811727c2002c08b800100161c6c86e9344802f0d041b9400b80164cc400588bb002e12241fd8059009602dc054805700aa14dc66791470dce06c4422810d10163a14454405980020b5405d86e90a6e211440588af0abe4e8c2d2886f1159012e36091290175005e00580170096034c02d8055080603d402c88a881eb0d841c483831166229c327853701ea32f445b85b123c103d629b8001115a397441e883b10261fc42ee81cf26e204dc44d40d3802e144c025800b01a614ec4568e5d108a202c07a4137915a257c45740f5821a4a2c43a40d3801622a4025800b00b102ee364889a80b31f6c457404b801622ea00cc7090679005e998800b801646ac005804b122e14c4002801711b6159c2a68e57108a202c002805700aa)))) (q (q (ReplayFast.packedGroup 6 0xf3c70844a9895225948115035917643e280dd20b0dd1404e2b4855f17a93ef680d89f493fb1c0c4fe918d13d93b2676485710ac626c2764c9ab0aca2b22733c99b0ac2265a6b5c9cf0aca2d92316c8131e564104969862c8e9735ac5f7856513fd11b67fa90f5068611b488f434f8e960e3410a8899038601f4024834f115d3966299932b1d92396258dce6716350f1e1e384549f07204c3f385d50d5a131a28cc5190a7d3c8e25490129e3f01f403c825a965715bc5954eab8b66420c9b4914c93fb192c4fe40bb86d202ea69ccb550c562d62631cfbd11064ef40614b3da56629fa595c56113a52c1e1e38402953f1a6ca28825c95230864520c2e727de10e21bdc37b284128963248f58805f14dc01749c7833e0bd479149bb871224124afc6e5254d02c60f092a6805f00bc0588a41160e1bb441e88470fce1ecc4af8a9f051a21a44dd89c692bf00bc0588b070dda21143ab86e505ba28944e3919f05e60aac78f82e303be257c6844a25805e02c4376883d0fce26ee0868b2b18ee2ce2058ca91016226ec512802f0d921b9c42387b3215e3d848d789b6952302c44dd8a25005e1b2437388470f664a8454882f3107a1d94a3489a09523467c18c89a1051a26da512c02f016226ec95086c90dce20f43b286e505ba0aac75f813b13b242bc2b581529377289405886c9005e1b9416e82ab03be26ec08880f905c60bcc8cf8a031e1e2852512c02f0d921b9c41e87e713762dac63b8b7c937700bc36486e701621b9416e82ab1e3e21143ab895f844e198485781b3027236147558d668163002437282dd225602c44af898f834e46a24afc6e505ba00bc05886c90dce2114405883d10261c04381810d0556073c9d3895f1e1e175c60b495f908a202c41e87e7005e1ab426293a681631b24017810d16d63c3c5be402f93761bb442387b3016200bc4af898f144a0a347b0886926992896058802f12be26ec548898f0dda21143ab89a5033e04e430f80611525263e9b08a250c9a263a548c6ed108e1ecc59e8a9118c60a3446388691389318e9b0921f24992a469b0898e937702c4017895f13764ca4548864d278900be631895f01621b9416e81b3005e067c9a6498fa78a263a631c0b10dca0b744af89bb03660684017495f8dca33344af4385806e12741c2495f81621b9416e810d12be192481a495f8dda20f43f3895f164e523c59a4a2783c2212a118c5bd111902c611891af22c206cc1188d390dca0b74058912b0d921b9c42387b31f06289c03081a71b0a319475d82aa944f1b2437388470f664fac873898c84631b9416e80b122c234e4895823093af07ac87042318d921b9c421877d107a1b9416e81b3144e45ac2a68d850c26068436489a71396273c4eb864d00c207aca448c630462082a8b5c6e505ba45ac36486e7107a289c0d988451016468c32682ef2789468e55181a100c236149958c65154a3aec425516b8d921b9c41e883b1cbe3cac4d3864d0c264e02513c6bb13224d54513516181621b9401b8d398c3e02c69e880b122d646d479b86e505ba0aac69c804522c234348fd519f85da50e28b5d3d101621b9416e81b3236a00be6c28661044e0aac0ef8ebb18ca3c7c6b38eab0a8e153408884df07ea0fb41fd80f91afa35fc6c18d43005e0d048b582051ae93aae26b84d90e1a3e8c6be86991b0600bc6ba83d9040a3aaa78fcf1f04f60b8269cc6c90dca1b9c422875705ba06cc8da8a4f055649ac5a6861b170237bc0f58d66816300249e893d9021a1b94953810903b6040c05885771f460e6610a8559113102c608486e505ba20e495381db0096040c36486e7108a1d5c41e87e7016212ec477839918ee467c60a4399a33e2fda058c1030dca151c0938d3925ce02c41cc91a2a7b34f4436486e7107a1f9c0868b6718ee2de29ebd3b122994f4637286c90dce20f4409931322994f162b5924ca74f069c82e8bf2a7472d542038b64a7034a744eb5369839e0d842da536385da0bac4d6536185da0bac4d253558c9a4f22425c84b071e3dda9a9c55f13e146be17691aea69b069c4dd5345a5fa0562482c107021e2412459c0c11165051e00e81469ecf16f47b34ce39072338a9a1c2a1281d4ce6075936299b301cc66c53378d76527a998c55f2919404e2b390129aaf355c31f431d8ad60c721a9c6d906a5435e32790d69acb157c6b24c638ace318a8bec26722f922ce05a88b2a57b1adc95e4459819a11628b5c3d322d53f3e0bc8fce8e8305fc3a052538cb64f42291c52324a51c86137872083e306040f84f0985ca4da26edc2051bb5241639689048b6b05dc7848fe286c70d8c2da85d4a5fb42bc32491b5a5fa067c8da52fd834e2752292d2fd0a4a4c52994c9bb05de2a4298acaa905de27428d1d1a3165d2dd64ec8b752623160483452fd85d60bb429289aea5db2a9c17789cea5774aec4e682ef15494aee17582ed13554a869508ab105de2762950c2eb05da26da495c6b5125549f6300850897973ab4023839e87731b741dc84b50a763f2a058d2e70ada2c7c08d8bca802b029c05881b70029497641c810712d148f641c88a6a463157c2b58a10a44b48942b785611385489659285651381487e2b589a4a42b3b4c26e51fd896a349a769c4b71b1526664cc8ed313353a2e74593c4a3db0bac8e551bb8e064ca28d5cad705de) (ReplayFast.packedGroup 6 0x134421a901f1f46106c3498cad0c122e3c1df81cd1906069419d848105be04fc6fd8cfb04c63acc0f7443d8c4a172438e939b004e137435c855d0d82181c3028cad09121a6c7278c57034a466c793833b05e610f44758a7c887b2b3c373883b0fe23d643d2914913320bbc7c9433f86920b6c05b834905b6114441c8db90c4a3b4c083833f23de152c26e810f1e5e4584656433f86920b6c22888391b7218942f78ed305aa041c09383110a9613743ce810f1b16028c8b090bd11e60cfc656835f0d72162c34d8c57087a181c79380c5034a37ac8ab81bd00d21dc43bb87530eda1f143c98dfd1bae35126fec1d7053232426ebc86120760f3ca2d8c549b7319742f685c11b1536be52a8a2914c6264c2b882ef1eb101a603481ef04c637fa65dc1d31c090d2601c8348988f2f741808c45a6be0b2a1a4c3490555154632a86770e450d261a484510e3a10d426d845106921c749cd8435197e3114087810709a2311c2a88839235e32ec30986e29977189468687d88aa3152c08780b70aa2184c6d78c5b9d36422c7d045519f1a1542623c71d188e10d2624c8e30c49311622883490e3a4e6c65f84350c3218746229383188e3b641e18c490dfa32b40878e99174a343469d8e551d5e1052624c4d70869311e15087d5108203743d1428384f60a0c9ab4c459e021b6c26b84cd0d723a74a2b85bf1cf9233e6dc8c7a8aa339e43124349855611441a48c490bd21c749cd8613197e375a09fcc5b18aa32ec6228cb1198a233c6238c6d0aa203cc09f4dd788a2152c08380b71b5e0f1405f8eaf024a333a6d7c58b195a36ba624c3490c4a312476c84510e3a4e6c65f841b021e3e340f38d0d1bae0cf487e8ebe9baf071400f82a50d261a2480f84d11d3a18148b88d04997f1c7434d8c571e4e0cf21a4c6190e3a31242288cbf0dfa187435a8ed928920f0c087839b0146343426e8e990836375c6568ba50691375e34d8c571e4e17fa65fcc4908a21bc465f861d021e079a1a4c3490d12445442085fe86930d247058b94997f133474e4c4985563124640c2a10cc21f54698818b036203ac90d4c4983be076c22882a121a61f54698886d031619840d880eb12cb42f465c48cf996231142168cbe826337340988d2285670acc4b2460b8c1632041ed8dd68c170f741eb8c7c88a300e4228860b26e231247a582ab05b637f44674f4b9892182c19682aa9893182c9b8845105560b6c6248dfd8cee1b8c3128dad8b7e36dca054c4988a2182ca3082ab0e3a312419d82db0a9243ec9b88c79034a20e421a865519723ebc13e90fb0a92157479791ef060a28bc7aa8ec5281634ac4304c4988a2182ca3082ab05b643ec2a493710e3a31e421a855d0d360c8c17180f903260444023940b0c4a466c74d8cad174a02e48c6460b88a236b430582d505b60cb44678677267e061c62448cf8e3a10d432a8cb901d637f421e8fa10c49182e6d6871d08a21954a308045022200947d6833705e6062c7938cb90cee4cbc3058545119e3d2c6564fad85423eb27d7c7d926ae18927d6d461008a079c088861d0c26178407c928517ba1b8a72acfad1f5e17340f34dfd8caa19dc8cd843d1971370668686d49b73371c1e98dca8b1b163472a48cfa4ca233a6d7cba51c3d1b5631f864100fe034a2ffc2db0e360cf2228c0390bfe518422886d50556419488646d588a217fca3093710e3a1b5416d854921f6498c07c8111007e31e46d4833b034a0b7c676898d145a15bc5174da9853a0c8c11282e098f33d7482f833a834b06948ae8c79040a36ba0d2cdc1034a36a26dbc04720c536ce63c8db907a636da664ccc904060f646d94a2f946e28bc8598a2c98a7011c1ce46d58bfe0aaa228c5ff0e3a114415583250f0a0b8c07c8c5288a317fc8f790d305421f549b7936b05b61574797803f0a9243ec8a281110c1603ec85e911510f611446568ba5231a36ec6fe8207198917fe01d8dad0bfe1b5488681c320cb45ac1124b8f9d5e0efa5c6ceaf22d619fa36ac5ff0daa197489946d59b5a15142ff86d50e3a478c19b818b1e4e407c65c855d21f60114a30811114ea079c3058cad0c263c746f6918c8dab0b6c83245ffa3c636b40f081df0cc21b54312901f171a45142ff85f920c52e360758f271d5e12940c3933f10911b5633081df03c215148f18dad0e3a0b6c30c8f01066e3c740c5901f0222009407c83c3073a3c9c8a28cad26924454173847f10921b547788947171a146c5c746d59bda1b5453051e39b5a0a8419683292686439c1659065008a51840f386130bc21b8c83150658c3a44ca624c6250dc617846244dfba75a37ea6efc05f23c536b615490e70faa44cc30e9064887b10f46d64c839bbe320a8d7c0451d3a1ae448985c103cd463652c8a572166298a6efcdd907b2377a88fd11f1b0529d62f48a74919f37b44674deba31a320a6f4cc831bba0f4c6ef4c8b9bd637a41e78c8a94eb29d41ce51a9804a004c08851a3a4c6011c684518d9bb20f3c6ee516b815a02f40d850a5848a429273cc6df059a0c2436f8e78a2c318141358ea328c51b5651c8a5914b61b5452a48cf919e296284ac3c51959383e65f8c91212a331a249ce0f22c2124c64e4e09823629f24b2c9651c1145a62b78561142d45868b483cb192d447e1ec8d7ca1cf0aac02281b89c2318341684965993e)) (q (ReplayFast.packedGroup 6 0x4fc14e82a51072030c38e843d0672061c171443d837204fc150829d054a20e40618fd50652333c26b832f8d26407a0dec4d703790c960dc82a50d2a01a462b880310a63e949998508837304fc38e806903721534155804509ae49740ded04f0c4906e638e813f066e0cf40c581b1014e3abc8b58069037a4dc4a1f86e1064a06e408f82c5096a4ecc489835921d90c9637082d10382446448e41bd8e3a04fc19b833d031606c40538eaf1c9a45ac43f80690556200c0de886f277217a4221843d09fe0cbc192860b040a32741eb8c9689ff14d4810443d9bda10f2221c84d1d4a142221ed08d204106f609f871d067a3abc72681bc865f251c29b8b96864b0c9419783db07ba37ca197cc8f07ae3232192cdfb192106f638e8337067a062c0de86610caa25d20dec2ab008a01a465c86250bf21b7492e9062827f04fc98d813f05b600dc034813f05b606f4191883905420c92196c00905c6058c21a43258212189447681f70c0d06f609f81bd05b600da118c71d12f106f609f81bd05b604342a641bd827e0b6c1188625037a1c74192833b05c600240af8784864b0b6c1188625037a04fc1928601228a0022192c2db0e3a18940de8069027e00243c291450eee1a0a118c23105b63e8c312869123360aa409f8f2f062f0974004423185b60b540348475062e189436e84150a1e00947e541f18d7a32ea09fc2a903e204fc191832f10720b6c16a80690462518421e86631fb2153430982a10d120cb4192844321120b8221ec13f00d20b6c41c832f03e208c4762940b28c20a846d4432d8c261a4c19285ec846308c430241f1827e0b6c344869b0646189403486dd0bde0cbc196883905aa0c4444688eb2736153492a946128ba229c35b88f90c2200fc27f850308ae1014a1281f10f26455c101915283e310f46418cc903e238ac1ec8e26911b3d744be888d28c123ae09f82db0d26407c3128069107223aa49fc5fb1a3d23ae4198578914f1b7475a8d269067041c3f8c10f12d11e4e52b8a631dba296a3bbcdd5097a3ca42844771893222b23b6cebf210210e2360c5c50c0d1a0e38589648c0f1e0c694802887270e8488d8fa0827f0aa409f437f8b8a22320dec6550cee32e209fc13f037a212ca30871d0cc61c3416d884b0a9a20e416a80690c260c942f6837f052e0e4c22480290d3e03dc2848dd51e7a063419d43258d6e1acc2e08f67127e349a14bc65f203e1124a00869e837b1c740de41d7804a0e720dec29706763dbc16d81bd0a9a0b54a3081d7027e20e403486250dba197c1818305257e3d5495e927d0d3d06f6930813f90720b6c03481bd0a9a3dd4087813f020e1a0a0dec71d0c0e3abc72691ad05aa3cc48b5832505b60c440de925528c23b140eb81a50d82410ca05822519da28b4515923514511b060d28d2b1962342c4308e331c4e35046fa8dd9009a01c4136818105623c9451c8a3b1486202451f41bd8e3a20e403484b5020e043c36088bb037a137438585ec8d83043c083806910720b6c341c9690c49181e16d86830a9a043c0838069096a20e4303468386760b54341946103ae0b6c92a8ec51ede01a43608f670ea719742f646c1834a34ac6a08cb1025a363a341c10f020e01a425a883905b6181e47786058c4a413c26d813e80d300e4034443d9a8e41bc62a434999a21a0c67241f7822e0022034c1f700d210f41a444518aea15dc1cb443d8c3a0e6e909810d072d0d260348349021a01a401b81f70e3a3b8c1cb434983ee01a42ba8577006e0e5a0fbc71d03ee10d40348785001107de03485750a8a07dc034833f8c3a00da0fbc33f03ee01a42bb85750e161c74081810902d2344419e87d504ee0a94344869b1db234340f384bf0daa007c74e841b069218141e143498b1632b42438ba51f9a34ea19fc2a903ef0aaca3c862526e201a42ba926502da058c8f7800923de15dc2ba855d03ee0c8c17141f78fb209ec0d28d2b10c228ba034c03900d1075e63c916b03ed06ee62b883280d30d24154806881474e6c1cd406986920b6c05b81bb08a2041c41c8069072a0e040eb802880d306ec0348451020e1c741a4883905b618940519261086a4dac80f810f09a613648788693114e36bc30381a483770d2416d80b703750a5e19282968377114441c813f00d2028c80f869308a20d2416d82d524c24dac38e843521e236bc2a581ba852f0cec87e82e284bf498c89e8438837713740d2827b05ce44c472d40a388a201a41a482db021e1894083883909ae134405190bd23de377c8a2413f837636e2051c5730c4a162c5d28dbb198a043c26880a311e642f468986b91c92031c30386051bc23904101872080d30d2416d80b7027e114426c813f0e3a11440eb806909b61e120ebc71d27363e740dec4db209d01a609f8451020e20e48918451069220e4769871d273604fc87282d5020e049c16d83110c4a17bc19f84352742407c7d180290d261a041a68ead1b66181c0d28de9037a01a43b887530eda1e4c7078cfb03ae33b4112825f04fa0a5c69681f11be10cfe22884db027f0d2416d80b7069204fc16d854a83df382452141cda1fa4cfa09fc34905b60cfc0dd862508a2004438e813f23de1e146ef84d1217a45120ddc65d0b8617b209fc33f0022114438e939b01460d2401381bb05aa041c09382db062218942f785c9087a) (q (ReplayFast.packedGroup 6 0xaaca3082c32345329e85692d0994b14c472b42c3808e36b4684935c85830b0408781071c9e1d4a160ce33071200f441c82ab1952136c26984d9253e0b04161904f0d323922161ce33070220e465482ab09a64a7c16182c10712364426c84db007a4dc482786850d321a5c0d9853727d632946534e4f907222ea724c537034938ce3728daf254d38ae32786511529389e3278651145538962bf90689c431b0c7a98f5b107a38448ef864f1455385e290928a9c2328cc3298a689c1f186c0344e09886a134407a4e039d5a375a676c68719591e5e03c81a50f2d33062fd8cc08f2f33b43cb4dff8bbe36da390d3eb0e4116868a192470b42074c7644dfda1f217346c54dfb8222439c07d88c09beb196c069807d0ee1007e00f80210b9d37ce29b92ac9be3295c4c98a592752298a6f6c3a122361902536c9a314da021451b4deb85da479a391c5c50e4537a65ef8c19080e30926efc2eb047a3b7c9594247848e115a4b6c96d2299376693189991cb5375e74e8fde98c719846314b29965249326e0d1e526cd2ca65948f5a9b7326744cb8137132936ce4099098889f1984056829b04fa3e1c12c844f0d3d28d60e98662934328d49e489a09b5f187c0344da99bde0aaa435c5b3253621aa08ec36d023935de15581db1b150cee573808517a10a0613a81fd05020cea6b5cac90a7e2b526a5ce670aca15bc537497580d6370219dd16b067516862d08975248d351e2bb91b69a8b041c1dc4d3b8ad6288a696c21d148134a614491d48e5f1cbc8a64d13944215c45f140ff8e3603fa351c4070d45342ea308b8e99f7086c3b84ce58a562fea664d1a91d8a0f0c6564b2b90722caa663c63f0c82172c20a4cbf805223e407b850a82c340fc0b0944c9977494c01f944c93fb45bc6d8883d107e27f2016c02d281932a61c08d8a994f368c663812d1a9532966ce8d951ae235dca018c6c988b31141714c9d91ba18fa1b3c36706d627ca648c107021e00a47569214903b207441b46a98d52198a647c5b10be93236646856f0aca2b52583cb0708a92fa62558be896531b143648b28991b26b42b089b088bb20e40878d8b0cb211721a5d3890b060d2a641c653231532060d3885698f34884335929b10bd315663b84c906da2f624b1c53912c530ee8368bd29093193c3288aa48d271a4c4248ab2971f498c4cc84389657041c0878a759da603d2390cc6d1aee368c6b88d951b1e30ec1e78720845308a422a48498d26212242bc1a113b51d3e5a98b190f7e27aa00dc74f10ae0f6400d4a3b8cbe1274517c38326f5266605e822527dd25f65df8b97080e2ed24bad209202525967d58437128306541714193a526064c21b491d89b2182a475c3a11f1218f246dcb8b05da288a1a4c34922ae08cc4a048a79b1e36741ec8c6c911b194c4f9460ba352314a1e6c88d079a182a446ce25194a0f5471343cd87b60f34653487597aa48245e9468398ca1a0c6be4853818246ca426cc010cd62ffa1afc6b50d660d7a424c2ed13711f563ea864f0ca22b12307c60f1722194c55e4771a79e095a38dc71b0ee22fea3eacad70ca62f0a3c9d16917ea15945024777965635aa3b8c36706d62f7a38dc36906d62f22360d36325d91a4e17782eb13b51a0e1e78d7e8cc71af48df445d86fa11747df4645a23e319231bcfab1ef20b8a305cca9079e38a2302caf905de288a301c48308f619122ffce03066917e69ef891889ff10447e3444388fa190221ec52b17fd0e3e50082ef15b10cfe0a1833d860a0b8a14ec50b07da1442034c03900d106e6135850c827f13c4168406980d204fc0dc871d0f0a05a43ea41bd8556076c02541b980d20cfc0dc813f0e3a01a419e800902d210d20dcc5ff10723b64034804b038a042468686890d2618fc0044069837a06e409f82a70c3201a415087d5109203743d18c8080d301a430e871b1e2644ca14bc57f204906f60dc813f00d20a5c9b8943f053a078438e90d32736189437081bd09fd0cbe7dc86c0853b01a414b943f26e206e409f86e10bf212d40838e9d235e0e3c0f342978372197c38e832f10720a7414b813f067a10f41d08443066e062c46d87710d3d110e25080dd08ad10f6034813f03720cbc38e833d0886153479882ab008a0cdc36e843d1d22418a197c32f054206e414e844324de17fc022869b074229d422b45ff827e0aaa197c13f054220e403486dd088617fa14ec443037204fc034871d053a0cf419b832f087b197c38e8dd51e7d0a962f48624853b04fc22188390556180c3598069054a1c742a6829d1d060ce48a3887508fa10f2301c13f088620e415080690bff0aac899886f235e1ae407b854d1ecd110e93081b8837b418c8738e10837306e409f80690c3a1c7478981bd054244ca0dec13f0372186403486d90bfe45ac38e833703163abc43f861d197e3c4c38e8337055644cc0228c810cc2451412c906305be18da0dcc13f00d206e415081bd26e250fc37084430bf3153487391331ece418a27fc54d1c2d110e37084b521f23a747cd432f9e623882192c6dd11e6184214ec54d21ce14220dec1b9037a15e419741bd864a06e403482a110721c7409f84b5053a02fc1558045020e200c92e91af0d6606f41dd8d8b08723b020dec1bd087a121c28484d70c0510f605f84850872421c6a141bd88fa06f4284429d8372) (ReplayFast.packedGroup 6 0x2bce1b684c90d56420a572c13716d5299609b86c093fb257c37281e313fa12d4083810f107231224fec115126206cc381870103c61b9405d8397232215348ed8d8f0342273a4f6c83b1cbe20f4795851f0b0239ec7a28ecb218a0bcc7fc8ff48a331b1c28c44c786da131a498caf315ca27f44f6895f1ea63d6441e883b12624a247958e5f253a041c0878fbd14ca22de33088f3116e1dc2579c11515ca27f47a98f59108e49148a187b3197615ac90789aa94cb1b0c5798565251229947644af38d8627dc4ca87a7135527f6572811503c6191c37f864913fa2b3c97e8b5f13ee1b0c29b8f6c93fb194437f89ed12be2b944fe88391976041c08780d320d243e42c08ac693fb2b9408a89cd1ea63d6442386510f662bcc4d549ed95ca27b44fe8649178e1b0c7878bd693db2b9459589ed1eb215942b78bc093db2cac57289ed1b623d62595c1e30ca232ec3ea8d570d862ca63ed8d6a95e7402c9038c2a95cb15a46554a738c36284a4fec6c313f928b62b881d0945732ec95d495f822a257a4d2c5331a7d268632a80bd04fa32724c6c369173d223644689b2836b07840da494b8b9a3482447c56926a51f1601290508da71724a3e44ff8b9613fa02bc4b700ad1aa62b0894a8bef12d47e445d585da40e22d0c51b1add163e8cc858e8a470c447da44e38a52138a264c56d21ad12ce26484b30c9e13ae2bf8ac889931944259c57f18750d9e2ea836906ce27b206bc0d71e9911660698145207d10ae29b82b4871f506462c841486cb45143348c9486970da429142b1a526164a08ac115056247bc3348e6305e646b49b742b185421c74330869f056251448f742b5a74a47dc71a42b1a3de05b49b542818c36286211cc1a102b107463548f5a822b4dc4034861b0229053e1b685dc822b04540f1814f021a4ebc31b91431b5a1aec7a98e21107a20ec8a48f2b1cbe0744177899d133e14dc904929d0472268438e8281086a135c4cd8cf519a20ac4a4841d1931a41a42bf8a30829f045436181e30dca3d4c41e881300d220e4083810d029e07441a582b50f4e37dc47381d306c239bc6fc85af0d5a1b8c91b92150b4229048a88cbd044623dc50a42b58c6e01a40868f53108a202c41d8e5f107a3cac15a89b520d2385c2bd8ae31bf214ec1f38508856b1b943fa929d06c237e437182b516560d161118a40856b26dc70b8ae4829f1b94086810f0c6e0f247a9883d10261b0c0f1870b0e12157415a84db09a2135c52083451eb2053c6fb8cbd03a6284c737857f0d5a23da0a7c14f136a3894575414f9ea620ec72f883d1e561fd494e814f134a389454c414f9ea62114405883b1cbe210c411883d0ff21b940f5942727f219a433886730746014c1a0836515da26dc4688537029e45da1b2c0d301ea18f40ea86e2869707447a988431046491c7ac834b05de28644e289d70d1a286a1a5ca9b15e2275c3468af2856b0f247a986c303c61b94384855d0aea290431b84db09ae0d147ac8df10a6e15fc73d906911ee286435686af09660ad21a2c10f159e088c70480d31b161b8c1da911103ab31fc28441d18d1a2b3a0a7c14f1c6a417463883aa822b1b0c08a853703c607546d68f53107a20e435d8345279207446dc4345945614fc51641d583c636b47a9883d10721aec29b8a33279207444ce41158a6e1b0c03483c9022a20e40e8c2ab001201a438e8655065a0c8c6f04115a8c207ec31b93af0a6e47ac7a988451016210c411883d1026078c1a2842b0faa2ca4539838f0b6237dc904834b1a1e2a5c56288c303aa07440d086d306ca16b4a1a867309220452215d1eb1ea62114405883b0f32210c411883d0fce078c262921d09921ab4357842b1cde074c6878a9509d62b32215d1eb03c6194471585d31a1e2b3436981eb19d6346c0d08673270a11642d64345868a1f544ff91ab27890d168f58f53107a1f9c26290b309921ab4357834508562ca485c82b59ea62114405834b10761e644218823107a1aec6ff93c91122223c4e286d303d619cc2fb82b507561c3c3e2902d27323b326ffcf5310761e644218823136613ac54d442b9ea62114405883b0f32210c411842b13e62f6c58f84eb83d61b4c27590688857194c2158f35136537c650882ef15d13786179830506063c6473692c89b5b389c7084a7394e61fd478b4a739026415484c85dd14e6074c56c4d578a621f52684c11f11813326334934e872b4f4ca059017072927f635d86e913fa3d6a654c6b7118124163368bdd215a24121c0c4b507023eec1cac39520693226180866d19123112482d197059522de10c8e7688f3164c23c84850d3d212e11181048e5b039412e46dd843a355a160c6dd116d078e3728ccd0c260b0439686e5055636bc4af8ca7120a212c30f854d03c60bcc185830d05760af46aa8f55007246a46ff94211ece0f0c6568ba483c70b8c68481e30d66170a482c2c11b5e257c3728ca90c3e144c48286130556329c76290fb28421b847b382bb0b8532a61608daf12be1b9415589051952508430f854d00721acc3098ca70af2170c3c28fa305761a647b381a5199237c2654c2c1120a187c76249058cca1cb40878905195208643b84d619b7637846d08cc504064faa630cd611ae2080c63645c398c20b8a161c5c10b86012a160c2c10dca3332160ce3305820b0ca058d0a8587)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22de335896c913f194451a4731864245f474740d78dca035c01785d10b2f29041b2c2dd2799084e10e915e841701a424e91450cf2434c10e85972015067633382a1093a0d9206bc20b033a035c034849d228a19a430d8e6305e62e349b7420b833a035c5c7926128c1067603480d7093a084c10580d70cb21c747df80690c361c0c3808f530e6238947a9883d0fce035c10586590e3a3efc380870300d2127430d873105de067442188230ba22bac51881eb284e29049e682230cd207ec65c81cd064641a40d0870f1ad11cc641e88130e6215fc47b86ad0956175c4d681d3132d1cc64d8899b1bee284a2d4d3a5199243aa2cbc29f115912ce2b5925884173d4c41e80d7054e01a42ae849d23be3d6430d820b0427451433492b484173d4c41e87e701ae0a9c2b9819d00d2127432c820b135a389456a420b8fb61c747a9884310461df441e87e715d628c40f594270cd21a7c14482090ba64ae20ceca97291e2a6206bc4b301ae00bc10f81cf0d863d4c41d8e5f033a234c737419d843e035c01784b312be398c33493510e023d4c421877d043e174439880d7005e12cc4af8e631aaa11cc11381cf0b0a06741098a4711e223d457e8b5d03d619cc1048f430415084e0d19346833b05f44e640d78b2e087c0e7819d0e02482438185d100d20f2425981df03b61cc43618f531cde20f442285af0d5a16cc409880b127224dc5908be10bba181c5e782ff2522160428f82fb05fa16942d380d70425165e259821f039e067438086c31ea62774737419d843e073c0ce81d10aba1a3444f419d862212cc11385d1043e073c39886ff0c92165c53586c3126e24d459089f71c1e1ba47868843108a07ac2d8877d1046202c2fa8209041619a4338867301a245147a084890b0a06742d445978c8e12cc15090d300d2087c0ef85371bc206d2259c5d1043e073c39884b3257622dc0e889bf0b2e491245bc5d10e6224c244fc21f039e448494444b38ba2383c398889f0966087c0e78f5924123ef2259c7310ca226ac2599068913f087c0e7870124122332398c89f116e1cc24eec83b1cbe234a398c89f043e073c32792091ea620f440985dd06d215a40e8914f0c361cc24d7c581140d234e32d900b043a234a44fc9af113e0a84330821f0e3a01a432781cf0d863d4c904872b107616cc72f842b8c3610ac60d45ad8a6e16b24e3cde1201526be4d7876d8eda087a4d7c21f279629024afc1df05e606d2498d2bb0ca2212471589c71355233656682ef13e922de017889f843e073c361872b0b5e223610e903f071e4fbc9c847f1a79a29021b7c9492846204210fc1e3022a087c1a58b5b13e60bb40d18f53268e20f4179876528d10d2e1b7811503c6087c1a587030d861ba43f882ed141239ec50847f18d861ba45b88e7b16f10dbe0f1821f248e3d641a5864b0ca6045410f81e30dfe1fc432387010d860dbc29b91b5220a3db4179900b14351fc65b886c70a3e16048da902c86df1bfc10f81e3111a34bc570434b86960dbc44f88b703c6087c92381071eb20bb441c8a1b1ea61fc441e883b25c6286245bc89f0696087c0f18ec31eb20bb41b3489f86de0d2c10f81e30e02191c37f864b159e286c7a9883d108e1d943d9819f0bef21a4694815886df087c08a81e306de257c44f90f9248e17dc292489f822a078c10f8ec31976149679b8f5886df0dbc25a895f21ee14942fbc10f020e37d2292c4b521ee172c4668dfc86df194c10f81e3197640343ea436793fe1f6c508434b822a078c10f91b50a6e3d4c422880b20ba2de210fc11512621c0c10f834b06ce0bb44f78f531cf627c21b3c9cd26222d5a1a5c931022a087c41c8a2b0e020d2c17689f71ea620f441d8f2b1cbe4a744fa8833043e24c408a870114560d2c17689f71ea620f4795883b1cbe4a744fa88130b66078c1b3861b13b90d2e41c8b5f1ea620f441d8f2b1cbe4a745ae834b10662d521a5c6c321060dac30d8b44843f04544af89310bee087c1a58107021e26bc292883909820bb438187010d863d4c41e883b1e56397c44f83c913be420c94e836f13da22dc50549df8a6e1b0c50690af2951227e4af89311ea620ec72f883d1e56204c08a85f7043e0d2c083810f135e149441c82ed0e0219843b8821914ca00a4850929d113e279a292c2ed05d61c0c29249af9262087c17682eb0bee1c0c65d8525935e397473d89b0869724c44ef821f822a257c49885f713fa2dd410f84c106960f242928839021e041c38187010d863d4c841883d10760dbc7958e5f253a27b445b8b728a4b1c0c9508525262a39742d991e106de27b21a5c8391262257c10f810f020e17dc372811503c627f41a586610ee208647698c4886974a84398834b262927f649885f70e06045465d93151cba39ec7f845f792be0aac4fe84b5020e043c41c88e3194e2b9437085f695cb257c37289fd1072041c08784b511c6078c3124a65a15e39644f449fd926227f44efc2ed0e0204545328cbb13be2b945798f53107a20ec7958e5f253a186c5004ae5826e280a4efcae50b662bcc4ef8539245d2b965018e3b13d127f64af86e1055627f4572810710721fc465385f78b863dbc2fb4ae593fa24c438081150a6e29943768cbb107a20ec5728f2b243a397c94e861b16d1087e498811514ca32ec520821115ca2bcc9d1821f1ea5) (ReplayFast.packedGroup 6 0x614522846501b2216c3a3865321950cd605e8625017a298c52e8f53107a204c18f93d714c1065e05e8a63032e184c52e842b005e0c7e9e687d8832f02f45318a390d9207f431285130dce211c3d98037032e264a189cd891f420e842f88d7e84db298430980bd03fa144c5318a5f0d8a1b9c41d8e5f1086208c41e85b711422294618866b21c24dfc01b8d89212e17cc0c289930d0e1a24179826d08de360c6ba833501b229143a3831327b502f605e8a5928aa295c2958cf514b507f66c2853714c5065e7fe8069148902f605e85211b0902f626f83491b120c7c1cd861914be0f142c985951afe02f40cb85f1148e07f46b3439b86920c7c6c4848108fa35fc30c8a5f0be219ac6b38a61215a3f4a1a4c349090a0c7a1a4c6690dea137c45088a5063e1a1c34486190d02360c6ba8a5f2116036423c85951afe02f40b881971af60cd41d48a4704ca291451c939710b50c7e2c08d8684ab2c7c17a8b5a83f7188c00341a5851a377a003c06905ba186441c82a9000d04be6c78d95079e31b2003c12f021a00e403482dd0df6001c097806905ba512462b8348800f01a4097800705ba30e40878c4b289251ea097c00700d20b7461c812f242600e41cb8545034a315c7d18163086d06960348c4b05b9017e330805e825f001c61c806905ba00e430591a928c20f0c0fd812f036649942a28c4b19da29ac7d18f2f034a1c82097c0390cc21514625825500bf017c09742558cc22a7c625412f8d36097205cc6610e59001e18f806905ba1c64003878518724e0c01c839b242611440b692650a8a162c5d28255017204ba1cdc31f28c207ec01c806905ba1bec0d992650b162e946b0431f800e01a416e87190f0a15d486c8661021e1dc413d821128ea00e461c8ba50366041c2ae86f31c121ae42dd944b1a020c7c17982e3027610e40558c5722f62e942c5839b15f62d243f98b4a87370bd44de8b0b034e0bb48488c2c863f06cc1cd831f0512317c8da90af18f2148a1cdcb4d16a23fac565431fa59e1c5443387b3034e0c7a003c007187201a416e839b000e30e403482dd123a182c26d94491f3a1bcc648400780d20b7437d8007021a00e403482dd242630e49c1812f24ca349403481a51e6624ec2c98ba5017104be52b8a3914b234ac08d851b1a81001e03482dd0f024e0c61c8007036649942c58ba51b4236ec9f581d32369001e3c0803900d251249d7860f12b206cc680812f04f609d40034d0194ba264c51c8a4527d61af43df412f807204bc7998349887210da097cc5f025e0d2212ac27b04ea09520ebc00f03ad09de170827722bd1cb6032872d00d933fe4cc814924c531360568fc0989732b4379909c987301a430e82dc825f04cc0978c4b189a08cc61c4c9983424e7a621cd0118860f3c67f4053809a014c64c4d6988e611c47094841801e3ec200cc8410031356e6e3846f1b9d170602281dd0b82123269fc5e9055534be1468e0494d724ec34d909483f31b6c0fc81dd0555010e36d8a6b020e010c15546d384321b4a694c87f04b93486856934b05c1170635b85c11a1126be2bf89ae9a131b8468480289a3715fc7758c769a1f3a744ef4cf5a0ba33ae7748c7699a31b8483d445b9eaa116a664c361266132f6365890a922f0df448b4c898382403a638c57f175d31267aa8efa9823294c17689a2937f1b7c4df4339859640a419c4be1880a24225e7c6bd1dd92f1e10e900b063a0bcc4338f4497830c04482c9050dbe38b25bac4ab1ab12d7e10a889906c210146d54a6b94d607e40ed82aa8ceb157c33a4b2b8c922eaa594cfe11dd2385a590d21d100e4cb257ed189102129ae5728a6a95e701ac021c0431e3a426c16780bd02492b96155810902063e340214ae18b5e4182535d46103f307e49a58a659ab6010a0fcc2cf059a07e40054a478db63a7c16542c789e20b1a51ac21121e528ae335870106de40144b64a07a3fe1b84644498d9d42198c2d8898c93fb04840c6942b209127de0d08a0493eb09a420d49f3834226e24f8cc110e29104e20793f68767104c1bc83b2898f4a64263405780ae27be085810493db0104941498d8ba252641b6898c93bf428c3b849dd896235624e3c5770d19223e2b5888e937f480c07b80428a7f159c29f47618daa190c23f87608f6f1edc00b49ad80fa01e412c49ab84320b824cbcfef233523f637082ab03b646a487388fd12eb3c74168493182060e6234bc36b06d22d5233fc0bd017e19fa34ac0d70d2e15dc215802f0dca25d485d86950d164a3c62e893092eb035c34b842b005e1b9444c841100fe24c247bc69921751a5e47b80d7085600bc2bb86970869257e32c839106fa045a49cc65908220ddc9fb48f788561b9406b802f0cb2174473a92a711ee1a144ba437d8cb20df420893f6926b1734830493185ba06f247bc577012e45b247ac577012e459a43ac411005114fe2af8b64885714dc06b823100d2035c98d8115039e10ac32a861b0d861b9c41e883b10261fe472f853f10ea0a8486989c690eb19442e88b290fa914fe2e885d7129216bc35685a910ea14fc5f8442b81ae4c6c38e8f531076397c00482a10cc210ac15a94448857035c98d871d00d204540e786c30b12002415086611ea620ec72f883d1026252421548f18552333a24fc49f1e15233662e9061044600a208bc117115d)) (q (ReplayFast.packedGroup 6 0xe1434a908502ef20e4081810908c20e640ed8a3502ed118624c84a11cd645521c2d085070a4bca21ec55d0e321e1498143858c3a0e12105c1a305da1ecc3b485f68107082c5c489c71442068c2308083153e0784546861f177a02e421e854d0366018463640838106118661186bd08c1020e0418a27153d11866118a9f04162e244e38a2108c21924613821d183a15fca419211168111861058b89138e28842b582ed28d9020e1058a9f044e2e244e38a2105da25fc5f18d130346198457b8b0f1846193c38291e70ed20bcc17b82f905c6402c09d831d184e3ffc108808321be42dc230870f1dcd2c3e54f81e115ee082c5c489c71442344c5f18a9f05da32ec30f8c27177a192c9024af784162e244e38a2103462a7c35e8c2303c226ec54680b903662ef40308c28953f2bdc54f8c2304162a344e38a211712068c30f8c1d1ec22ef42bf87b1101614d48c04a9f84162a7c5c44acb9baa31fc3204a9f953e194435e8b9b15192ae62bf8a6b94d638ba4e3c20b021a2ffc4e38b88953f157c60e4a6b8ff2201ca3f4a358432088c00449c7887a069c55c48b9884222e24c2c21704b122a633388a911ea0e62105c9c70cc2271c52c8b411b5e308c105898505e61c7498d871f17fe10f469e8a9e930b082c4e3900b060b29ac171420b938e1c7410582e320160a849b781871e4e2e3434f420b938e36bc38e870d184601a44c28303060a0a84736869f0cd228d40e7820b138e43443d1821112da309a105ca35138e073c1508daf0e3a26141828069060639b434f86691846092c173813b1596082c5f1864f183a22342d785d726122042565c9c7054236bc38e8985060a01a41818e6d0d3e19a41798c2314b22d046138c9510c645dc60e4a35938e0a846d7871d130a0c1403483031cda1a7c33482f3184629645a086cf1856095c51a8c268993068426449c79596271c9308be2938f271c510856b15ee0bbc329808500d2068430f8c230d7a464a565c43d17fe271c51081a1157333d460e49c780d2271c0868ab90c3e308a55ccbff1a7a10f455c82f305c6307409d930a957329645a08a9f983a22e645c9176938f271c0044a598e460c043368a590dc217fa535c00926de057c9b545ff85aa4dc485690a50bfd2966336830105aa42b41664a478426402c1428ce293c30cd43ec491b8a422772482d46500d123862028d64914b0bd451c48a1830e4c02437d0fd1ba5219e2f483968fe70d0c2149071262e02221eac7f307aa31ac1e88c6c87ab0f4c1ea8d9c8fe7364c63483dd1b291fbe3918008875f3edc1d78e0d0be237120d6c8e1035a030a391c66d044620e43f78d2105aa1c8c9e647ef8b8a1b7c9e1883906020b5474b86b910de1ef23c0c1a10fdd1dc618082d512091c8e2df82d526e212346234721804a009c0048cfe8dbb01a401746858afe242a340c6650b7e1b74a0544c98a5633d2223c1e103c507a634282f303d22ea42648ba70d0201a448d82ab039e011422382e727de03e436b8bab0caa034c64e86d51da219a4731804317591b5e335864906dd111e34282f309922e9c34081e9259e2ea410893cd088e2eaa342c68503d2132434080430c491a163408069169229640f48ba9161e07ac17a8da91b851326340912b15721a140348b4914b207a45d492b30f5a187441f84c88d0b01a45a4868103d20bcc17a8b0f05c242b4622468180d22d240f492cf14b2001c16b8bad0dd2211c3d9868103c6078455c828d10d200dc4f0468183d2001c16b86248a930b5c00344c9a3f22eb2234cca71abd07a63098ba703d219a433b8bab0c322eb43618e630dd20bcc41e8f2b1ff243d20f4c06914b22d240f484c915720bac146861900d22d245878bad1ebe49a20f4c4690c32184c0f444699756186452c8bad08d22ae436187a70c262e9a264c069099200bc30c8bac8993196c2e293bf1fd209ec74d86d7175a11a6034846926a200ba234c6e51ea620f4409854903c611a45d381e9165613222a4c1cf03c22e9c0f4914d175511a636f86e500d22d247a98845101620f4795891b03c62e9c0f48bab0b6619242a485fd03ea11a417086b904223b4c3178b990e1e51fa2a4c6df1abd132615582b90dbe01a45a4891b0da6132447685c713c2362c17693951731132635c861106ae3b4c74944698556163436986df175a246c16982e10bfa182410886b91fea129c7698549173243ec26486eb08d238a20f4ca59175a2e9c3128f53107a204c421877d03d2510c55c41e9a76e074c6fb8bab1752195403486df0e462d240f4933c8cbb01a416e45f3977a19ac5df429181aa08cc7c7819f052116d60d38b4c8b533ac4284459583424e3a2c9c4fb024d146e0d18aac890b0bac91d4481866a4a9a23ec6851dad11e641c88e288df10ac01744399da61ae221bca110342054a1cdc5f11bb50cd61cd83348863307459d81eb15090ea63378b3e8737187c1a4c349006e0cd21a4c61d066b011468643138a3e46f2136c6490d7a4bec8e087a106c2073c41585b4848719841508259255245143208441219907f635e865310261e1c40688e70862090a0cbc1d31485061641e883b0ff2397c2d440bd817a298c19a861314be1b140fe85130dce20ec72f819704da16fc32e88a1114a00dc4c981e31912359c18986690d0a1a1c344914b212e35b46c18d7504ca) (q (ReplayFast.packedGroup 6 0x31ec015848900ba359c81480f7008e137c27e84fb09e20aac74e8dc7119e15648ac8dc88117018c0a58067001a37141fc805d1ace056c6a7817b09b233c463d802b09120fd40458dc7119e118c0448397083e005a045cc7b009a36fc03894011e7237446d38c75261d02266df8cf10bd217946d38c7504ba249a031c067001a37141fc8c7b00ba359c03183f51d1a04c2031c067001a37141fc8c7b00ba359c03180890261018e033800d1b8a0fe40318c750bd22472044c18900d206ba031c05d1ace019c7418dcf08ca00346e283f918f601346df8cf100e2122403188cf280237440d881b302e20c443b940638056033403189930e6e1ce43ca87e3092a02140d983110531005e066874501110036033800d07920f640368c7a801b33c402e8d6701ca003400b805505c9005e02e8d6701c610b4066801702961d147d4401780ba359c071842d019a12543f1805d1ace01546e18c7b009a01c47bd81710ea209c43448dd0801b039463d8cf11b7e032c3dd80e518f636fc67880cb0e6a485c10387c1009a10b4019836100e21224045800d003a01fc6e484570686245400b83731b8e14ac1f68dcc819710b439f87d10fc220c4065913f044e08ac6d38dd11b7a070c65a827f044a3724313840c811736fc63d804d085a00cc038805d1ace1f0439a921718ea081c02280e9002e371c0788f3120521b84045850309f63a741358cbe81e30134691813107da03c48be8dd129163e5c1ac8d1e81e3060c08c8dcf09e607a200bc05d1ace0d0423183ad002e4aac1ba86d10982137c2d88111205224cc0ad8d23103e353c0bd917d191d03a6026802501e203dc07c8d230262353c0bd917d1ba2522c6e3834108c60eb400b92ab06ea1b442dc8c8f1266207a072ccf100ce01b420083ef1b9a1ee46e340e388ce11946e882791b9d0176033805d1d4e31ea067c06700d901760cd805d02664fc46e680f7075e373c06784fb0b2604944df80bf078a0fa42cf8dca819f01740cd93f101ca2504072805d033604cc6e683af1ab6373c0bc93f101ee033c026843d024a1b8426f84f1266a03a46788079007e22ec03c8dc705563a747788f99049e22fc6de8dbf1b8a438c0718f7e81d303dc092933509e21b846a78dcf019e066c015814d01d202046a782ab021204340ba816f004201fc2bb8dc90fe617841cf8dc482eb3a7448988bf06ba37143f98dc881d301748738dcf09b214ec87189e281cb01740cd81331b9a0ebc6ad93f1019e063c3af8cf101ca052c8cb40e5a6be13c47d580f700ba00ac26f86e100f6371c1558e9d008a3df445f8f991b8a438c11381bf1f6d038e3e08fb6811713cc282813080cf3ac4033402d9b7e369c0168f6b0195019e0458dcb015e373c2cd8dcd00ce371c1f680db1f2e0f144958ea881b70fb427c84ef1311019e05580ad015e022c6e58dcf0b3e359c43f8cf101ca372406d80e51b9202ac05680af0116372c2cf8d6710fe33c403880e318f601340748dbf00ce05d411382330456369c6de8cb51ba216148be4175815602b4057808b1b96167c6b3887f19e2038c63d846500ce03143a2883081cb022c6e5859f1ace03a46df80ab015a02bc43f8cf101c631ec2328067068e108c07294a70e7e1cec3e087b526b215f420540e58116372c2118067018a02b411382330456369c6de90090c4e1f3a06dc08b1b9602bc20f842d22263712016cc7b18ea00b46d340678116372c0338dcd07ba31ec07185a31acd019e1f183c90116372c057806728023e5c3008dc509f613cc23083a11a46373c07280db01c637244a784e9009e36fc6788d67064a1cec3da8fcf25b60984313874d1b79019e1f180af1ba2019c6e28fd1127e0f92033c0671b9e022c6e583d918f6038c2cf8d6680cf022c6e5846707c60f2406280af015638fc9da84f31b8a37241df83d900ee1084012801318f6019c07280db224a359c6df8cf11a460c94133804f02ea1c9a1f1c3c90116372c4678dc7079600f46e2432581963aec6d3408b81161a1c6e8408b81ce03ac1928dcd0116373c1d7d3f109ee41d2045c3251b9a022c0768dbf0cd2039c63d804d01c233c40758d67015611cc0bc90c10f820fec1d790e301ce03ac05780ab27e213ec7d943afa7e2002c26f84fb075e371a192c0e701d6359c0998c7a85230fac428408b81ce31ec0758d670a7e0f8c6e3847101da36fc13380e718f601340708cf100e203ac6b380c507e20c94250875d0e7a0a4401585e9190e3b64113808b083e1364433429180e231ec02687cd0f1e1d7439e8dbf18ea0a446d344a181d6359c0bc92a51b9d0c960758d67064a05e40ba8dcf09ee348a192c3e31b8e11c40768dbf04ce19a40738c7b009a0384678807101d6359c06280ab014e1d743e6873d0f1e0c949f8843d052213c427e811f1b4e3a7445f432587e2039c63d80e119e200ac07680c5014e31d42f48049190e009476c8325044e189404384a10a7a052c76243e381ce03ac1f185f709f64fc22fbc0e718f603ac6b3853f82663732230cc7b1b96233c1ec8fd11b8910f640193f0870b4b0c84292130cea4adc7a988470f6620f43c3843d0a7e0e1484286ff0e060a3495982f305c2333410892d525e510f6961865f087a36bc979443d8aba10f444992b6887b19d41c2855d0d861e9c346928c870b4b0c21e92b72606) (ReplayFast.packedGroup 6 0x84c30c8330817b084c05e8647046601043278a550e323efc52b89930992296a119c61d042502f60348a451326084c38c819f0ad602f47818a3904661efa05ec9930ad601a452282ed0426144c05e81e923a208ce35e861d008102f60348a451326084c29e8a5703661afc05e8deb05ae2292115c61914bd084e0348a63148a069c29b8f53108a202c82e8a5a83b3192475540fd90564b82020c23301fa2e746388baf00823fdc5dd404180822ebc07e8b9d0e323b9426489e48083010455e82eb0622099407e924b0c1e20343d58a5d0b6a3d8207ec041157a01a45a682eb01fa2c4c63885b51de903f60348b4d00822af407e8bbb0e3229740ec8b91042609244f24213851a0bac2b88085033e21a43d5876502b1076607e9449177503f60208abd00d22d34175891f124a248c3618f53107621144238e5f10161ecc07e841f175e157c9d28c711eb219a438a81d918ba0bcc17c873103462794085811681fb3d4c41f86bb00822af40348b4d05d62e443078250808308cc1158b130cc2249418882f504c22eec0179443043a0bfc0f48213207e4fbc05680c10cf60a6c0c78c9d1856010435b86b30b961ccc07e8cf884c308ac188824f04e22e4438c822b16260bd43308bb904c227947ee8baf173a101c8bb8f51231d09861158261162509c61158b1324262794130cc712905093e9ee8719148e402c109867b089d08ae0348b4d04e208ac36d824f05e60b84856903684572eec130922b045509c6a21861904c32eec36186e9045620f441d884505e61fe472f880b05c604ec13082710e060c5463889630b4d09c67ac82658abe2eba130cbb90dfe2ebc63885570c524e92128d18b175d093e38c806905ae3c0c30c8043176e144ca2a86cb0b6a0e14638890a84931b6c16b8f0323e22b94084813f9f1a04fc7cc423380d22d32115cc711aa902e601d80b883ff37bc0ff92a8837f39ac80541af8c9642fa0d4c1cf0e55065e6fb892913ad063e14d8984831b043422e41899a420b14164931d0f79059e1778166823336a408c41878db651720c0c33b141d04f609e8aa082ff107c1a5417b8c3a33320bac65d055505c633589d726ee46720b5c6cb0e25059e2b886530f3d0536910937721c1037e06f8e30827b065c59f4133839e25b206cc1a91d0a03641904131998e214c805411983d60002079c6c5203617d2078c26b0a0d03a606989a081cb44bc13b40e3879a509461a83cf1c821c3c72140a38146488a00fc2ab03be1b6c0ed81cf22560e1438c86190c464f747818ebb0086517400f8c7311fa24640259213020605b40b485cb23b232a41358f7101c62d945aa857f1c15038e07181a70d05038e5ce8b9f174216ec515898c803f198415581df03b644ac12286890d3642ac16682d119a20b1c0ca8f7109f61b548ec801f090e220a068d2d71945033e6d48000819700ec39640c789f613bc65490f6813b0c0474a408b85b21b6c03493710c3224143108af28113188c03440678b62227a031c2eb051a0bd4389405d803a008c703405b8e1a1c642a14055801e40fc04e404d88ee0a42019cea30b2100b638c90b0801b4aac019842d0f6d0006033805d1ace00046e5805518f600346e68131031240a479886e1005a06dc7809255096a22cc9308e4c805b01746b3805518f6003409881891e6203dc42e805d1ace015463d800d00ce04c40c481b102b6353c0b4814b036e40a479886e1005a33c401580c70002372c183832b11b237247408dcf0b1e1fcc6e2844b179617ac155400d805a33c402a8c7b018e013403880011b9601746b3806700b606c47418171031606246e78dc31a4600341e483e907e2371c6ad8dc509ce0d041d587c11e9e09c41328dd10d1e36fa006c05d1ace003402dc05b029600b4678805518f600ac063804d00e200046e5805d1ace1a1c34d8dd11b7e099c03180870e761d0c3ca8295062239c499c817127e6373a031c227045608cc6de83491b4d016e00083fb1b9501560008dcb07fe033a016c05d1ace00b40b580011f46372a016c05d1ace019c0d8806518f601340008dcb089a371402e8d6702e2061c0c6818b1a9e373c6e1807304a246b46df841f088203441328dc9068611ac3a49070800301746b38067005a06c40c581b3000234c4790402d800201740b38d66801b01a40d9400180ba359c4508063001a3714033800102620fe463d4001805a01746b3806700aa000402d82e2800300b402e8d670666018c6918067001a37141fb8c7b00aa370c0c0804f19e203340d8814b02b634446a780f30002373c2328741027a37246de863504920022000c0cd00e2019c71f8dc708c604f46de8273000224046e88dc904e21c9c839406380ba359c8148063005a01746b38fab05c60624091801d0652214c44d406380ba359c016805510b100b60068dc519e201746b3806707f231ec01580630296022c6e6813107ba40a4798802d09be442c1a68dc922b2371a016c05d1ace018c033800d1b8a0fe463d808b1b9a056c6a7813120523cc437084df008e03dc1ee814b19e200ac0268dbf00e202241f38dc722b2372403f8859005a1adc25a85011a7e373c0de82ab0fbe05fc686841f088a45f43b092e91ba100b603f8dc7008e141c48980f5005a107c20b408981120434629408b8116348c031814b19e2019c0068dc507f2)))) (q (q (ReplayFast.packedGroup 6 0x193c3618f530ad204dc3958f5b108a1b042d7880b21f20ecc7c98df30b4d06b620f8f37248e06b44d98aad0a361b0c72c804103760c6c1798f5305c620f44228f5b02761d944058fff085e16b20ddc7ad107e47e430d8af0835b194c20f81aba48e1492090c0eb1e4e248419e81b281db1c740d581ac81cf0c1c69a404f809e033608681b2809f00cc16e804f021a00cc090404f84e6043400c803318620334027804112b20d7c06b864f0e9d013e00c925100fe33740868033044e013c23a84a501ce06ec330868306960d546c5404f89be013c6c140cd84e6337408680190066137c1138d8101da360c211835f009f013c6bf83d12936361448e8d7c809f360c066807104aa35f4322879107ae1cec6c2806d09f613cc3ba8ed11a2a361c6ba8d7b009e1f4a12ac34d249d03b66c0827319ba043400c803306f235fc7d280ed1da2039c330825d1af631940228f3b1afa10a412a80d71f462e5c5b084d707b64b921bccd8104e63374086801900664fa41d18fa309b635f4341842906bf010406b8b96862727ac58c948316a509ce086803322f63b4413982e104960aaa139c03305b9091600c80688243320406b91b481e303c445383d707c503c61ee8c66803320e400c40dfa0d2286a00cc0df03b600641bc8d8a81bf20e4086801907160de478a8d8b01be196c67d40df821a14ec78a8033096a0aac078917b0156200c06f82dd0db24afa06fc0331a8a445406f914481e30aac0198107003214ec25a83e71f961b648f782dc81bf0fcc00cc53b1e2a00cc25a8df90e161c2406f8121135a006407882dd1aee0ed4693835f048a100c79787a3186d09167c08f490b5100666fc870b024226b406f87090a760aa49ad8d771d1600641da80eb0805048615080331bf21c2406f80f105ba091475e81db0d363c547b4906b1bf21c2c29d84030a1e0ed41db8689128e362c663802f127903c615490dc81bf188c01992a7054237e43858f1f1ed23c5438480331a8a14ec12e8d331e5e100c1da80df01e2362a06fc25d01be45ea078c0270cb6173410d844080f73b447c3405d9072070c0144033862610b4139805d00661b8425a8e9d0a76380c7c5811f107222fa019c53b0dc212d40228e9d0066375c1da80f103723ac49c68f81080500ce29d84b51f164664825811f024200ca02ec27300f60174312407b896a412c3708313085a041c330891300f6350c4d64313821a0c4c29d86e1096a112c26e93a106f2103491e842d1e2a09cc37084b521f21984226444b862614ec139842d0dc212d438584db1e3e43e454888330b9e004c1ac81b901e24e347588e888627198487c83131e3e09cc02e8d8b0b921892189d0f904e601742e3862484e743e433281e11e3e3dda02ec05d0cca112c29e84b521f23cb42f18f1f04e5017602e853d0dc247c441c831280bb112c29e842d0dc212d438587090ae615d478990f91d5a0174226c5cf1bae00444ef405d8dc23aa42fe8cc100ba3ca42e1444b8a7a4a543848f02837719143418c4d0375111603f8874888318fc21ed3d50c850f7645383dd07c510b625a90f70b96173441c8d8a8843294c0d189a2881b103408f86e108420f9c9b9442187ea103220bc7a519011036012840d020e314a206c4bd023e1b84206885519a23cb40e4440d897a103496087c4881b0b5c7ba440ba66a411a13dc9ab001109d62958bf48387070c8e18ec084af09ec13a8256880317a483e43ff8a6a14ac5cf43fba9464df428443f98b8a528c31c861087ef3e8c65643f18c4a19dc7d743ef8d761bb441e89af0b0215fc7c99355180d0fb62bf8bb487d74f34852415b81f2056c9fe43e58e52392a1f1c8a718d60f6c6c643cd85ae188c29e80068767069c0d089a6875f0cc427684f711810eb66458001040a325a051c2ab008e3ab405143ab8e16489a1cfc6d91d5a5174a24924e82a30bac328878702a2475a1cbc28d00c2069c10787291ec10e260a280d30cb20b840c8863e8703193c2b6837586da3e0a1b9c62924850d2e0ed825c869307848f8401f85ae007a1a3d14b068715fc5b243418d6a12d42a486fc85330b5414c433b8e06160428a92ca86671b1c3738845101645cc9488581198619cc33892dd0b490cc616b804286530aac192c5c10b7a1232189c4b51d3a3242172c563218d018e3678062801b0f2c00642d99072341202ec00f00b90b263638312858b12dc1d9429b831627f214cc723140d0a5605989a0836b077c0da42918ac23f5a13fc67d282d09e603e884a84e70e241c0411d8d7a0472138c07d0f2d0996142844e837312ec0dc42518a6e3392114c65f045109261768ca4845714aca20836d2631084e16682cf0382062478440bd846601a452280bd04261c6411582f3114a092489a87848457084c38c822b039e08cc02080bd04e22954327810d14ae34ac2b682650db60b5ca238ecf04a10996119804104e22954327826500d229141098a390d9e09cc530824f1452296c17584e484e728e405e810d14ae09c452a822b039e08cc0208db51022397c83f427184261c6477280bc845702f410987191dca08cc0208a550c9e09c4530821300d229148f888a50fba47d4115427184261c6405e91f114721b3c0348a45114a099421a857514b6295c272925b05d604ec81f8a2884cb02f435f810d14ad0986334824284a3) (ReplayFast.packedGroup 6 0x148470b8897021a114c4a8401d803a00946bb806a8147102c16389748017055c41c800b01060b5c8f886db008a187438c86230662084c78180a30072515478e851300020ebc1688cd109e24cd427d90e712263e6407a85af06ba484c9ee822702da05a40b18d430176124c3418c4319161a1c06a8e151ad206440b9c17302f2354a0c8cc8b04c60144156875d0ede1cf410283ad1fce326a05dc623176e2e7c8ee8b92801702ec00581f903c608f41798190847b02ec0fc81e30016398c3348009066a4d5a0c8c33505c1002e7a980bb03f2078c0ee8d21108e1ecc52c914f001620e40c886e11efa047c16982f30a460c6a0c8c0bb03f2078c0e788470f6620f43c38a59229e002c0c889b5133e282c14692b305e60b84108823d0dfe39ec509419181762114405800b03220abc146829915c50abe53d82998a3e3dca0c8c8470f66296405d914f0016148c19040bb888e1b0c05d8191181600cc5fb8f0f1829064614c8d2d088e02ec3618191181e00cc5fe8f0f1835064614c800b0c920abc019819114021f6c50942af888e02ec14c800b0322282a14cc177088e02ec14c8c0b182a00cc3ed8bf685333d4c41d8e5f107a20fc22380bb053200cc1578bd50fb62f12157c38117e206a45fe8407248506a636188d30352058214ccbcd026e04345f541f9855e002c7a981f905320b2c571833b0fb62b6219dcf53108a202c0058f15157e14e417fc1a720b90b2e0058f53108e1ecc0d68a87241e2bc2157c00b1ea607e441f86bb055e2bc45ed82eb19050abe0058f53107a2964157810d035a05fc56642af9e2e506c566838115b10a667a9800b01760a640fc8e7b1e2e158c0868fbc853302ec7a9800b14b20a648a781f9107a1e1c73d8a410dfe159410889b5133e2e0c50c42998176137c7a9883b1cbe20f43fc800b03f24a5c2c386691aaa0bcc17082e3215a04ec6af855b0d661014a0f800883f3211c3d9883d0f0e2bac5408c15051a0bac95981d30ca2461a05dcf53017604340fc8f2317e107e608683851cf502ee7a980bb1432366460a40bb89be3d4c41d8e5f00161b9405d900b0fe20af419e40bb817619240c88a130abe39ea0c8c6c305da260205dcc1b1b32287a005c00b03f207840c880bb0662020a05dca590176002a0fcca59001647c404180bb888e02ec5c0419194b2002c0198b69032247c404186c31e1e2dea0c8ca59001607845c0819105ae02ec04141918016077c41c81db12321adc6908a5903c22e040e7803316d21b846688d0905a2439c07a88bf04d22e1c7f18b5d19fa2dec25584c680170a6455788390016020c0d68b8103c606445b981d185520c920c8c2ff05e60b8c09d84ad16f5002e41c82d723e2002c19281f8801747c40228d0d23921b6c16b8f8d05a23e645208b7b021a002c2bf8b6909e214042958e1e817717440d680bb03a22aba05dcf53107a1fe40c885810afe2dec18080ba8323355417982e302760b848058f53107a1fe405d84df095a17fc5bd40bb85c242b4171813b0176050c0a2885d05aa2dcc5bd80331c5e2da205dc2e1215a0b8c8cb85c305961b8416a8b7280630d7c0184087843a196c805903f03221902018c031026e09cc34a81ad010e0c1c55a408780620e141b5852925e900c634a846f01ae10ac0d68375006209cc23781ad156e0e2ca218b9e8063193c05d838501ae052c0d6853310120da424789a50dda474c19d883d1086211426f88130fae1f2440583630bba10cc21d83df265611ac0648031010e3fb41d840bb870a09cc34a846f08561b9497783a316aa2bfc5a3864f01761b2424787f50dce2da441e87d7055e10ca1d1c695085604dc5a284e309562d62139c42b07460d7c1398695035a0edc5528519154d0ede34a846f08560f441db8b5887a311bc215851916ca0ede1bc84ac84e710ac13983a30d2a035c5ab810d026e2d8a1d1c0d7021a09cc36186e9070a0cec41d8e5f035a32ac34a8307152a49e45634375948e2b1219dc3850d2a11bc06b842b035a1b0c374883d1076211472f880b06760dd45238a9724f22b4a19dca47158a0cec5634379827640fa139c2730716186c1bc43758c9e0dd21c5c64f0dca10ac989920886f30c1c1af8273035a2b6454e836d20562baa1afc10d01ad09ce2158695035a09cc552801916aa14a43768b590afe1aa2139c0d7021a06b434a8273060f035c237842b148d09ce54a8ac505ea14a427587a4835b09cc0c2c185035a17441838f53107a211c3d9835f0a6e0de4a0d84b3118e49fa1bcc991118e27621afc22702fe0d7c4e6920f13290d7e520822303190d561428de4867b45444f882f308d10c1e0868185830a09ce215822704ab17440e8d371287e343433641858a6e0744175818514921f6c5264185830a0744376883d10260bac6fb861b16d246ec5bd4185870a1944372818519e64bba0c2c3850ca21bb441e881303a20bac12a81d3118e239c39285af0d5a06145a591bb168d061641e83850ca243bc34b8b6b16ca19640c24255817a43bc52441d18d860e143288f5a837715dc32c93f708be025c22241ad8ca206b40e982ef1eb2052c25941ad85de19442b581d082a305447b0417f82fe073c0d6864f037609541778a2c84ab06ec0d6817f039e193c2b481d105d61b0c7a9872b0d5a38044e941bb82fe073c0d680d70dca)) (q (ReplayFast.packedGroup 6 0x2d66c880b5077e0f0c05f86090bf624b205acd91016a13ec27782d305320f0406081c8816b029c12b82d700d20b1c15780b5077a18943e2803712ae03c443981e319010b1e03680af055f098c1e040a79f4e3f6c0538262853313ec68f860d2781098e75485030c124f02053c0a708ee20e473540ab8c0e16f40f340a79f4e029c25e804c814f098c0538fdb1f4e095c055802912d20aa43699461052f252c00440ab84ae0aa407580ab015a029c7ed8fa704ae0b5c03481091066184c7aa821f0a9a320492a871b1b1d098e3048fda84af364412b80c7818e18941e183c1016a0ca2063cd910e32186478180c70785095e75485fb0c124cec9ce9203032a140c092424d8caa10fc207889b0d3d09166f78256847f08fc19b42419da2039211fc2ab07d60b8211dc1a71555086e61f8b7e84132b540d68bee83f3299c1b68a6e8353076c0fa821b224d064606883a11f4105e616d8619019d055e175806682ab0bbc033413193ae207c4118f2b10c64a7206ac90f16be201c80a40bb8c36020a03bc61b00ce020a03ac245009d01ce40b93c680e30b74000406f80de20f40c8406f8322055c06a831101761b94037813100e24a9c086821f031a088c9084071826201bc3fc87870eca0354039807700e201d40e7810d02aa0bac11d828d207a22c20aac0d5200221e2098c06f02ae043469640f38cd203ca037c06f0ff201cc03b903d128501be09881550ff201cc03b8ff302f206a40ab80d5017601bc0ed81df20160874179903f09fe00a40a2888b0a62467a0d4c07700e61fe47f9892e82f3055c10e8161148105563fc807300ee05e40aa81cf03523fcc464807700e61fe47f981cf0f0e0354038807505d608ec14688b083531e1c06a807100ea230c175823b051a22aa0bcc78701aa01c40bc81a9118643a445541a982f21fe43c380d500e601dc0388ff3035243a445841a980ee01cc3fc8ff3119105e63fc807300ee25147f98960826302ec06a86bb026206a42b681f902f2078c46582eb27d905e603b80730ff23fcc3c381cf02f223220fcc07700e61fe40d48ff30176111c4b041a98f0e02ec4a281e3039e05e422388c282f30354038807505d64f9a098c41f1076397c3eb878701aa01c403a864f041205e446f919d0cd204c446182eb0482074c455413182ae0354188865b043a04c20bcc7d704121fe405d864f1076397c41f815701aa1aec4a1918b05d60bb446181a904c5055e0ab823f02f224dc05d80d5026e07e44a686ed107a1d94800810d112905e60ab8179017508fe0ab80bb02f202ec0ab81ad11a20354188802f03f21bb441e8765200205dc44a41f98a6e02ea0abc0bb01aa055c7a9883d0eca25dc800817b1129055e05d8e23017608fc0ab861320b201cc03b87f903f108fe03b80750c65035606a81919ea602ea06ac0d51b5e0642104c07700e2193c8294191907a1fe441f80bb00e601dc0c89371085607e681e896083231c740c8866d17ba50fc16a8d0d07d63bc412690fd1c71064605d80770856490c4b041799ea6400c82b415583c602ea06ac0bb00e601dc7a9883d0ff207e205dc07300ee01c405d819102f2035445e82ef0ad60a6206ac19101aa05e4039807720021d8c3fb903d119103560bc819f041205e4176807300e203540aa8565116103563b387b10412035444e8ffd02f108260bc82ed00e601c403a828d052e082411f86ff02aa1d9c3d88f60852f067c0bc42098f161ebc7b040d58412073c8f880d48413035436d817905da01c403a82d70c3a18640ab82090ca216c497c85d6841301c403a88b5051a08ec3c4878b0ef61ebc1049379063105e60bc8877017622040c8887901aa01c430e86191122055c2d887c284c701cc03b8ff30ab622140198888832305e405d807300ee0644440888b207a098c3fe887d105603540bc834905ae22443f89057112906460bc80bb00e601dc0c882ed120640f43fe882b052e34b4486429781aa02ec03b807520ae18cc14b8906832315ac05d807300ee01c40c88299920640f44008769209906462b580d502f201cc03b80752002068c3b187670fee1ec481e819106920b5c4b087f121be25aa0c8c19106350a5e30a815681ab02ec4888179112e40043b187f701aa25ba0bcc17912de05e405d891100e601dc81e857f0ff2201c086947f12a105e605d817884c70bd40398077207a3d448bb419185ea23920bcc07100ea05e436d82d723e20424109830d03220b9c3af8cf683231b6c16b91f10212084c039807705be06446a8423d85c2457c429835482f3098c0a1823d02f200240848de30ebe0a5c0d3806f00ee01c403a8cdb19c2088c16f8269115d0a5e03b807100ea3a640d38cdb19ce338416f863919be1c3c6744263847a05e4004807300ee01c41718dd305ce3b4411181030212069c6a68cd5088a028211ec0771206043447d852b052d07e681e890283231b6c037807300e2040c16b91f119ae09a44398ef082f3484c0bc8191047a33620c8c179032207e4a25841b06b648e442982e3047b058c9ee41f988fe338a0c8c07100ea1064a26821d055233da0bcc16d27b903560398077207902ee044896f0abe01cc03b807100d240f440087690176256c06a89510032043446a889705de413206ac08912de01cc03b9325207902ee044896f00e601dc81e87f9100e) (q (ReplayFast.packedGroup 6 0x9fc02186110a06098c1868e6b18923d5406287090aee093414c8d9d1ae2345c6d18da100a2060c1378fc2808700841bf800505ae466c2a682bf0c120752016c6e107f60afc1fc4021800a20e401686df0b8a1f644cb80210d72071c02c82e3020200a408784be805b00142c6800f03d20b5c0348ca70c4a316c00580370a42152c0d98c991ae2365468b85f109ce368c6d08679056100862e28550803f07940ee85e127a6246200dc6e1000a0b5c312803728160e542df8db6800b0aac022800500363c7485682e0803700140e08839003e1b7c2fe86b910da3a4c0078005038220e436f85fd0d7221b40e7801f003600841798997005a184c020402d83d200b41f68bbf0d9a1cba016c1e90d8e14dc2c48ba10dd62eca010c6df059e00140e08188803f0014370801f0556042410981c110723c742fe8606803f1b84002801b003e44ac01982ab0c4a077c2fe9062803f001441c801f055601140e080ab1e39007e41c8005208e047c15580451efa3e32002c005003e1b8441c8cd100364ff49d98833021e22ec3124005803e1b84166883905a23344002801b055632dc7be83f10011007e00f801b137e520200fc00f03d2006c03485210a9606cc64c8d84800b006c89582ab008a18940ed86df24060b3407b8839032a00a447993210009006e00780690db6006c89582ab008a01040e781db00420b4407b8839005222fc134804300662464990801f022216bc0698fe30b76002c01689490a2620448ee8e5f104a4a745ca40438db62994010c01b0556076c30c8d208037187441c86db055601ac76c804512263e3435b86db0e32186437e80a31a6d00562a580330a99003e00a82a90036005416b8021001e014c92a8043007232b402d805f0aee0fda02fc69b006e3e8c34880ff1e5e2184658825d1e35016e00d8021001e0054021803905ae32b4084805f03c61894676869b1f461a4492b8f2f065e0c5a021c01505ae014c92a801b0042003c03481b300f23204021821f0cce032c02d8cac80f30084007812f1b1e36549f483cb1b39017e00d8021001e017c01c8cac80bf003c010801505ae006c029925527d2016c01b858b001e008400a82d70036014c92a93e900b6040c08486250dbe33b434d805f0d6e184415c80e280bf1b7c35c88e30bfa09c202dc069036604bc640804300be087a029c01b002a0b5c010800f00d204340d98039195a014c05b812f190238f410f40538dc212d4286938d0a0d006e00a82d70042003c034854b0a9a043401981b3055200e426b80431f46006a021cc8103c60a6200ac021001e01a401c8493056600543418e71222e06cc726829b0cbe04340b4805a802b0aac0228021001e00e41598493002a310c03c804313da04342a283250165010e15580390042003c24982b3002a310c021912b01360232021c0451e5e03848f480a1021a094c1d2401580de005408680810086032415580450042003c01c82b30926014c2a2854d0dc21874059822727ba18640b1869b0d0e426c1d7800b191638546b4817301a2099c030885a81671b8409f40158102010c010800f00720acc2898493055601a49f5808d22560ecc8f98c8b046a0a3411b861d10ae152c926801506490236010800f00720acc2498fa309ae430c2a2854d2266186447e404383360aac010800f00720acc2498043016601140348c4d011a152c640854d064a00cc0c2408d8db6512430c8dfa8087008400780390926010c0b18021001e00e47d18492808705bc2bb8c4c8043010c30980430dbe008402380f7016a5172021c00f00d2010c2f4861d01f5010e31282d70e32061c78980428043003c034802105ae0234063862501f7078c01b8c8100d206cc01e8f7507aa3e8c26d84491d89031e063810d0dbe184ca2e40c7818e184c30540c7808e041c05ac4d308f1023615480218042480c41c82ab03ea1b7ca0a8401203a0072010c021059e1b6c04640218042023615282aa80431b6c1688f1d23e1003e010808d001e173405a82230c05003e0468839069a01b40079393018e23ac98f8e77282609fc7cf40c78b7e041c0eb408d869a0234063806d01f2498a063c08d069a364400880b5015e11ec23b81250d7203ec1e180c721f20b5c1ce80371a15049601180111072172445d81c523e2189207dc0110c263ec47ce84cf0cbe00244b940b580220d341e083bf24e612d437c408d869a364404680af07820efc05a81db0da502d6019806d01f63cb4420408d869a023405f830d2392051c10c806c811b0234173834d1072011c07c86610052076c053c75f04b502361a68d911072086403680fb0d72362c02585df0c1501b641c804700510086046802506b2004c010802712320d5c47183c5017e0494057806d04d61b6c03486250ea6152c0db88f0811b023405380af078224fc1df40a7811a095c05a883905ae3644735854b077a13bc312929f1b161532046c0b5061a095c05a82bb1b22072404690a70a1502360e4825705521adc3a980b50616095c1548039097a12d40538cb3057201a441c82d70c4a0ef4735808d26a2252c02581b301e20a666408185a36a06141d9408d811a318c004408d8222342c04688831cc1072612b80a7016a01a441c82f305ae364474d83bf078621c40578ea9233606dc05b80f105523a4c08684d11922320420b86d307dd) (ReplayFast.packedGroup 6 0x10404881eb10d605c40a682a10afe2d2a092c0a501c203ec30e80410b621c645d992130e3e2e541158ba0823f047c07d8b170cd616dc07080c9014a18740208b112202101c1368b0a823f01a407d811f16a2069c77a857f1765047e05e80fb01920294335810d0c3a484c02085bb24962074a1340fb814a038403480fa8203160c00d40fb800a093a070c0a50c3a029405e80c9008203840ab800515260bd438c85b10d7a024407d860f156a1dac4d48fdd156e08ac55d40fb814a1c640028a9305ea024473a89a9033e3ff43d48e5f1995038603480d1008216c455180c9014a02f40aa89cb021a1c647728b4b00b608ac5a240d18c3a0292064c55d0122419c0524091814a1c2c30e92ff0caa010404a806f017a038404880c916162e540cb8b92812302f4052806f012a187402086bd00d2191c07080d1169e024458a40d181c202f4052806f0c3a010403480d102ae2bea070c0bd014a01bc04a86610caa191c5498abf02622b02064c0bd0192198438580a525fe18742b6857101c203ec0f580d100022adc1a9854881a302f4052861d00821954034877f01a22d4207dc095173e038e08689e681c302940378b0d021a26f2068c0bd014a01bc04a861d008201a457d8197169d0326052806900de4c1a04ac6190149023e0478095201639ac81f8c59028a034a063c069000a00ba052c00501921b7405280c9000a031a016c51f0059032e255857f199218aa052c00500d2029457d82330c260a0c5a7807183d601c2052c0c90466111c00280371ea6211c3d980a501963d8417a81a31379032e95980a4819300145da8b1901920104065806916a60bd42bf91770626217c52392a710261fe45df81cf204e0d84068810d05222e8a068c4051fc625f2065cb1901921b3c02086bd176a2b0c328806916a60bac17a84e4819301a45da80370afe0c4a063c0310081031603e807f1f8d02d62b2880c816745d42d340b1948605ec54283110842304464240ab851a0f94a0e40a59526513c4d440a3a30a3d8c8fc40a18c3a0a34031816b13920bcc0d182e31ec204ec3d4930924e9024e288854480f301e4210408d8546024a036c61f000a01b203cc08303d62c240d189c880db18746d780b080bf01b4605805f088e020c895834903f501b602f806d011a193c3248bcd181e002c34a8078811b002c35e806d16e62cc417a808d181e00bc04187190142217c3fc91511bd6282c6028ee512f22f341728bea814301b45b98b3122a23f92046c05f00da00c403cc24f0105017e02f8ae300f2302c328806d16e601bc53d8b3103a6507417a80630f560694334821110262b8c0368b73051a01e460581d30ca20bac0fe93b70bae2f345708c0e80bf020c02f8ae280f32b8c30e808300bf3d7c53d806d16e6507402f406d811201b46d78c0a80db020c005803080bf002c598405b96ca15fc0368b6d00f2017c046805b16d247e48a58d55107a19a417987f91f4210148ca903c811b01b45b6805b28120d1a03cc34300da2db402d914b1aaa48aca04406d8686016c5b48a490c3a2d9c036806f15fe07ac0e98aa7029a093c5b5406d80b62da4036807916d600c45b68aff049e292455381eb0ef201843118b4680f3192435e8385229a20543cf805b14562da2036c06d16da01be311800480db016c5b485b10ba21b1402f8f530e5620f45aa88130bb20d84002849d042a2d9471289ce80bf2d9c553865100b62da44c18a4880b7186402d861316cd016e5b6803100b3186c00240538c3e001201ec03b007a17b2028c1a91da5010e0e98a9300d22bec36582e105c6402c1088b170cd643d4414882f10421ecc647820110d21c643c28163137900b60378332804301bc77e401b80de1d1a00ac06f0149001600a80690036008400282d7001e00b429b854b001232640d983ef0b163682016c00505ae005403480210a6e003c2a5802d02ee2e942c58c9903663682016c00505ae00542a58021001e02e42c681e900d23974422880b0a6e00b40868ba50b1633146a4812d070a45ca016c1b311e2087a010c00505ae003c00a806916a607a429081a7176a007e2c086cd0abe246c91f890a802b003c00282d7017a01a400a86130082007c0108b53005a2b0c14693b710361ecc966402d80d2001416b800f00422d4c00a86130082007c32486bd00662e8c01689eb05da067c2b7946a805b001416b800f004200cc5d180150c26006c0bb925512fa03fc6d58bb48043003c00a800505ae184c020801f0b66192499088390dc2006c05e8069004200b492a87250086073c08486d30582040c479404380d202f402086490b6600b405c86ed0e4a20f442281cf1e561d5c10f945d0a9a32640d98a4118da04d4108820312a618c434d8d712212072a016d10f03a62a8c55b8009049226a2010c8391065007e0078015000a0b5c309804100362efc00f8ba1006606b4560401f8fb62eca00ac00505ae189400d800f1072329c00a81d100d2189401b8c99036602f40f1803916a62b0c5df85f313d6317c326856b0d1230cc5cd4015800a329c034800f05ae189401b8c99036602f40f080330172005492a8c608037001416b8021005a189400f801a805b01bc01086e1000a0b5c41c800f00d24c842e2837f28861f64309919b0cee1e0c87b8223044200a4036803f0a9a495463f802d083e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1430f8041000a01a459d8b7f283a0a343d6877b0c2610c4030820c80e3186c60a4035a1a60492016c02d1a5a01c406b8f53107a204c002803501e61bfc4a4812c81e701c406b8f53108e1ecc422880b000a0f2441e877101163d648ef864f136228c44628aab10d2067c145828f268e14dc83482f90202406201ac02d00e2290411180d71ea620f43f387710116073c963821f031a00d47ac941b0ba645e456a40359a96074c646402d80e2035c7a988470f6620f47958813000a0f243b886c3011600b4520821101e6420c8a68a251fea00d4212846d171e1304a3040f395da2854541815116f900b603880d71ea620ec72f883d1e5600141e488470ee2022c079800b027e28544b38b7d0cc249fc18e8bcf034600b485693470226301a09fc649253903ce038805901ad01c635d808b00e203cc5088c171ea620f43b2935515d22a4409f8e0f16f2068c883923f268d04fe0798071182e29fc7a9883b1cbe210c4118c15234e34844eb92211cc62cd48d8811385e61b842e140f380e2187c063407181e60014034930700e2038459a407180d20014020808b0c2601c4526899b215228f2038c4471ea6211c3d9807113862c0c8968a9880e3078c0e784470116044c038828d05ea423c4d840718dca01c45bd41139ea6211c3d98f6524d23b6a079c61f0116284453f80f316f23d4c42387b310d2067c146934724562ba2079c65514fe1b0c04587710e3a407c30d8b350aba30548fc81eb1eb220f441d87650fce397c3cc80b301f632bc29b8bef086e131409d86af234a0b8a059c21d11a603cc121408b827e022c0b582ef05da02cc60c8b7915d2044c805821d05e609847314113816604fc53f8701182e05ac1768b790ee22cd40988e0f182902ce059808b02d60bb45bf82ef15de044c10e80d8822702cc0458c1f02d60bb45bf877116762a143808069026202ea059c16b05da04fc06b80b305561fc45e0811316f902ce06b8f531076397c0b582ed05de1c0416a8aab028e02cc5be416b811604fc5088a1701ae05ac3b889d282d70bac4d8808b142e04fc5088f531076397c3808147016628520a3c6c3043a234c77b80a681171864045808914260bb45bd408b8112051c09f87030e02022c4e98a1102ae26c403789c30262093c50a408b8112051c38082ed011601bc5818131049e2df20a3ca4d05da266a09fc13f028e26c41758daf13a504fe0a382ef05da36bc555408b8dca1864045813e828f051c22381e122561a0450a8c1f05da0b6c5be4147828e05ac176861d1b5e2dfa0b5c1470c3a285a045c2ef05da2bbc5188aab011605e40f58a98828f189c38080c70d86111c374883d10763cac72f929d0c2e04fe57582ef1425044e7a9883d1026073c8a6811314220bb43b88b7882271c047a9883b1cbe20f47958627088e077494e8dd92582002a059c62708de1b0c374883d102645340e793712106192441d8e5f1e561f9c059821f021a04240fc81030f4e20e494e800b11c6129c089805b15aa1b4c1c288f9034e14dc5f3902c822714c42b384c48167189c36186e9107a204c79580b303b20022059c627018e02cc36186e9107a20ec72f8f2b253a29ca059c62708de1b0c374883d102645340e79371108a1d5c41d8e5f1e56031c0a5821f027e15742b98f5903420bb402d8537253a2ca405992f1026a2dec5b7857b094e044c36f8f56827f197c24e862d0cd604b630d800a824b0b54002871d203e34c413282f30612398c736937481d703ac10f81cf111e049435986df025a3d640a3813f029b05fc95d41479ea620ec72f883d1e56204c005894923624a7406f413fa01608741c7830d004a473a096c0eb1ea62114405812d111a061407d812f8a6e4172092c0eb000a049409687f10c3611a41798d55135e14dc8cf9138825b223c7a98845101614dc97e85a720ba51148d84125800a20e444780eb043e073c7a9883d10263d6409289f5025a45342eb92a10b5e076c21c412d8366162c7a9883b1cbe46c48da80df1b364dfc30d8c20824b001410f81cf1ea620f440987f10c3611a400582f31292047e8d88d5481f730ec8368651159103ae372821f009e12d437080451f31038e805821d1da209047c340e1855a00bc372859681b3198417382a104b24fbc3af40a78cc20b9c9f780a681ab0db41b840d1800a01a40588a5281930e7c2a440bd88e20e6a052c0eb1145010e2958042812b201c70b4041800a0102021c57f01a9006e17c82f708ca036400d4041812a010c0528b1501a201040348b4f019202f4070864f172615cc9ee40e180862c54068804100d22d3c06482f50d7a37ac07140bd85ea1af43678043157e0bac32880bc81930e140218b1500d22d3c17a86cf1762069c1ff8684817b13945d840918d7a1944242404380d2047c0028091103e02f406489d7008626f41768afa819302443d58005023e03ec58b89e9289e2d42021c0a50c3a0104048885f017a207c00280c90cd647044eb909705e6010a048cf2b000a047c07d80e10122029430e80410b620494380812d0cd618bc94d821104ed04b64f482ed16a10496052861d00821af4002811f01f603244068649162e27a45a88bb3033e321208fc005025a2c442bf80a5025a2c44092866b0c3a01042d8811f0e021b2c413840724262c2a096c1250cd6029407080bd0c3a) (ReplayFast.packedGroup 6 0xc38c81ed0059011e001871905ea00b43118041008e0244086853515aa2c847728ac8808f069c518803b8d7a221a00dc5350081000e038803b005a000c00d8047044e33345bc8b3525d6028c60a861b008214cc4c740a3805a000c038801b008e333401d8b3516f229fc95381cf0145011e023800300e2006c0178097948e00b2023c03b005a3334574403b800600c400dc047005a00ec0018f53108e1ecc422880b00e2111c04b87010dfe19243258b7912ba0014086853707922fbca3f817d00364062052c6610136063c2bb883908b6050c18682e2812f000c7a9883b1cbe20f4795803b253a016400540738e060c548b9404780e600ee052802d001200b407880a500063d4c41e80710d760e146668209007606b4975880d01f600140388003005a19540d68b7910723d4c42387b3093a23d449c811705e62cf201dc02d199a2ba4001802d0caa14a441c8137159200ec17980f30e02476c0028361008d00ee2e8802d0caa20e40018f53107a1f9c17082e326ca28d40a281431eaa06ec1b09233098600ec25386e10d7203d431d809721a903ce0388aab00061b0c11d9010814b00b408680a502ee00b2052c0a5000600b40798c170202340c67140f3800a186c00180a501e63d4c41d8e5f107a204c0a3800b17ae51c45f940f3800603cc3348e6305e6040480594448203402c60b40f3805a03cc6718c1681e700b4671944480e3000c038842b019350fc080937080e301c40bd802c814b111c0014071800600b403887ef00124c6c1188655022a2fbc76c806b066a01a419f82e1290e11040918acb18061adc359829c80e300b498d8bd30006004c60b864b0d8608c45f785290dce20ec72f883d1e5601a494e807080270a849b5821d0f4605941734003805a03245fa8231000602940098c19150a2bbc0e98bd90c9e1af45bf832724ee4802064c0a51832004c5ec836d150a000c57781d30192029460c801317b215b426088190fda09d462a4073805a189c0044003814a3064016800302c2307c00980f1045a2fd45ec827518aa01cc3f54003814a30640098bd901e22fd41b6822d005a04243278971039e076c079812d0006302448c85af0bb623b440880831cbe209409f8459183d04b60e780a51832004c5ec80f117ea0db432787eb0fca205c72f8db50bb6234c60f410185aa296418086df042503ce079802d02020bcc0da8304820303cc59d86cf005a0cfc03480a5183225c406c8211043a085c60f8e6d26ea43ca079cb3b039e029460c801317b203c45fa836d005a193c4b88b7f148e307c81388111cbe20947f2929d010638dc990861b0cba06f2078c10d0059001e00280068193004c5ec80a51832193c2ee40c383c20b0c08186650556003c30b837b04324a8c6538244814b333401640478192127c0614013805a333460c8013004a2bbc98d8b7f150a194435e8b9b021a0e12012d31b02ee291a009c02d2636022c4b880090026127410a889911ee0ddc20e817710a60d3a009c009199a004c6a380471a8e04341ce40138012197c04d818f004e009400983990d3a12647aa838d0286324c05282e2818739ac17082e30442050c061400f808201a400792a68193125c209408b9dca00b203bc36b008100ee60181ad15bd00b60168623007500b601d80f3005a022c60c8a170d7a49b40648bd90c9e2f3c3d08807102e01dc0788bf506da426405d4077805a49b40798c19150a00ec0458076819300b493680f318322a1401d808b019201de03b8aee819300b493680c916fe2a1450b80f3183200ec0458667020219243b88c1f1676186c150849d010632e43349427103e06843b2837902a50406113841f005a49b40798c190d7a285c01d808b101a201c0788bf50d7a1c143b4879f0eaa0684295815321b650c409c813502b2060c25788310e761d6c0a040f18032385c60440c9805a2a140648aef051a03cc60c865106221af450b808b24da086a064c02d01e6306435e8a170116067c06487ad06360bcc8058c1f0c9249b43cf40c9805a00ec080801918121b340648815142e067c1888a8501e63064045926d01e238dc85a8c1f2456242a080c02d150a032440a8a17062203cc60c808b0f2603c46968c1e81e31af4324914d040e086a064c02d142e03cc60c86bd01920bcc80582e3183e04ec32485d481931d540168a17033e00ec045831b0f52397c0648019264503260168275027100ee0168041000a01a401d8a17150a2dfc32e8061033e00e44378c64807700ec0348005008203cc06480f114222cd45bc8bef033e01842978139241a3ff2078c03b019201a4020806101e2274c3bb805b06d614bc0d0875881e3010401d80c900c2001407889c3244a2c940cf836b0a5e1d62078c1a7008214d4020803b0192018404582f506361eb43aa8138819301a4002804101e6266c53f8a4d14de352c51e819f06d614bc8818ffc807700ec0348005008203cc30c812d079a001c3798039036604040d080c901e2379c8fe412d8e3200ec789803900d201040d9858b020206846c38c6500c229e2080c069008203cc4cd8a111362274c0e98396807720e433094770202076c154803b025a1c243778c90825b01a40028f132706044e0d98cce82030aac0838005079a001c37986f706823f2c86c810f11de343c135911c81e701b4016861d15de)) (q (ReplayFast.packedGroup 6 0x53209ac64f029d04b60c5889b1a51046606b80e1160903ee779907681e70ab408c8082817704b45c28069026a043407980fb002604e405d4135826a2872096c137025a287209bc14b026b04dc09a41399bd2370461294a5245904de00194a5034213245fd801f181a04dc03a401f8a42007a09bc02124c200145c29137167d04d65458af5026a5294079802124c200141d48b84826b03cc520810f1a1a0aac57a8a1d17be02149d794950006159417781a1185a07340d9412d826e04d4096897b294a04e40868123034e4cdc1c2831b1d721eac3d48dc10ff2397c0528715000610149204139a94a04d4096800902722f7ca4a8569034e0c6c75c8c4f0f5104e6a528135025a4bdc0019271034e0c6c3d587a90ff2397c38b87150cd21aac8e393bb0aa5048e81f808f000604ec3d181231e0904de09a8b3f294a069c77a4135821a2feca528703025a069ca3f8251100e242c3f386ab098904b617982e30276000c0d3810d17f609445ba41238f561ea43fc8e5f1dfd03ce0798a1d17f60476264800281e709445fd8567266e2bd408e8009294a03ca08ed31b294a52541288bfb0ace4cdc57a8123023a2872091c2ef250d04765ef800904a22fec2b3933715ea03cc3f7871d167e000c1968d1b204a0bcc45c41018956159c21340f3970a069c68c82eb100e03cc40640fb80060e145fd84c900862872079c80f0f661c045c281a7063648ac57a8f61151503c6717805a81b701a400282dc818f134c62940a380d2056c6e9406f995a100c020405f807a01bc01e80a30c32017a051ca4b03d617bc156803d03f6033a037c06f160100f65bb86e50146016c8e5803c81470434051805b017b1b0c05ccf0f0005028e0518001800a0002051c9d10042087c5ab80a301ae187c5b840a39ea620fc0e786bb11fe1b0c0b38aa9088e076c7698b710c9e4824395805f0b5e40ca040c0050043188c086802080a3088416c40218cbe3c542c5802100a238dc92f806585ba32040d98d8680a3008413980031e2a3e4493084050c3e03848da909f165d008624e80b90cce28bc03283831e2a15cc0288b070146150404c80811f2a0f2408389bb0042111423e949c8043162c2b986670a263e542028215044e107c063870d08fa0a9c34c81b3004232046378d971b4a367c6bc8d8708e2099c14982a9040e358a010c573054e3d4c36188451016008405e858924fe42bc2d340bda36a48c42d340218ae6162c15381b30cce1c3434c847d039e4e1c10890ad004246d46378d971b4a35e405e8d7280433d4c41e8f2b0d86000c0108ff505922832063c0031c6e45448d889af1ea61b0c2b2883d10261d9406380211291031e3808771268900867a988450eae20f47958573039e4dc43c281b30d324e1c10890ad1fea42bc62f936d00422942028c0b90cce28bc04c80650ae60e0c8ad8f95018e137420180511d6d031e08384cd11c502e605c80c714763e4420e80af021a4a02063c721017302e432c8a2f007e031c08386d4818f15cc23e40b9870615cc32c845522b610441118d8a81470e0c2b98f1507d20f1a04bc65b1072402c10e81bf10f6110a01ec6eb0005000604b81e303ca031c32b85bf00d21b9402080a3050617a40868613017200f4343869b1d0e0b740d9800119161a0c9f58595040a064201ec06900820b7401e8492817317a40208c5b07260e841dd8fa101b61a1c15480390a6a4232051c0b9012e1b9402086c30dd220f441d88450fce397c4058037014614e4001857f23023f944e040b980d20104361805b0a5a1b9c41e87e7014701042968c770005025e018804681170bfc0014047811601a402380e100c327140cf8060808f0434023408b80d2011c582810d01c101c62bf800280c303847a988470f661b0c4e28b0505da28fc01790111ec248ac54d40478116010429c8069005e1b940308b0505d60bb402389c480c3022c3728069008214e416e802f01c201c4175804785ba010401c804700c2291c519408b80d2010429c86e50dda210c3be82dd005e022c5828a3f00c2025c54d922b02f9025e14693b1041d022e0208539131e01a402085390dca0b74038ca4f00720184023c54d193d00b615a8003800618740168071008e02e4020932700061c64045402d80e2011c5bc804700e22934001871901e202e4020806100e2011c016805b06d614bc1f087c710261f9c90e90411a72519c5be4071817201a2023c071000618740798047062229fc59a8c150146025c0b88c168147000c0238c1514fe03cc59a871903d60c440168ae925d6018ca0e91a70f5a1ecc21a879b1dca157476380fb0d4e1c12023c00300de011c001802d023a0c445238b390e32484c9ee871f163a2c940518100823b00b402380030d7a03cc51e8a9905d619440e992010aba4bfc0868b1a8203186459b40f380de000a05cc6230005028e1b6855d0cd604745158ef9039e08441d582e68123087432d82e122be214c1428cc6808f011c01680030e3242ec0518a670cc23f74537852b0121028e023802d0146000c0b8871901e602e438f8bf28173000c051804703d60ab42f78661005a09142e8862300824f7422880b906d6018463e40f3808e0ab40168311148d028e0388047000600b4311804127ba15dc2ba8bd517e2149c59040918c462c8402040718c32000a023c0470aba) (q (ReplayFast.packedGroup 6 0x4c0058001005a00bc372803100c220e432a92a700d60cd4170915f10a63b44142829501d2331c2e68049093a06ea030c02f0caa00b498d88390d1a04540358ed9066a44c422082e105ce1adc359830302be05948b28e6d01de237465c4031802600b4017803126361a3408a8335006b058c17340318026002c01686e50902002c13b4013801600b40178013148d002e0178655005a0424005802f005a00047a9883d0ff200d40308031044617e48d88d5505e60b8c09d810d00e50186017800b005a00047a9883d0ff200d401882231072011e2e5804a80633d4c42387b3107a1fe4005802f0e4600b401882e705c204ec0a282f30006398c33486410daa10140858ff315ae4acc02d403590720874047903f000649248e487a3027605144418679293a1904454840524f640ba016c02d005e1954023803500c2011c223802f0caa00b47a9883d0ff20004005900b043a223481f80eb0fe20af415d8acb0d6e04ec14e8072808f00bc32a8061043e00b40008047287e187c76c8d0d03ce1734220404780c200b4000861f00063d4c41e87e7008e03ac0a3407da6e21c74986833880c3002c00080210c3e14dc7a988451016022a028c0c100a100b603e800b005a03840308118805b00bc016809d00020064005900b05e6047a04ec02d013a00c43618003014a07ac8fc883b1cbe02cc01740a580163c3c593409d801604fc50c802d000215ac04e8019181616043c0409d801604fc05e8bf6805b002c7a988451016000401680210a6e022e1b3946f000500b604e800b027e00c435d8f53107a00b40f58a1915e234745ed402d8062022c052871d0c8e3d4c41d8e5f043e073c7b282890a6e00b2052c00b027e00c410f9247013a3d6485c81eb0552033a04ec6c300162a6c58f89c522c6194c2cc408b843e073c00586bb01c2046454d8b1f1a5e2712039c003070a46c42aa8c4117d1017632c88f51272045a023c00b035500be03e800100e60174023802f0016008456792471eb101ce02e8047005e002c79b800100421db202ec00b005e011c02e86c3017246aa02ec02f00ba002c3a58f5880bb011c05e8ada808f00bc023800b000615fc06f4047808e389400140479ea6210c411802f0062002c02e8047138a275c140405d9ea620ec72f883f00ba000c1b993a480bb00bc005805d24623d6202ecf53108a202c361800b00e235548a582f30cd201744ff80330a6e28244aa807313a90176179800b0a524d044aa831513a900be004802f1ea6000c41f800b0afe490c354810d17f2101c5e1402fa63600bc0018f53014a20fc2029242806301f400580310116267453486bb1ea620f468e8a3300ba0494544405d801600c402e8f53107a29a441d8e5f1e56011c325929d0c362a1a02ec05d0016022c4ce803114d21aec7a9883d1a3a0274519405d80161b0c045899d006229a42b48a4f03460bb47ac90111b5a192c02e408b800614dc3768845101620f43f3800b18ee29c411882ff149d00c601886ed01ae00c400586ed108a202c527808b0063002c29985290062010206bc83d0fce002c9308003291e29c203ec61f000101769158a8880630084538400b80fa00c410f80f7001612e425b810f00b900c608680f6801700c406b864f01ee01f47a9883d1026043410f81cf0bae25242d790330015035e07b810d01ae01f407b8137025e1dc47a98845101600cc4e68e1716ad04be0978311005e01f407b85d1021a03aa097c137024b402c179814081ef04dc18380f7000604bc7a9883d0fce14dc63b81a700b503de03e81150e3a04dc15090d30cc20b549ad8d31065605a409240978cce20e4a21821d037e025c27f8ded081e19e424c848680fb01f47a9883d102645340e7904106c200047958137093a029c10890f51fea19a42028247045101f634a813702ee01f40008021000638943ed8a0280fb01f40008137093a0854696407d800204dc34a807d070e0084012840d022101f600080212756000c0008361093a008434a8f53107a1f9c09b862b029a101444c807d0ee2016a03ec001026e0d847a9883d0fce000c315814d080a008441d8e5f00fa19a4474407d8002127409b88992336008434a838706c20e147a9883d1026211c333863d0c821adc2d786b300fa42b407a85d9039e03dc10582d31aba27ea0a6c0010042000c24e8f53108a202c41d8e5f107a1fe472988e90cd20bfc8a2805e8283460c0014137826e0954215413782821bfc7a9883f026e1aec7e28002828317440a08003030a04be7a98845101604ba0a0c14d000620e40a08f53108a202c41e87e70a6e053c4248e352306122463b82f312be016a0a7c53705fd053609b8f5882833d4c42387b31076397c41e85d1035a04dc35d8141239a00240c289b715620c6c834870f274a000a0a0c009070a05047a9883d1026087c2d59288828f1f546ab8c7682830084000413f8c36000209cc13b028a0b7c5f08ff2826f04dc09c80bd0d8104e60818839021204dc09c813f055205040148f53107a1f9c38186e50006051c0a68c7700b60bac73d8ad2829b47b486441479232172c004414183ee0ae414b413f821204e438085d10556073c0f381c50382343490482e900160bcc36f9273137e480c2818e6482731744372846f05ba0aac9e68ed9008a079c0e2823c826f17440008021021a) (ReplayFast.packedGroup 6 0xd440634051815a0142048c661031d023e2e582c4811b159c2544087818a233203fc0b5225101ee2b186a280ab005c805402b80d205e2012c0ef034602ca00ec0b10091005e048806d005600b400b8021014e001408693ef05ce052416e801c802f0244012806d017600ac00b82f3005a059c02a804f014e073c08686bd002602340bc86d701061b7c4fa80030b16056c0544055812200ac0168661021a01ea012c091005600b4012805500da013a02ac02b0122015401287d90106198403f8839061a0b9c90c813b017616c404387a3289a0a8c0e788dd0c821014001814102b6155c70d87fa810f02440158055004a01fc41c808f012e02bc65d81cf243202ec3ec808305e61984663866906dd01fe0158091004a00b4429808700fe105204bd1e9197501fe3ec86e304d10096016866100490156048802b005a198406a8025804213fc06b8097010e009402a818f22bd01561a2807f013200a407c805481af1984151903081ab1c0404882f3005a198406a88390066486405d864f020204642c08bc7024603da06ac02d0cc24a9c52380e2814b123c020409181ae0e1401582f3005a20e405382e7039e07840ef81db027602ec06c8145000600a40528091002641e436b80832642000c0ad811901aa04da052c02b014e20e406c81e101760bcc330800501ba096404780a481bb00ac17380d902c61ac206cc02b148101ee13b807a81af00ac0168a41071a05dc13b40a9880e366a015c02b00da02ea046c1011bd603da015c21d0026023485282f30056003a046c0d7005a02a4020821d05be09f410880170cc20014187885300da066462b800301b2003c125816f021a1c2404640d9802615fc20c8e4502020494a4180f681af00b405482df04fa005c6498003000a0c3c0cc857f00c902a610e801305e601b401580ba814b004c015c02b013f186c041408d802602ec34f866928b23be430d80fe80571b5c33586cb039e43cc10880a6802f00b46288017005a023401540958d3e120c037408d83161984046830f1ba605740c7408d98e619841859117055204b2015c02d0365005e01681b3005a391c639808d031600b43308095036e445c06e812d0f46004c33081cf0696052c63982f3005a3b440f08005228206f405d83c91262000c2c88419002e056c99086d70105005e70c8e1d1942341c20484070056005a04ac18b005a4e2a046c18b1ce200b603480d9005a0874009402d9b5e02ec150871d0cc2025424e869f0cd2027c14f802d0119027e6d780bb012a186c0ce8863013e02fc052800305e6524404140a5a63606c49b7409f8c36025424e931b05421c74330869f0c4e4d249b7867f0361025604a91450946027c24d80a526de45ac090409f812a186c04186610542451424d84a3013e07fc6d780bb21a61c74052936f01da4abc14391ef0422073c45b40a5a1a622b204fd0d301ce3a5204ac61b0c4e19a488a8daf01764dac06c821112da073c8f7803f02da027a016c2110265004e016806d01c2025408a8021008200b400980e90006051c2af80a501d603cc0d180df0066035c36684b10a3a07ca04ac01301c200b420f804f01ae02ec32786bd014a03ac0af8571101a0252052c10d01c100b600480eb005a0604070402d8152002407580a5022a00b400d40a9801203ac00980e9014a058408a8571034602a4020802d802603a430f802d01760a340f8416181c20084004816101d50606010816182c203ce00980e9028e520a054c01301d20bac2ce848f0d7a02a405d82f501e5058600280de81c3000c070801301d2051c0b08ceb28fd03ce02980de8003000407940bb800202ea032c00100c9034600080d082ff000459d4079800201e2050c001014102c600080b0827b000409e417d800206020bcc0011901020e000808282e70004536416b800227ca0b4c00113ed059e0008dc082cb000434940ff800203fa0b0c00127e9057e00088da82b7000471b4153800221320a8c0012561053e00081ee829b0004a4a4147800245fa095c001025505060009276827f0004936413780022fb209ac001166504be0008bc8824b0004591411f80022b4208cc00117a104560008be4820300045b040fb8002268a07bc00113f103be00089b881d7000451140e980022e2a070c0011801037e0008b4281af000460940cf80022c2205ec001165902e60008adc8167000455940a580022be204ec00111ad022e0008aa080eb00044ed407380022b9a035c00114f901860008a368093000452940438002283a018c0011391007e0008a76802b000450240138002004c0648b42802700040018015180212ac2af917f005e004a00ac001003e043451140138002005400981e10176073c034804300622f92021c811026900be3fb8e5f1ff63bba00ac001000601a40188be50ac64dc45a18013044e0c444c3898b22fe007c51180c3021a370460093f5005e03ec68d82f105fa0bec24584910029007e00080690062000c00981a10992007c6008c13137601d2018c0010006004c01083851802010c2648a22805f000435f800322fe0402016c001151d004e0648001151e01a40098009144634ec57c802d1802187c05d810702aa0ee4041402d8002002408e8a22802700040048605144634ec609800100d2187c05d92b10017068429086bd23a10006372802d199a)))) (q (q (ReplayFast.packedGroup 6 0x33c82e857f095600bc4024041808202ac05080bd056e19a4255857f034623847d04041806202ac03a400f8c3e003a019c003001a03bc26480b88053020c00680bb00520594024802314b2000c2558033023a03ba019c13f05de37dc01888110afe00ba014c0bb010604fc01480fb00ce03ba014c00d266e02ec0418029027e1944001879f02aa1fa483b801e8053047405c4023802a0bbc05c401b80360aac06d861b0045006e00980230c2602ec00d8165027e073c8e040199d7e00644cc81488047006c0b2800d0106008c30f81650106008c009800501a200a4326808b02e202ca014c00502ca008c009866b0262030a011c013027e4cdc0a887a101fa20da00dc00d28c2097a006c05700520104086804d0046003401982dd0366013c0bc857300363aec7d18c6500ba02c40568d7f1afa13ec0624041809a073c01480230176003401980690cba043409f81652382189418f80128037003400d8d84806f02140184023809a00340148037004600cc25a85e10bd2137468f806905ba06cc0bc8d7d1afe010405a805d07fa319202ec2dd036605e46c14057801a01a2026c033001a00a40ba4023804600cc006806912c9008e00684d71ece136c38585ed09ae15d415480690072044a00cc0230385003630f861b0052008400c814d017600cc041810d001a01240268013145604c409e404d820e195441c853b004200cc087863701a601dc1da808f0a124a4c2c8404980920182006c029021a04fc05d80830b621af40108019029a00cc02b813d0e0a1e7c42787691042202c61e8029021a04fc36580190042130426f8003009a074c0f580ef02d608bc747800d02b1013609f804d01f5015e014810d027e02ec04185b1004200640a68662809b05cc11c404985de03ea014c6230c3214f401986d923fa12d4014834d00923e12014c53d011200cc36c91fd0072041c087810d096a4a543ce870b0e123c4c154826b10a20134014805192760252024c0bf1006433a014cf1f1a1e00a2019c0530dc200cc25a810f00923e649b880bb0066043425a86e1021e01240b286bd096a00cc3708005021a043c0838049027e00840a688371cbe209441c847901ea020c94e801280933e648f84047999a004201ac57f0f9500460848010804f031c09a4011806a004404880091072035401381e7065e043402340358022024400480351072079c32a80278046009c2e68076806b00d4048800910720aac08692a70206329c069894b0bf2011e2a3942f0022050401a80470176194400180990b1615fc0958dbb2046074c02e40118122002441c81090092020c00881e70096003c24e89388093024441c80090fb2466c1118411009500460288099000600d404888390012011c05d86510d7a00440118027295a088c48481170276101409c809d0ff60bac40a8df70091014601a8ee525ee024441c800900a2042c02b868b01be0df448b802313dd015e0858c5d13de09e449a4051812215dc00480510022008c2e6847d010d014601088390a96015a01ac231006a50bc04887ef067e04a42a380bb008e000c2c5857f1c3e35240a781d3055236ea01ac0910fde00d432e833f1072002432a871d0c36349415481091296014419688030206012c2ac80d3076a18f41fa92de80a300240288839067e39b438e868d0caa04244a5832d02c6040c025832305ce034c88886390d3d00d604880090d1a4f3401a409d8ac239ca03bc029044610f436a405d85d60122023c091008e01dc98d811f014a027c04880472636047c02e80b9199a02ec06c800280ef024402380772636047a03bc077199a02ea03bc091000615fc02e80b9070a0db487f92d880bb08c4023c091199a02ec001857f0166011c08f810d01320db487f930528fd011e0238081008e000c065805d05e6524402cc0590105017604c80dd0912024404e8009199a02ec001857f05c6017409d913b00ee48a2065c0990122000c2bf80b310ca202ca3f404781ba122404880470e0e000c2bf809d00123334059808b01ae3f94380814d10be21943f387f91016037c04c80cb0b463bd206fc39106fa041413c83892959037604880030afe02cc06e808b1fca219440581a71d1d037604880030afe157c0598005034e3a3c40387f9021a186c04c90ff010638bc91f8cbc81af024466680bb0166022c7f2885f10264a9c0e789e11292020a023c0470cd202440048ee501ae03547ee8099000615fc08f8ccd0cee02ec041836d0d961c446d9885e808f024477280d51fba0264001811f008e0294666861b0176020c06cc5b10455035e0488ccd0299011e06a80031fba026425580910012027406b84050c8218f4111804681af43fc80340d5812219540044099812202e4001801f0012333406a83850176020c2bf81571bee016c40887230132397c1798f0681ab024400489e10c36003a04cc0910e3a0cb2048c003013604ec0168091013204042bf810d14d604ba04cc09900aa004a04cc0990176005c2d980d50ffa20ac7fc81ae81ab101c81e409b802e0b8a048d0bb01361c6400b80911072402c13d810302120b8c1cc81431ea9021604580850249031e933805e818b06cc16e84d9199d030e30e816501160284067401d8c3a0072020c3cb008102d61e7804081630f4c02040ad87b20102054c3a70081026641c80c2812f) (ReplayFast.packedGroup 5 0x50ba014c025004e00b4014830100f900a66d780248047186c000400f80520094016800f070a009416a80bd005a007409b8547285e046c023858d004605a461791d08057383c0124029804a01a430d811d004a14ac013854701060b540238d250b1a00c407d8f110085009e012802d001d009600a8029003a009405c8047001e03bc2d08072804b00a400e8027003e011c007802501f5009e01480270056004c1c2801d005e1afc99b803300a602f2019c0630c26054a017c80d106e217c4129201253a074c0418613017500ae1c28027005200bc05c801f00661a843539337199a187c002802b0c2602f404182f509c100ce00f801d173500be1c28029003a1afc41b87f7005e466c202918f000500be04186cb070a007401486bf106e1fdc00184e5247e38ba013c0270053011c0b2402780b60074023800f00ea168402f40258b4201aa00ec01d0176194400b80b9004a01cc0238b2901dd009600b800e803b0074036800e803b0074009864d1b5e05ec30f800500da022c05c80730166009427a401d8c3e150c87d806d199a187c0028069260e184c00e808318b6009c6ee81eb00f2022c09a817f019e135482d40278c3e01a400280a900e600f409a80710cdd006e0d981791b09005e01680158006005400d8081004d005600d8027012204fc03680bb00aa004c324809b0276005435e88370fee03c4014801b002e009c1708211012204fc03680bb00aa004c324809b0276005485b86bd21261c3c0bc8eb8802b0014010801500ea132402d401585da2ae400a401b802e0b84108809b027601b405d8055002616cc048813f005e006c17680f7035e20b43ff8e511cd200ca017c017004e0b84108809b027601b405d80550026010405d86bd0c92024409f80f700fe0162013c09b02760154009801700da02ec1708211004e00bc020803502010106324807a806b005c17082110176192403d86a5024900be013801705c2084404d813b00da02ec02a80130b6602440178035003704fc08081af105a1ffc7288e690036003402d4027813604ec03680bb00aa004c3248091004e00bc01a857f0082016c25592c50ffa1ffc4158865253a020c30d92ef00563562020c00d0042006c41a802b13b900d609f82ed05ea41e492d80338036003400a402f80620bb4067402780da02ec35e809b0276024409f80550026192400b82e1042216cc82280350d5612c4255854f004e003402d86a5017900a600a85d500b5006e02f82ed0085003e023801b001e184c30d87d9000a01a41b2400f805236bc019801b0052000c2df8839001a059400781cf091a187c04180d1027e0104015805b25de)) (q (ReplayFast.packedGroup 4 0x4bfc0888193007e3d1c28440038072333c0348005019a028a000c003008e000430f8053001e003416e80b70025000e0088017002a000c05d86bd001e04fc0b2801b05e6002c2588587232a1f2a005c00b002e003c0b280bb0d7a005409f87050f1a0074000800d00e605f4874806a8037005c0078165027e0054001800b003a02ec35e8001001a46e400d8072802b007400780150299002e00780150022003c05d801d0202003c0b28075027e193c000800d0016017a00ec001001a000c2bf858b008e0084007800500c9006e0a6813f01761af424280fb027e02ec0cf803a8027003c000800d0a96006a007c0c9005a003c0e7800100d2187c010814d001a383c023813f010602ec001857f00261fdc00e813b188201cc03581550085007600080690c3e02ec7078083001a00840a6800f039e004c72f851723420b8a009c8111291003e00e8001001a383c371883900d2043c692800f129629d2007c001001a011c01093af0c3e053409380830026000c2bf858b001e05cc0988036803b041c000400f817600040068cd319de053c09e81d3023601ca000c02500d2187c007802f004e009438e801d0002007c046806a80030094007871d047e00940148069005a0004011808a80030bcc01480bb004e00ac04180011bee2bf409a402f804e) (q (ReplayFast.packedGroup 3 0x1e1476a84d727f9002635b84cd20c5001e00086fb0556011437886f50bce178438686b90996418a001c069000a25940008003000e1bcc0dc8619219e12f4005800d0cc219540048018801b000400580030de6001c30e81b90c32433c04b86f700720034284806f252639fa006c0010c3201a400283c119663f6c05780e50d3d002e00080030de6001c006861d037218648678097097a1bdc41c8069000a002c00780a704321e140258578801f000400186f3000e003430e81b90c32433c04b84bd0dee00e400784351f4601bc1e080090182518411291c4801f01a4002870b032614241e08fdb00a1002e000800d1dca) (ReplayFast.packedGroup 2 0x10c46000430c800100061bec1558839000e043400280090002000c37a878503d9002602281631d8223e42a240058002000c37d800702060434002806912ca0aac37886f510721ae474e89130bc23b8413587850326024a003c00100061bec15580450de21bd40348005000e002435c8f99049e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33675 : (runProg 6 (evenMask 217) (s33675,get4 s33675 0) p33675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h48 h63 h64 h74 h76 h84 h90 h93 h94 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33675 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5016,Z971,Z971⟩,⟨(R u116 Z1864 116),Z5784,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2645 116),(R Z7737 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z247,Z4071,Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5167 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z6813,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨(R u65 Z431 65),(R Z4438 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2228,(R Z6994 u28 28),Z2228,Z2228⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5638,Z1746,Z1746⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7447 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1064 93),Z5049,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨(R u116 Z2706 116),(R Z7765 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z296,(R Z4141 u84 84),Z296,Z296⟩,⟨(R u120 Z1223 120),Z5220,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2072 120),(R Z6845 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z2933 57)⟩,⟨⟨Z538,Z4490,Z538,Z538⟩,⟨(R (R Z1632 u28 28) u64 64),Z5460,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z7211,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3318⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z4917 u84 84),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1764,Z5668,Z1764,Z1764⟩,⟨(R u48 Z2467 48),Z7483,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z5098 u84 84),Z1101,Z1101⟩,⟨Z1954,Z6720,Z1954,Z1954⟩,⟨(R Z2769 u125 125),Z7827,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4208,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2136,Z6875,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R Z625 u29 29),(R Z4558 u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2282,Z7268,Z2282,Z2282⟩,Z3376⟩,⟨⟨(R u65 Z840 65),Z4956,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5709 u109 109),Z1814,Z1814⟩,⟨(R u121 Z2541 121),Z7584,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3883,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1132 7),(R Z5134 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 Z364 71),Z4334,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5279,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2194,Z6940,Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨(R u74 Z683 74),(R Z4627 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u62 Z2354 62),Z7407,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3449⟩,⟨⟨(R u90 Z908 90),Z4993,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1844 u52 52),Z5743,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2590 116),Z7627,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5023,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1885,(R Z5794 u109 109),Z1885,Z1885⟩,⟨(R u116 Z2649 116),(R Z7744 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z269,Z4087,Z269,Z269⟩,⟨Z1182,(R Z5179 u84 84),Z1182,Z1182⟩,⟨Z2030,Z6826,Z2030,Z2030⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4450,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨Z2237,Z7011,Z2237,Z2237⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z736 71),Z4714,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z5645,Z1752,Z1752⟩,⟨(R u63 Z2415 63),(R Z7452 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5061 u84 84),Z1077,Z1077⟩,⟨Z1931,Z5969,Z1931,Z1931⟩,⟨Z2722,Z7778,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z319 71),(R Z4150 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5238,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u57 Z2086 57),Z6852,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z544 u76 76),Z4495,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1640,Z5468,Z1640,Z1640⟩,⟨(R u48 Z2254 48),Z7224,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3333⟩,⟨⟨(R u48 Z778 48),Z4925,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨(R (R u48 Z2478 48) u64 64),Z7497,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R Z5117 u84 84),Z1106,Z1106⟩,⟨Z1961,Z6749,Z1961,Z1961⟩,⟨(R u62 Z2777 62),Z7850,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4223 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1387,(R Z5260 u109 109),Z1387,Z1387⟩,⟨(R Z2162 u10 10),Z6882,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z647 u109 109),Z4571,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),Z5589,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2292 u76 76),Z7287,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3384⟩,⟨⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R u121 Z2548 121),(R Z7591 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3915,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5142 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2825⟩,⟨⟨(R u71 Z368 71),Z4350,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5286 u109 109),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2210,Z6945,Z2210,Z2210⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u74 Z691 74),(R Z4634 u109 109),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1724,Z5612,Z1724,Z1724⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7414,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3458⟩,⟨⟨Z917,Z4998,Z917,Z917⟩,⟨Z1849,Z5755,Z1849,Z1849⟩,⟨(R u116 Z2602 116),(R Z7689 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5030 u109 109),Z1023,Z1023⟩,⟨Z1903,Z5809,Z1903,Z1903⟩,⟨Z2665,(R Z7750 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z288,Z4099,Z288,Z288⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨(R u48 Z2045 48),Z6835,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4463,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1606,(R Z5446 u109 109),Z1606,Z1606⟩,⟨Z2241,Z7023,Z2241,Z2241⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,Z5657,Z1756,Z1756⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z7467,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,(R (R Z5065 u84 84) u109 109),Z1087,Z1087⟩,⟨Z1942,(R Z6309 u28 28),Z1942,Z1942⟩,⟨(R Z2744 u61 61),Z7804,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4159 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5243,Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z6859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u12 Z555 12),(R Z4524 u109 109),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1651,Z5476,Z1651,Z1651⟩,⟨(R u12 Z2258 12),(R Z7248 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3351⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4929 u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1791,(R Z5682 u109 109),Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z7541,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R Z5123 u84 84),Z1118,Z1118⟩,⟨Z1968,Z6756,Z1968,Z1968⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z340 7),Z4239,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1391 u89 89),Z5266,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u74 Z2169 74),Z6913,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u57 Z3032 57)⟩,⟨⟨Z667,Z4583,Z667,Z667⟩,⟨(R u65 Z1694 65),Z5594,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,(R Z7356 u28 28),Z2310,Z2310⟩,Z3390⟩,⟨⟨Z868,Z4982,Z868,Z868⟩,⟨Z1823,Z5723,Z1823,Z1823⟩,⟨Z2560,(R Z7596 u28 28),Z2560,Z2560⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3955,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5151 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2842 63)⟩,⟨⟨Z387,Z4425,Z387,Z387⟩,⟨(R (R Z1521 u26 26) u29 29),Z5298,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2219,(R Z6961 u28 28),Z2219,Z2219⟩,(R u116 Z3105 116)⟩,⟨⟨Z705,(R Z4644 u109 109),Z705,Z705⟩,⟨Z1732,Z5619,Z1732,Z1732⟩,⟨(R u62 Z2368 62),Z7419,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3500⟩,⟨⟨Z942,(R Z5004 u109 109),Z942,Z942⟩,⟨Z1855,(R Z5763 u109 109),Z1855,Z1855⟩,⟨Z2632,Z7701,Z2632,Z2632⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),Z5042,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1921 u109 109),(R Z5826 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7756 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z292,(R Z4124 u84 84),Z292,Z292⟩,⟨(R Z1208 u56 56),(R Z5214 u109 109),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2059 120),(R Z6841 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u120 (R u116 Z2922 116) 120)⟩,⟨⟨(R u12 Z500 12),Z4478,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5452,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2245,Z7199,Z2245,Z2245⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z751 71),(R Z4912 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z5663,Z1760,Z1760⟩,⟨(R u48 Z2458 48),Z7474,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3854,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1093,(R Z5090 u84 84),Z1093,Z1093⟩,⟨Z1949,Z6714,Z1949,Z1949⟩,⟨Z2761,Z7818,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z328 71),(R Z4171 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,Z5249,Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4540,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R Z1655 u94 94),(R Z5484 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u12 Z2262 12),(R Z7253 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3359⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4935,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1799,Z5694,Z1799,Z1799⟩,⟨(R u57 Z2521 57),Z7557,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5129 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,Z6764,Z1973,Z1973⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z344 7),Z4318,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1427,Z5272,Z1427,Z1427⟩,⟨(R u74 Z2177 74),Z6926,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z678 u10 10),Z4614,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1701 65),(R Z5600 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2320 u61 61),Z7400,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3439⟩,⟨⟨(R Z888 u26 26),Z4987,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1831,(R Z5730 u109 109),Z1831,Z1831⟩,⟨(R Z2584 u52 52),Z7608,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6802,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4430,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1563 63),Z5308,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2223,Z6978,Z2223,Z2223⟩,Z3116⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5626 u109 109),Z1740,Z1740⟩,⟨(R (R Z2396 u109 109) u112 112),Z7441,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3509⟩,⟨⟨(R Z966 u84 84),Z5010,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),Z5775,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2640 116),Z7714,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5017,Z973,Z973⟩,⟨Z1866,(R Z5790 u109 109),Z1866,Z1866⟩,⟨(R u116 Z2646 116),(R Z7741 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z265,Z4074,Z265,Z265⟩,⟨(R u71 Z1174 71),(R (R Z5168 u84 84) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6814,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4439 u109 109),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u93 Z1581 93),(R Z5435 u109 109),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2230,(R Z6995 u28 28),Z2230,Z2230⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z723 7),Z4703,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5639,Z1749,Z1749⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7448 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),Z5052,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1928,Z5855,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7767 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z298,(R Z4142 u84 84),Z298,Z298⟩,⟨(R u120 Z1224 120),Z5235,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2075 120),(R Z6847 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z540 u76 76),Z4491,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,Z5462,Z1637,Z1637⟩,⟨Z2250,(R Z7217 u28 28),Z2250,Z2250⟩,Z3319⟩,⟨⟨(R u48 Z774 48),(R Z4919 u84 84),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u48 Z2472 48),Z7485,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R Z5100 u84 84),Z1102,Z1102⟩,⟨Z1955,(R Z6721 u28 28),Z1955,Z1955⟩,⟨(R Z2770 u125 125),Z7829,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4215,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,Z5256,Z1377,Z1377⟩,⟨Z2157,Z6877,Z2157,Z2157⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u93 Z628 93),(R Z4559 u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1666 1),Z5504,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2289 u112 112),Z7273,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3378⟩,⟨⟨(R u65 Z843 65),(R Z4958 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5711,Z1815,Z1815⟩,⟨(R u121 Z2542 121),(R Z7588 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z365 71),(R Z4338 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5280,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2196,Z6941,Z2196,Z2196⟩,(R Z3069 u127 127)⟩,⟨⟨(R u74 Z685 74),(R Z4630 u109 109),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1715,Z5608,Z1715,Z1715⟩,⟨(R u62 Z2356 62),Z7408,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨Z909,(R Z4994 u109 109),Z909,Z909⟩,⟨Z1845,Z5745,Z1845,Z1845⟩,⟨Z2596,Z7639,Z2596,Z2596⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5024,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1893,Z5802,Z1893,Z1893⟩,⟨Z2651,(R Z7745 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z270,(R Z4091 u109 109),Z270,Z270⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨(R u48 Z2032 48),(R Z6829 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u120 Z2912 120)⟩,⟨⟨(R u74 Z484 74),Z4451,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2238,Z7012,Z2238,Z2238⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z739 71),Z4716,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z5648,Z1753,Z1753⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z7461,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5062 u84 84),Z1079,Z1079⟩,⟨Z1936,Z6009,Z1936,Z1936⟩,⟨Z2735,Z7787,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z320 71),(R Z4151 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5239 u109 109),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),Z6853,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨Z545,Z4498,Z545,Z545⟩,⟨Z1642,Z5469,Z1642,Z1642⟩,⟨(R u48 (R u12 Z2255 12) 48),Z7227,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,Z3337⟩,⟨⟨Z787,Z4926,Z787,Z787⟩,⟨Z1787,Z5676,Z1787,Z1787⟩,⟨(R (R u48 Z2479 48) u64 64),Z7508,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨Z1962,Z6750,Z1962,Z1962⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z337 7),Z4231,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1388 u89 89),Z5262,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2163,Z6903,Z2163,Z2163⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z652,Z4573,Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5590 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7289,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3385⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,Z5719,Z1819,Z1819⟩,⟨(R u121 Z2550 121),(R Z7592 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3923,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5144 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z369 71),Z4351,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1515 62),(R Z5287 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2212,Z6946,Z2212,Z2212⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z693,(R Z4635 u109 109),Z693,Z693⟩,⟨Z1726,Z5613,Z1726,Z1726⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7415,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3488⟩,⟨⟨Z926,Z5000,Z926,Z926⟩,⟨(R u116 Z1850 116),Z5756,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2605,(R Z7690 u28 28),Z2605,Z2605⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R Z5031 u109 109),Z1046,Z1046⟩,⟨Z1909,Z5812,Z1909,Z1909⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7751 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z289,Z4103,Z289,Z289⟩,⟨(R Z1205 u56 56),Z5210,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2048 48),Z6836,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨Z493,Z4470,Z493,Z493⟩,⟨Z1608,Z5448,Z1608,Z1608⟩,⟨Z2242,Z7031,Z2242,Z2242⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4909 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5658,Z1757,Z1757⟩,⟨(R (R Z2452 u112 112) u127 127),Z7469,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R Z5067 u84 84),Z1088,Z1088⟩,⟨Z1945,Z6345,Z1945,Z1945⟩,⟨(R Z2745 u61 61),Z7808,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4166 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1361,Z5245,Z1361,Z1361⟩,⟨(R u57 Z2100 57),Z6860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u12 Z564 12),Z4535,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1652,Z5479,Z1652,Z1652⟩,⟨(R u48 Z2259 48),(R Z7249 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3352⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4931,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1792,(R Z5683 u109 109),Z1792,Z1792⟩,⟨(R u57 Z2512 57),Z7542,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z5125 u84 84),Z1121,Z1121⟩,⟨Z1969,Z6759,Z1969,Z1969⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z341 7),Z4240,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1393 u89 89),Z5268,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u74 Z2171 74),Z6914,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z675 u10 10),(R Z4590 u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2316 u61 61),(R Z7359 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3425⟩,⟨⟨Z877,(R Z4983 u109 109),Z877,Z877⟩,⟨Z1825,(R Z5726 u109 109),Z1825,Z1825⟩,⟨Z2579,Z7597,Z2579,Z2579⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3967,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5152 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6795,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u1 Z398 1),Z4426,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5299,Z1553,Z1553⟩,⟨Z2220,Z6965,Z2220,Z2220⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z707 7),Z4674,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5620,Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z7420,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩,⟨⟨Z943,Z5006,Z943,Z943⟩,⟨(R u116 Z1856 116),(R Z5764 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2634 u52 52),Z7707,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,Z5043,Z1056,Z1056⟩,⟨(R Z1922 u109 109),(R Z5828 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7759 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z293,(R Z4130 u84 84),Z293,Z293⟩,⟨(R u120 Z1212 120),Z5216,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2062 120),(R Z6842 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u12 Z503 12),Z4480,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5454,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u12 Z2246 12),Z7202,(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u126 Z3303 126)⟩,⟨⟨Z758,(R (R Z4913 u84 84) u109 109),Z758,Z758⟩,⟨Z1761,(R Z5664 u109 109),Z1761,Z1761⟩,⟨(R u48 Z2459 48),Z7476,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,(R Z5091 u84 84),Z1097,Z1097⟩,⟨Z1950,Z6716,Z1950,Z1950⟩,⟨Z2764,Z7823,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z5250 u109 109),Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6870,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z599,Z4546,Z599,Z599⟩,⟨(R Z1656 u94 94),(R Z5486 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2270,(R Z7254 u28 28),Z2270,Z2270⟩,Z3372⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨Z1802,Z5696,Z1802,Z1802⟩,⟨(R u57 Z2522 57),Z7561,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5130 u84 84) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,Z6775,Z1974,Z1974⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z361 71),Z4322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1433 90),Z5273,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u74 Z2180 74),Z6934,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u74 Z679 74),Z4615,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1703 65),Z5602,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),Z7403,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3441⟩,⟨⟨(R u90 Z895 90),Z4989,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1833,Z5738,Z1833,Z1833⟩,⟨Z2585,Z7613,Z2585,Z2585⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4062,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5160 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z6808 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4431,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 Z1571 63),Z5431,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2224,Z6987,Z2224,Z2224⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5627 u109 109),Z1741,Z1741⟩,⟨Z2401,(R Z7444 u28 28),Z2401,Z2401⟩,Z3510⟩,⟨⟨(R Z967 u84 84),Z5012,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1861 116),Z5777,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2642 116),Z7723,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,Z5019,Z976,Z976⟩,⟨Z1871,(R Z5791 u109 109),Z1871,Z1871⟩,⟨(R u116 Z2647 116),(R Z7742 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z267,Z4083,Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z6815,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 (R u116 Z2909 116) 120)⟩,⟨⟨(R u74 Z473 74),Z4446,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u93 Z1582 93),Z5437,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2233,(R Z6996 u28 28),Z2233,Z2233⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4704,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5641,Z1750,Z1750⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7449 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R Z5058 u84 84),Z1072,Z1072⟩,⟨Z1929,Z5858,Z1929,Z1929⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7769,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4143 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),Z5236,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2078 u112 112),Z6848,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z541 u76 76),Z4492,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1638,(R Z5465 u109 109),Z1638,Z1638⟩,⟨(R u12 Z2252 12),Z7219,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3321⟩,⟨⟨(R u48 (R u12 Z776 12) 48),Z4922,(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨Z1768,(R Z5672 u109 109),Z1768,Z1768⟩,⟨(R (R u48 Z2475 48) u64 64),Z7487,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3863,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1103,(R Z5115 u84 84),Z1103,Z1103⟩,⟨Z1956,Z6727,Z1956,Z1956⟩,⟨(R Z2771 u125 125),Z7834,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z334,(R Z4221 u109 109),Z334,Z334⟩,⟨Z1384,Z5258,Z1384,Z1384⟩,⟨(R Z2159 u10 10),Z6878,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u93 Z631 93),Z4567,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1668 1),Z5587,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7274,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3380⟩,⟨⟨(R u65 Z847 65),Z4960,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1816,Z5712,Z1816,Z1816⟩,⟨(R u121 Z2544 121),(R Z7589 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3885,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5138 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z6783 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z366 71),(R Z4339 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5281,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2198,Z6942,Z2198,Z2198⟩,Z3071⟩,⟨⟨Z687,(R Z4631 u109 109),Z687,Z687⟩,⟨Z1718,(R Z5609 u109 109),Z1718,Z1718⟩,⟨(R u62 Z2358 62),Z7412,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨(R u90 Z910 90),Z4996,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z5748,Z1846,Z1846⟩,⟨(R u116 Z2598 116),(R Z7649 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5025,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨Z2655,(R Z7747 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z285,(R Z4092 u109 109),Z285,Z285⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨(R u48 Z2035 48),Z6831,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4455,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u93 Z1591 93),Z5444,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2239,Z7017,Z2239,Z2239⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z740 71),(R Z4904 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z5653,Z1754,Z1754⟩,⟨(R (R Z2449 u109 109) u112 112),Z7463,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R Z5063 u84 84),Z1081,Z1081⟩,⟨Z1937,Z6041,Z1937,Z1937⟩,⟨(R Z2740 u61 61),Z7798,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4154 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨(R u57 Z2091 57),Z6856,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u12 Z551 12),Z4506,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1649,Z5471,Z1649,Z1649⟩,⟨Z2256,Z7241,Z2256,Z2256⟩,Z3339⟩,⟨⟨Z798,Z4927,Z798,Z798⟩,⟨Z1788,Z5678,Z1788,Z1788⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7512 u28 28),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R (R Z5119 u84 84) u109 109),Z1109,Z1109⟩,⟨Z1963,Z6753,Z1963,Z1963⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z338 7),Z4232,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u89 89),Z5263,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u74 Z2166 74),Z6905,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z654,Z4575,Z654,Z654⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7301,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3386⟩,⟨⟨(R Z859 u89 89),Z4980,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u121 Z2551 121),(R Z7593 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3935,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5146 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z370 71),Z4362,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1516 62),(R Z5288 u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2216,Z6955,Z2216,Z2216⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u74 Z696 74),(R Z4642 u109 109),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨(R u62 Z2365 62),Z7416,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3489⟩,⟨⟨Z938,Z5002,Z938,Z938⟩,⟨(R u116 Z1852 116),Z5759,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2611 u122 122),(R Z7693 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1049 u29 29),(R Z5032 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1919 u109 109),(R Z5823 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2694 116),(R Z7753 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z290,Z4107,Z290,Z290⟩,⟨(R Z1206 u56 56),Z5211,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2053 u56 56),(R Z6839 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u12 Z496 12),Z4472,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1609,Z5449,Z1609,Z1609⟩,⟨(R u48 Z2243 48),(R Z7192 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4910 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,Z5659,Z1758,Z1758⟩,⟨(R (R Z2453 u109 109) u127 127),Z7470,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1090,(R Z5069 u84 84),Z1090,Z1090⟩,⟨Z1946,Z6517,Z1946,Z1946⟩,⟨Z2755,Z7812,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z326 71),(R Z4167 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),Z5247,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2112 121),Z6864,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z4537,(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R Z1653 u94 94),(R Z5482 u109 109),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u48 (R u12 Z2260 12) 48),(R Z7250 u28 28),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3353⟩,⟨⟨(R Z808 u112 112),Z4932,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1793,(R Z5685 u109 109),Z1793,Z1793⟩,⟨(R u57 Z2515 57),Z7547,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5127 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1971,Z6760,Z1971,Z1971⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u7 Z342 7),Z4247,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1421 90),(R Z5269 u109 109),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2173,Z6917,Z2173,Z2173⟩,(R u57 Z3034 57)⟩,⟨⟨Z676,Z4602,Z676,Z676⟩,⟨(R u65 Z1698 65),Z5598,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2318 u61 61),Z7370,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3434⟩,⟨⟨Z880,Z4985,Z880,Z880⟩,⟨Z1827,(R Z5727 u109 109),Z1827,Z1827⟩,⟨(R Z2581 u52 52),Z7605,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5153 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R Z6796 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u1 Z402 1),Z4427,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u63 Z1560 63),Z5301,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2221,Z6967,Z2221,Z2221⟩,(R u116 Z3114 116)⟩,⟨⟨(R u7 Z710 7),Z4675,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u126 Z2393 126),(R Z7434 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨Z958,Z5007,Z958,Z958⟩,⟨(R u116 Z1858 116),(R Z5766 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2635 u52 52),Z7708,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1058 93),Z5045,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1923 u109 109),(R Z5830 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7760 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z294,(R Z4131 u84 84),Z294,Z294⟩,⟨(R u120 Z1217 120),Z5217,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2068 120),(R Z6843 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 Z2924 120)⟩,⟨⟨Z519,(R Z4482 u109 109),Z519,Z519⟩,⟨(R Z1630 u64 64),(R Z5456 u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u48 Z2247 48),Z7203,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u48 Z762 48),(R Z4915 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨(R u48 Z2461 48),Z7479,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R Z5094 u84 84) u109 109),Z1098,Z1098⟩,⟨Z1952,Z6717,Z1952,Z1952⟩,⟨(R Z2766 u125 125),Z7824,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,Z5252,Z1374,Z1374⟩,⟨(R u121 Z2125 121),Z6871,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z620 u29 29),Z4548,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1658 u94 94),Z5495,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2271,Z7265,Z2271,Z2271⟩,Z3373⟩,⟨⟨(R u1 Z814 1),Z4954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z5700,Z1808,Z1808⟩,⟨(R u121 Z2535 121),(R Z7568 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z5132 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,Z6776,Z1975,Z1975⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u71 Z362 71),Z4330,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5275,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2183 u122 122),(R Z6936 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z680,(R Z4625 u109 109),Z680,Z680⟩,⟨(R u65 Z1704 65),Z5603,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,Z7404,Z2348,Z2348⟩,Z3443⟩,⟨⟨(R u90 Z899 90),Z4991,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1836,Z5739,Z1836,Z1836⟩,⟨(R Z2586 u52 52),Z7614,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4063,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5163 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6810,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2863⟩,⟨⟨(R u65 Z424 65),Z4434,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1572 63),Z5432,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2225,Z6988,Z2225,Z2225⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z719 7),Z4695,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5628 u109 109),Z1743,Z1743⟩,⟨(R u48 Z2402 48),(R Z7445 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3512⟩,⟨⟨(R Z968 u84 84),(R Z5013 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1862,Z5779,Z1862,Z1862⟩,⟨(R u116 Z2643 116),Z7727,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R Z5021 u109 109),Z982,Z982⟩,⟨Z1879,(R Z5792 u109 109),Z1879,Z1879⟩,⟨(R u116 Z2648 116),(R Z7743 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z268,Z4086,Z268,Z268⟩,⟨Z1177,(R Z5178 u84 84),Z1177,Z1177⟩,⟨Z2024,Z6818,Z2024,Z2024⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4447,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1584,Z5439,Z1584,Z1584⟩,⟨Z2236,(R Z6998 u28 28),Z2236,Z2236⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z733 71),Z4713,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,Z5643,Z1751,Z1751⟩,⟨(R u63 Z2413 63),(R Z7450 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5060 u84 84),Z1076,Z1076⟩,⟨Z1930,Z5864,Z1930,Z1930⟩,⟨Z2719,Z7772,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4146 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5237,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z543 u76 76),Z4494,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1639,Z5467,Z1639,Z1639⟩,⟨(R u48 Z2253 48),Z7223,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3326⟩,⟨⟨(R u48 (R u12 Z777 12) 48),Z4924,(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7491 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3864,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1105,(R Z5116 u84 84),Z1105,Z1105⟩,⟨Z1957,Z6748,Z1957,Z1957⟩,⟨Z2772,Z7843,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R Z4222 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5259,Z1386,Z1386⟩,⟨(R Z2161 u10 10),Z6880,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u93 Z637 93),Z4570,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1672 1),Z5588,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7283,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3382⟩,⟨⟨(R u65 Z849 65),Z4962,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5713,Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z7590 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3653⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z367 71),Z4346,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5283,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2207,Z6943,Z2207,Z2207⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u74 Z689 74),(R Z4633 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1723,Z5611,Z1723,Z1723⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7413 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3456⟩,⟨⟨(R Z913 u84 84),Z4997,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),(R Z5753 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2599 116),Z7668,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5027,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1900,Z5807,Z1900,Z1900⟩,⟨Z2656,(R Z7749 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z287,Z4097,Z287,Z287⟩,⟨Z1199,(R Z5188 u84 84),Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z6834,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4462,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R Z1604 u127 127),Z5445,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2240,Z7018,Z2240,Z2240⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z742 71),(R Z4906 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5654,Z1755,Z1755⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z7464,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R Z5064 u84 84),Z1082,Z1082⟩,⟨Z1940,Z6217,Z1940,Z1940⟩,⟨(R Z2741 u61 61),Z7799,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4158 u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨(R u57 Z2093 57),Z6858,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u12 Z553 12),(R Z4523 u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1650,Z5475,Z1650,Z1650⟩,⟨(R u12 Z2257 12),Z7244,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3341⟩,⟨⟨(R Z805 u76 76),Z4928,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1790,(R Z5681 u109 109),Z1790,Z1790⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5121 u84 84),Z1114,Z1114⟩,⟨Z1965,(R Z6754 u28 28),Z1965,Z1965⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z339 7),Z4235,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1390 u89 89),Z5264,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2167,Z6906,Z2167,Z2167⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z655,Z4582,Z655,Z655⟩,⟨(R u65 Z1692 65),Z5593,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2306,(R Z7322 u28 28),Z2306,Z2306⟩,Z3388⟩,⟨⟨Z864,Z4981,Z864,Z864⟩,⟨Z1822,Z5721,Z1822,Z1822⟩,⟨Z2556,(R Z7594 u28 28),Z2556,Z2556⟩,Z3663⟩⟩,⟨⟨⟨Z194,Z3939,Z194,Z194⟩,⟨(R u7 Z1148 7),(R (R Z5149 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6790,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2840 63)⟩,⟨⟨Z386,Z4422,Z386,Z386⟩,⟨(R u62 Z1520 62),(R Z5290 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2217,Z6956,Z2217,Z2217⟩,(R u116 Z3102 116)⟩,⟨⟨(R Z702 u94 94),(R Z4643 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1731,(R Z5617 u109 109),Z1731,Z1731⟩,⟨(R u62 Z2367 62),Z7418,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3498⟩,⟨⟨Z940,Z5003,Z940,Z940⟩,⟨(R u116 Z1854 116),(R Z5762 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2613,(R Z7694 u28 28),Z2613,Z2613⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1051 93),(R Z5034 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1920,(R Z5824 u109 109),Z1920,Z1920⟩,⟨(R u116 Z2695 116),(R Z7754 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z291,Z4115,Z291,Z291⟩,⟨(R Z1207 u56 56),Z5212,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2057,(R Z6840 u28 28),Z2057,Z2057⟩,(R u120 (R u116 Z2921 116) 120)⟩,⟨⟨(R u12 Z499 12),Z4474,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1614,Z5450,Z1614,Z1614⟩,⟨Z2244,Z7198,Z2244,Z2244⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5661,Z1759,Z1759⟩,⟨(R u48 Z2455 48),Z7471,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,(R Z5071 u84 84),Z1092,Z1092⟩,⟨Z1948,Z6529,Z1948,Z1948⟩,⟨Z2758,Z7814,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5248,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),Z6865,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4539,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1654 u94 94),(R Z5483 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z7252 u28 28),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3357⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4933,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1796,Z5693,Z1796,Z1796⟩,⟨(R u57 Z2518 57),Z7548,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5128 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1972,Z6761,Z1972,Z1972⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z343 7),Z4248,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),Z5271,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u74 Z2175 74),(R Z6922 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z677 u10 10),Z4603,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1700 65),Z5599,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2319 u61 61),Z7398,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3437⟩,⟨⟨(R Z885 u26 26),Z4986,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1829,(R Z5728 u109 109),Z1829,Z1829⟩,⟨(R Z2582 u52 52),Z7607,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5155 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6801,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4429,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u63 Z1562 63),Z5305,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2222,(R Z6972 u28 28),Z2222,Z2222⟩,(R u116 Z3115 116)⟩,⟨⟨(R u7 Z713 7),Z4679,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z5623,Z1739,Z1739⟩,⟨(R u126 Z2394 126),Z7440,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3506⟩,⟨⟨(R Z964 u84 84),Z5008,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,Z5774,Z1859,Z1859⟩,⟨(R Z2637 u52 52),Z7713,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),Z5047,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1924,(R Z5833 u109 109),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7763 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z295,(R Z4138 u84 84),Z295,Z295⟩,⟨Z1222,Z5218,Z1222,Z1222⟩,⟨Z2069,(R Z6844 u28 28),Z2069,Z2069⟩,(R u120 Z2928 120)⟩,⟨⟨Z535,Z4489,Z535,Z535⟩,⟨(R (R Z1631 u28 28) u64 64),Z5458,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u48 Z2248 48),Z7204,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3317⟩,⟨⟨(R u12 Z770 12),(R Z4916 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨(R u48 Z2463 48),Z7480,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3601⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3860,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1100,(R Z5096 u84 84),Z1100,Z1100⟩,⟨Z1953,Z6719,Z1953,Z1953⟩,⟨(R Z2767 u125 125),Z7826,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5253,Z1375,Z1375⟩,⟨(R Z2131 u109 109),Z6874,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z621,Z4554,Z621,Z621⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨Z2276,Z7267,Z2276,Z2276⟩,Z3375⟩,⟨⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,Z5703,Z1813,Z1813⟩,⟨(R u121 Z2538 121),(R Z7578 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3882,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1129,(R Z5133 u84 84),Z1129,Z1129⟩,⟨Z1976,Z6779,Z1976,Z1976⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u71 Z363 71),Z4331,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1487 93),(R Z5277 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2189,Z6937,Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨Z682,(R Z4626 u109 109),Z682,Z682⟩,⟨Z1706,Z5604,Z1706,Z1706⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7406,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3446⟩,⟨⟨(R u90 Z907 90),Z4992,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1839 u52 52),Z5741,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2589 116),Z7623,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4070,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5166 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u65 Z428 65),Z4436,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1574 u29 29),Z5433,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2226,(R Z6993 u28 28),Z2226,Z2226⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z720 7),Z4701,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R Z5630 u109 109),Z1744,Z1744⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7446 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3515⟩,⟨⟨Z969,Z5015,Z969,Z969⟩,⟨(R u116 Z1863 116),Z5781,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2644 116),Z7729,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33675 ok33675)
