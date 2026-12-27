import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060384792) (lf 6493974574551758274586) (lf 90117)) (node (lf 1335331) (lf 1117015860944044056) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 8634058113476532584506) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693645) (lf 6493929528659879837704) (lf 7315693645) (lf 7315693645))) (node (node (lf 79791760605869320014209030) (lf 918836587893719098) (lf 1044943975939096608) (lf 79791760605869320014209030)) (node (lf 3288637453) (lf 981870486714220572) (lf 3288637453) (lf 3288637453)) (node (lf 132505178579089) (lf 8633995070778330677320) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007675) (lf 1044946173351772168) (lf 1007675) (lf 1007675))) (node (node (lf 14027071633) (lf 1117012563415990362) (lf 7674755355251759988778) (lf 14027071633)) (node (lf 101717107957927) (lf 112155823800360) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374874) (lf 8855473095452583051340) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3424553) (lf 882806691430170636) (lf 3424553) (lf 3424553))) (node (node (lf 120407194837147) (lf 918836583665713176) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 981884780365381686) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382180388) (lf 9150666049822886068324) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490139) (lf 127553281441812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 819740903416971292) (lf 7231871359099246788634) (lf 1204359)) (node (lf 6778298403) (lf 85767544438812) (lf 6778298403) (lf 6778298403)) (node (lf 1053962173263995018) (lf 7896107289032050409536) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1892527) (lf 6125039683181291503624) (lf 1892527) (lf 1892527))) (node (node (lf 1155085) (lf 1008911878707740736) (lf 7231916400593078714404) (lf 1155085)) (node (lf 1433771) (lf 9150593952646429409308) (lf 1433771) (lf 1433771)) (node (lf 6107586579) (lf 8855401035659521736776) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 936856486981271620) (lf 14161240211)) (node (lf 34638576050203) (lf 136347495596072) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1080983764853276756) (lf 6241755165) (lf 6241755165)) (node (lf 3424567) (lf 6493929535256949604372) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736230924) (lf 1026926274868150296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 8634085132875273601078) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 792721503602212896) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391851) (lf 7305604289999667413014) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 100064886702120) (lf 7453376403172240179226) (lf 2483134469)) (node (lf 127005875364007) (lf 8633913981795782049820) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 981890277923520576) (lf 130306155323589) (lf 130306155323589)) (node (lf 974965) (lf 7674584199774221926408) (lf 974965) (lf 974965))) (node (node (lf 647199) (lf 1026930675263766600) (lf 6494019617145101828134) (lf 647199)) (node (lf 1080969475564880016) (lf 1116992771199516712) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134423) (lf 9150611991234194735176) (lf 14430134423) (lf 14430134423)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546404981246148614) (lf 1035913683047514136) (lf 1044943978355015748) (lf 84023517546404981246148614)) (node (lf 499741) (lf 1117015860944044072) (lf 499741) (lf 499741)) (node (lf 123159933796510) (lf 9150566962934502342742) (lf 123159933796510) (lf 123159933796510)) (node (lf 3440961) (lf 7674539170375017906196) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 981896874993221656) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821732469624815622) (lf 900822185693216826) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 111058929401918) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539315) (lf 7305649325995941199894) (lf 3539315) (lf 3539315)))) (node (node (node (lf 73735) (lf 136348502523944) (lf 6494019613846566944800) (lf 73735)) (node (lf 102816082649251) (lf 7896107269240841109532) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535523156041) (lf 8634085138372831739968) (lf 44535523156041) (lf 44535523156041)) (node (lf 991349) (lf 7305703361494888349704) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 126452897726548) (lf 7674755353052736733222) (lf 3288473613)) (node (lf 12416606357) (lf 1008911876090232872) (lf 12416606357) (lf 12416606357)) (node (lf 6510256153) (lf 9150548943038434689100) (lf 6510256153) (lf 6510256153)) (node (lf 3277083) (lf 6272640659568023879692) (lf 3277083) (lf 3277083))) (node (node (lf 1677910025) (lf 131948911853592) (lf 1677910025) (lf 1677910025)) (node (lf 12953518256) (lf 8855301946572114755638) (lf 12953518256) (lf 12953518256)) (node (lf 6913024067) (lf 8855491117547673960538) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 1044925283435839508) (lf 3457357) (lf 3457357))) (node (node (lf 87045020344130017658339344) (lf 1008923970718318616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5436416069) (lf 981886979388637242) (lf 5436416069) (lf 5436416069)) (node (lf 13355992207901063725098) (lf 6051198663690790535176) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3539325) (lf 909828289865531414) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 119855827861528) (lf 7305631313796454940698) (lf 155659)) (node (lf 11208532131) (lf 1117018059967332376) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8486511182484352008250) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 7453160220494521352200) (lf 15906726117) (lf 15906726117))) (node (node (lf 900799099506311300) (lf 1008908580441292858) (lf 828753601907441700) (lf 900799099506311300)) (node (lf 11068532865974057336844) (lf 1080949679992766492) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 132506252353681) (lf 981894675970031688) (lf 132506252353681) (lf 132506252353681)) (node (lf 892989) (lf 6051198665889813790732) (lf 892989) (lf 892989))) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 909828291610361904) (lf 1543675923)) (node (lf 101167352135846) (lf 1026932871938015272) (lf 101167352135846) (lf 101167352135846)) (node (lf 14698504347) (lf 9150666036628746534988) (lf 14698504347) (lf 14698504347)) (node (lf 3244331) (lf 127552744570892) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 1008908577555300376) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734143692867) (lf 1053942375477051446) (lf 46734143692867) (lf 46734143692867)) (node (lf 130307497681061) (lf 792708309060026376) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 7453376399873705295892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 85770967351324) (lf 6494019610548032061466) (lf 1335435)) (node (lf 10773348921001831055364) (lf 1080949679992406044) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 8486403099391829803072) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723697200) (lf 7231844327605877866504) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 81000833945388945089052676) (lf 1053947875249963072) (lf 1044931881579446308) (lf 81000833945388945089052676)) (node (lf 4362477609) (lf 9150620974244193681436) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 8486484168583169130568) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 7305586270103599759372) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 1117024658312331376) (lf 936859785516154954) (lf 83418980732527781374738436)) (node (lf 94905178115550791936065562) (lf 1035945568885194792) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 1053965465221333076) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 7453160227091591118868) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 1116998268757737496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 9150611981338590085174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1612353544697462822) (lf 909818392448942118) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3285391) (lf 6125039690877872898070) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 9060384808) (lf 6125057710773940551712) (lf 9463472261)) (node (lf 1035927981531652230) (lf 7527136358968959959068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 1053947873035190336) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 828753600028393480) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 1117002668079775816) (lf 828759099599880230) (lf 1187975)) (node (lf 3959840803) (lf 963872580610506792) (lf 3959840803) (lf 3959840803)) (node (lf 6510272597) (lf 8855491107652069310536) (lf 6510272597) (lf 6510272597)) (node (lf 3227925) (lf 6272613637970259607564) (lf 3227925) (lf 3227925))) (node (node (lf 118209782145171) (lf 100059182333976) (lf 1044949476047454278) (lf 118209782145171)) (node (lf 11732417495893935505438) (lf 1117019159478976552) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510223393) (lf 9150611998930776129622) (lf 6510223393) (lf 6510223393)) (node (lf 3457347) (lf 6493974571253223391252) (lf 3457347) (lf 3457347))) (node (node (lf 10805829787) (lf 1053954470104891416) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 8412616119798322495546) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 6051162634893771505672) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424633) (lf 7231871356900223533078) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 918834388870463542) (lf 7231916398394055458848) (lf 1122439)) (node (lf 1053944579064422538) (lf 8486403079600620503068) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53331750395977) (lf 9150611986836148224064) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147479) (lf 891813890416492552) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 12349489300) (lf 1080969471201902632) (lf 12349489300) (lf 12349489300)) (node (lf 8120967241) (lf 8634058123372137234508) (lf 8120967241) (lf 8120967241)) (node (lf 3178785) (lf 1044926382410612748) (lf 3178785) (lf 3178785))) (node (node (lf 2214797321) (lf 900819985864507416) (lf 2214797321) (lf 2214797321)) (node (lf 1597507) (lf 8043681236124437119030) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 8634103170363527299168) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 7453232284685629177876) (lf 3244369) (lf 3244369))) (node (node (lf 106113677910173) (lf 1080981565829988376) (lf 106113677910173) (lf 106113677910173)) (node (lf 114912455614661) (lf 1053944574500307002) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772442827) (lf 828743704423596040) (lf 15772442827) (lf 15772442827)) (node (lf 9060024331) (lf 7305793441184017317910) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 6125057707475405668378) (lf 548883)) (node (lf 11476983971) (lf 1080992560946429976) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 9150611983537613340730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 6051225685288554807304) (lf 15906676941) (lf 15906676941))) (node (node (lf 106507) (lf 900825487650652224) (lf 1044926384021225508) (lf 106507)) (node (lf 4228259887) (lf 9150548916650155622428) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898653840) (lf 1053952271081701448) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1933532) (lf 828743704692031500) (lf 1933532) (lf 1933532))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 7453376415266868084784) (lf 10134659219)) (node (lf 100617260679318) (lf 1117004865827602472) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241869909) (lf 1035945568885194836) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 7674737324360576057356) (lf 3391789) (lf 3391789))) (node (node (lf 8043618171440365453450) (lf 1080966172666970136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55530505183301) (lf 8634040096878999814198) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 666609718516678668) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457381) (lf 1044946174157078548) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 1008892087498440732) (lf 1044928582373425178) (lf 1597603)) (node (lf 1368103) (lf 819740899725983772) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 918839882737614912) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145169) (lf 1044923083607244808) (lf 16175145169) (lf 16175145169))) (node (node (lf 7526974222789667537028) (lf 918844280247222279) (lf 909817289648881700) (lf 7526974222789667537028)) (node (lf 62125695639569) (lf 864791188308672552) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995625029) (lf 8412724213885960978504) (lf 51132995625029) (lf 51132995625029)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 10537312389) (lf 864776894657298456) (lf 127556502716478) (lf 10537312389)) (node (lf 12550750362) (lf 1008926169741606952) (lf 12550750362) (lf 12550750362)) (node (lf 15101288663) (lf 1080989262411497556) (lf 15101288663) (lf 15101288663)) (node (lf 3162431) (lf 6051225691885624573972) (lf 3162431) (lf 3162431))) (node (node (lf 720662262378037388) (lf 981894675969933336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56629748359235) (lf 7379562422871689527354) (lf 56629748359235) (lf 56629748359235)) (node (lf 15638257831) (lf 909823889604427824) (lf 15638257831) (lf 15638257831)) (node (lf 3457393) (lf 720658407912374294) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 119856096297000) (lf 7453223284083444187168) (lf 10000375941)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707800064226900869260) (lf 8634040102376557953088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007699) (lf 7674593206973476683784) (lf 1007699) (lf 1007699))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 7674638259462424887334) (lf 1433739)) (node (lf 1466531) (lf 1053944574500093992) (lf 1466531) (lf 1466531)) (node (lf 6510272585) (lf 981896874993287244) (lf 6510272585) (lf 6510272585)) (node (lf 3211543) (lf 7305631306099873546252) (lf 3211543) (lf 3211543))) (node (node (lf 963870385950048390) (lf 112155286634520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356260913) (lf 837769591886659638) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101206689) (lf 9150639020528540401750) (lf 15101206689) (lf 15101206689)) (node (lf 3162439) (lf 7305631310497920057364) (lf 3162439) (lf 3162439))) (node (node (lf 1302683) (lf 119852807913496) (lf 1302683) (lf 1302683)) (node (lf 1035945575462789254) (lf 9150485882748046737466) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117024664621465828) (lf 7231754255613330292744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 981884783653765174) (lf 1044931881311010848) (lf 1122313)) (node (lf 4094042155) (lf 918820091528314908) (lf 4094042155) (lf 4094042155)) (node (lf 101553310987325458780586000) (lf 9150639008433912496192) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1080981567642140758) (lf 936849888971980842) (lf 9731940489)) (node (lf 34638307680295) (lf 963880277192015912) (lf 34638307680295) (lf 34638307680295)) (node (lf 12691792315561036808216) (lf 8486511192379956658252) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 32437673615379) (lf 1008906378532012056) (lf 32437673615379) (lf 32437673615379)) (node (lf 97322144410151951708749891) (lf 8855337975369133785142) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442819) (lf 9150621011627589025888) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 765693304674533396) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454621) (lf 1035947767908483096) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912455614601) (lf 8265105217603160948794) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7453151213295266594824) (lf 1941613) (lf 1941613)) (node (lf 9060024344) (lf 7674737329858134196246) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 1138821) (lf 136348502523928) (lf 7231862351899992031258) (lf 1138821)) (node (lf 15235113123) (lf 837755296490520604) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 9150639005135377612858) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974503) (lf 7231817306008113594376) (lf 1974503) (lf 1974503))) (node (node (lf 1155211) (lf 105562176651328) (lf 7453250307880231714852) (lf 1155211)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8265105225299742343240) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1080989263955099748) (lf 1044946176036126768) (lf 10403111059)) (node (lf 16711688377) (lf 125351037141032) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1008926169741606996) (lf 6510321741) (lf 6510321741)) (node (lf 3260721) (lf 5903633724897170210836) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236557) (lf 105558753935384) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 8855419040162426601526) (lf 125907571876035) (lf 125907571876035)) (node (lf 1044961022799544484) (lf 909809595953266710) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408231) (lf 6125012669280108625942) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1409359877) (lf 1053928084040663068) (lf 1044931880908357658) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 7084387479601361141788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 8486421113790339317824) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057856689) (lf 828752500516749320) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 139275) (lf 109960491597896) (lf 7453376408669798318116) (lf 139275)) (node (lf 105564995960976) (lf 963870381587218472) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974726246480931749908) (lf 9150593976835685220424) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162383) (lf 828747003226963980) (lf 3162383) (lf 3162383))) (node (node (lf 30238650343447) (lf 963856087935844376) (lf 936859778536783934) (lf 30238650343447)) (node (lf 499771) (lf 1026943867054456872) (lf 499771) (lf 499771)) (node (lf 1794263) (lf 1080992560946430036) (lf 1794263) (lf 1794263)) (node (lf 3309887) (lf 693635710636474388) (lf 3309887) (lf 3309887))) (node (node (lf 990879889489035404) (lf 1053952271081603096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834057990211) (lf 8486367067296275890234) (lf 47834057990211) (lf 47834057990211)) (node (lf 15503777959) (lf 127555160989744) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 1044923084546768918) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 125353654517800) (lf 7231871362397781671968) (lf 13221666949)) (node (lf 1333091880732491784) (lf 8855301932278463594524) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 8412697187890150195264) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7453250292487068925960) (lf 1859795) (lf 1859795))) (node (node (lf 783713206245867654) (lf 117656804573268) (lf 909818389160509478) (lf 783713206245867654)) (node (lf 12282388627) (lf 918839882200645672) (lf 12282388627) (lf 12282388627)) (node (lf 5839069209) (lf 1053954470104957004) (lf 5839069209) (lf 5839069209)) (node (lf 3326231) (lf 6493992581253686394892) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 123151745089560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702560) (lf 7379562420672666271798) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 8855446081551400173658) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 6125057704176870785044) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777241) (lf 128649974677528) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899528773) (lf 8633995063081749282874) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621449416) (lf 1044912088490803208) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79790579942186610048679940) (lf 1053942377691824182) (lf 909815090625626144) (lf 79790579942186610048679940)) (node (lf 2885984269) (lf 8412634117704157593628) (lf 2885984269) (lf 2885984269)) (node (lf 132505178579145) (lf 8043699260418551283784) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712007864) (lf 7453376393276635529224) (lf 16712007864) (lf 16712007864))) (node (node (lf 10805715081) (lf 1008926172627337306) (lf 7453367404769078444074) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1035937872303685672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278219) (lf 8486529206778466173004) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260711) (lf 7305703363693911605260) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 1080963973643681816) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 8265060179407863906358) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 8855473108646722584676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359067) (lf 7674638249566820237332) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453079196) (lf 1026943867054456856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 128106595131529) (lf 9150548933142830039098) (lf 128106595131529) (lf 128106595131529)) (node (lf 893035) (lf 5903633718300100444168) (lf 893035) (lf 893035)) (node (lf 102263641554968) (lf 1044949472826228758) (lf 102263641554968) (lf 102263641554968)))))) (node (node (node (node (node (lf 155653) (lf 9328820248) (lf 828750302701420570) (lf 155653)) (node (lf 2617548835) (lf 1035953265466703896) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 8855419042361449857082) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893029) (lf 828744803935240200) (lf 893029) (lf 893029))) (node (node (lf 110510650499205) (lf 102263910203450) (lf 7674755349754201849888) (lf 110510650499205)) (node (lf 4093943821) (lf 1008892084881096732) (lf 4093943821) (lf 4093943821)) (node (lf 132506252353737) (lf 8855355999663247949896) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007725) (lf 5534689831825006821388) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 1044946175633473578) (lf 14027202705)) (node (lf 101717107957911) (lf 963882476215304232) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191309338) (lf 9150621000632472748108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3522857) (lf 909828289194442764) (lf 3522857) (lf 3522857))) (node (node (lf 102814874558611) (lf 102260219002904) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1008906378532257846) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132963) (lf 9150639029324633423974) (lf 130307766132963) (lf 130307766132963)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 837755301926486044) (lf 7305658335394219212826) (lf 1335431)) (node (lf 6778331173) (lf 963856087935942684) (lf 6778331173) (lf 6778331173)) (node (lf 8634058123378647646346) (lf 8043681241621995257920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957100691630) (lf 6272613635771236352008) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 5167521805) (lf 1026926277217255488) (lf 7305703376888051138596) (lf 5167521805)) (node (lf 1433767) (lf 8855464061865049227292) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 9150548940839411433544) (lf 14698602707) (lf 14698602707)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 1080992562489983082) (lf 909835988728627270) (lf 1220629)) (node (lf 32439015923739) (lf 981902372551442472) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1117012562409111636) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 828744804740546580) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397525) (lf 1035933474257109016) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878649893058) (lf 8855446061760190873654) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1612353544697692230) (lf 101165808132128) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3441003) (lf 7453178242589612261398) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 105562176487464) (lf 7674755346455666966554) (lf 4630618117)) (node (lf 819750800901554310) (lf 8855274910680699322396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 1008911876090396736) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 1044925282630533128) (lf 958563) (lf 958563))) (node (node (lf 647215) (lf 1035937874518523976) (lf 765703200279183398) (lf 647215)) (node (lf 131954281685136) (lf 864793387331960872) (lf 131954281685136) (lf 131954281685136)) (node (lf 118211661586583) (lf 8634112164368642523208) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7674539165976971395084) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279848181766) (lf 1053928081825431576) (lf 7674755369545411149892) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 1035953265466703912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 8412724221582542372950) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 6051252713483388846100) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 1008918473160097816) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 7896107285733515526202) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404873) (lf 5460866824533992112136) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 7453223278585886048278) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 136348770959400) (lf 828755800662294560) (lf 188423)) (node (lf 129205167022243) (lf 8043681221830785957916) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412365) (lf 8855446067257749012544) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 7453277314084833198088) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 128652189450324) (lf 1044946175365038118) (lf 5435957261)) (node (lf 12013838485) (lf 1026926274868150312) (lf 12013838485) (lf 12013838485)) (node (lf 8120868937) (lf 8265123241897275113548) (lf 8120868937) (lf 8120868937)) (node (lf 3293467) (lf 6494001588452941152268) (lf 3293467) (lf 3293467))) (node (node (lf 18143619751945) (lf 136347495235608) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953518240) (lf 9150449851752004452406) (lf 12953518240) (lf 12953518240)) (node (lf 15504023779) (lf 9150639022727563657306) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 6272640663966070390804) (lf 3490125) (lf 3490125))) (node (node (lf 87046200935750735069642768) (lf 1026938369496236056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120437257) (lf 1008908577555513402) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 6124985639985762959368) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3383707) (lf 127555698081814) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 123154362794008) (lf 7453205266386399789082) (lf 286731)) (node (lf 11476967587) (lf 1053968763756265496) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 8634085135074296856634) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726093) (lf 7674521149379438624776) (lf 15906726093) (lf 15906726093))) (node (node (lf 109960357789828) (lf 1053944576715079738) (lf 7231871364596804927524) (lf 109960357789828)) (node (lf 1433647) (lf 1116978477548601372) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653896) (lf 1008916274136907848) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 761917) (lf 6124985642184786214924) (lf 761917) (lf 761917))) (node (node (lf 1812111379) (lf 1053965467167572064) (lf 127555698294832) (lf 1812111379)) (node (lf 101167352135830) (lf 1035940071326973992) (lf 101167352135830) (lf 101167352135830)) (node (lf 990912328639266970) (lf 981902372551442516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260715) (lf 7305793435686459179020) (lf 3260715) (lf 3260715))) (node (node (lf 6862900449933387776138) (lf 1026922976333217816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412128323) (lf 1080963973643927606) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 909801899371872264) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 7674737328758622568468) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 85771235786780) (lf 765696603209416730) (lf 1597579)) (node (lf 15369281699) (lf 1116978477548240924) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 8633977051981774651456) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792527724592) (lf 7305631303900850290696) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 112710479126669) (lf 1080969472745799744) (lf 882806693040783396) (lf 112710479126669)) (node (lf 7583703081) (lf 9150638988642703196188) (lf 7583703081) (lf 7583703081)) (node (lf 14698569875) (lf 8634058121173113978952) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 7453160222693544607756) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 85764591550488) (lf 127557308973136) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1053959967663112232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 1080987063388209236) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 7674521155976508391444) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682645) (lf 918844280247222296) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026932878448541828) (lf 9150620988537844842550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257891) (lf 936839989810561062) (lf 15638257891) (lf 15638257891)) (node (lf 3375473) (lf 6272613643467817746454) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 9328820264) (lf 6272631663363885400096) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 864776895999770652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 1080969471202066496) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7231871349203642138632) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 112159514853452) (lf 7231916401692590342182) (lf 1302673)) (node (lf 3959840787) (lf 981886979388424232) (lf 3959840787) (lf 3959840787)) (node (lf 5839167561) (lf 9150639012831959007304) (lf 5839167561) (lf 5839167561)) (node (lf 3277077) (lf 6493974566855176880140) (lf 3277077) (lf 3277077))) (node (node (lf 118209782210711) (lf 102258474024984) (lf 1044949476315889738) (lf 118209782210711)) (node (lf 11732417495893667069982) (lf 1080992560946429992) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401323032608) (lf 8855473100950141190230) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178821) (lf 828750302298767380) (lf 3178821) (lf 3178821))) (node (node (lf 10805829783) (lf 1080976068271767576) (lf 10805829783) (lf 10805829783)) (node (lf 963880284776317062) (lf 8486403096093294919738) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 6124949611188743929864) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 100064618512438) (lf 7305703374689027883040) (lf 1237127)) (node (lf 1053944578863022218) (lf 8633977032190565351452) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418185) (lf 8855473088855513284672) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1026938371845161046) (lf 7453277332776530870314) (lf 3288604689)) (node (lf 11946721428) (lf 1116998268757737512) (lf 11946721428) (lf 11946721428)) (node (lf 6510157849) (lf 8855419052257054507084) (lf 6510157849) (lf 6510157849)) (node (lf 3211553) (lf 6494019602851450667020) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 918834384642424856) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8265042165009354391606) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 8855464099248444571744) (lf 15772475619) (lf 15772475619)) (node (lf 3342673) (lf 1044926382947483668) (lf 3342673) (lf 3342673))) (node (node (lf 123705863954589) (lf 1117010363385823256) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147973) (lf 1080966172667183162) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772442795) (lf 666607515802435592) (lf 15772442795) (lf 15772442795)) (node (lf 123154362793995) (lf 7453367393773962166294) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548899) (lf 128651921014808) (lf 6272631660065350516762) (lf 548899)) (node (lf 12013854883) (lf 1117021358502264856) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8855473085556978401338) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218402152652) (lf 6125012661583527231496) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 221195) (lf 918839886160166976) (lf 6494019616045590200356) (lf 221195)) (node (lf 3154468903) (lf 8265123215508996046876) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 1080973869248577608) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3162371) (lf 666609714825691148) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 12953526455) (lf 117653516222504) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 1053959967663112276) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 1044943974596919308) (lf 3457325) (lf 3457325))) (node (node (lf 8043618172539877081226) (lf 1116994970222805016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 8855401025763917086774) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 666609718919331852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 1044949472692011028) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 1008892087766876188) (lf 828759098794573850) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 8043600157037493141532) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939109294114947140) (lf 8043699256020504772672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145137) (lf 6125057697579801018376) (lf 16175145137) (lf 16175145137))) (node (node (lf 918813498284261508) (lf 918844280247222283) (lf 127554355183652) (lf 918813498284261508)) (node (lf 91882494649641645491159056) (lf 900819985864507432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6241820741) (lf 8486511190180933402696) (lf 6241820741) (lf 6241820741)) (node (lf 3195149) (lf 6125012663782550487052) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 900805692213133336) (lf 909835981346619454) (lf 85771907383428)) (node (lf 102816283967642) (lf 1026940568519524392) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843419) (lf 1117018059967332436) (lf 1843419) (lf 1843419)) (node (lf 3211583) (lf 6125012668180596998164) (lf 3211583) (lf 3211583))) (node (node (lf 990879889489084564) (lf 1008916274136809496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 47834058006599) (lf 864793388674187322) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 936845487368699952) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 7231844335302459260950) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 6272640670563140157472) (lf 11074117765)) (node (lf 26940786647049) (lf 8412580074508629049372) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 8855401031261475225664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 1044926382142177288) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1026932874555457612) (lf 1044931881713664038) (lf 1302663)) (node (lf 1466515) (lf 1080966172666970152) (lf 1466515) (lf 1466515)) (node (lf 8120967255) (lf 1008918473160163404) (lf 8120967255) (lf 8120967255)) (node (lf 3227927) (lf 7453205258689818394636) (lf 3227927) (lf 3227927))) (node (node (lf 963870386419851398) (lf 5637472280) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356162593) (lf 7896044233139708969014) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 9150666042126304673878) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 7453205263087864905748) (lf 3211591) (lf 3211591))) (node (node (lf 1302679) (lf 123151745450008) (lf 1302679) (lf 1302679)) (node (lf 1035945575395639430) (lf 918836584202731578) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 7305541231908302716936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3219847) (lf 7453250300183650320406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209157) (lf 1008906381149601846) (lf 891813892027105312) (lf 40133852209157)) (node (lf 3288686605) (lf 7896125283639350624284) (lf 3288686605) (lf 3288686605)) (node (lf 101553901350691461298454544) (lf 9150666030031676768320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 127555698245674) (lf 10805715085)) (node (lf 34638307581975) (lf 981894675969933352) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449786056728) (lf 8634085144969901506636) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3162407) (lf 1044928581433901068) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 1026920777309929496) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 8855491120846208843872) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 7453250299084138692628) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454609) (lf 1053962166686400536) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147913) (lf 8486466146488078221370) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194667) (lf 7674512142180183867400) (lf 7584194667) (lf 7584194667)) (node (lf 9328459800) (lf 1044943975268007958) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1204357) (lf 136348770959384) (lf 7453223280784909303834) (lf 1204357)) (node (lf 8338730055520019054755) (lf 864776894657396764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 9150666026733141884986) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974447) (lf 7305604282303086018568) (lf 1974447) (lf 1974447))) (node (node (lf 1269899) (lf 105558753935371) (lf 1044928583044513828) (lf 1269899)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 8412679177889687191624) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 7674512144379207122956) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 1117018060974129252) (lf 1044949474571059248) (lf 12013723795)) (node (lf 136352328261814) (lf 126450682986536) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 1026940568519524436) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 6051207677487115059220) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 963875879145439256) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 9150566945342316298294) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062975421309026468) (lf 747682208390889498) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424615) (lf 6272586621870053474326) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 1080949681804935196) (lf 909828290133966874) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8043618171436002656284) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323595) (lf 8633995066380284166208) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057660081) (lf 7231862342004387381256) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 963880280480464968) (lf 7674737337554715590692) (lf 253969)) (node (lf 131954281685166) (lf 1008906378532012072) (lf 131954281685166) (lf 131954281685166)) (node (lf 1761367) (lf 8486529204579442917448) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 693631312589963276) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 981870486713761816) (lf 127556905418814) (lf 47832447000599)) (node (lf 4094124061) (lf 1035951066443415592) (lf 4094124061) (lf 4094124061)) (node (lf 14698602655) (lf 1117021358502264916) (lf 14698602655) (lf 14698602655)) (node (lf 3350935) (lf 7231817312605183361044) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1080973869248479256) (lf 1302559) (lf 1302559)) (node (lf 56630151012419) (lf 8855301948771138011194) (lf 56630151012419) (lf 56630151012419)) (node (lf 1044962122311188646) (lf 15570763893) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3391859) (lf 6125057705276382412822) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 126452897726504) (lf 7305658338692754096160) (lf 13221798021)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8855419045659984740416) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 828759097586614280) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 119856096297044) (lf 7305793449980110340134) (lf 1187857)) (node (lf 12550824099) (lf 105558753935400) (lf 12550824099) (lf 12550824099)) (node (lf 8120885273) (lf 1080976068271833164) (lf 8120885273) (lf 8120885273)) (node (lf 3162395) (lf 738667308863750156) (lf 3162395) (lf 3162395))) (node (node (lf 1677910037) (lf 125351036780568) (lf 1677910037) (lf 1677910037)) (node (lf 11806208975238779502624) (lf 7527136373262611120182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181475939) (lf 9150593986731289870426) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 6272631656766815633428) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 131948912214040) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416071) (lf 8855355991966666555450) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 5534689829625983565832) (lf 1925227) (lf 1925227)) (node (lf 3441021) (lf 7453277321781414592534) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 7674728328156437577760) (lf 79791760533807327459983364)) (node (lf 4093992973) (lf 8855355975473992138780) (lf 4093992973) (lf 4093992973)) (node (lf 114912724066449) (lf 8265060189303468556360) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039992) (lf 7674737322161552801800) (lf 2039992) (lf 2039992))) (node (node (lf 11879456905) (lf 1026940571136852058) (lf 1044942877098541098) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1053952271081603112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 8634103159368411021388) (lf 51133398212635) (lf 51133398212635)) (node (lf 3309863) (lf 7453277316283856453644) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1116992771199516696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8412634131997808754742) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 9150621013826612281444) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391835) (lf 1044931880505704468) (lf 3391835) (lf 3391835))) (node (node (lf 8265006124671624773776) (lf 1035951066443415576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035209) (lf 8265123232001670463546) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194661) (lf 6051207670890045292552) (lf 7584194661) (lf 7584194661)) (node (lf 102263909990424) (lf 6051252716781923729434) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 286725) (lf 117656804573208) (lf 720660606935629850) (lf 286725)) (node (lf 2885984291) (lf 1053967664244621336) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 9150566947541339553850) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893005) (lf 7231799291609604079624) (lf 893005) (lf 893005))) (node (node (lf 79174032212100) (lf 981886982677020730) (lf 1044949473497317408) (lf 79174032212100)) (node (lf 11068532865974057386020) (lf 1026906483659014172) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 123709085524113) (lf 9150503904843137646664) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007709) (lf 5682263784414951669772) (lf 1007709) (lf 1007709))) (node (node (lf 7674638256168252833928) (lf 1026943869403299936) (lf 1044949474168406058) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 981896874993221672) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 8855491109851092566092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162411) (lf 936849886958714892) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 963872580610506776) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1026920777310175286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425541) (lf 9150666050922397696102) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 864776899690758172) (lf 7453232287984164061210) (lf 1597575)) (node (lf 55528088969221) (lf 981870486713860124) (lf 55528088969221) (lf 55528088969221)) (node (lf 1053962173196812426) (lf 8265042170506912530496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 6493974564656153624584) (lf 1974385) (lf 1974385))) (node (node (lf 5167489029) (lf 1035933476472012864) (lf 7453277329477995986980) (lf 5167489029)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8265123239698251857992) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 1080992562758418538) (lf 936857586492899398) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 1008923970718318632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1026943867054456916) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 675621312126959636) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 1053947873035026456) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 9150593966940080570422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1612353544697692198) (lf 792724801734443046) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3457387) (lf 1044919786011836438) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 109960223064104) (lf 1044946174559731738) (lf 4630683653)) (node (lf 1035923583015338118) (lf 9150422815860589019164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 1026926274868314176) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 6272640657369000624136) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590002182) (lf 1080973871060746312) (lf 7453250308979743342630) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 918836583665713192) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 8855473093253559795784) (lf 14430036119) (lf 14430036119)) (node (lf 3178773) (lf 6051252709085342334988) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 1080949679992307736) (lf 1044949475913236548) (lf 84023517546408279781031942)) (node (lf 34638576148511) (lf 1080989262411497512) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321697) (lf 8855446079352376918102) (lf 6510321697) (lf 6510321697)) (node (lf 3522881) (lf 6125039689778361270292) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 1026932871938015256) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 8043681238323460374586) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835915977) (lf 5682227753418909384712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 1044925283570057238) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 837769595577647158) (lf 765699901744300064) (lf 319495)) (node (lf 837765199679471754) (lf 8265042150715703230492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 7674638242969750470664) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 136348502523988) (lf 828759099868315690) (lf 2214731785)) (node (lf 12416491669) (lf 1035933474257109032) (lf 12416491669) (lf 12416491669)) (node (lf 5704851481) (lf 8412697194487219961932) (lf 5704851481) (lf 5704851481)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389))) (node (node (lf 2214797333) (lf 837769590141796376) (lf 2214797333) (lf 2214797333)) (node (lf 12953452704) (lf 7527172402059630149686) (lf 12953452704) (lf 12953452704)) (node (lf 15772459235) (lf 9150666044325327929434) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 6494001592850987663380) (lf 3178833) (lf 3178833))) (node (node (lf 87046201075363972919820304) (lf 1035945568885194776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512329) (lf 1026922976333430842) (lf 4899512329) (lf 4899512329)) (node (lf 15906726115) (lf 6272559592575707807752) (lf 15906726115) (lf 15906726115)) (node (lf 85771235328007) (lf 909809593067487254) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 548875) (lf 123154631229464) (lf 7674566195271317061658) (lf 548875)) (node (lf 12013838499) (lf 1080990361923141656) (lf 12013838499) (lf 12013838499)) (node (lf 58829040083011) (lf 8855446063959214129210) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177957) (lf 1044917586049024008) (lf 16175177957) (lf 16175177957))) (node (node (lf 109960827576454) (lf 1080966174479351866) (lf 7305658340891777351716) (lf 109960827576454)) (node (lf 3288719403) (lf 8043744272225569259548) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 1026930672914825288) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14020074998952721350716) (lf 6272559594774731063308) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1812127763) (lf 1053965467436007520) (lf 909823886718648368) (lf 1812127763)) (node (lf 828762948696850582) (lf 1053954470104891432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810525) (lf 1008923970718318676) (lf 1810525) (lf 1810525)) (node (lf 3309867) (lf 7453367388276404027404) (lf 3309867) (lf 3309867))) (node (node (lf 8043492070650799079562) (lf 1035930175722176536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021443) (lf 1116992771199762486) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132933) (lf 909801899774525448) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391845) (lf 1044943975133790228) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 963856091493089308) (lf 7453250302382673575962) (lf 1335443)) (node (lf 15369281669) (lf 6863008536317934354460) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8855337980866691924032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792527724592) (lf 7453205256490795139080) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 909828290805055524) (lf 112710479093893)) (node (lf 7583834161) (lf 9150666010240467468316) (lf 7583834161) (lf 7583834161)) (node (lf 981902380672499858) (lf 8855419050058031251528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293449) (lf 7674521151578461880332) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046451145187332) (lf 819740897712504856) (lf 891820483057057854) (lf 10182981046451145187332)) (node (lf 12550815914) (lf 1080981565829988392) (lf 12550815914) (lf 12550815914)) (node (lf 14832738461) (lf 1117015860944044116) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 1044917586854330388) (lf 3506491) (lf 3506491))) (node (node (lf 121506840682637) (lf 109956800512024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878649892996) (lf 9150639002936354357302) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608643271) (lf 101166881873968) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408241) (lf 6493974572352735019030) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074084997) (lf 117656804573224) (lf 6493992592248802672672) (lf 11074084997)) (node (lf 26940786663461) (lf 7896071240443822080028) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132676) (lf 1116998268757901376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 981896878281670732) (lf 7305703377987562766374) (lf 1433745)) (node (lf 1499315) (lf 1008908577555300392) (lf 1499315) (lf 1499315)) (node (lf 8120885333) (lf 9150666034429723279432) (lf 8120885333) (lf 8120885333)) (node (lf 3326229) (lf 720652910354235404) (lf 3326229) (lf 3326229))) (node (node (lf 819742003734659206) (lf 105557411561496) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 1117021358502264872) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305041) (lf 9150621006130030886998) (lf 15101305041) (lf 15101305041)) (node (lf 3195205) (lf 720657308400746516) (lf 3195205) (lf 3195205))) (node (node (lf 1319071) (lf 1117004865827602456) (lf 1319071) (lf 1319071)) (node (lf 1035937878814244998) (lf 8633977048683239768122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803273) (lf 6272523563778688778248) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473785) (lf 7453232285785140805654) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 100064886947894) (lf 7453277327278972731424) (lf 1368199)) (node (lf 8633913991695749628042) (lf 8855337961075482624028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192781) (lf 9150620994035402981440) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 127555697967112) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 1053959969609433174) (lf 1044931881982099498) (lf 5436088337)) (node (lf 12349374612) (lf 918844280247222312) (lf 12349374612) (lf 12349374612)) (node (lf 8120967193) (lf 9150566957436944203852) (lf 8120967193) (lf 8120967193)) (node (lf 3244321) (lf 828755799320117260) (lf 3244321) (lf 3244321))) (node (node (lf 32437673631771) (lf 100061195714584) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033730115) (lf 8486403093894271664182) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 9150612004428334268512) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 6494019607249497178132) (lf 3375445) (lf 3375445))) (node (node (lf 106113677893777) (lf 1008926169741606936) (lf 106113677893777) (lf 106113677893777)) (node (lf 110514274869385) (lf 1116994970223018042) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187)) (node (lf 85770966892568) (lf 7674728322658879438870) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 77978150488493595035746308) (lf 128652189450264) (lf 6493992588950267789338) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 1117024657037197336) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 9150620990736868098106) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175161575) (lf 6272586614173472079880) (lf 16175161575) (lf 16175161575))) (node (node (lf 352267) (lf 918839886428602432) (lf 828755800930730020) (lf 352267)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1117002666804412488) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1053967666190827620) (lf 1044943977012838448) (lf 12013707411)) (node (lf 16711622839) (lf 119852807913512) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 1080981565829988436) (lf 6241869853) (lf 6241869853)) (node (lf 3522861) (lf 1044949472155140108) (lf 3522861) (lf 3522861))) (node (node (lf 1286173) (lf 900825483422728216) (lf 1286173) (lf 1286173)) (node (lf 55531042086981) (lf 9150548930943806783542) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040516) (lf 720652914045222924) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3539301) (lf 5903651740395191353366) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 1026906486276390940) (lf 7305703371390492999706) (lf 1089541)) (node (lf 56628540153895) (lf 8855256896282189807644) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 8265060184905422045248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16174948529) (lf 6272631650169745866760) (lf 16174948529) (lf 16174948529))) (node (node (lf 918820095555379338) (lf 918844284475113544) (lf 7305793448880598712356) (lf 918820095555379338)) (node (lf 132504104607919) (lf 918834384642424872) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820693) (lf 8634085142770878251080) (lf 6241820693) (lf 6241820693)) (node (lf 3244301) (lf 6272586616372495335436) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 918820090991050776) (lf 936857579513495614) (lf 1237015)) (node (lf 102816283967642) (lf 1080983764853276712) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843415) (lf 1080990361923141716) (lf 1843415) (lf 1843415)) (node (lf 3244351) (lf 6272586620770541846548) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084556) (lf 1026930672914726936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 8043645209526441345082) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007367) (lf 936845487771353136) (lf 15504007367) (lf 15504007367)) (node (lf 3506545) (lf 7305631311597431685142) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221601413) (lf 123154631229480) (lf 6494001599448057430048) (lf 13221601413)) (node (lf 1333091880732508196) (lf 8486367050803601473564) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8707854107422429315212) (lf 9150548936441364922432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 6494019600652427411464) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 1053954472319729740) (lf 909828290939273254) (lf 1433735)) (node (lf 12550856883) (lf 1116994970222805032) (lf 12550856883) (lf 12550856883)) (node (lf 6510272537) (lf 1026932871938080844) (lf 6510272537) (lf 6510272537)) (node (lf 3277079) (lf 7674566187574735667212) (lf 3277079) (lf 3277079))) (node (node (lf 7896026205551422750854) (lf 117653515862040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35738221944865) (lf 8264979114614571089974) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709823778976) (lf 8412724223781565628506) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227975) (lf 7674566191972782178324) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 125351037141016) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8043699252721969889338) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 7453115184498247565320) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375485) (lf 1044928582104989718) (lf 3375485) (lf 3375485)))) (node (node (node (lf 22541666230281) (lf 1008906381418037302) (lf 909828290536620064) (lf 22541666230281)) (node (lf 7315267627) (lf 8043699236229295472668) (lf 7315267627) (lf 7315267627)) (node (lf 101553901350691461164236816) (lf 918844280784126024) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 206716307161204) (lf 7674728314962298044424) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879456909) (lf 1117010364661170262) (lf 909820588183765034) (lf 11879456909)) (node (lf 65425170161703) (lf 1008916274136809512) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449651839000) (lf 8855446073854818779212) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3211559) (lf 828759097855049740) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1035927976698888216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 918834385179476022) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 9150639026026098540640) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277145) (lf 7305703368091958116372) (lf 3277145) (lf 3277145))) (node (node (lf 864779649745649808) (lf 1080983764853276696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128107132035269) (lf 8634040099078023069754) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742821) (lf 1044916486537379848) (lf 7315742821) (lf 7315742821)) (node (lf 100064618266648) (lf 7674755344256643710998) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1335429) (lf 85770966990876) (lf 1044925283838492698) (lf 1335429)) (node (lf 1351717) (lf 900805692213231644) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 7527172407557188288576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1925351) (lf 7453178234893030866952) (lf 1925351) (lf 1925351))) (node (node (lf 1400971) (lf 963875882433953856) (lf 828759099465662500) (lf 1400971)) (node (lf 1450159) (lf 8634085118581622439964) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 8486466154184659615816) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 1044916486805815308) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 111063023042622) (lf 14161207443)) (node (lf 1531963) (lf 128649974677544) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1035947767908483156) (lf 6241820749) (lf 6241820749)) (node (lf 3359031) (lf 6124994653782087483412) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 981890277923356696) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 8412724203990356328502) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070777794724) (lf 765696606900404250) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457383) (lf 6493947550754970746902) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 1116978478823964700) (lf 909811792090742810) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8412553052910864777244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 9150503900445091135552) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789224625) (lf 7305649318299359805448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 385041) (lf 981894679258415176) (lf 7674755351953225105444) (lf 385041)) (node (lf 131953275027600) (lf 1035927976698888232) (lf 131953275027600) (lf 131953275027600)) (node (lf 5839052823) (lf 8634103157169387765832) (lf 5839052823) (lf 5839052823)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 1008892084880637976) (lf 127557308121150) (lf 84022336846697872777953286)) (node (lf 532541) (lf 1053965465221333032) (lf 532541) (lf 532541)) (node (lf 1794207) (lf 1117024657037197396) (lf 1794207) (lf 1794207)) (node (lf 3375425) (lf 7305604288900155785236) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 1117002666804314136) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 9150449853951027707962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 15570763899) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424627) (lf 6272631657866327261206) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7231862348606289805445) (lf 128652189450280) (lf 7453232291282698944544) (lf 7231862348606289805445)) (node (lf 7181131819) (lf 7527172387765978988572) (lf 7181131819) (lf 7181131819)) (node (lf 5302214727) (lf 9150566950839874437184) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 792708305369038856) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 123154362794068) (lf 7674737338654227218470) (lf 1140957193)) (node (lf 12550824083) (lf 963875879145439272) (lf 12550824083) (lf 12550824083)) (node (lf 6510256201) (lf 1117004865827668044) (lf 6510256201) (lf 6510256201)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 126450682626072) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187618913386528) (lf 864791189650931766) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6778806339) (lf 9150612001129799385178) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 6493992585651732906004) (lf 3195211) (lf 3195211))) (node (node (lf 35736342700049) (lf 136347495596056) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453641) (lf 9150503897146556252218) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992207901063921738) (lf 5682263782215928414216) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3473789) (lf 7674638250666331865110) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 7453376406470775062560) (lf 79791760605864921497911300)) (node (lf 7315218445) (lf 9150503880653881835548) (lf 7315218445) (lf 7315218445)) (node (lf 132506252353741) (lf 8412634141893413404744) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007723) (lf 1044943974328483848) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 1053962168901124186) (lf 7453376411968333201450) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 1080973869248479272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8855464088253328293964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 7674638245168773726220) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 864793387331960856) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 8855491123045232099428) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440987) (lf 909828289731313684) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453079184) (lf 1053965465221333016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1044949476249747652) (lf 8412697184591615311930) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7584194637) (lf 6124994647185017716744) (lf 7584194637) (lf 7584194637)) (node (lf 105562176487448) (lf 6125039693076896153626) (lf 105562176487448) (lf 105562176487448)))))) (node (node (node (node (node (lf 548869) (lf 117657073008664) (lf 7231844337501482516506) (lf 548869)) (node (lf 2886000675) (lf 1080989262411497496) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 8412724206189379584058) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175177963) (lf 7305586267904576503816) (lf 16175177963) (lf 16175177963))) (node (node (lf 900799099506311300) (lf 1008908580172857402) (lf 6272640672762163413028) (lf 900799099506311300)) (node (lf 11068532865974057385996) (lf 1053928081825890332) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 132505178546321) (lf 963880277192114248) (lf 132505178546321) (lf 132505178546321)) (node (lf 893021) (lf 5903624713299868942348) (lf 893021) (lf 893021))) (node (node (lf 1204243) (lf 1026943869671735392) (lf 101166881423408) (lf 1204243)) (node (lf 100617327796375) (lf 1008918473160097832) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569883) (lf 9150639015030982262860) (lf 14698569883) (lf 14698569883)) (node (lf 3195179) (lf 909804095509348364) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 981886979388424216) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 1035927976699134006) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 9150666053121420951658) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490145) (lf 7674728321559367811092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 1044926383350136858) (lf 1204363)) (node (lf 6778298373) (lf 1008892084880736284) (lf 6778298373) (lf 6778298373)) (node (lf 1679437) (lf 8412616123096857378880) (lf 1679437) (lf 1679437)) (node (lf 202317723697232) (lf 828750301493461000) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 5167620109) (lf 1053947874981527616) (lf 7674638258362913259556) (lf 5167620109)) (node (lf 62125695688745) (lf 8855473069064303984668) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 8412697192288196706376) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 7231799293808627335180) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 1117021359777448042) (lf 127556637884486) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 1026938369496236072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 1035951066443415636) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 7305586274501646270484) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230805) (lf 1080969471201902616) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412634141899923931268) (lf 8855464076158700388406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400238163494748198) (lf 792724802137096230) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506539) (lf 6051252714582900473878) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630814725) (lf 112159514787880) (lf 1044949473094664218) (lf 4630814725)) (node (lf 1035927981061849222) (lf 7379562406379015110684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323533) (lf 1035933474257272896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 6494001586253917896712) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1044928583178731558) (lf 1187979)) (node (lf 3959873587) (lf 102260219002920) (lf 3959873587) (lf 3959873587)) (node (lf 118211594469526) (lf 9150620998433449492552) (lf 118211594469526) (lf 118211594469526)) (node (lf 3195157) (lf 6125039685380314759180) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 1116978477548142616) (lf 1044946177512521798) (lf 100615985488019)) (node (lf 96111964126363120197550110) (lf 1117018059967332392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332555735073) (lf 9150593984532266614870) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 6272613642368306118676) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1035940071326973976) (lf 4228112407) (lf 4228112407)) (node (lf 127008023060679) (lf 8265042167208377647162) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 5903588682303826657288) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408249) (lf 6494001593950499291158) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 864791193073483830) (lf 7453250305681208459296) (lf 581639)) (node (lf 1053937981793255562) (lf 8412616103305648078876) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 8855464081656258527296) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147495) (lf 1044931879700398088) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 136348770959444) (lf 792726997066711082) (lf 3288473609)) (node (lf 12349489316) (lf 1053947873035026472) (lf 12349489316) (lf 12349489316)) (node (lf 8120868889) (lf 8486484170782192386124) (lf 8120868889) (lf 8120868889)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077))) (node (node (lf 1677893641) (lf 864791188308672536) (lf 1677893641) (lf 1677893641)) (node (lf 106115221553312) (lf 900819986669961270) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 8486529217773582450784) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 7305658332095684329492) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919787536) (lf 1053959967663112216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416009) (lf 1035930175722389562) (lf 5436416009) (lf 5436416009)) (node (lf 15906726059) (lf 6493920521460625080328) (lf 15906726059) (lf 15906726059)) (node (lf 85770966892555) (lf 127553415659542) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 286739) (lf 125353386082328) (lf 1044923084815204378) (lf 286739)) (node (lf 15235063971) (lf 1117019159478976536) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 9150593969139103825978) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 5903651732698609958920) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 1116994971498381370) (lf 7453232293481722200100) (lf 1138699)) (node (lf 3288719399) (lf 8855401011470265925660) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823225868432) (lf 1035937872303784008) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1941725) (lf 6493920523659648335884) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 1080987064931844192) (lf 7305793455477668479024) (lf 5570256915)) (node (lf 101167352037526) (lf 1080976068271767592) (lf 101167352037526) (lf 101167352037526)) (node (lf 6510321755) (lf 1026938369496236116) (lf 6510321755) (lf 6510321755)) (node (lf 3375405) (lf 7453376395475658784780) (lf 3375405) (lf 3375405))) (node (node (lf 8043618172539944263818) (lf 1053944574500093976) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 8486466144289054965814) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 936823497136144392) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424613) (lf 7674755343157132083220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 981870490002604060) (lf 7674611231267590848538) (lf 1597587)) (node (lf 125355399856260) (lf 7379517370382741323804) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458688525) (lf 9150485886046581620800) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177961) (lf 7674566185375712411656) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 1116998270033264704) (lf 127555698196516) (lf 702640716170477700)) (node (lf 62126769446953) (lf 837769590141796392) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 9150566955237920948296) (lf 5704933445) (lf 5704933445)) (node (lf 3326217) (lf 1044917586317459468) (lf 3326217) (lf 3326217))) (node (node (lf 10537312403) (lf 837755296490422296) (lf 909834881834975294) (lf 10537312403)) (node (lf 12550815898) (lf 1117010363385823272) (lf 12550815898) (lf 12550815898)) (node (lf 1008927827197264028) (lf 1053967664244621396) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522875) (lf 5903651739295679725588) (lf 3522875) (lf 3522875))) (node (node (lf 121506572181645) (lf 963880277192015896) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 96764875489328) (lf 15638257863) (lf 15638257863)) (node (lf 3441009) (lf 828750302432985110) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221568645) (lf 117657073008680) (lf 738678303980027936) (lf 13221568645)) (node (lf 22542605918217) (lf 8043645193033766928412) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 8043744292016778559552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007715) (lf 7453232278088559411208) (lf 1007715) (lf 1007715))) (node (node (lf 1302667) (lf 1008918475777507404) (lf 7453277330577507614758) (lf 1302667)) (node (lf 1532083) (lf 1035930175722176552) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 963882476215369804) (lf 5839167513) (lf 5839167513)) (node (lf 3162391) (lf 7231844329804901122060) (lf 3162391) (lf 3162391))) (node (node (lf 963857191810515078) (lf 109955994943512) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 1117024657037197352) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 8855491115348650704982) (lf 15101304993) (lf 15101304993)) (node (lf 3227973) (lf 7231844334202947633172) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 117653516222488) (lf 10671579287) (lf 10671579287)) (node (lf 8486466154191170060422) (lf 8855337977568157040698) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 6493884492663606050824) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539321) (lf 7674593214670058078230) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1630343) (lf 963870384875814966) (lf 7674638256163890004000) (lf 1630343)) (node (lf 3288686629) (lf 9150485866255372320796) (lf 3288686629) (lf 3288686629)) (node (lf 62128917192777) (lf 8855491103254022799424) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 909801896486092808) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 909828291207708714) (lf 5436219409)) (node (lf 1499191) (lf 109956800512040) (lf 1499191) (lf 1499191)) (node (lf 8120770585) (lf 8412724216084984234060) (lf 8120770585) (lf 8120770585)) (node (lf 3277089) (lf 765688906628022284) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 963870381587218456) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 8633977046484216512566) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 8855473106447699329120) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 828755799856988180) (lf 3424597) (lf 3424597))) (node (node (lf 123705863938193) (lf 1026940568519524376) (lf 123705863938193) (lf 123705863938193)) (node (lf 128107132035271) (lf 8043744288718243676218) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062978719843958954) (lf 7305577260705321746440) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 85771235328024) (lf 7453376400973216923670) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1106053) (lf 131950455947288) (lf 738675005445144602) (lf 1106053)) (node (lf 12013887651) (lf 819740897712603164) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 8855491099955487916090) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974507) (lf 6493947543058389352456) (lf 1974507) (lf 1974507))) (node (node (lf 614411) (lf 105558753935367) (lf 765702100767555620) (lf 614411)) (node (lf 4228243495) (lf 8855419025868775440412) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 8043744296414825070664) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 1053967666459263076) (lf 7674755358550294872112) (lf 14161191059)) (node (lf 136902151184567) (lf 123151745450024) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1117010363385823316) (lf 6510321749) (lf 6510321749)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236565) (lf 918839882200645656) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 8265123229802647207990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040484) (lf 720652914447876108) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359079) (lf 6051225692985136201750) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 1035913685531148316) (lf 7453277323980437848090) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 9150404801462079504412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114897932) (lf 8412634137495366893632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057856721) (lf 6493992579054663139336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 918820095354028164) (lf 109960223162440) (lf 7453367401470543560740) (lf 918820095354028164)) (node (lf 132504104607889) (lf 100061195714600) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704818709) (lf 8855446071655795523656) (lf 5704818709) (lf 5704818709)) (node (lf 3293453) (lf 6493947545257412608012) (lf 3293453) (lf 3293453))) (node (node (lf 30238247673875) (lf 85767544340504) (lf 127556636950590) (lf 30238247673875)) (node (lf 4362575931) (lf 1117012562409111592) (lf 4362575931) (lf 4362575931)) (node (lf 1843359) (lf 1117019159478976596) (lf 1843359) (lf 1843359)) (node (lf 3277119) (lf 6493947549655459119124) (lf 3277119) (lf 3277119))) (node (node (lf 990878240020267148) (lf 1035937872303685656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 8265006138411358617658) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007335) (lf 127555160940592) (lf 15504007335) (lf 15504007335)) (node (lf 3539313) (lf 7453205264187376533526) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074183301) (lf 125353386082344) (lf 828753601639006240) (lf 11074183301)) (node (lf 1333088032240467976) (lf 8633941003393546321948) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854109071898083468) (lf 8265123235300205346880) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 765686707604766728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 127555698212902) (lf 1433759)) (node (lf 12282388643) (lf 900825483422728232) (lf 12282388643) (lf 12282388643)) (node (lf 8120885321) (lf 1035940071327039564) (lf 8120885321) (lf 8120885321)) (node (lf 3293463) (lf 6272631652368769122316) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 119852807553048) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702576) (lf 9150422830154240180278) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 8634085152666482901082) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 1044923084412551188) (lf 3260743) (lf 3260743))) (node (node (lf 35736342732825) (lf 126450682986520) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 8265060181606887161914) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621465800) (lf 7674476113383164837896) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391869) (lf 7231916392896497319958) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134926082057) (lf 1026920779927552054) (lf 891800691847708704) (lf 40134926082057)) (node (lf 4093992997) (lf 8265060165114212745244) (lf 4093992997) (lf 4093992997)) (node (lf 123709085556937) (lf 7896125307828606435400) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040040) (lf 1044942874816839688) (lf 2040040) (lf 2040040))) (node (node (lf 14026940557) (lf 1008926172358901850) (lf 7305793452179133595690) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 1026930672914726952) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 9150593979034708475980) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 792710504392294412) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1053942375476805656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8043699250522946633782) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 7453277320681902964756) (lf 3342681) (lf 3342681))) (node (node (lf 1008894837821505680) (lf 1117012562409111576) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455598217) (lf 8855401027962940342330) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 5682272789415183171592) (lf 7315742797) (lf 7315742797)) (node (lf 100064886702104) (lf 1044946174291296278) (lf 100064886702104) (lf 100064886702104))))) (node (node (node (node (lf 1597573) (lf 85771235426332) (lf 6272640667264605274138) (lf 1597573)) (node (lf 55528088969251) (lf 918820090991149084) (lf 55528088969251) (lf 55528088969251)) (node (lf 1053954476615417994) (lf 900825484228100160) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925295) (lf 6051252706886319079432) (lf 1925295) (lf 1925295))) (node (node (lf 1663115) (lf 981890281211904064) (lf 792723698531827748) (lf 1663115)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 8634040106774604464200) (lf 6107586627) (lf 6107586627)) (node (lf 3482023) (lf 5682272791614206427148) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1117019160485757030) (lf 909834889216999492) (lf 12013756563)) (node (lf 34638710399003) (lf 131948912214056) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241820701) (lf 1053962166686400596) (lf 6241820701) (lf 6241820701)) (node (lf 3408183) (lf 6272568606372032331796) (lf 3408183) (lf 3408183))) (node (node (lf 85837127663781805736280084) (lf 1008911876090232856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907571875973) (lf 8486511180285328752694) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 792721503199559712) (lf 1892455) (lf 1892455)) (node (lf 3359083) (lf 693636810148102166) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 100059182333963) (lf 1044942876024799258) (lf 1409392645)) (node (lf 127005875298467) (lf 8486340029205837201436) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 963875879145603136) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085497268139327664) (lf 7453223270889304653832) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647185) (lf 1008916276754251848) (lf 1044946175230820388) (lf 647185)) (node (lf 1080969475564880016) (lf 1080963973643681832) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134471) (lf 8855464086054305038408) (lf 14430134471) (lf 14430134471)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 1026906483658555416) (lf 7674737355146901635140) (lf 84023517438318590189256710)) (node (lf 4362575901) (lf 1080987063388209192) (lf 4362575901) (lf 4362575901)) (node (lf 1761439) (lf 8855419057754612645974) (lf 1761439) (lf 1761439)) (node (lf 3408193) (lf 7453178241490100633620) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 112155823800344) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 7527172404258653405242) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 111058526748734) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473779) (lf 6493992586751244533782) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1105927) (lf 131950455947304) (lf 1044926383752790048) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 900805693018800156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 8412724209487914467392) (lf 1712209) (lf 1712209)) (node (lf 15168323762) (lf 7231916385199915925512) (lf 15168323762) (lf 15168323762))) (node (node (lf 2214731789) (lf 123154631229524) (lf 1044943976341749798) (lf 2214731789)) (node (lf 12416606373) (lf 981890277923356712) (lf 12416606373) (lf 12416606373)) (node (lf 8120967253) (lf 8855401037858544992332) (lf 8120967253) (lf 8120967253)) (node (lf 3244315) (lf 1044925282898968588) (lf 3244315) (lf 3244315))) (node (node (lf 2214797335) (lf 128649974317080) (lf 2214797335) (lf 2214797335)) (node (lf 106115288670369) (lf 8265006136212335362102) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 9150621008329054142554) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 7453223277486374420500) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293657) (lf 981902372551442456) (lf 53330676293657) (lf 53330676293657)) (node (lf 4899528713) (lf 963872580610719802) (lf 4899528713) (lf 4899528713)) (node (lf 13355992207901063921706) (lf 5903624711100845686792) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3506557) (lf 1044931880639922198) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605869319544422404) (lf 864793392365174842) (lf 7674737335355692335136) (lf 79791760605869319544422404)) (node (lf 4094042149) (lf 963856087936303132) (lf 4094042149) (lf 4094042149)) (node (lf 123709085556881) (lf 8486421118188385828936) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 7674755336560062316552) (lf 1007707) (lf 1007707))) (node (node (lf 11879587985) (lf 1080983766665396314) (lf 1044943976610185258) (lf 11879587985)) (node (lf 11437512784544503480342) (lf 1117002666804314152) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696388745191374922) (lf 9150611993433217990732) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3408169) (lf 1044931879968833548) (lf 3408169) (lf 3408169))) (node (node (lf 102815008792731) (lf 900822184887795736) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 963870381587464246) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 9150639028225121796196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473755) (lf 909808493555859476) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453062800) (lf 1080987063388209176) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 936859236700815496) (lf 8486484160886587736122) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925805) (lf 6272568599774962565128) (lf 925805) (lf 925805)) (node (lf 109960223064088) (lf 6272613645666841002010) (lf 109960223064088) (lf 109960223064088)))))))
set_option maxRecDepth 524288 in
private def p35613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce295ec29700ca071493c91e90dee1f0c39a52bba1aa4ae61798fe0a36f01348db52b78fa21b6a95ac10902ae04f2959c09b03a24a82958c1cb01b14abe104822ea55b0f1c2635243a486097a8bac09d22e913ee27e84fb22f14aae024919a8d7f1afc06252a9809a466a953c19502e949ce0329272a54b0fcc04452a3893a45ea950c10301b14a7694e814ca53f01ac0a7929d80361c8a365c7a90d954a6e04a9236a5331d4435247b78f6e1d1c3a2835ca52f01b41f785b307a14a5692e81e6a527001403c423b8476031290ac29323d11d763e9875c8843027c2104755818a485409f46bd818a1ae435e87d10f861a943aa807b000e0ef2948c06d05360362946c1c501264a32947c2f30df54a3608682f3246d4a2e12f800f02e94a2603083dd077d4a1e94380c4a3e347c406252878d7a48ec03e46c38d860312942c06102ba04fa941c34f05714a061a181e0a4bf057492f527f8d7203128f5d1eb04711eee3ec87bb0cad49f631e82c0a4f70184127803b00f149e6190834687970dcc1e5521d82ba0394128828f0df547fe1a982b28df7018490987830df608dc007800523fd484e03086ad0dae487211dd21304751cde3d48736a4ef18f415e52758c7a0b0a939c10d0386025419082f302ea4994902d2170dbd1a5600a80c5240a1a52938c7830e191d3e3e1874e8eb71cec3ad526f8d760312903c321018a481c0ba518b818a11c48c586b8a4db00e403080e5032e01ec935d247024d49a691e81e0a4cf48ec35a5265821a04f2931c50f093a14028f1c06d23c5498619e82a906b91c9e3ec8726a4bf018407281bf03c204f492ed2170dd9496e3d4870aa4b303d415c5257813203d491752558f921d02929c29b0485494633a868d0f8e1f643eb524f8196034c90c51e38536478a3bdc7d90ef51cf690b87088e4b1c943f1873c8f931f2c3e446c18d820312926c31306c51a8e1ab86a30e492f662368bd8a49707c41b2436786ce479607991e4a49300b400d822f05d5491e36387d30d4d489e0789226a48b0b940d95243818a481438347058fa21c12920c0f1010948fe3e186f6a47b1bb491dc7c30d5148ce0328251246548e60ae81e0a46f018c0629215028948d63f18724a46700e403c46b38fa61aca8bcc6570d1a45e43dc41738d721c14062817304bd47ce32b91f30f1548c607b922f80a602ba916c7d30e0d484e90986f6a457019490f5229837a066406280a90d721f4435852278132012405752258d7a0312911c7c30ea94886379921f840e08e290ec079000604f290dc04d2329486602580848e371c6c06252178f861b4a90ac6d324271f0c35e471b8d7e46bc09e46998d321c6a8f2c09903524792908c7d10d9d479e03c80c523ce1a92907c7a90dc147ee8fd86f2a41b070c09e520b8fa21bca904c7d30db91d463e88750a40f1b74902c7d30d7547c68f886c0831f026c0c7520381960ae2900c11102991b5636a87a90df147fe09e807923fb1b3c8fdc7d10d4947e60f091f7824e1bac8fac7d30d8d47ce3f187b8884b027c21251f1846e47be34c86faa3db012404247a18fb21e828f5c6fb018a1a6436041938136064a8f4c207046d064e08c8192a3cf1f4435c51e580a202ba8f1c20904854786034808a8f6318a434fc69f0f61021e02780868e4703e404246a18136064a10ac6a10e45084e10982150cbd46f629691bca3bf171433b473d8e7a0d628eec16f033d1a763e4869d0e820d5a8edc2cd05d11e16346854b0f0a1f5a8ecc3150cf5475e18b867aa3ab083c01946a38d461cf28e9c053045d474639e871d8fc61c723c2c7d90f09473e2928690a39b04ec17d47bd8f7a195a3b7c7cb0edd1cb63c087890e59472e3f18778a393170433b51c78b9a19da8e2c5010cae1df43e587bca3870cbc19882db04cd0ad615b82b501b1470629680ab03de06d28dfc2190542099a8dec1ed015606d23a5c29f04cd128624c84a1072e00543a587d10d2546ee3058525083211328dcc01b005e0e92106c20d04160cca8dbc06901f602128dac52906c207e28d9c37b08391cc63e88730a3631d5c8d7c7a90da916b61e685ad0cbd46b616782e6a35717ec8d4c6630b02469e346878f0f961f6a107c20d041e197a8d2c06f0795468e07c91a1839607d28cfc117095946760e68540a33703e48ccc0690109465e088813283ff14a422b41f983fe032c0fc519580d20fec04451938aa2124a8c8c2c101ae07ea8c7c06907f202228c6c0ff06be0b028c5c7d10ec9107604f841ca313154c34851878a9a1a428c2c1cd03ee153c34843f7813e0dd48c243e980de0fa41b983cc810f01a407e83f7010d461621c841ca3071294253865d22fe0b9a8c0c68d06ae1f5c3ec873ea2ff08b41158032a2fb14b4348517b8a2619fc20785f709fe1a343bc91798fc61f528bbc5e722eb0a841345173842209928b8c67f0bee103c2f0516f8cc219d42bd916d8f8e1e363ec878ca2d719fc2898605050a45a634687130f661f728b3c5290d21459633f8513081e14128b1c50f0a01458624280d8a2bf04840c6515d8cb216ec15182429a8b457469584cd1a89457626984df1a29456e8ad8337067e290a8adca5906762eea8acc33d1895455e19e8a58a2ab17fc156862ca2a71a041638343066e0c928a8c211053e092a8a7c2ad0bfe0a128a6c23504a9) (ReplayFast.packedGroup 6 0x49ec03c803705ca3b72383c2731d311bde1398dd4818b03148168ef11cb248047b981670336431472c86bb81ce00e40858712818b0fa490081cb00d64b0c0a68291012a0c84103825f0e0e1f4c35d87090f861bdc354869700ca0714017810724424b840738251018a487c2cf8f89033600e400a807d07760f541e68f0e9f13167c74c8037002a01f41dd83d5079a3e22970cdf103363752900c1cb00d64802233c17308ce40dc86790eb012607141908297040e097c38687830dc61c5c83692df25b23dda96fc0930216065c0ba471780d6072c0a6801b020e02ba233c08b02e6119c81690c51cb2071438b906706a6467496c8f72a5b715c401952d982224b3e03592cea53b0b9484c52318886123a8cec0e702c6065c93492328e2f072c862806b029a006c94981cb00d605340888f73032a041c0b3803901ce1c4e93592328dbb1f4c36381268d731ecc3894467811605cc94e86dd233a387480584671e7e40ec13782e52035119e1a981c104a2039c0328095052202640b192330d4a1aa43e887c30d721bb438b80c503ce07848ff826f08ce065480d92312085467603592a7233a0444967c1d302994a9e1488095040e0c8412f87090f861bdc354869700ca042c91081971c5a039c1288039243e005403e859f06d20ec41ea83cd20f946761488095040e0c8412f87070fa61ccc0e292cf1ea51b7604a829100d6393c812905d01ce0714190835325a63da4088814d019646743e986dd0e0e097c917800f254d4b4e0b181971fb6078294ec17325a64a7296ac0e724654b4e10381cb052201ac0a6802d0036041c0579293035a03cc04c826f01664b0480d52cb888e4622057c0f3013248840ca80aea53b022c0b98e4f204a072c035814d02223da400d802d01e6026494e8253211e4a4c0d680b3258308bc95fc6110d214a7601c810700360c840e280e700c20254949819502ea1b7c3e186a902ce01e2949c0f321f30264057408b82e601ac87c9037219e43ac04981c506420a5c103825f0e1a1e0c37187231df64444920906d03324884085808b1eed490603581cb029944460498107022205d40cd8f76a1f305cc148911124820f4c3918ef121f24a2e02690fd8502426287cc06b010a0444045d24f02990216778906701d640b404980651ee600fc042808b220603f41f983f9220243f487c845b086248a2920c3d30e4649041f4526584e63c0a92ed25d0332065c74c525d9da6066c7a9524185220254103832104be1c1c3e98733038a09cc9678ed2a44302540e28321259605d2888d0c50e464b0a7edc0950dde1bac3d487d30e161b749454723809201ac92043d380d6072c94e417382e60f4c88690f506a24b42370d2ab25a11b4e95490b08d9f012439143d387a640dc86790eb1fb6024c0e28321052e081c17992d887a70d4496283d3205a3f4c77880e105024264954906706a606640af81c5079649740f043d3a57e0f4c1f4c2731d810f4e17981c7040e0254148832125b10f2e0e2806505e649921a8c04901e246620b9d11106a24364886903d21ea39bc7f2911d02c20fa41e9810d0386039c103809304a20a3c032803924661a943e886930d9e1bcc0b98015027e08e41b483bb097644cc03783ca87d3039c1038251051e1b8483c83b3032e0f4e7bf826f1b510f2e03283cb07a61a942cf87d124410f2e03c8081007a0f541e5912e8767057408681c3012601940bb86df0dba1f0c3e986a90da61bdc35d86eb00f202049428239018a078c01e83b30b3e11941f446e182c204340e186e09b530b9485846e181e6039c049809904de47948588f7f00a648cc05786a5032a1f4436d817686a3444496090cf218a393c8128fcd0522025419081c5021a484c95d86e102f605d41a8905d06a6065c7b48da924f31c1c3e9919d8e660d226d4c0950522097c102877985ca423a1a8c515032a13dc0738061052236a405081d501e648bc38487070f861f4c35486d30e66058409f84bb093a467427f85510ef243841a487e307ce0d44372807b00720682917c0950132097c102922f211d1b8608681c501ce0c8404a82910dbe1b7437087c30fa61ea436486eb0e16097c0028205211e49e482e815d06a607840cb82e51ed149e6029809901e647940578f69032a0564093521382c20714073806106420a4493286cf0da61f443e186a524261cd41549278a427018404a92130f061c34949825ea58f1ce41a652c1a2220a5c96082f31f463f6c7e98093038a0c84103825f0e0e1c343e987830e661b8c9638fb7259f0d4c1a452c7838a03cc0e692c7069e07d4964c093032a06a40ba810b1e514b1e14b8348a5830a5c9608e1d206e3e8c0738251038e487437d900b02b2479479f52c1852e024c0e292db038a0a5c96490eaa2234b4c96092cf25a64b1c0e2809300ca0a5c96a8e6321d63f6c77d8321040e043406e803704be1c2438387c30fa61a5c36986f70d7600540a2823d018a0da41dd84bb0b3e444496ec06f07a54b5614b81c501264b5496dc321040e4b6612f92d78e0e1f4c399834ca5ab0a5c0e292c99fa6396412892c8a5a7443487a92d184e63c1a1f4d12f22660fa489c52cfa06e4b36760827320594b2e92d825ea593039c0b086faa5834b04963d0cf258b4314961c2731dcd496e92d86e0a5830bcc7ed8fd3257f09cc75547398f06)) (q (ReplayFast.packedGroup 6 0x45ca042cef105024264147806925160b9404243e981c23f34147827501160bbc10383e90e161cdc370915f20791b867e6808b05de081c147827507d21c2c39b80e104e63b4c78383531df50fa687583e881c33f3437080e1049a094484c92a91cb103860458fcd0dc240b413a8ef121ea43f472c90ef006e03840e28093051e01948c886f523de1acc35686c100fa0f54140909922ee02442138461220204042a8848ca3230a3c1778237001e080c84c917722e600dc07091910d4e47d40b38126a323059c03c5177833645ce1728f72a1fb4aa487e515785523bea370cfcd04ea022c17786e107d1454691f874a8dc3081c14790eb0e121c2c91f8737046e09448a886e11cdd45461478321038a0d32875c25f06424b4213acfcd011609d4875510d82ba1c8a875c2ef206f443481b81c521d61aee1908295040e454213ac3511f9a022c13a902d21ea39640e286bb20ce0d4c3c18f7305de43d4128828f21de455c11b82032539455e1a986f90e6e0d2a35dc2ef23ca3dcc8ab82032132014c949819502ce1aea8b1c4932596123a8abd1e51ee60944147823723de1ab40b380e704a24b5403c8f73006a06a494942759f9a0d44045915722c639bc6df8dc1207a09d483c5163840e0a3c177916304a238b470e835306423bec399c25f245a1cca8b1c207051e0bbc3a586f50df248b439b825f0642457e805835303820d2a8abc2ef22be39bc128874b23de1ab48f291571efd457e103828f05de457c12682511c7e38740299293035202bc0858df0a2bf081c147874b0dea47bc91686ad04be0c8470e91e51e7e455e0b392d4a2a34b5c12f514f82163dda7e6d0c5219e4b0c81290d9038a431414a8321219e022c17783511c9e039c7e6905d06a60d1c8a787331ed248b412f8205211e0b9486a4fcda04a484c7e681cb038a0c848ab915103523da28a8d025064207149098fcd039645448abc0f3052a07d4917834f0e161cdc1a35151a04a042c0e28295064206540ba92c70dc5453e0de92d2a22301948f5423b80ca08ea836c0df2451128624f84a08b5b01bc2d64f77852a48823f1c29123fd1f8614b928c8fbf042c93647dd8a5a46d23edc0ff23211f660df92b48fab01bc95247d381f647b23e8c1bf25091f2e0df921c8bc7116c944407d80c201f203cc06100f101fe030807e80f7018403d408180c202022f0c67d0bc1177e33e85e28bbb19f42ef457f8cfa1772281c67f0a0513fe33f84fe8afb198c2be44138cc615fa0bac09302e908de032823682ef024c0bb417b812605ea1e0c06707810efe03383be8823025c20943bd80ce0ef21e1c067078505e60498178847b019411e423980ca08e20a2c063028904fe031813e8283018c0a0414380c6050a09ec063027902a604b84108123024405444b98cca12e212fc09504bd19d63308674864b1a0419245058cfe1412280c67f0a011f0e33f916286531a0419443278d020c9a3dec34122ad1ece19e914e8b03198c2c045798cc615e22bdc6630af51ea603592188f4b1f2c3de479b8f961e6a390c7cb0e411c063e587008f1f1f2c3c747898fb21f52388c7d90e211a5e3e186968d931f0c36447478fa249fa349c7d10d251d163a387448e5f1d1c39747158e8e1c52381c7470e051e1e3c487868f031e243c047738f121dca3b1c7890ec51b9e3c486e686e31ecc1b8479f8f661e923cec7b30f391d863d987608f231ecc3c8469b8fc61a6a3cbc7e30f3d1dde3f187968e771cec3bb476b8e761daa3bac7a90ee91bbe3d486ee8e9b1f4c3a646f18fa61bc2346c7e10d191f5e3ef868c8fab1f5c34647c18faa1a323dfc7dd0d191ee63ed868c8caf1f0432b47498f7e195a34dc7b90cad0dc63a48370802b1a6c00a46978d2e0052349c69300291c1e07280610e0d3bee19081c5052a0d1a3c1c061037a039c0b182510072065c383474b80ca4852391c10d00c64832389c06d24a51c3633f92628def02748df46f3813a1d2a36dc101232502de04c80b681670264059424380da090a20fc09f083d108e04f8422849701b4125424780da091a122c06d04890926036824884db02741364265813a0992133c09d04cd09a604e82688d9f02748b9426b813a09aa363c09d22ed0f3603783cc829b01ac0a6415380d6054a0aac06b02a90236034808c8163026405840b5813202d20a8c06b02a1053e035814e811301a404446a98136457a0c6c09b0319062e04d818a8323026c0c843cf80de0f3a1e8c06f07a10d5607e921a82e701b48a8408b82e6022c86c910d21ea4b4488686cf20f240f487a8dc11b7e1c8c737827584ea3dfc13790b105ca447213ac25101d606f41038093051e01940858163032e467401c923306aa1a9435386a90fa21f4c3e186930db61bcc36386ed002a4b7c0bb921f23d204a40f18561093e0c8c33782750a2e45e2367d0f5221a4b449008f7f207a03147378039221a039c08581cb00d6053400d9293032a059c38944678a2245e2062c06b0d9d022e0b9808b08ce031481b90cf21d63bec04981c5052e0c84103825f0e1a1e0c37191112212490483692df1eee09e417290a4818b031496681c5258a1bdc72c8ef120ce0d4c8ce8f730502426417290ee8e0f49a403c46f781260a440358321040e4a9c12f87090f861aa437b92650e0e09440738f8904e605a47694f8980ca) (q (ReplayFast.packedGroup 6 0xed42cf90b7243642e21dcc34f06be0ee495e911c86e3042c0cd869302ee024409485610776127c1c58370a57b081c95e82ef1e064804984c0e11ef90ee61af83b924ae014c05992fb92be4a9e305917c8773447414982070642097c8568709247649ea1d9c293040e0ecc7f2832125ce097c0ca8709247649ec03c8fc3006e4c221d9d2fb0526081c15286fb05e636fc6e092a720f20ee4783803703324b0c03c83b3067a09f487543b9a54e0a4c97d86fb05e6447408683b921624c1e92b8053016614b492252a785264bec37d82f3223a04341dc90b1260e4c3478392a7261f0b947bf530da4ae014c0d6930b85864b7c05943b985261bec1798207012a019401d927b0d4a484490587470d2604fc915836909760ee42cf92dd22654c1e1a78293040e4c1c7f2832125ce4af412f819525721c241af923b1f6e49ec9618fc32613495c7555307869e0a4c37d82f3223a0d7c83c91731efe4b0c783930580a243e40598195035e1c1c348803d089644ba981c0fb04e94b8e93f8690a5a700648cc4fdb8aca16526c6c19920e91ac69138f02821f154c1498207012a0194042810f01f603d407f81031c3a39bc7168dd525ee39fc19081991fb6488412f92e303c6000c91686b124de118c048410f810a043c70e86d3a58e1b4a6c5d2ab0da73b0413c91b7203505e61af903a821f154c1498207010a4b4c36992f726064c146c58d8d1cde38b41908f7725c63f6c12f8003021e09ec13e86b103c61c2c0488519241e1f048bb8178a60b09e498291b721614c1613c820701c249cc98287a9236e3d7a982d1b71f854c0e0508293040e066492e8e2d20f20c8412f8709242e0f2c3d48fb68da70a4c10391a10da639bc19081c501c249cc12f8df11c121c2c900873725c30bbc1a646d384f24b8436952f3853a18cc15e52e1840e03848db83e91ebd46860508293040e06540cd91a31cde4b84190825f0e121c2c90b873707964aec8d08e08a347468c1f48f7ea3470a4c103832104be1c2438592170e6e0f2c97991a306be4aec7be52f387d23ca2969c553010a4bcc9698e6f1baa49cc04c8e0900d6074c980c29d01b14b4e2a9820725a63c1c7bb927302163aac3d48e98a5f3447410392f59eee042c7be52f3810a154c97c92f525e54bfe2228690a5eb0a4c10392c725ea3c1a97ec32106914be697c85530526081c97e8e6f1baa0c8404c825f0e12485c1e58e09256301ac95852fd8aa60a4c103806925563c1c190825f0e12485c1e58eab0396036419887faa5f707140e18fe4a5f30a7404252f3a5e6375297bc1c5037a41e297ad25d06421ea412f8eab0e12485c1e552f3832a489c87c8e2d00a2065c6f852f181ae07d2972c63d091d4b5e31d8690a1c303fc15c4553a5ae393c2a98ee701ba00dc8629025010a436414a8321038a4b949718fdb0d621a94048807b084e0f541f390e125e2040c82e81e30a861232978d2d71c9e431486c85531dce03749728037204a4b8c352807b0d6202441f390e107aa109c04292ed81fe1234247863b23114b9681285531dce02140cc905d01fe0a7497282b8a5d7462424652e5a04a3b9c042819920ba0d7c86a52bb869e0d7c77d82ef24024aea2a9d2eb218a409486c92e5204a43142a9905d21b20a5497592d71c9e039419081bd1fb6078c97186a521aa021407a809325da01ec7b4877907aa150c030820504be438c916926f08ca4384977c63d0925154e97592d71c9e4314812855303523da401c90d925db042c9719190a5d7021407a9025032a154c82e8197245e3da22a9d2d71c9e021487190d5218a40941af92e921c203a486c9257211e081414a832104be1c2491d8552a5d303d493a4553a4ae423c01d807b0aa60f9c87052e7a5c61a9403c92e5800600147bb52e386420a5495b87050fb6003c12f52df8c1e1a423edc321038a05d22a9c3d506be438c31e87db0aa64a2296bc08525a63b9c8628279236e423a969d2c701094b46307917ca59b04cc08a82e6a597152423852c780d21f4a962c37707514b0e01b81990e0d0dc61b88748a56b15942f7523da47a078a875c0df0d4e1aac35986ef0122078428991808d8b08bc2c3865e824f1b1409346c9a4761b2490b90eb00f54a9e0cd810b006e037404552a58216049a949c1651ee5465607e9194a51b059c7b9528b8a92078a944d28522c703cc8b152858c6e1a4293fc0f7035e1114058526ba46a1f02361c7470d861a943ad926aa4db083c117526b80fa001c1de46c5a4221b12934c72f0cad49961b992dca4c70b3c199525b82ce3a62929cedd05ca3c0a919c4c525b948be02890f8a45312ec2cf92dca44305d492d825ea43b059c90e521fa47601f290ec1611e51486e1b983cca43339ac90ac2e51c7d484e0269198a2a34544384520d86d60efa8ffc447016547b63a2868ca3d715648b751e988f218fa8dfc37307d60ea28dac60b0d214676308917c8e471d2c36a8722a32716441d451918d8a049a8bbd1cb09fd45ce0de819700721c1a8afc2150cad43f623281e2a1d704a4265813ea06f07d47e6c1fd0a5606da3c1c10103ed1b86346874506b10de629481fa86ef0de41bb865e811749ac03c408581160bbc7e68085206d0fa607c827580964662070c19b229d021613a8fcd01c20fa487a90ef1de2419c1a9902d050242640428e590f06) (ReplayFast.packedGroup 6 0x43c877810f21ea154c23180850116093c84c910305ca426410a8ef1205a07147b9810b0336049c1e58fd303c203fc081906722021abc94541e1a05a426410a8ef11ee6066c24f90670d5e07840f1834f058618f42a491008d5f066c085803723ed127e1af81cb206d049e01b8126842b03d410a408ba05a43d40e28297251e3f4c0458ef1006e126c24f8f730d6e0bbc35746b7822248040a6906701ae032c94192c2893f01e435391f52549126e0ca819920ce03fc0b8408ba1ea0a5c81681c5251e3f4c24d849f01163dcc4a6833112960d0c357d29d0d27080c93d91fb046d022e14b81c5251e3f4c24d810b0072022a24fc34f06be419c383917300764a747b9449b81ea06540b89067032e48bc7b94465859a0b9a231c085021e39642a990f5205a03ec98192c71ee63bc4085803f03360a7436e80690da20f2c7e9919900320ed60e980d88717181c161427d820649f209ac3eb0799043e0428135207a043c0e0838b201506be14e82b882db15440fe410f821e04d4042855302da3b0401b903d035e093c80d904520760e2c80583b5019a040c231807b0d561bbc31982bb069e09f40f0446387ce410a1dad00b035e40ec822824f20363b0401b8293012a01941da807b0d4a1a9c35587470d661bbc13e809103c2078c231834f24ea410a1dac1af2076093c80d82e5201641147608037052602540328f3f033a0ed40f081e3069e0b0c31e854920850ed61ea86eb0dd21acc3a38091084e11849729042871740ec822834581fe11920d7cec1006e0a4c10383b500f2097c35282792416406c3a58343207606bc805870704fb06741c541af86be25320b6d03d01ea05b40e0900b04fa093c80d81af207509f60e0900b04fa1a9493d8079203600e492b81a91e7d09f6149820724161c143a5834504bd05b607a903d02da402c13e824f20364c1c81d427da0760a4c9478fa3040e09f424d86a50d56482c38286ef0e964a0412f449ba4f601e480d803907170b9479f427d81ea0a4c04a8065032a495c80d927b0d4a02d487c920b0e8e007c915859f04fa410c22392fe84fb116c919904082db40ec07a816d049e06bc80d416d86be03d481e8293251e3e8c0e5817103fa06a479f803900f21a94905874b05de14d40a94135821e154c042813501ea03fc08192f702da3c1c83c9139040e0a4c13c90b100ca0a9488e913b261e066413e827b006e37046df80950216464495b87470d2605dc22d836921d644cc03d85af07aa0f320b6d2f70526081c04a80650642097c384870b245a0ed491d920f0dde49bc127816d0fb6000c085807b0716126c172907521fa44a224dd05121fa42f21c5cf5321fa3e3a0b6c49b24b904d60878553010a04d4127816d037603040e292f7216244741af81af03fa3c1c2a18551006e44e41f382c300f61894357876b08e505b60878553026a093c042816d071642c489d911d1e0e119483c930f033200dc08583bb069e47e2232c35f077718cc161438b810a154c0878135049e05b41498207012a0194190825f0e121c2c91692712476483c377926f0d6e0eec232849b0fb6000c03d83d507160b9478190750122078c21384690a861234894449b89360b946c68f0289373b740cc905088cb49743ed8003021601ec74c8f5307aa02440f1842708d2150c2468f8e8777154c14982070642097c384921707961c2c39b8085021e04d4127816d07761194970920088cb093c7e182e51fc10eee1b881cb07720d7c7e6817087734c247814171839605c21d9cedd01c23d7a1b8ceab01c23ca20b6c16d2162447410ad25700a602cc2969245035f495c02980b30a5a0d7c96f82c282db0a4c103809500ca0c8412f87090e1648b491d9217241e1bbc39b926f079605b424f82150fb6000c085807b06e2014497e834f0716495c0d7930a87170f5482890bf03c6150c23292ef21790dc67a98f9103c2078c1a78465058618f47c74215832a495c82881971ebe0444028813282e30d7c0fa416d86423f0c7fb9257032a4b243ed8fb7000607840f1807b069e1194161863d1fe904d608785530526081c04a8065010a0ecc09a8371038a4bdc10a8f07006e01e435286a724161c1435991f50e96097c177816d02e209e490080910d2642c47bf842706d204a41c5912f00b60eac2c8913a842b07146e08dbf25ee0a4c103809500ca47947bf810b007201e435286a724161c1434991f50e9648ac12f85610cde0c8c0b681290936195c10a82fa86e302142a9810f07660a4c103809500ca0ee41da825f0d020c841918dbf1e0e00dc03c86a50d4e1aac90587470d6647d4377874b24560bbc33783711efe480483c81990122078c213854308c644e4248863d22750dc695b8370876b0a4c04a80650e1248b491d923f24de01e4040922b007a00dc1ea83b50b3e3c3490d8f0e877302142a9810f07660eec88e83bb093e41e41dc8135054a3e247bf894d217236a295ec60b0bdd42e6149820724f609dc352920b0e0a1d2c915825f0cde0c8c17d90b7a3a20d5a7c4c10b0072065c045449f813201ac0e5930087730d3c1dc849f1f123c1c96190789f130a4c103832125ce097c92e8709247601e401b8f891e05127e1a783bb20f245cc9828f7e87770a4c103809500ca0c84973825f032a1c249169257247648fc937927b00f20204915803d07aa)))) (q (q (ReplayFast.packedGroup 6 0x1a43e9925d0dd502be03f8215015e06bc0b4900a835f02bc042807f011606bc10a425f8ae64b6a0d7c1af076a074c0d783b525ee0a4c10383690642097c3858737076605741a480cb01ae0b043198ff686930d3c1a443b98b6a197a1dad2f7076a04440a682ef0d7605a483c43b586d24bdc0b483b3840e0a4c190825f0e161cdc1d98fb686d341e40ae8fe4835f059c0b48f5282f30c8493c825e815f085403f8085015e059c79f8179035e072c0b08fa2835f40ec07f81f503520b941b440af810a01fc0458215035e02ba1bfc5750cbd06be1bf81ae87670bcc1a641af81fe06ba1bfc293040e0d7c1bf911c86e302640db40af86e2081c88e83b9040e0a4c1b8911d0642097c385920f038a0ed407f80af093e035c0e583b32592495a24fc371223a02bc10380ff03ea065497a40af840e0a4c190825f0e161cdc0e2834f068e0bbc95c8f7d03960534085801b015d0ed60ac8f7c86e303fc10383b506e23dfc0ac849f1fc90dc607f8161093e0dc21dac35f053a49621d9c293040e0c840e2825f0e121c2c91f920f0766073404c81f501b201ac96443b382b20bcc7af824f0e950e2e0b38f7e842b022c103807f010a049c10a8e1d1c5a07847358e1d1cde0ecc14981bd040e0c841c5825f1c121c2c39b85530526044431d806b020602641da463b81ae4b840a643b39cfe0ecc73745539baa09e490a43b3837a081c03280e108b639e41c58e090222074c1d8c4c5029d0e2e10382930642097c3858737021a0bcc7bb81d71df507860f086dc842b021404593030da6081c8db80690fa6497410a4127810a03fc0458293040e049c1f48e1d039a0e2c0fa81a91baa09e490c438b9cde0dfe19087332575049e042808b024e39ac042808b024e40ec042808b024e0d443584127824e362c70e4369a03609e4760412786be03fc1038127039a07d40ca86dc824f46dc9558127032a085610a8f0704f242c210acf770766042c13c8e98824f03fc1af81f501ae0ae2045c07f0116393c093816920b908161bf837d0cbd049e09390d4835b1d6c1de412780fe022c72781671ed2479477382790ef1043e04a8295240d022e04293030115038604a82950642490a05ec5290899022e04291b7211e08148128f690216022c82e81971eee4362045c085236e423c7b49025040a4aac77380e121b101fe04285530116036c05e807f021e396407280e901ba419c8808ef1205a049c84c925700a647fc35b4127849e080c87a81ad1fa6049c87741ad85e60f2c36a8236821f01fc0458085021e419c06f92c71de1043e04580db00fe4aac77880e3220202341fd9102818b11140d680b080ff022c05d80db0aa6021406280e501d2037403f900b20863b040878f3f02e301448ff92e2821f043c127901b042a40ea087d03d021e3e8c81d812783960d7c31d410f85e604243a586d5027901fe04580c501ba039405e80db0aa6021403f8ed3021e3c1c103832104be1c2490b923f07963aac90082ef0e96093c929410f9d32042c783820706423ddc12f81950e12485c1e5837102e20ee203fc08b018a03942a9808500fe049c12791e5021d049e03f808b018a03948f2907906420e2a087d051042a41d205cc377074901fe04580c501ca154c10380b9017602f40328085021e41e47a98321021600e412f92210e12065491d923f0d2e495c1b49051049e01fc91583d50762167c1e6907c821f03142a98207011602ec05e80db010a043c1278127223a3df485683210216495c0ca9220824f049c0858705042a42c2382c2070642097c384921707963ddc0ca925702e23f0a093c2151ebd043e04580c5017202f42a98085021e3df40858039223a081c032832104be1c2491d923f0d2e01fc915836907aa0ec42cf83cd2245043e06d80bd01d2043c1af8127039618ee0fe91890c760b0a357c20706421c5c12f82ef22a1049e06d80bd01d2043c05c8127021600e4357835f25d244ea35bc1ad0d211abe10380650642097c384923b242e48fc34b807f079648ac1b483d50762167c1e68fee824f3dfc0938f28821f081c89c8f8f0642042c12f8f770e12065490b83cb1fea05c489440c5811602140628e1d01b64b1c76080e3208602341fd9044818b022c04280c5021e1abc9818dd501be38b2357c10f018a154c04580bd01b602149638e2d01da39fc1038e6f0642097c38587370d6e04443578efb069e49d474046af85de4b3a1c5c3311295043e06280850aa6022c05e80db021e0e2c1f48e6a871702f406d930306be39bc6ea86b70642038c0e58e7f03fa0cc48c4838b131d043e09180a10352468c3578e6a818b154c103808b017a036c04280c50dba043c96386eb8dd6042c7bb8f0701be41e2375cf5301be3a62087c553010a022c06d80bd018a043c97c46b1a23a081c1dc410f8aa6081c042808b01b602f406286dd06be1ac4955810f03963f3236ece6f229e37c2358c0bd01b61adc955808d0d62038c36e913907f644ea36ec20724e60dc2358cf0724e63aaa087c0db011a0d7c10380bd021e1abc0fa81f901c2038c06b913909060b02062c0c524ba4b1c0f040c5832a468435786b11e06031473546b18d621ada357c20702e21adc9558f070d5e3aaa35bc2071cde3824357c32107961cf412f4463a2a2097a0f0cdf1032e38b2093c2f30e45043e8d18df08117) (ReplayFast.packedGroup 6 0x14cc41788fd04ba3d1a47fc3191f32448c34885f101a2031c04f8019013a00a403a86070c1608bc15e853310e223ec466866b11fd3d1e04e9075227606640cd8f46a27741d404c809d1d1a065c7644ed98132027476b8199209523fe04c9139105e23fc42880a70556088c76c513986721a04330851324a144ce04c809d013605bc05390d91d6e09bc75a507982de41e2394c0a704463ac2192c3250e521f2433a5045a08a20e2891c0990136448c897c52b03e206d2821c09f003202740149042a247440c26f911d89ce2032881c80309da237a828c09f013a17e430190509e4b425c7de82f3210d3c7e20784fe9e2f3c9478f83211e2d40ee33891cc9f3342e44478f99220620f40b789032076148c880503b911e42e47cc9103107a05bc481903b11ea239c267881aa1eb009c00c81329fa709742078fd321e9440e881852b22013f4e7e982f32189440e04c809b036a07c4880c81b1226138447350fd8ab6097420785dea1b3026404e809b1d62404c13990149f333e6441e887d01a200a412190d8a1d71a3c0da50d990c6031c00c90eb23324362875d0fd01363e5c87550fd813e026400c809d0052026c172822f036e01d42968527124e235c481825d081e40b2875c09f00320274014809b220243aa7ccc09f00320274014809b1f3243f4880c22f00ea249c12e902aa1fb3e640688029048643ae43180c70032026c8cc901721b3027c04e809b0446247403a892704ba3854127901e9f3321f406880c7013e006404e802901363e6412188631f2e088c48e80752332249c85e90bf84ba407a7cbd01105e63e5a85ec2f31bee093c7cb4f9981a200a4121819510fa026404d82e51f320d7c856d0ad05e63c5c7ca819d1d3d3e6643180c70032466440d80cf01360d940fb853511ea04ec7cc8df704a23e7285cc0cf004e0532858c5c70ced16ae2d5865ea15b026404d8ffd1e660674759508f8f7e1a7c3134d9d8d02027404d83291b3a49aa841c5f904ba0ca42ee872b8f3e1caa3d8c7b10f7d41f63df87910af141e611a9026a0eb026404e809b1d6a3ffc0ce8f34a0cf1e7c2ee48378a1a208433586610d020ce441b883b0bfe494282ec7c70ce91f4e2df87d2906f0ce434086190c2e20dc41c855f0bf20974360c6c10bb93f0e34083391f85414646a807511a541160b788fca08701d42f7822f0cb60baa7f7c5f90bfe24927a6c55b0af53ce63408fc29d9b026404d8f391fde3d340cd8ecca0831c9c38f4f399e72401281bd0371065409604f809d0bf2180c8128878a07b124c229503b813e026c251850aa06f137c415502580ea21da80dc8e309be2432761c19d032e3b0a805c78d0f12193c2bd4f399e72067475d4fef832e06647494fe5853e0844122471381fe0824389829b045e0af430682cd0d220ba418581ab232d3f8614d8fb69f9b2c64580839115dd3f0e2fc825d0f8248d41924217842e086432f4fb7841209127d1c103092104d61b981349f2303fc1af82b89f1303fc0e680d89eff0a647bec20b04c93dde01781329ee717ec6df4f698ab645ba7afc5811ea745b433a4f3f8ab6104a794c05b25893c3e21584291d293c3619e82ad2301154e2a985dc9e0f18a477ec69f0f9906be0d783bc9df7058474142ff820203cc74d42f785ee193417f4edd88560242769c40f1d8105d60e1810d02e93a061f3807a9cf3149c0db412987ca12dc094807a9cdf04240868e848253491c0944e6b888e1cca72cc11f0d411d5603187549c3b016c0194dc18ada197a161c0f501650aee16180cd057536fe2ac857a9b531ddc3c54d8d8ab21a6a6c5c5c70cf11f6e089818a8fa70e742ca47798c0e1a423b3c78f0f450eb6306863e87470e8c00f83ac8e931efc39ec69f0c591cce07b80b28e47196c2cd4717830e498a385c5c90b291c2616782ea8e0f17e4382c7c10f2e178237ac4830aa91bae3df879f0bbd1b9637387d68dbb1d343b346d38ad2159c01946c18f2e1f0235dc5230d211ade29491b488c7144423146b18c3603620f7d25506b107ae0f781eb01b11abe91a86e48c77143434845b5859e0cb22a9c7c90f45127e24480d88937156c2ef446389321412230c09901e603621dac52d237a036404c81b487671494285438b8b4a1e743a4436980aa02c21a4c3210699037607480dd01ce3bf210ac29106a60d1a0f0c29106a61b0439c834683bb14ac0dc41afa53201ea0bcc3df07ca443a0b8c5070d51049e07d80bb809e463a057c1cf0299022e1a981c10e0d02160e382f3027901fe11782d105d101d630492b4806f021403f8075218a022c72c803702d2419a01bd0ef0116396405d80af006e093c94e40af81ba479477840378176022c72c902d23ca3bc401b81271fa6480424d90f505de0a5c1729099040608dc05786f523de1acc356809100fa109c1ea846125da4402093c08b02c2396205dc08b251a3962045c08b20ce4c0c94940af8126019414b81c523e1022e07d8069233600640e6930080eb01fc04580af01b602ec03a80e501d2037409390831da605c40b38f52824f049c76091e502ce3cfa093c293040e049c8f281611d56480478382ef0642118a093d21d24b60a4c357838a817702bc042812701763874805806901be1f4c76040bb824e02bc045807f010a06bc05d8293040e4c0c71681dd02f239ba0d7c20703c2)) (q (ReplayFast.packedGroup 6 0x19ac19c86610d02207c04f809d106a20ac4178839093217bc2ab9178903f0b1c19c86810132026c42e88d5208a207a42ec66b0cc2034404f8099013a00a404d80750bde155c2b5824b006e217430280a70f7245e475c878f09fa236c47d83950af1217682888cb22f21264466440b8a1a1a3c163866b06721984340809f013a20cc46f840b0a4a23e424c816f10b2243403a85ef120e155c301917890b30b1c19c85f911fd102e047883311a2029c46f809f013200ac00c809d01363bb475c825d081601d4483885187560e54780484f8e52447446f484b881e43ba423c60d0d2120d604f809d0bf2180c41c8075106921062a184df220520de302905090470d8405382a5050d207e0538eb88fcb0974879473d8c1e23f2303c45508a611dc1d445479e8e3b341908606811f0c647cc808f014b219405285470e53026404d912e814b02942a3c88909be220a192c66b0ce90296411866b21ea220c05285331109029605286910a522204053809f0132410c3fd888b024a103c74c40a58a2a19fc1a085f120e9028e7a181991d11023e18c8f992172448c04780a5064a028c40f8f35103e00641af919b0a8e05bc42885231096137c42a40a3813e027403a80d10052090c06780c70132028c17287e50e520d7c0fb85470a4614a42058917106e029c39e8dcd04a23b8241bc09f013a20847e9882e8e533d1c41b40a38e5203440148243018e006404e809b2026421c420909304a238d484d919b0112172405148418136027480980d10052090c7c88ec88e5303440148243018e027439487e51082391412990c725e64302420c0d101320274127885d1bfe37347c88e571c460bcc0cc88208fcb031c969472981a2031c04c8019013a026c75a901f0502093c81490311c2a0af42e48088864b029404790b906323e6489187290fca00a400c822f067202741928223212d0c9643b866b058e0c923f2c029003208bc0688243018e027404d87e5044620d443b9199108223ec0b790bd203d210606780c70a4643d40fb8f468fcb03440148243018e006404e809b20263c9484d882125e63b648cd87e48e5300a400c822f01a2090c19c8681019e031c04e881f1082216416386030e520ca40b78f2510a2148c29281f7108d1ca6286866124d5029604790b906323e6489180d10052090c063809f0132006404e825d014a3e443948075045e4bcc42783211e1209e4859484f8052006411780d10486026404d884f108221dc111901c909f1fcc13c8f97202d1fce74f8eb305e63aea394c8791072102c87a86078132026c8568ecc814b023c18c8f99224602941b2440ba08a148c80d40a584ba1a3c06780c701320294190840d1db60b9482190450a4607da052c68f019e031c04c809b1d6e43641729043107220540fb852911c6235409280a71d09023e85c83191f32448c19c8681013e006404e8029011e0d7c8cd80a50a8e097475b840b21b1151e06880290486027404d8f9b203e40a48158e1505e61ca2052c01923360d7c89180d10052090c04e80a50a8e181c3f287f310ba391412990c08fe7207c3f9816f10a214c442784cf10952176127824d1ca91f9606880290486027484390931e4a38d4394c2511081181e2a386910032466c1af80d10052090c04c809d05ca08bc960858f0c1a181c3948ef3013a026c0cd80a71e2e3d8c17988688e7b026404e8eeb03363db2394c09d103e20ec15590ec8c0f026404e8f7121ce430c7778e570336094440f454786be0ce4340809f0132006404e802904ba0c842068edb081708bc03a8879107219ac205440d84f209bc77b440b8d2217c404f8019013a00a411792c100ea23542909074814b033c06381f6811f42e418c8f992246234c3038729011e0b947a39036811f181c3948f2f205a023c7f78f3506721a0404e8821103e20cc41d866b055619d483a90610f9a151c39e40a3813a424c76c881f055620ea047d02d0c0e3cbc39480d10052090c04f8099011e0274348860f0c1a21747ff884721263b6484c8ed7210e412c7de828f10421f9440f88270816103405180a5037e04341198694a05b181c39480d10052090c063809d057a1a44306860f1ffe211c764cf251db22082423c099013a088c40f88550fe6211c0ec80a71d913ffe41a8f35a1ea3d1a797c0d1018e3cba394c0d1018e1ca4797c779057a0d92394c25d0e52217248bc82702de233242ec09f01364114285865d21ea0baa394c09f00320274014822f00ea406a303c0c7013e006404e802901363cd412e86071d6e436411782e500ea466440a8839121a07647ca8f2f02b2383a303c0d1018e026400c802901360af4348860f0c0e183446a883910ba08bc39489169e6b03440148243018e027c04c809d01363ad47cd901f205a3cd4809828120520af496b86912056183c81782f3085621a279ac09d01363ffc1728f471e6a055c3f74eb78132026c13c826f1d6d3b6e76d8273213d23fe12e8d9c91fb027c04c847d08a5234e85c83191f32448c19c86810d2217c487a88fd11fe3d1c28a825d11a621e4899c66b20eb198492848d382de0344063809f0032027401480750c0e182c11782bd22664364423822311a523fe2f880d10052090c410866b11fe20e43059139104d23fe06880c7013e02741b28fd3057a183c41348fd86323e6489190f511fe) (q (ReplayFast.packedGroup 6 0xc540fe8d4b1c0e37e41ed854919be3914777c5c50809352e775886b01a6032403481fd1dde202c2a48e27062a2fdc47085c51a953bbe06980c903fa3bac435845f01aa01bc034867b02b6057c6ef82e51c3e238412684050b9a0b047124eeb90d6117c06980c900de01b4035806903fa238420285cd1dd63bbc6fe815f1c413bbe036806b02c205a47d44eeb8192035416080d303fa01b43fe880b102e152415790549dc30abc1ae4ed9897a3eea76bc06f00da01a47268ecda11a094c8664e5780de01b403483db07ce3932435c0d31d6e03240fe86770cf6035476687fd0fe221ac72b91c70b9617141608817101e204415786630bf618b43d6878d1ee6093c405806d20aa369c2a2833d0f1121ae3f887fd101619dc06a806d00d2200443584dd1ca21ffc13e91c71c8e0abc40b486b862a21aa766c0d31d6e03240fe867b00da01ac7118ecd02c2059c0b48f191f520b941278fa69d9b0354036806b00d23b340af81651bfa382c6ed82e51bf60934706827d1c013b3606a806d00d601a47108e2f1bf2056c6ef82e51c3e0934718827d1c493b266f0815b1bf53aee12881671eb93ae6700815b1bcd3ade18c867a9d5b01b403580691d5a37f40b38f1c9d5b01b4034816102b6378a719c06d00d601a471981611f753a9e7538ead11d213ac45d4ead89aa136445f4ea790161ffc268880490d721ac2e288e191c2395e405880109ba1ffa470c8e109ca138445f48e191ba13ac45b486b97ee388c72284e111c208d44354e4590e608d44844e2390a613844244e1590e6242411a885297ef1fc45fb87f49bff057c7014d9d8192124c307848c8fbb0324249848d0c7a1f749424d4f849a399a6a5c0691c6134fe0ae81631e59337e45f87ff03be22425fbc235102123ee47d8e309727149c348492980da01a472490c904a64222490c251049e4272391c72305cd2476037806d122f158c2dd430f80da01ac187421583820852489c28f22210d668e88358921b196432e821a920f09b447fc2d5065d1d7e1b583d907791d3e238921f0ed102a622c842901520e5c3a7875e91fb16cc7db48fba0e2094482f48f986ea1072478c5070d41239e109824291c7070c086814491ab1294469c3830cbd2346149823c9193071c0a2488981e2022243bc53510ed22062f48383083d21de33488770a6634fa43cc7bf0f3e15fa43bc6690c92192c326866b0cce21dc6298d4b11e223bc5c986610a6e188430e80d910f22fdc16a88810659220e3cf877e9103099c016823f029e0c4243ccd4f066e45ec66f8d4f210605ac0b791c1151d21de5c98d4b0a6e188447888ef01b207cc926487580da091401480d890e31f1c3c6857890db145433f82c702de4712434c55b0abe33e2432c62f0ced213e300884e90c74b74201485d8096478242cc39310a3156c2bc484f872215e221bc663086e46a43c482810f5a18b23b0c3410ec120e620c8454906b158c42744338ab218042bc843310671d8c3c947618c0a029c21bc7bf0ec210da410c55f0afd20561cc839f00651f9602a80b68fa71e543818254881715ec1c7c78f0f5d029611a90d6811f023c40a80a5111d023e047867b071e1ca4410840b011e20f43e987e50a66240a3f2c50b125217fc19c8729107a0b1c0b785150d6e23fc49347d38132026c46b80a70a66240c0b78eb8871f102c40a8339122620841638681011e239c3328517071e20d43f289290bfe1efc3cf8839124e097442589210bba155c2ad891d0c2224a448980c710661f4c249484f8b7e1652419c09f013202742288833073a11bc464484b8cde157c8bc4839813e027430585ef0aae15ac8bc866f12411f96205881511ce0e3c48985171042027c04c860f1072114c292852d120620f40b788590fc920e6473847909ba232241ac09f0136125424c83b312050e3e1c780c70922023c31a83608fcb185c493438f811e102c40a838f1226027c04e8835125220e403a85c90fca249a41cc86311ae239c0158019005224741d5822f072a088c855483591ae239c04f802b003202742368833124e01d448e83ab072a4482419c25d21e10e3e46b88e71226031c0158019071e2322417c2230b0120b62fb90fc905708d41c548278ab2198c8bc482390463ab42148ea6904710ac2168fec871f12341d28469071e4482410c40b10fa2056047867a88172104427840b104221d440a853310e12056436851f204a0ce4330868102de1cf624c86078f82472c280450b8a521cf2205c841011e213c411840b0a16237c30385151029181e12e85f9058e0ce44138d9c8a1709742fc82c7067202640138019013a147c6ce8eed033604cc7b7440b9082023c427840b1046142c4868607236a2342303c8df013e02744868075120e02640158019084e029c428450b9082023c427840b1046026404d850b11c6181c46580a71d72209e0b788158a66236a285c50b09ce205240fc4770aa9142e420808f109e102c411851f0cd60ce433086810c0e142c2f892508a17027c04e809b0bde1964285881e8c0f027c04e8075013200ac00c8606904720cc411882a8c0f182c30348238a6a1334416440b811e2104427809f013a102c2918529106a0974411882f1096209a411c2c70cc209742fc850d06721a043468d9d0e2a208c48b48359082023c427840b0a52148c286868f058e) (ReplayFast.packedGroup 6 0x78c83581231dde01bc0358fb500da416c06a80c905720c4c3fa82f320ed078e02080df00be01bc091806d20b6094477787f080bf037c037806b00be0e2411981e3037e0f9c7f841e381be01040b180e5007201bc036806b03c643747f8911302124b5412886a51e4e48442a18f830fa1078e06f804102c6039401c83d500de01b41f18dc703c61bb491d80791c0e111496a90db1da2437a222c06f221e3b4488a423384660e2402f80df008201bc036806b21ba3fc40848445069e37c492f444581aa032415c438980be0104064806f002e06540ce823321f23c42119c3e701bd0246292845280bf017c0df806b00de06f47d080df0082058c0918091230e15346f98f6f03721fb2048c06b00de0f54064848d1b3a124c7f98eeb2509017e06f804102c600e41ea80d3019201bc0108913091a124c21384450d92386c2968525087e063475f87e71052388c1c4805f0d6a0244789863d1df2094440e405f82c6039401c806f00d6017c91d807925aa08cc7f9863d1fb108ce90b81090fb208cc34b4e2380de01ac7858fe90122042435a912d242e021270dc42700de4a1496b816300723c4c88a809124ce4b52364c0c907aa367497f848c888b03241ea8493091a037c037804100da1b247728445250a437a364c06b00de01b47e5810901921234213816301ca00e40ce80910d921ad2703ce2300de3b5c6f5c24f2145244e06f80411c0e1bb470d8deb2476058c072803900de01b403589131f960424364491382c64b5448980d5019201bc23e84431e2d386e06f804102c6048c0ee8df30fd9381e2a180df0082058c07281e31be701bc02080df1bd606741ea9187074e0f947854deb832a032400b90f881bf01046f58df28123067406f80909be701a403783d501a6032401280171f16137425b8e71074a3fb47038df30a5207da703c06900de01ac703815b01a600847cc88051016386c298818c9fdb0f547c58025002e01bc03484b71ce20e942968df29f3301a4037806b1c0e056c71581970fd93e2e034806f00d6381c0ad88009bd701a403783d51f0637ac73d83e11ce2374c6f94deb808201a4037806b1c0e3e0c2a88e2b02ae37aa7c1c4d109ae3dd643589108c7318e48c64f6f888e244a7b3c2f30f953c9e0ae923d00f13a9e2c8822e9c8b09748a9463787be0f9c892444187ca4502020c63707be010431b806f00d611046f783e7224a3fc417281611c8a42ea73ec2932455110631b83e507ee15341ea806f1cfa450434883a7819211041d3848e8d27093c3494e7d87ee1534942863707ca0fdc2a683d501aa03240378e7d1d4e3c5e15e81789d4f01bc064848f01aa008c348860b088e099c785827321ed39f606483d51e2e123a734c85f055a210a711c2a504a23b5a31bc04107aa01bc03486371cd239ec1f08e231ce139a603483d507b60f6473a8e23804a005c7114dd3804a005c29483a48c6f0fdc037806b00d2154431b8e691c06389c29a8fec8c6f0fdc31b80c907aa123c6e983d50192123c1d391869ba7374c03780691cef39f41ec8e769ba715349424913802e1cca31bc3f700823c5c172847d0aa2153431b918700d201bc06a80c90046182c22382bd04ce374c7538e608c6f0f5406a80c900da01ac03483d91c9638147148e3b1cee080c0df86910c6e18442238e730ba60af46e8809708ba167c72f80df049a244a78bc441230e0fda753c273050238d273fc0d501920b026ebce7f085a375a72bc18711fd18de06486370876123a711c3a9074a18447b74df3804a005c1d492bf07490fde6e3886b07ed37c617991349bdf01bc0368e5721b937b61f390ba9b8b0f9c8a44041808201bc0348def1b8a0f9c7c54dc580d201bc0208def00d63c9c1ea8f171bda05841f28f831b8a20146f5c4cb10013716034806f1bde01ac79381610aa23d442a68025002e14c41d28deb08863cf40d88dc51d2d37b66e380411e2e01a40378def00da3d9c1ea80c9092618f46f68f7480830f7c0204ded84a2214a6f5c0d3019200840c681dd250a48c26e2c1990fd901060348ea71b8a21ac33b83db07b237ac6f980411bd937166e38ea700d20f6c1ec8df31bea37b46f5804107ef202c2778910808301a41ea805f004a005c2988f9907ee3b4471183a51bbe37c46f084270886371404b845d1b8601046ee4ea787aa3a9c034806b1bb63e647f68dde9bd701a40368de3052e37aa7f6c15f097a20127ccc55107b637ca7cbc757244646bc9128009027d371e2a18dc69f23156c2fa857a9ee3158c2cb4041808241b2729c659098d353e6a78e529edf008400b917d02653d8e049906c9e6b4a142494f2f8ab215e2792c297251d3c5e0378f8c9e130f7c8934ed1804a005c8c94ebf9d7e40240cd8ed09d7f06740cb8ebe9ddf01bc0358fb502b23d42775c5251b89391612787f09b8f21ac27484eb10310e9e01280170c1e18341d34dc581a600848be818c905f20bc6ef8dc303323772417c82f1b8e066c707482f833a065c6e241398c0620ba09bc139026e1a52711c025002e16341d44d4b862e19e266fc3190cf121ae4358e230fe121ae75b8eeb19be094443583e71dee117c03780691a9639140b087ff1dde2fda77bc315061d391606980c903fa03540358fad0582471c4704d4b8a9205a44054cdf9dd621ac22f80d3019201bc03580690cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xcb28b6c78922a31cfc1ae514f8bfe361a89dc5170a1e347a682c5ff0c0a34126bec5ff0c0635f289cd1390a26143c67b51399ab61464676456f8ade197a89ad1351ab6145455051358a1e146c54c512f8f924272896c69506592946527850f14a144961c390f6a247088c821511d98ca146c52d5113a22629f428c8aa0a227148428d8cf6a2231484513510f8552460268ecd1d0a26335a881cd251be62c5a87ecb810a1e2e0a87cd0f90a1e145454150f99a32146c540469d8d3a19d287bc5f51ea62142879c6030f1143c624c84971a812a4e28f8a92a1bf144428e8ce4a1b3144428b8d569527144428b8a92a19b1e3c3a043a980b60ea2860c16b04b60cca3d3c22322dd1d8e26f8ca4886b144428e851719c50a0e1ca851d0f461e9c3c787631b3a0a0c21a50bd8a3a1efa85dc7770f8942ce2ac866722dd42b614e863ea1571d1493050a58b8219e2419c4351066104a84ec6670ce9426602980b6a1270e542fb86650fae1ee449187630f1e10d413c8d9c91a70e04469508d8cf217042e68cba9a87133426f8d4299f7180c3028cfaa107166c2cb85c9074929de53b908314e2146454150838a3614846694a778a3a145c28f8a76a0ef2a2c2908cdca0e717dc2fa8cfea0db03dc058443388d210ca830c395074d3e862fb8fa0a0a30dec20f504b87fa013c2025045808222fa821c67d0ab617d4818d1a70af540be33e855b0bea21e2816c1db03ae27e2785cf0b14a5250e0ed8942a0571e8c3c78850918f0104463489180822242812c72d0651407e07e8088a03b11ec06c501b894a00ca24dc5f50935405e3cb87aa87070e0c2125009897238fe3b987928dd70a8480446458dd6190c32285df11061412375c7c10dd6472c71f501382de118a804c26d006210927ffc4df09c632d27f8c4df09c632da7f6c39d10693fa61858fcb839e04640c64fc18202124a46ac8d508491b961c384b883431b940d04fbb8ab217ec83e4fb58f421eb43134fa18abe1baa772c4e11dc93e6626984e9190d3e2e8cf865e9f07129c32f435ba3da0d6a7b7c55f24d13cfe3d287a30bbd3cd61ce859a9e4f11e42e4839d08011bae33e86ea9e2f1d9c2bd4f118be63602785c1d9134122de02088b69e13198c4914ef989ba13246104eef83b631ca775c4dd09be13246514ee589ba13244d74edb89a6273a491c67d0bea156c37549199b0e17ec6bf4915922a17cc2fa8918922b24542fd89228e0b19f4382474f81d21d3a3b0c5210ec1043e0e2810e81c30714070412b808a04aa054c36d015110362068eda88670e442194ed18672420a1a4c295069136762fa8d9c8d930cec364444187be110242cc5f510b120e629288389d9b040c93b4ea98c1e47a23f1c0eb0fc51f7e0b187de8de7016c3794ea78bea3cfa410c5f3104102be08c80ae8fb3018c3ec47d581f61f523eec1d10fb92226024888882e307440b84e6380a249fa37bc5eb0ded1b3e14f86ce9c7f194c2824e239c4638fc12890a49c4709341278e629c370a941b24e078412090a6f9c2230c0636fa35ec29b0491095e111860304ae36fc3c686fe825712dc09541af8d7a000400681ae9be300bc1d44def8412091a6f6c5fb0af137ae2b286090b2d374e167832e87830dac1e04dc781ee02d26e2c2a10bda188a468c20711a1201e28888069b3b0e5479f4a7594ea36742fe85fb19f5367653a8d7d0c02341253ac5f30bee17d467e48078a3e147453a48039036200c26688069227274428a893691e3281c4e5839513b521c607d82c0905334dc1ca8d02903b17ec2c087e7871e18a23eec12111e11f461018297046d1d3602591968de71644378c20b045d1b760e887da8d9314548ee46b58ade00ca34bc5af07991a5610886f28c7b3b341288dea8c7318e462184cd18c918e626484d318990e5e14d824481c7015487c404387c210c402180e308b60dac31c875f0ea6488c3a68769072e1384238463987c210c402180e3099e13541cb86dd08e118de049810d03861a52222c4cf09aa136c696443fa3c2007c8d243f78c0215e21d3c6670ab221c433a40c5818a237426988d8818b137c26688e880bf202c26f886b1031010602f804107be01ac03483d507b60f647058e05074e03141fb43898a5a06e21bcc2531f7508ce3089166845306fc075875483c712b432f40df8a6a2012020c04100be056c25e88051002137429a880a818b374c348405f81be01bc062805f07aa18dc78485510fb9031602f80df07aa01bc012801704660de406283e7222610fc88a40c587aa0de402f804101be00e40378025002e11140ac863903c603146f7825125aa1a9c3788ed11bda080c1d485770451078e03783d50192078c6e2838925d518e6222810902b201bc036863921be4b543529211010a44da31cc3d500de18e47688ded05020f9c7884639804a005c21fc3a5074e032421f91891e69111603783d500d6005c01183e71fe23fcc0628ea905023a9c7e040c58192005c062928886f3017c06f806f088a0de2246c2ad067a0d72222c55107aa36741ea80d301921a448c4848d0a5a07da119c23301aa18e41c4c3d500de37141d38440846701bc1ea823307124bb46e2438986be035413e83d500de009400b83a506f30f9c1f2913e84670d7c34880d3019214b41bc41e39b8a110c220405f81be0104037805f20e6) (ReplayFast.packedGroup 6 0xe5419e843691cf0a8c4735271830e374a937c4d1190e13544d6407780ee494e0c391c2a3db4aac64c84cf1365477623692c280ef467403b519389d63252372c51109320bac2cd81230dc901de03b82cf065e211c0d382eb04563ffe2da82a104cd1df6346871525d20a12382d1cb24e101de6828435059e01dc38291c302d616d412d86950542099c01882190c46197c8c984bf092a16ec2df91dd0a021df47ff8d28a3bb346427389eca2e319848aac33d251936c6273899e969712948bf47c389ce27fa382c077059e341438291c302d616d412d82a104ce086410582eb03460d94152865f092a137c97087c30efe1df434f86291a711df63be877f0f921e7c33a86490bb91c1603b86611a0a10d43828db109be491466c8b4b189136c626f8d3896970ab423692b68e0b2d2c33e80770cc2341421a87051b6230c419e87890e7e1eb458092610a9245526d8d2e71b6245ae27689989b6311b433e8661256d2d2e03b8705166b13b44ed470589be01de03b8705238647b40b585b51aea356c67b926f04b61dfc3cf91708e0b01dc926843516961c14694866524a619da382d24d1a0a10d459a8b311a32338c6ac8c570556199419e868d0e2a16d412d828725b610ac3824b4ba49a341421a8d2d18ca199419e87c123964ae49374b35a49a0b3c95291ff1a0a10d421082bb166a2d2c46e8cd318864774973840f067a197c6d8849522f52d2e682866509322d2c61a833d18771f048e592791ba52d2e2078d05166a0aec93f8c3b16960f54235848b222d30ee24c8665067a45ea5a5d19118492cd69698d2a80ef01dc59a8d1f13e713844f94b3580ee2cd48f689f709c2348a59ac67d00ee341421a82bb166a2d2c6688b1513a230ec6204b4b9a0a10d433292d70cca10d46828b3508da138496d899c966b2cd43328d2080ef10d403b8b4b23da45aa949c4e11a7545ae69d84e1142531be974916a969719fc68282bb0bc22d2c66c8b1d13b2312461dd2e708da077c8558d9f1b1e36ca5a5c67f1a0a19945a5846d13932c3461d90ab13912d2e332867f1a0a138496d89a48bc334e46378a111696199485540779a0a01dc8e1816b0b6a096c8f692930bc2499e66e84e1139917868f685b504b6470c0b582cf254a47fc23685e111ca2c848ee82ab0cbe12548b2862b0d3e1dfa2f0c40f24ce1dfc3cf85e0a527342420785e11a7a220c93351eda56a337a6c7c101092101de94991ed086a01dc33f8d05084226fc4cc82bb25ce103c2368db125b501de94991ed0cfe0b3c952843500ee313466e82ad081e31346828b2105764b1c85540779a0a10d421082bb23224b9c24591e125aa31d4580807708de363c97252e7855a0aac56d529389c247b421a929325ce2732974c25b0b694b9e4d4846d0cca19fc68292daa52710d4210919105761994682848b25ce4a4c4cb52e789ba4b541568994a233103c88c52e58cfe0aac96a90ab183a01dc2378e64a5ab103c2369116a3db19fc682843525aa336c62591590842103c4ed82bb163e077c15492611b6247b296ac67f1a0a4b9468492d518e54b968c884e109ba26ea971c5bd0ced4b8627689d09dfb3bf431652db855a4ada96bcb05138242ac6194b35966a27d48558c5aa5ab199496452d38cca33d463192c9867a1f048e592b924cd4b1e2108db0a1570cf40ef90ab0d194b0e155862ca5830aac31452bb894a197a95cc16b1ba54ade19e8748a56b0b3c18c82e705d20cbc2c781a70d21494e2e38c61067a494a949c33d25254aae26584e513c1134626884eb139d4a96098822d05d511a6236846919254a762078502a52719f4946c7890f5a4a222cac8150b294a261568628a5070e7c2cc52818eee1eaa929d25319e635cc59e82ab0b961d242358cb4a4ff0ab41558ae08e171834385527d8546090a93dc5630b3149e60b58500a4eb18342ce525f83be0d7221ac43524bd49ce156835ca4e312643e1526f99ee48846ad91651ae949ae0d981b701e602ca933c49922c9498e00e80310749493633f867d1aad191692f924519a63464694924d081e191292fd25f0a32143c668525f99a6144c68c525b8ac6197a92ccc750a32322a929c5f90c0a33ca926ccd30bee34a28eec5690ace4772921d24323f1491e26f84e309ce26ca2a9c5530ce9491633f867d1a3d490e27084e5197148f61558748a4630aac142522f974a13745b9522d8a2e14446ad521fa43e310a915c2a906ad48866ad84991a59487e2748c1ea42b2e0c2718b6aa3f7145c2888c56a3f328044de84dd13b940f615687489f33026404f80c720791ffe02087fe9dd747ec7758f9923f1464e01684ad2325481e011821b04c203628fdd215240e47ea90cc50f1a4548566868d2d09ae322a903c4cd09c632628ffc09b065d47ee65c84cb1a8d47e668b84d1192947de2af85dc8663026c04e8330a3e313b426984e9135d47768ee803323d3060c19751e5a3ca136c2778c98a3cb26cc26b89e0a3bb0b6c16e803286e3026c1b851d1934e269441089a2836b07f40da51c3866202748e151cd836606dc07981fca38b19fc33e8d6288ab115407b8492a387470c1508330a25b0b548968310a37b0cb48d1c6f70cbd46861ba841ea3270b6c2b4865ea323172c33b4d058bf234128a7c5f9229d463e2fc86051a0d46360f683649fdb18447f6517385aa)) (q (ReplayFast.packedGroup 6 0x471428b86630c0609ec14186030a2e14e4331822704ed09ee3018dd302d614e48e285170cc609ec141cc711ac60cf439e427b8a72471428b82718c06198c13887890f82410c3d687970c5209bc8e842778ab6180c62e8c7325a230f4207839510660a0c2ef827704f509c613887ad0f1a1e847a6827723a108863018c6f0a7201dc16791ff0442470c0bf85b51ffe456415086f704b61a54011820b240e0ad417581ed034e06941b28691054a4a84309844f070e128469c881d1639128681591d084433da463785390442143c97042219ed231bc29c92450c0601dc110917304b634bc95a916b0cc60cf488b42218c0616d412d8539248a198c1108b5d1712089e19e9066844314e492286630cd608841138c48844319ac29c92450cc60884113c33d24a1088633585b504b6374c0b5889b112e310419287c70f4245dc24d840f19c613a41138221094243da8bbc77b0a013da6637840b0a72348c2878d3b19a7180c16791c302d616d48de825b092a4744441850098df3da4669840b212631ba7b4ccd31a1a102c22289d299a7334c26f8cd308163da2849c4e7099a2782637cc6f140118e631c8c549ed313846b4c4c913d5334e2058cd309da3b6a671cf691891334e68b844513b931be27384cf1a8d2166270897a856b186c15a918d01b117863ca8703229910de8bb878a881710dc20580770bc2317c6b492711aaa349419e85f90cfa199428884991875178621b85e10816318419e86631a5221649688cf3167a088c154927118de355a42cc5e10816318430186631ae649c492690d922a920ce33e90928bc34b949388eb708160b3c66984350bea19f43318833238e338c95b87bf0bc21e4442c8c7aa56f4adc19e84e51849338e2fa866318ae338c19e8d60906710d42ad85f525ae4bbc19e8c3515c2103c1ca82230506126c13dc27b10654b9675b852d25be49c420592d725ca4bbe2fa92ef0a22310c69582ad0fce3d341118b16a5df17d433e866325de410c111915515c14bbe4f98223167d4bb62fa82af25d71f9c7a652e5881614b496f8eb7067a318c3448ae0a5af17d462b8d59055a1f9c7a692d584462cc2671cce307223292669c4350bea346485285e119a54b4e3c78f72a5930aa458b52b7867a267a852c33d18851a2634482231e9a0e3c1385093881e424a78bc315214909fe02b92ae84e3156c314827104fe3c5c8e8525f867a497a939c7890e7e49ca6bec5f91af947462ad85dca247248c7a64d618cfa469c42849238e2a1e52205c43708151ede28b850f1a3511a63db862c88670e3c316440ba56e102c8e8843322fa183c2f884690cca145c4918d6109ba26ec860d0ab15f9358633f867d1ac1248e23491d1218219f449150c1886645f42f8840b08d2145c332915488d34744219917d00ee17c420592451a5e11a4860850f191213ac4e850c18cc64304275912312a543064d690ab15dd102e8e88077086645f42f8860f2182102a963c0f90371102e60f8c4518963124237855b15b64b9c111840b0c59445e88b90678f7e156c83352b7a3a214e4937cee524dd34be89d92451a5d4aae2af92798cde08d42d2481d844620728e8c7ab086645f430786770b8a188a8acc8d3084938fe441857e966700c425647ab854216d2268cb33097110ce2198437859e0c642da8fff04160b9a219c43700ee10cc26887ab1c7e14e44ea8c8d09b2343a71fcca709d627ba3d5c92300ee33ec33e87ab0a723b92268c433086e134471f8d1f0a723f364ec8c9109b2344a71fc4d1086e248a268c43300ee10dc67d867d1c7e13448ac85191f9945666688539199e26fc26c8c7489a3307c8ac853909a14566275899ca287061c1974e3f886e450c28b867d0cc601dc67d8e3f072a21443c8833d0f7d38fe28b867d0cc6137471f5143886e430626e89c989c22652219c077086e10cc4e48a0509d632f24e4c66300ee10dc219850f0cfe13dc67d89c9218233ec331833d0f721e3c8a18391027213ac4af5143937242ac57d50c1985613ac4d2492389ba13844dc45e18cc6103c33f87c1124643042f051178a1e19fc58c90ab13a910ce27b8421086e01dc67d91590a1e19fc955840f086611a64ea84eb191910ce23491c908663f36331833d0f72410c3c782231f9a2142219cc1f0866311a234c3a309160aec2349143222e0e447e68c93055e307a8acccfb0cca143c33f84dd22b213849648994a2b3143c33f8c1d1c7f26ac8558aec99f717e467d443780ee471c21b4b338ee21e4442847ab8a2e1994599477f840a4b7221bc2cf0c2629d4348850d0a4e374c0b581a705d20bac18c821d086e491495592b51a5e17843d5877f1a6245644f9c66320851dfe23692e70c5917868e5929c886f0b3c30986911ba6069c17483190a4e143453a86650efe27244f9867f0bc211b433f843698b338fc2c049c999d219fc4e4477f859e184c3488dd3034e0bac10e82e90632149c286877f18b12cce59989ee98b3199427089ef24f22672599cb33215631623bfc677093219f433282cf0c261a446e981a705d60ba418c821d02d6143453a85c5256e4594207877f0f3e138496491d0a56f199427089c5132e49e619e90429a5f34bc62489d924f22c7295acd1b18822c5493c89d0a55726fc6188b0119aa49e633190aa886f138450284371349448e19e9122886f) (q (ReplayFast.packedGroup 6 0x10422b0c56300de01b492644119eea243c48486670cea1f3434f841111420abc2ff86288823035431189090cce243c33a87cd0f3a1f1c97c8e150b4a156448286090f8a1c74439865505f20bf42b086530c9e16a43bd87c9008219842ed880b10e604ec47486910a1a14e447b850109fe05ac22e8dd3077a221c3a9831f0eba1ee42fe8410818b2444037806b1ca6031297cc313061d47462dc92d4869307141a450f982ae4be240fc529103d34be2fa8d2e9f2f17d48e84a93952643e2375c5ed0dd521462fa88509073182c41c413780c604da425c67d109513ee33f84fa8e37018c38d41e18382078275dc0631f2d11461278eba889f1144347844ea5f306fc97c532d87c600f403d42398df21aac03c800504714cae02691d4a1e7198c879500b8cc6402a994c5130f713bf677e8674a64f0abc8c043a580b20e925c8c10101b125de29a8b911712133c4bb41ef83de19d2992c3611f130a747c45323853a492a990d3211b0e17f468353218be617dc684531f809e47820dac09b013206d298ec1491ca503c607880b2919b144428e88cca637058c0ab8e00a4b307c40ee522fa4b2145c28e8c7aa3e347c4917531983921a82841c569210539261168e48a62f0b346e0531584ba0a12217c42f0afd4c4e9898d2d0a323372989c5170a3a33da841c60d210506d606380cf03694c1604f9304a6232b1428e8ac69863145c28c8c30a61f031c06882b88e0f1a0412e870684d30a64134530d8946197a985c1cf029d481e1699206a407035c9015309841609aa983c2cf05d1338e6a08ce31aa14c161ba8032a5ff108c2b383750b35420e00e803121054bf658b82351a4d4be6084813ea42b262426f898287030e0420e51f1a42a13a48f852f7a5de2d2e7c18b4aa4570cf491552f58a2e3f0a977c2cd0cbd47c65b38b6b09be2dca724d17f1cb63922844c2d70cbd392609782e89c7300e403d49219c9238e44909088a3cb47c48f252ed823a197a972c5970cb6159c2b482eb25c304bc0194e5b85a20b4c01942d785ae4b82724ce491cb54b8616c8032a5af010442252d585460912922d245135a13b4645524589ce137c4d95243a48a47328fcc2ed05d60b3418d5193a48647e48c98d2c9c93094c1268e489fff252c2768acc9a17342c7ff52b789c22c02736ce6d2216094486b417d82fa06c295ac4a705b2197a929c65d061148be9178b8ca193432490fcc2f189a137463250c9a43e138c26f8c249cb743244908e5a835f019c0d7525180b20e941668376822b045408b865ea49b16f42dd5245839a06ca903c6a1036147a660480a51599471608d84c6a387081c07051779b661d228acd15922ee1394265899aa2b330fc60f84d913313ffe8ac8c4c9a173ffc2668fff09ce266a4efcd0b099a139c4ef5177932a45ae2678c20a247005c012806900de0eac1ff49e7a246133427389e6a057136c4ed4fff987e136c4cc4d0b93a2136c6854fcda0563f327b4cfff1ed213942678ca2a2cb34f450a84cf1aa5456662a84cf135144b627389b8a14b138c85251239a26136c4ec5117a22e138c2668c9ea22f324426b8d12a14b13bc4e7506787263582825c4990a22181a815d02b13ce132c4dc502b89ca133c64f4fff9a2e277426c8c949ed326f426589ea8c8b01dc29a86449e9b34ec6a884cf1425191616786449b634b3c2634d59880a412c8cc4d5783d61552697c55b0afd33a6241840499c7103c6704cd3892e2c8a5bbc5110a3a2dda637c5110a3a33a2627c6130d212e5e24c8497189d226e19e8468912f088c976488392460a22419c76d00ed207618d82e68edb14ac348473d8e7a14442898cdc8e7b348c28e8cec8c8b494c03b91e923fe0cbc32291bc8e0b47cc7b9417f82fe0cba37bc395072631e235ac499093a345a322c17f095a00941bb83810c8a1a76150832c8c8b14ac23f844f0156036223fc47f01b1177e44191648bb314445cb45038afe220c281456d8cbe12862b686b4881715bc019427b8cd609de2ad85f50f4d098628b8b1484331c4439f41ed894a370203bc07703da08641308d2500ee139c4fc42618432137c03b81ed043213b44ea422189a6343a10cc1ed081601dc6998077081635b42708a0883db31bc0f6822104ee470c0bf809b0a7201dc1678fff0b6a45648de80230416098426082b505d644b46be81a7034a068c34883650c264a8410c844f167a2e841c382230cd63d7a13bc277044231bc29c81ed249a198c3018dd302d636c419e827b1aae436439e427b8b6a096c30184a10a2210d49688d5925aa09ea250c55b067a16d412d860309411346301855b0943198c36042838f2e177213bcc6f0a7207b49268d2911ba237c3018277238605fc15a8d2b04e2143421a8219a38605fc15a8539081601dc1678fff0b6a45648de820b0432098412d8695097e0bac31184a10b7606941c385d9203a113a13dd1230f6509de0f68c43214a180c6948c6f0a72374c2da816b04b619149688d2b055a2c5c11191230509089e156869c844331bc29c81ed081635d46968d5b245a334a0f6cc6f0442145c29c840b00ee0b3c8ff8227238605ac0bf85b51ffe46f415086f70d2a008c1059207092a12fc15a82eb03da35f4311812306ca16ec98192a10bb20ffc26f8387097213443b687051ac5089e26f85b504b6374c0b5840b0a72) (ReplayFast.packedGroup 6 0x3ba63aa8ebb00220ef26ecceff1dd23762778cf391de13d1e28b851b14413ce679c81df03b2286a79ccae103ae289a778c959129a076c4954eb59ef637d41288f6a9cf339e453f84e514c139e626c84cf14bd236e4998937099624e2454c319183d013e0278088913f03ec0464895866e0b1c1a18f38911b0974872488b8d0219f4445487f8132026c73c46e78672097415686a2833f1f5c373819e9077026404d81b1107622347a34825904a22a444f889510fe233612e809f0132027404d80a71de23ad4207816f1115221633f868111090d6e19b835a9197233446d8513119538fe20785f71c7e13fa800c2950e353fee13c82731eb93d0e331902e9e7b09747d04283a6160974141870e9e1b17fc7864f3184ba1a8a762d23522a53afe7a48ecb03364002051c0a31e6139567628ffb03363d0a71ac099013606c406780c703fa14ac1b84dcf8a360cec34081db22d937360cd8ec69b933afc79e49259b9a24946e4826f1b9d249613982791c6d2236492825d111937366e68e35050239529a4c02f09523ed41d94c579516145c5504a858a36145c5424a5194a2146c28a8c56a68f027404f8074a68b19843d853438682146c3c45341872a214299fc5fb0c514cf6500846d13994cee23589faa4ab495484e5339a3e615e2221c44306d14cde2ac907ca66b03a49964d618bea35820f7c66b03dd4cce69384ed13ad4cc626f84e713f51f0e26f87c2a65f139c4f15325890e18fa281c5f7081e144c2814d8b862a362a2a9c55f0aa54c6e18c909086570cac98ac17123794be615791198686424e34083372301410e8e28db09e0f424c4e949ed9e0e19d2491c25d0f673e4449187b2901b088c7c8446b88d64be233cc115006511ae2ed846b06820ce449e8077131111ae23589f90cc619e440690428cf319e425989d28cf311ac4fc86790cc635844e9851113da14e488c46dd8dba0eca985c33926294be630e89fca23347b484991df14013dc602880b6901b088c4ac467988d6180c4fc446ba23211ac33b8a0088d711ac7f692f888d711ac50089590c3227fc98589c30bfa44644068679133e0c6c15d833d1b724c6c83a86691ee2278298dc51d13a519e6406846b140218644ff930b138617f41898678901b4464012880d0c324c2c8859091057519e64b88f070649138e16882e688d746444d9846b09c62802235d30b138618644ff89b308d6122c88c911b0cf20c6415d530b8c3227fc1558958a23316fc2de92f914013dc630c89ff055e28042b1834f1ee2182430882bb13fa270c16692bb261a108c88c89ec9ee318644ff85631ee2087430e89fd0be618a43d7870104aa08c42dd83c725f3138c4d95091a64a0d8a271c4e313a510ce21985809c87074419742a7846a0a9a6a7d0911a9e390a848d09104a2093c8545091a122094c86940f18a4614ac0c64049809203c221bc5110932156c1ca83f7081e10da78fc49d1e3d4b2e308859c817b11f405e5295813a0a845c84eb3833a065c759528b9a9a283c2678d36a1f312f487c52878cde08d409b46a3a2a60d0c35150afa15e401e885824d21ad3b3e332851f0f113af675e819b032e3b3a75ecebd033a401a79ecf3d1d2d3d469438e8a9e9f007c0444f3b9e7606647a74f3d9ea2066479e52879e6606647a24ee984a23ba2811c03b204537fe0b48dfea49b05a40af8e00a22b05a40af8dfa8473094411c50e3842e0992822c2110b6209127cfc1c11f3d408e12980789bef05a40af8df6864f0b1c1934fb583a2062a7bac1d302a5058e0b1931b1bcd3d7e0df929502793c9e25e90229def03b49454ed784220a7c1214e319c0e38560268921819a4662488c1192615243e07c81fc92170dec96e49099212077c0ed89389213266c0ec8a4c920b0f6c96548f782220542474c2a30491237625384c6919f0c4c8ed48bf86761e22450c31308c9221e7da857e90e7016c982472d8e5a1402429c5fd161920c66bf86011a0d202e30782ba8fd7018494347a78426091a3aec5b302691c3622d84bd0ebd194e07c85548b53027414f80d88b4311741b783bc825300e4094416382c60574790455d81ce01f2217c2c112410d1e14b8346882314643c442f98bda107a158c16f0e190a9e16382f8844b469c1fb421f82b2055c71840c59b52169a012c853018a00944888041238e22fa09bc2c706860be2012c1371212010445f80c5004a172448285590cce180c3d34025826e2424333905d043e03143c68041117e04dc48480c900de01b40348025002e37cc482860d1e4e233c05992f91c2a3ba405388310d22149c47b841d21c6103c30b890a843f03143d08041117e04dc484866101aa0324037806d002e228415c8ea9067a0aa446780b321a644546dc86051dfe185c2d08789085e242a09bc619018b08940628677122103160628873008222fc112890f0b5224142fd806f00d219ac33a87cd0d3e18a4313845f08020e1c4058f5f026e087a062c225082201bc0368ef7018a16ea112c411008222fc2e289111016139c46e421f854a08741268ed6826f243c2fd866b0cea1f3434f86270c520ac43e387a1008210442cf87eb08b604dc1b583bf24461da430e8471121610a46974137854e0ac433586750f8a1c743e3878d0bf63d7c2bc821f044a093432a855d026e0bf22d4c4110b5216fc82245a9923a)))) (q (q (ReplayFast.packedGroup 6 0xacc22d84591d2e3a6426283b912150ace017811b023a046474281c5012624147408e8b00ca3b3435f80270042013c06c87190df200b474d82ff254203f47438e8f1b860d4c12882b30c4a3d3c74b845d1d323f842cf8e7d1d1a17b475d4fe18c463d7e2f4865e9e9f0ee49b983cc9d9b0084013804f01b6036275dc32f04d93a068d0802d048539be0a291b10b4124163f0828b110300b48cd47d58b6e197a3afc5ab1d391d66027814e8e6b0fbc8d2434b9d0e06fc17780db018e3a3c151804f00e205740828e93077e0d4c1a58e9d0e6a16c491d8fb70eb1178e9ba8fe48023071c03180e902ba1d7c3b286a524761d44908934d027a12ec00891d11d2e116c2f182950b3e49123b2c0e91d011d7e0e38007000600ec09e8e890db23f843ad859f0bc616e474b470d9d26070474380ff1d26071c74181c51d0a04640e08e87009e02bc1af8303029e07f419685310d411576128855c8a77027c22f804f053a03ec1ff44758eb63a54074804f08ea3a5c22d870d0ebe241474184bb084e2204278c14f1eea0b6497644759d3a15240ea80e907e616bc09a8dc31d2a05a499686ab0dde4d5c8c981e688e303a422f8e991f1e11642384473809e0a7407d80190faa3a721aac24d06aa3a22072c0e502d201ea1e5cebb0779084607e808c8393072400f8e9d232a074e00f87d51d1e02ec74380eb06f63a6404b83731d2a3a6c2278f8f08b215241f0847111621d949b58e92839716cc74541c98d2e3a72042c0bb02be3a1a027c1c91b8602141ea83cb1d36032c02783e11d29072604283cb07ce3a6a0ddd32d1d2902161088e8b07963a6c0dd8e9303a63a0c17981cd1d0e074473784731d2e116474c837b01d215240af80851ebe1b640e5876b0c4a11d421390512366185429d92dc83773a4c1e58e9b01d213c40e48e8703763b320e5c0cb01ae0d3c1a982c11d1d06ee1088e8b00ca0f2c74d80e9039606ec14b9225247e0bcc11e800f02be1c6a0e5c093270907261e58e9b01d2084474581bb0176072c0e48dc31d063a147378e9301260a5c17992910e3503a607480ed253d13c62cf84731d2e13c46e1937108e63a5c0658f4f079913c627882110fc33a2c14b8e9289e3167c2398e9709e23a5409a8e9c89e34a441e58e9b04223a2c03281bb007a4cb49bf86a5046a48443a3809300123a1409e81cf1d0511ce76683cb1d36116c1088e8b097a11cc74380bb0392370c7428e9301d21f82239c4bd07963a6c1ed845b04223a2c03281bb1b2603b42a4815f270e1b6490b875b0ed61cec37683bd08e211cc27884f31dee079c00685fd0a3a0cfc912828f26890f2e1e58e9ca70f057c1088e8b26be40ba1e5c3cb1b860fec065808c87973a4c1e58ecd83a63a0a1e5d29104223a2c76683cb270b07447424ecd84223a2c17982971d3a06ec06b86d70e723b341288e8f04fa0d3c1a54ecd84223a2c74e81bb01ae3c940738ecd1d1d4e0e19b86a2a6ff4a441088e8b00ca06ec8f380931d0a073c9238e92a6df03ac073929f9d0e02ec6e1421184224a7a9b0ce8d26de3a2294fc0d723374dd412243c187823a52108c2111d1a0824744826f1d3a466c74752919df605a40e58e86a337032c9794759a0463a2236dced7012a3a322d9c5b31d390f4e25e8e82877f0a44747810325210d16183865f06ee0474256420386de0efa05dce9d26fe3a5c05d8e8f068a3a4205dc0bb08b63a6c1fd86310db502ee07c80bb1d2a466c7459045253e1d7c9b087591d0647bc1e982ef2552080c744537f87e64dfa9c0c2050799080e1018237049a3a4474783451d394dfe07c808ca6fb0c840bd537b84de3a229bcc5ad1d3947f68fe934ca6ef05740a68e82a6eb16c474e53739e1e3a6a9b8c3f31d394dbe1378e8e8113006404f80c71d323a7404483fb1d360fcc3b48e9681f701a407d80d8a6db0c740ca818aa6d707041488746a6d33a1418e818a852b025414a92249e1f0fbc74e4e1d86ee38723b4c3db01da019c22c80970ed23a3c822936926aa48923b4c1271e1e3a5407d80ed08b2466400d89050ed2488c2d0870d09763a0c0e9814ea6d3488c2d084bb26d206fc0de8e8312223a129b4d04500ce025c22c80ed0e8e1d940768459120a3c3c9b3c3f9263d4116145828d051e3a348228e8aa6cb03e417f8dc307b6094c01d9358a6c705547415361a3363a2c14780f901763a54954808d1d120fec101824d1d361c343ac91ef046e4d7e1798e92a3370a8c2d88245003a466a9aec26f1d194d6e1fd808ca53f12ec25e8e8303964a7a9acc0e900f946861828e9086ab0d5474e4439887246829abce8726ab0704749528f823a4222923ce831df64a3a922cfe51d1948161298e88a3270d4c74948e387be370a057c0af1d0a0714749417591c648140ba4c0187d61a5a277c67d180113a68c99245248e13bc27489d2a14f41342a490a6a6a724dc49e84df128d4d4602b8132a69f139c2768d249f5f2fb42708c0e842712fc1094e279c4e05847d74f1982c2059c0b48f18a473039491c4ea19d4209e41378ea49d433a841398fbe980319fc3408c009f0f3c3c7c34f8fa69e3e3c2168e9aa69f10c42148e98a527284c9498d74a69b05740a1534b864225f28e8d1d10b7200c496e5153905235ea817c1bf097a050a239c45b0a920f6c2395001812a400279cc05b0755) (ReplayFast.packedGroup 6 0x3a6c049c3fb0421022605d8e8726aa02ec743804f01263a3c044829d01f5072605f8758812702fc02780931d2e3a441f9843f029a47842618303003e16b2049c09326ce3a52049c36b07ae02ec743845b208a03a42a4806701763a1c05f804f029e053425d82ef1d260ef41a9875724461bbc39b922503ca0854049819526d106260df84bd079505ee22d83d7241904fe027817b053604fc43a417b9d1e05ec96e84bb098a084c7418efb05ea1a94908824705de04640a1417b80624b5209fc6bd01fe3a1c0818e9b00233a4417783051d060044749411f8076036c072807d1d0e094c07f8e8e82373a0c0e39246821f15942cd408b821e03f46e1811b1d1e3a74748813f02f63a2c1288e8726de117c6c88d93023e05a404086ab0d5a1bbc34c808b129d05ee06685b104920c141a58e82821f3a74748811b1d1e05ec9ad8dc3027e3a1c9b7863108be36446c98169023e020435586ad0dde1a64087808b87ea3a5401e8e9302d207043f18353011617fc0f383410a8a423a087d36f0926150c74981c1021d05ee02781731d1609441aa8dc2827f013c05d81011b8604fc1288e8b02e70a8c2d88874827f04049b7817303123a34352817b1d160a8c09f41898176370c05f811f010201f477d8035007a00ec9208e951d120c0c1fa85912589047e1f283df1d2a047c74b417b817e482c3a582ef24824d7c74141738176370c0808631009e02741509295256201bc0208e831d2e3bec25e80812532168474c8dc50bda167c21c83c0827f013c03685b10b523edc9bd8e8c823f0dcc600411b853a040c93b8e9c821f0d4c0f340e19d0e370c070810f1d1e18d406a80c90579038608d804f0392038208dc02b013e3a6474e845d1d2e16bc1f783cc821f01b408740e19d0e370c747811b009e03640708e8b0696370c08d8e071d3a3a242d8817326b9046e151810f9d1603867b38e92817f00bc05f8e97021e3a1408f812101c2117474c85091ebe1092070c10f1d0a03847418905020e0084013804f0312072c08d80d9027e3a6c17f92b301fa3a1c7478dc302ba08a209fc17b027e3a1a0bdc0bf1d2e0f6c0bd80bb1b860384741890500c606240e58ecd02360464361417b82f63a2c0108027027e3a1c05d8f891b860944747413f8396046c766818901c23a0c4828107037e04fa0e5c1cb031205ec74580e11d06241408382a11d263a340e382f32535072e9b7829d1d1d062605f8e9701c20f4a0bdc2a31101046e0878e85005e00b404a80971d1a046c74c413f82be1d5208dc5ed04da0624212410f821e04fc74580e11d06070c04980bf1d2e24140838021004e013c14e8ecd01b203ec07f81031b863a1c74d815d08b64d7c38d410f81c23a0c09f8e8b26be3a3c749811b26de04fc745810f017e3a5c0708e830042009c027845b01b23a6c07e82ff1b863d9c743411ba6de04fc74580e11d06070c05f8e97120a041c01782a11d263a3417983210236043c0bd845d09ee3a6430f8424827f00b49ba813f26de0e5c747413fa6ea04fc01682b3021d04fe05f8e9701c23a0c0108027005a013c22d8e9b05462e44950824b01b203f41a58dc2821f02fc74b80e11d06024c0e18107120a12f491b40bf817e0384741810f26be3a2a087c5b3005e0f349b980e11d06043c08cc1c71d25043e01792dd01c2043c6e18efb01d212ec7418107027e46bc355932d1d2a300474e410f805e0462042c0851d0502fe00d80bf021e3a6c0e5901f1b85072e1788e8f26de00bc05f83cd0b3e469407089051df60d248d7823903950bc60878e9b0042009c02781c982064c02087c02f017e0f342cf91a501c2241407481c91b860bc41a48efb07ce3a3c36b91af021e47bc3558e8b00f6001411e42f1805e02fc8d280e1120a0d2436b91af1df647bc1f386ab05ea0ee474540bf81c20bc48d786ab07e2370c05f8e8b021e3a3c7878e9b1df60bd69b7932d1d2a06ee3ae8e9c821f00b414d82f4817f0fc46e182f1235e1aac36b91ef07aa24141dc81bb1d1e02fc08743f185e21b643b583d501760fc41f68e871d363a542a4847108ea11cc74741bb81c23a741f783eb1df606ec74d43b984a21574002823685e30bc4749434981c23a0c08384bb1df60502178c0e11d06041c0e3813d010b021477d8dc2821f03847418063120a041c017810f05360a647458e931d1a071c04a82f1244a03a474d8f0f234a0f3425d859f11921b54468410f81c23a0c4828107005e0084013804f01b203ec06d80ff1b863a1c0ae81bf027a1c6c8d7809300021aac742807b023e048408742f58b720912178d217247e051491488d085670bbc123411b8dc61ce436f923f040e0bcc8ab823681c30384150801b053a3a7408d811d005a1b149b04119a6e20f32087c3d526f10386749811d02361d7c0138021009e0364159920f1d9a046474281c51d023a2c08e811b020e00bc01683b901c23a642408ebb084a3a3427b937c81c300bc76681191d0a07147408e8b00ca046c08e80270042013c06c83b905661cdc9078107005a364420f8ebb1d1a081c190810f0692197c070817b06820bd417885570bf213ea20fc0650bb6197c2f5841e890301942ed85ed083f470c74643b9a4663a5c22d8e9b0772117474c43b99fc2120430b841e85673b3408c8e85038a3a0474580650126047408d89050d7e)) (q (ReplayFast.packedGroup 6 0xe3c2bc40739bfe389a030c5f323ed013e00d812f24d500f662b851f0a3634b2009d22d243234b2008c67f001f1994825400b8cb60c22004c5ff0abe0a0a003ce192042093c80c4005800a43b413c90a8800b0a04139909a80070154982400180021f840018e870002030c00280c70112370c0278e9305220efc7478e9b0022002a001c001000a03fc74782911d250006009800501b602246e18001000600f417f800f000e3a2a001c0091d1e02246e1825100063a2a01ec00101120024002810500263a0c04480e08007002474780891b86000c9024009807a00040048e9700263a0c00280891b86040c07f8e9b1d0e1164007815d1d323a2c1bd8e9305e63a742d792dd0a6a15244b8403d8002002474b80c100263a0c00280db0112370c177803d1d16018422c8e9906f601cc07f8e8702ba3a742d78c0125ba3a5425d91fd265901ce00082ef007a3a2c06080131d06001406d80891b863a3c1288efb0df501860098e83000a02246e18e9b05fe040c74387cb1d1d00f617780091d2e03040098e83000a036c0448dc300063a240078e9b05fe040c7438e8f02ba408c3529211028612ec94b8e9c801f002474b80891b8616e409f400980263a0c002808908b63a6c17f80e08007082400280cd233500060098e83000a036c0448dc300c23a4c0e380011d1e040c07f8e9b1d0e05740048e8b05e61a4c74e80031d1100260008e8f00123a4c005c0891b86478c744803b000a004c74180ff1d0e05740818e9b038e036c0308ed71d1a0a5491d8764800300240448dc30002094c12880851d1208247454001800a036c0448dc300c2004c7418e93038e0004912923f242e1d1c37486a50012002c74a803d1d160bcc792823b077202bc045859f00e6003c09388c91d2e12ec932403d801202246e1803d00763a24104800500f30334121403d8012004c7418e93038e02246e18061000a036c00087470d4a002c74a80cd017e013c8f393771d0e381c0408e88801702246e1803d00f100060048e9300263a0c00280cd019202fc04a80970002002c7468e9900fa3a2410588731d2a021403c86a5241602bc7038e8a815f0bcc11b4085800a03340448dc304a2090c7454079800a036c0448dc3017e013c05d807905fe03a203ec00900263a0c74980891b86094c03e8e8b05e620fa03ec6db00133a4c004807d1d150206042800480fb01f404a85e31d1901f617780131d06071c00280db019a02246e180610e8e489435286e92446485c045807d01023a3c74a80bb04a63a7474488fd1f6e3a5c2cf817a8117004c74181c7000a036c0448dc300c202fc0278e9b05fe040c7438e8f221a0d4c0f08e8526da48e2040c0131d06071c0448dc300c2001406d87470d4a032406380bf08be01f474781051d220c040408e89010b4d940dd8e968103082470e407d800a02246e180ff0311002617780131d063a4c0e3800501b602246e1806100fa3c9434982511d123a7474781031d36000e0048747244a1c6c352923f0006003c996807b047a3a541ee859f026a3a5a004c00502063a6c0098e8301b602246e1809500123a3409e86f3235e3a54355932c80fb0214009c1191d1601f40408005002603fc74380db0112370c030808b049e3a2474981c1052e1d1c04a8e8d1efe03941a780ae80fb001400981031d36072422d807c81cb3a7400986330575022e08c8e8b01160bbc0408731000a004c07f8e8701ca0c7474981c1052e0d32072c1191d160204905808b05de1d2c74680131efe3a243e88e92815f0464745808b05de02043988005002603fc743831d1d2607041a3408b817e4b3a040c0050112370c00980811d161a9407f8e8702063a6c06d80c9018e02fc1f38169023e4cb47448e9523c608241838e1c81031a94002801301fe3a1c0818e9b039212ec06d80891b8602041278e9d1d123a441f3816901ca4cb401a8e950de6164474691bf05263a5c22d870d035d0206002801301fe3a1c0818e9b01b602246e183e702d20202009c1c9002601f62628e968027022c0e484bb00fa1a943a881d31d1e0464745828f0112370c0028251241602fc74d810508b60ef4009823705de490203ec0891b863a3c08c8e8b04a2072400280db0192031c05f84c107be047c03e8e89007a02bc1078e1d1d29046605f804f2342053205dc03d07c64d62057c0bf009e05341818e90800b02ec0b98e8b051e4dbc0448dc304a20014003c11b1d2500160028e97017e013c1d8400583ca02ec0b98e8b051e02246e1825126de013c1ee845b000e3a3404e82a101b201ac74181190fd201843a392250fd61b0c352923f000a020409d8236800f3a4c0b98e8b040e025422d80891b860f7405d828f04a24dbc03080bf009e001c91286c3247e12ec0e58236800f116c0448dc307ba02ec0b98e8b051e094405f804f038e3a0c05782370dfa482c352855d000e053c25d81ac815f071c05741e785be38720f2c08b1d3502ee05d8e8e83a7022447140af85de02bc74141739d3a013c0b941cb85de0bcc9b1418980223a1a093c3dd26b103a69bb8e8681774bcc74e40899d3a024c0448e9707e6074c34b4089824e3a3c82280931d3603a405d8e8701123a0c006c45b037e057c1ed84bd03120034774418982be0f6c0c44127913e049c0498e9b01763a1c1f98e970ed214ec74c40898112) (q (ReplayFast.packedGroup 6 0x82496a85b7236e055c1f680ed028201340348815251e4b542db859f08b6019c1ea8ff71fbe3f540838097040603bc1468fa5244648940e28fe682af0dd4026806904124c1404f82a31c0e0b5c3a7839d255d05067f987e1224d03b671880ed010e05049549084828308240268141124209120a0c3d50b3e055c0a086d90eb60f0a0a0c2ef01da0b649548f570212056c25e814082af03b41f692a92101041e1cc809b102a048484440ed85b20fb41ea81bf04e617b417780ed1fca167c08387d90db2485c3ad86ed02ae09e40ca819d244e3c4a0abc59f0785041e7c6845b0bc503b68db8e151f6e0f5404383ed04e617b42cf82ef05b20134104806908860e741669199018e3874083874f01da06fc14881570fb246c41e190ff226e451c22c90008787116c1e145ed841249f2139c08707aa0fb48a484bd05b23e4c87c86d90eb616848a591b706a209cc2f686948bc70f0c3ab91af0bc50f0e25e83c285b3013410480691c62466406380cd1f6e1f8c16c81170fa91f8e1718e1c85233e047c98f8d1ef60a4400647e1860a38c2371c5fd0dc51f460e685548f97144c3ddc55f1c7d154e33385528ed7146488847699a8a35dc6a984c91a790ede1db8dc8838f1da40e181bf038e40123b4c769037a07147d847699f3e3e523b2c6cf06111d86266902a8d8b1b1453d851b19e91d7e0368033048a12ac92d474fa5aa23e425587d4807700ec127874e8cf301a402586788ebb14844df4759a0ee147c28e8a7c8eab029c757474b8e961d444bd84cd12dd1d4626784e717291d2e4b68b7f09b62e323a3cffb000109ce8828f1504e6446a081c103092512ee25d91e5197213544de473995762b0426f8ab68e6f197403784c688a70c4c84840e38a5211f431f845301ea038a398c33d0c060aa41118134833f0cfc0cf444da3ca27ac65184eb1a8d038e22980e308991cb6301860519fd1c9630185f91afd0af624e816f05791c6e0ed816f0ddd1c661a190b7250d1c4e1a1835986b24a1a386c6c30dfb410494346fb8cc6358237cc1d1031d1bce0b780108ddf0d0c39286c28dd3138426e89328dc711b431646df868607ba36ecf1902ca1b6e0af8dda8daf0f3472943278a3e05bc24c872d064d1b56037840511211b26607851b14891b1628c8521153d1b0e1a183268d7f3d5c10f8fb88d5f2f4c26f8bd68b2b196c16c85948d5b2c242fd8b0e8d4b1a9463d84e113551a9626e84e513851a664e285fb1395130e2618c61153a075c4fe469393fe269c0ed89448caf35dc7778aac8c6f03e426246358bfe4a22303d2a700ed0036076800c8bc7057c81745b3863238d220ac415269116a62fc930a8b33144c78f458d86624c6a0b6c1cd02d9072e30681ca8887013495740bd8c1e02f20b9c1a902e5073e3048fda8327073c0c940f781ee110a2bfc2cd169515ee034932a8abb144c94e453b80c618da138c67d04e10d361a68f688a133b948f6436981e60da227dc5f722f1136602b91d489af14a42aa44c5898a0f7c1ed83d91ce9131626283e507c239ea262d13f07ce39c2261c4c303b2077c52b44c392862692240c6631b9d0d6e340835a88eb0d0c1f144738cc60abc8b64471870e1d82153c66f054d115e15b84458c1a17249924439878e0ffa20fc40724ca1012205cdf3219a498208fc5fd023d0fc611f821a87c70b1c81d43dd91fe0b547f443d38a2a05bc30343cb8ab249e21e0c33f264d0efe19f87b88773198c2ac8601234e213a1d8c33720e90e5e11190a2871f16f46a5437b8bfe48c21b9c341014e14848b4828886d7198c3328c8c86c70e74385435588321b74255813300b2014441c434d869a135c852434d869a136c2738c86869b26b426689ae869749bc8f68c8b13a61364686421384263a84751434981fe07f21a3c4c7022236c2183c26304350c0e2e383018c1a165a17fc31508c90bd62c685d285e305bc19d81d706861b243578326857b103c2ef857e856705bc193429b8ab203a214bc2cd25ed0a563a487890a924542087c609021d0a4e34082c70f750a0e3d7879b24f109e60b28ef684db15643368656849717d4833423d8a7e1ac211dc5b111d108e61ce92ca846f0cf419c8a38845339d42158e72842b208c7f5421381423a847de82811fa1084610291a4803b00740168132840f033497841fb826204bc25041e580b24b120f0c681117d074e22b8525084a113a0e5c5c90b2d07266f28de704de3782096d0491d8e09e48294129896e04b2085c10b0251070602b8053036d06ee06380cf03f506be12e8060835b045c80d41a1859a4c5c2054189822606320bdc05120d905ce079805101610576018814d854209920a1c143029a38941279054829b094c1268e208287413470f8251209104fe016801b045d04f602691e0826b220c2bd41278da6166208fc46d0c4d03c607886908237183c8b3411982621c22074c39507ed03962b185bf250503861118603055215ec3ca87450e0649840b4825881870f1c48b40c1859a228418988cf06c20d8c18480570e2502ee22280bb09ce13b468640bfa6624cca002c0051dfe3b7c1378ef2817711146a3844509c2345a045c08b140235a44ee40af83a21a8204ac0951e46059c701409582c2056c6f4408b9e0e137c76d40898cba0c2a042c0d7048902066ca8d97034101f62fd85590c4e) (ReplayFast.packedGroup 6 0x1fe2034c0690a6a17b4479406989b61bb2020c1251e39005e359840501aa005c03990e10082210c12882531c65010606a8017080a01cc870806d00d601a40208e01019337f41268dfa8083035400b80d300e6158487080c903ea06a4359806d00d201047238dcb050238ca020c0d5002e101406980730ac2438406481f50352068c0ca806f00d20de41268e611c2e12f402082f31cb9010608681c300d201bc7308405008205140ba8e6f0da20c74711920902ee13dc375892486f3035400b840500e643841bc8069055238da2b0c6b3080a035403580691d5a1b648708561049a3b2236cc16702c2093c78d4073802e1acc03980d500d60b9487088010ac2059c0b08f208ac301ac0348eb8802f1acc039806b00d2005c17286dd1045005e00b86b3080a01b403580690573050c926816902be44541268dfc802f0ae400b86d901aa39fc13e85c90fc61bd215cc0170db21acc202837901a603240368069004a07f40ef84ed09c2208c3f581431cfe1734472401791c21acc202837901aa0324035806905720aa49268017004738940b08fac802f005c202837900e60aa406480d50572034c034802303ea158417281a91086249413386090ed9210e359840502c201b40358fbf107f093c7e34017880a0de415480c901aa0ae4359804100d601a400b8023045e23041118e3702c23efa2b0c0d3019215840fa4839924a05841094561907214ac06a91f90ac21db442386090c4520e629586d90b1e1a4236cc6b3080a01cc06a80c900da01a415c8d4f05ca3ad436c8801880a0aa41bc47eb85ca01ca0cec8fb033a376236cc06b00d2399c0ac8fde8d67101406a80c900da01a400b80230d660ae436c822f1a9d1b663f585f10db21acc40787ff080a0de42e685c5102e204415787e71be51fae3ff86b30db21fac435405f80be20023f5c691230e1f8e29491228db31b6403946b380e61ffc036806b23221aca3ecc6032165101603980410fb2101442d87e30db11fa626d87f08fc717144224405808201bc036806b00d21fa42dd8e530fd61f8c20287ff09b622ea3f1c7eb00de01ac03687e90fc616ec729861d123a2454020806908be20e441f88bb11da23ac2018627070e1eb43c68850907f01bc034866909b61ffc409880f224a100a41cc81709b623ba3f5c06f00d601b43f485bb1ca619dc40c86ed11e51fa63ec885a8fc71f6402087e90c3219dc4618811123e1f8c3f047e990b6170c96b47d98fd61f643f48860904701ac0348f190ffb37e40ad8dde8fd34b5c3fe85cd10ae156442f85fb01aa032416087f106f201bc0358069067a39a43f4924d08d21cfc22f878d07fe0e1c6f647fd8fb201043f588450b9621823f5c7d90cee21823f4c37900d601a4156924d09191f8e037806919d11f8627680248fb31fc427388488ebf17446a7474f8cce1d3a3a9c2af22991d3e2f989ec8e6f19fc99446f38bf2212a36ac7410a631c048a6442f80de01a420285c92245089629a886e812b18042ac822480e701cc04a880081bf0cdc361409580e619ec40c807309be009426680de80e701cc217867b01a60324037806b00d207f40fa852b012a048c36a88e50de623cc39b853105ce24040b6821d0a2212641ff8691070e164c2f884b918b2246a379c67b0daa1bb626788e48dab17b406980c90a6a07f22f6c4e709b6236204ac06b00d20252039c06b00d201ca217c67b118e1ffc1fbc4e7116d0de6448842f114a0de4456866707ee22ac42185ff0bc70aac4f6437986f219ea217c42f07ee0de406a80c900da01a442182c11cd910be21783f711560de42e285bf115a228c2fd830f10ce19ac8b7855b0c3a229a217c3f706f20354064806d00d20874217884287ef0fdc30c88a487ef0fdc4338379061d0fde4488379019201b400b80231086029411a85c9077608bc494437991220de445583f7238e22b21fbc89907ee137c01243f791220de44558619114a01a424186d50b92228c2ac85ed115a199c03783ff070e3d4c1fb85e286f3210c379889d06f21bb445641e18a2a0782379c379115a14d401284df11310de643583790a6a22721bcc89123be229406a862501920b04036806b00d20c5443387fd027608d47e38ead05ca0de46fe46ed899a226236cc06d00d61ace18d82cd062117b6448848300d2173436a45e38236224a199c65d038a098c19945b98cc63eea2dbc65b0cba239c2dd407f80b601fa2cac5ef0542438a255c341145912a6090926a88874aac1e1d2810c510d162b482090b2d0b663b38d2e81470b64051419b868a066c0cc8f54868b00040cb8ed485b339540ce81971d610b5e38a85a8852306c403b86a0810f021c09e428d855e2bba13cc2a901d902ee33186651a65022e05d808a84e71274620421586761bca101c65f038b12ac2548032837f2ebc63983431835055e411821502ae3aaa043c04d233203347db80fd010e16c42dc83fc82af10c47fa408787f2021a0a0ca7114fa1334539410780c6019c7ec40ed969e0ab45754087810e03b40838ff9010e1f848954107809a4abc1518e0704124b542db859f236e055c1ea83ed05b203b40a0845b009a01a41cc8593073a06fc04e8595102a4ad43af8107068a3cb47fb8fdf1f4a080c07787530d6607140248eae838b00fc0cd8edc837f06fc02680c7233106fe1cc82a31c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c1958c23066e32ac1ca851d1ac10cae1ca86010a3a10dc615832b2392330a195c33706550c4e1898bc4880b18645e48c27194e147465d8617197a157c20785f7066e043443c438d936a1384658401580de0dac2028c79177e31d400a8c1d0c320b2c24c8c7d190a31fc2ac86670c2e0b2464042cb916a0b1c3238b64859304343d287a304ba3e5a00acc79177e186464283370932144463e88b31162043463f85590cce185c64085f513e635843eb87c1104e1acc023838d0f021ddc16582c9099a005428285a30eb61682202c06f080a140c229464b858e19ac3d245038a06322465784cd09be325c29a8ca48a07192c30b86d10a03005c648855b1172140424e8c87047a032c281816f056a297a36ec22315dd1b662ac82c70cde4ce2325cca7191a185c65e864b0c3232ea325c4990f9514062898e3e88a71014037836b08a6329c64486f71846147419b86171ac232aa229c40506d6043428984530c0214043688c91192a307c20783370fae1e0427f864b20e91b4621b912d1995192665a8535222d173e89787b88a03185c0374453880a01bc1b58c8d184e126419b861722f632f2202c06f17922f045e28617062710dc5e6406f80de29d4229831318f22efc2028eb71839101663a836b021a0cdc2888c830f7e1a7c3688628862701bc229836b0626173c2028c890dee32ac28e8d61066e3adc61144058b9e01bc1898649080a103c289825d1e11101622985cf0c9210dc649840f00de0c4c210833b080a297c375848b0a02322a324c51300de29d4229831306d6332436c86dd0c911bae309876c8dbb043433d8afb055e460418a834316dd1b6619b86499d6e30aa2e7c06f06260dac2e78c8c8a0311b48944313979a2f241898bc088a7005c0378a7506d6140463c8c85116a2efc6418c8118ea31f424c85110c921b6460e86dd0d6619ac2298b648dbb043400746d98932192408685110f7e1a7c99f86d1855e2bb2359c55b021a45e419184d08c93156c45a8337183a191c5b2866b05264172323c01708a51406037850119122f046488c8d0a26103c19c8f428a030dac03785010b9e147453a810d06721efc3dc87910f920e5442880e91996192433a45cf994e32f424c833922f5163619b917a8a032f345e48313886e2f12037c3130a0201bc2b587dd03a2396432f45018c3a0c4c0b5850118f22efc63a8c7d190617ec0868339001d140617e86b30c8e0c4c17e858d0b9e0e540b58f2f0f221f34280909d195d14063c591cb0a3a126428046b385fa2f245e08bd120c22f2a341c02d1665195629a8c768c8f322464a8c8f0672199c28985ed821a41d22e7ccc709ce26da189c61d0625101619b88a88657043499b431380de1874202850d021a0c4c6428bbf190631d463e8c7f0cce17ec83a833b14ba14ac19543138b9e1014286810d05fa0c4c5e08c95191e199c83a8c930676297c295848b191611b4823831f22790c4e2e783a306260e5481f85ed195a2f3c666816f14da137c2958cb68bdb0e54286810d0bda2f146578ca90b72137c19d8ca50a56298a2f6c395207e14342d2816f0bda29a4295848b196611b48a245ed821a16e418f913086270bf4286810d1792330465d8667062614ac533833b20e910be30e806e880b187403783c30c3a04342178c79190a2efc6418c7518fe17fc2888404889b199c83a442f8c3a0e8c086844d0a260bf408685cf0b1a10bc1ca90fb207e169419091308b4b2f4426f84cd178e14d45e1458d991a158666084cd09be326c29a8cb0876317ec1d844bb866e16e2226cbc5194e32246568ca90dee147419c85b8885f2f0464a8c8f080b199c1fbc33920e90f0e2f3869086f3156499c432b89be31ea189c4df19610bf62fe8601197d0afe2da832b1ba505de15787e6821b05dc08682cf22864c54197425f838249aa118c65f044b005c12f41778cfe19f46558617195a1874654861f044a32940bb8c23021a0bf411880cb039a0c4c15f817f055a36840ed8a6285fb19fc33e8cab021a17ac2da4231844a150433f867d1956185c656861d195205dc61186470c9e18d43d7879b0b4a08c4189865f09820c4417e43138cfe043416a82fc861f03c424642258cfe14d44d88225192d0bf65b48af304531a0c32782af078649e2112c67f099e32220bbc017021a19f432386830cfe0cc40bb85330a6e32ac1128caf0c2e187c65680d913da07cc70d41778cfe05dc1128caf194a13b44d84225802e16340864177802e04342c68539097611320bac0170b19051630591ce821b1a045e0868112fe04342708bc6821b1a0433f8533178903c63a1869f0c69035698c81b881a7183c0ff406f8ba619da02fc01702624b82012c111029d00861148dd0802f005c01083190cf60086012802110c21fa429a884c804b009401087e10fe1009643080218042231c01083f70ffe008602f88e510320084270802480bf0084037805e80e70cec1e9406f8fc20086010848300de14a4217406f8042120c08d88472245008600b802106260c3c010c0210fea21ec26d822480db19fc83a406b9eca379c1278f5c80d30aac77e402180d2205c40c853310120c943e2871d0f9a1e7433580210c3a204c2f985e2804314d440282ef01a601bc036802110222fdc9559279102619542ac82fd101e182434880f10a56374c79387ed02de) (ReplayFast.packedGroup 6 0x541b5853307a61424968853309ee14e42648c2118ee327c16b8af08a13185c05444f7984a0ec422accb515ea157430c8cb285af088c15482d71b390f4e0868c271962145c3bc8cbd0bf22bdc85589b48763149c3bc4317866e0cec523428d8a3e147452e40a985923adc18b8c93191a17ec14682c9002a0ce400784f706d6043460f83b119160f4c52f851b0f721e3c22a8c9110a227cc02385fb25b609740548f0888ab322c52f851b1926043430e8c8f0b720e1c22a43d3a54e324412e8c1f19260ab419c83d28a03225c57744558c161064292845523750c5e1648eb706d60ec428082c90cf60ec418b8503939230921bdc51f0a2e299218bc37b0bf60ec400a82c90672003c1b583170a110dee1bd83b1002a0dac6588a670bfe0ab46e7437b87620dac1bd8501997e30b465b86031376145c08690c086f70a341d880150672003c1b5810d0bfe14042818c250a2e1a3438a833922fa182c56b8c2b044609741bd4503801e0ec428185098a72326427089ae8a070dac00a82c9076217fc19c83170cf50f8e2ac866d0e090c5e18b8517055a0f8c1a1831516d50f8e1ab87410e420c544d983e316d5140665884c9080b14e464d43b18a66003a146c28d05973adc164428d801e0a34649853305290a36007828d0a6648ba146c2cb0bf60054007836b021a14cc29c83b10f121eb4146800f0a6614e428443b1866e307c77c8c24851b31d460f8c8b051a1b8a165c015001e0dac6468c27021a31f428e833705fa32fc3c487ad0a6632c416586e28593003c29984e8802b2f0400785330a05003e2028eb7080a005400782c919122f0460f92d114be0ce40b78619191e2bbc38683b0859314041648405001e0dac281833923b218642b08c2314c632946548af316d2076c389456189320e342b08c2916b2291c2ac866f10d915862b08cb316da1c6c5344561893204342ac856102de16345b584e112d11636163866f24d21b0a2b0c10d143a28bc163866f22be4a1a281cbc709c225fa280c01525a2003a202c4e90593003c08d801480df02ac350811324b1003e0078eb7001e01bc6498c1f191a17ec00a8bc1067232241b582ad05920ce428785151916297c3b6860b192209741e9c6a3076347645b3432ba55e0c22164c317183d01be007801506d60b240374317821a4a32164c339021a0b246568c23055a47645b483431e6232ac305917d14c6147c786431385ae3e42164c3390a220b241898c2d23b22dc41a188951992182c8be832714d90c4e2fd8499067204341e9851106260ce408685fb251a291a189c3130a2245f4305831704e230aa18bc511021a0d0c7864313a3b2144419c85fb021a4a345ac42c98a220ce40868cbf184e17fc9464295996e13844dd406f97922f145e78bb10bf614440869154801f01bc0078c8917820ce46498c8d0bf60a5428780e119150a5664a88b90c8e2d9c33585ec801f00542b085a5001e32bc19c8ccd0bf6144424c836b021a09c4665860b22fa0f4c53740e18a6a0d32007c36b002a01bc2b080e10b4a04340078cad118a12643238b71058e19ac7f891670c1633242ad869b0f163e441118afc801f003c45e864716d20c4c3058cab04f62bca007c0c1021a17ec28887b909320a5432584df0ab6003c3058648801f45f48b3800e852b1444195860b16de27cc1118ab2801f04342fd84df14ca05bc00740e186721692037c01500de32245e08c93191a307c070851514be4a9c648825d0dba1eca070cbc1066e32340708c910dba27ca070cc8d06d6182c19b85fb021a459c5778c8b055e0a52037c06f0592329c6118cab0ab626c40708af28627459c3b142c986d601bc164831706720ec46668c2f0bf60c4a1d8c3b109ce26521d8c36b00de0b2418b8511021a0cdc1d88cc90bea41d443b8ff087630b2419b836b00de0c5c288810d06d617ec946432ba2ce47c218bc511197e309c65e810d066e17cc3df869f0c520b2e1578af6859301bc1b5810d178a2f3c5d88bcd0a2217cc8aa406f802a182c2b085a500de32b46578c230592187465442c9821a0b2428f917d14c50b2633383b080df00542b0806f0bf6333430585fb22ce3fc2037c36b002a1694305806f05960b241b58511021a1efc34f861d198a18a41578af88597182c2d2806f059633346178313821a14443df869f0c520abc57f42cb8a2204342e742c98c3a30a2037c337067645f45234015802e0dac03780150656185c1898c8118f222d45df8c7518fa0b2418b8b6485931264164850318fd0b26165855b0cde0b22189c06f0656185c1898c89178214046464313802e0054037832b0c2e0dac20283130b1a22f42d08317862e42422d0c3130b1a32ac2ad8af3072a18045b4850319523cbc3c5877724f116361ca8601086e16348eb8b6e8b1b126408686d91986140e2e08cde880b14746538cbd09321eec18c908c86570054037836b065631e45df8c7518fa307424c85110c2e32042fa8503080a3c5c63f44058bea1444202455d9be6088c15482d785ae1e52281cc1d177e2d9428191c918fd140e19b8453858e212a202c337021a1ee43c78dbf043a0bfa195c01500de0dac1958c89191a185c64884052392323a202cbc1183e163424e8c87081e0cdc3008513021a26b429a8c8b03be1f047d086e123960c842ae432b802a01bc1b584050c2e)) (q (ReplayFast.packedGroup 6 0x203240bc521138d20564e5873713e9204e4098a7b0a262a5a409c5210a2a33aa070c1d101c1204654a851314f1203e28a8ce4901b049400048098a66192a402c4a705f9200602c81328fff1a0433e8c168ff32e042898b748feb147c28b8a268fe30b1c28247ed921e01240dc47eb8e6643aa3f4c41d00e91b4e8b98fe50da51f8e08a81328fc3014c02b81b88fbb286c561816f15bd1f0e7db83108547188c15183108f7717e450847878f0e33c428e8d268f6b1f0c59a8d2a8f472c7c2668b2c8017196c1858111029e035c00544018f4610023d9cb3f0a2e2c7a248c0cd09211e9696e8d58848b13b44a9400b8ad2091400544d397be134c5f143ed87da021c48b47a39216113a14bc2fd0ace0a5a36bc5670dad0b568b9869505a91ba6374932f1a1d1e763f28049080d1e4e3c98d1109b6275a3c9c4e7099a2792201c08708051e1e28b851919ad1dce19c8bb88ec727e426f89d4882318042084237868208da3adc031003e08ba398c51d1a491c6e288851d16091c5628b851d160d1c4e2898a80890f121c06c422184423492382c13f09591bde00f8f768deb144428b8bfa8ddb017c0dc4139851a04e406c46a5822606421b9c6810d490cd6302837285ab0b5418885371222053c19a802d120d1ba626d84cd13a91b7616486d98a6e0a32369c2d5065e244418846d18a32145c66a41a1838a0682361ca850a3e2a6a359c4a50ad91ac608981328d4b0ce4879450584ba141210bc21704d502060ed80a701011a8e331907c8bc317846f9465584ba3cfa2efc16f093a177a282c40f093a05bc81285048bbf177c41644318fce2032216d1151c3d10ae2168431085610a47804431a23e10c478140218042375c21484311ba910b67829129085a4482325c5370d41035606a81b68c9314fc35045f788aa0b222f6c25d00c2405c31a409188be02422e7c61d22e9140e12e938281eb03d416042d786720cf45d8407f85be01fa00ac4f10621003e007801502ea0b5a1c6c01d05d50b760c68189027e1c2209cc1f30aa903860b8818d05ba46f200ac0e1183e04e464582d7002a2bbc8e48c8f191a26b40ef840a82730b5c00a800f01c232348e48c8f0ab22bbc30d8c1f1172142408d80d918ea1224164813914bd0b2629582c886d703d405a43338ab204e6053873081c303842818139001e005407083330c0e47241b5838c8b4b088c6f982a90bc10dae1b584e10dd2253c4db81db08150dae6598af514ca26cc0eb840a866703849178139002a47241b5838d0d4a0e54300810d0b4a138419989b68b4b04346598333867a4cda00bc0170665080e00b8202838b005c0e244d9802e13622d1c0172121049e00b8126835b005c0d644a1802e12822b6c0170ad907ee00b81fa8343005c0d0423d802e08f2001c0170005168600b8e1c83cf005c0f3458d802e42222bfc0170da515e600b8b908a97005c3584525802e4b92280c0172609127e00b857e88ff005c7244297802e0a5a230c0171cb5115600b847e856b005c15a43dd802e40721e9c01710290ed600b846083d7005c0f5437b802e0ed218bc017093d0bf600b917e852b005c8c140d9802e0362146c01722c100ce00b803282a7005c8ae413989d2038618b800f002a038409c811b0746180c29a811b051a18640a98c9d135e298463b8559024a0e542bc87930ee612e424c8533192d054e30d8509059e084430c811b0a66054c18a83dc82a709240a983d3099e0e544b4894f136e08d47e484bd21b5067e3d087988273186c2958677250a0cc4164401586d600546498c8d183e04e414a8c8b14be146c2fd8c1f033e26b214acc93191a003c645860718ea48bc4d681df15de11b42fd82af0c5a1ed43c3854a827300546468c1f06d604e44d68a5f192617ec0cf850d0a421a4463a860b0a0232420cfc33f021a1e2439f845515dd04e600a8c1f001e32340548c750a6a321c64985fb06d6043419e85331912144c24e8c3a802b00542818015132a14d48b5401582720a5417e85fb002a04e41bd800f06d6067c292456183b612320cfc10d067e1e2439f819f1366253c0ed8ee0833f04340cf4525802a04e43748a64833f075c09292b9033d14261678e4285fb0e3409cc139137614d4165c4cf194104e600a82fd06d604e429491670c160b2c284851f14d6225c50e45098bf604343c4873f25b6123422f84f783aa155209cc1391356133c32a4139802a0a3417e85fb06d604341ca82cb0f721e3c29a813885fb299c4da84f70be20bf48b38c7c89ef0cfc0868ecf0e7e2bdc22ac2af085f0cfc0eb835c802b0b5c0078015085e01da202c5712575005619e800f062e02a42998015001e02a429a876d0be20dac08687b90f1e04e41ca8c7707a7133c4d5413987a6133c09c8af087a704e44a743178a6a326c26789b485af038427442cb867a0d0452342c9802e355a054d2a70c890056288851d18f1003e16583d305ae297c6468015062e0b24054800f06d6043430b8c910a6617d4645851b15de19dc3dc85c10f1e37cc64743d3801e14e41e980150152003c2848533080a18642648c21193e2bc42ae8c9c880b115461243d3801e10140078533099232c216bc0a9001e0b2400a836b05ae323475b85270c060ce40868c1f0a664b44917868d0e2a1de46488aef04460aa42d442d785923adc054800f0a4e) (q (ReplayFast.packedGroup 6 0x22b24ded1b3005e36c2406ca6f190a325440689bc948f291c41749fd93fa2d3235fcd3f0d7d201632f92bb100906760ce8eb48d6708ac2b18f830d6600ca531cf8f1f0e3e12530cde1049a378a510c53514412956510853514a9295e02c8df10265295618c84e8949f1a3c2cd400b8ac6002a411c52d0745087e10f8e0c83130cbc4118188943f258c50f8ac0949304ec1094a478146093c43d4a4184ba05bc7cd442b8856341a2a9c25d0aa50d9e92b8366947f199419a4a3d846a21ea51cc0590fc528ce1d184c48f0746243c144d980ae083c32f84d90ace08ba518c5ff14210d868f18360945f4b3417641f7819a035c0fb47238c220e6c3914a2da34a131216cc2d91f2111062208e7682f30f941ef817904a642d2512c38508c1288675b834c943f04ec5974a1d82762ea250ccd1702762e324fecb11081e2cda4e4c2ab1387088c189486d8a3e144454c467181762a2c6998bed171a348c2ad86710d6a21b2125c663049524864d98920936b0b9c1748057232d26ce4d285351d6e4a4a4d2ceb71e99250e14e86229253088c5a648d191a20bb2490c9a5124231842708c4885070a0c08f492198922694267853518a1247e6908515151114862908c330a2a29222c6ca250a222882250cdc109421632483c90709da139c621491d8bfe41d23fccb770ff1246e5a884df16a922f645e85170a3e2a7236fc1db0dbd23ae475851d0a2e33ca48bcbe909be302a482c4cd17e9231e3409074913b16fc44e45218a42144c5274861918e137c19e8860915b15fc32f47c582de037a3dbc2d31011191645687b70a22355217dc51917a509ce5cb827284ef074c29741ef83de09dc4ec84df13fa14d40f789e684ef09dc27684e703de14d4694427789ce136c68981ef83de19cc3a58535100d07be33e86730cc219ac0f782fb04ee0cf433a87c70bf241d4322851f0a224d4c299893a8c8b17e433e893712264d0c29989d285f707bc13b82fb0a6a19ac33a87c70e4e01dc72292148967137c4c442fb84ee19ac33a87c70e4e19f445385f91c8a44cc46082fb0a22245a17dc2fb0dd219cc045823303de09dc33e85f9114e44cc33586750f8e1c9c72288c1059e26fc289914313a10bee13b866b0cea1f1c39386731c8a230433e85f9114e44cc04581ef21ee191425989bf0a2614cc4e842778f8a07be0f782fb04ee14d433586750f9e1d1427384ed1506075c9308b1684ef19ac273833d09da136c33e8d0d14fe17e483a8515120907be17d84e709da07bc48a853504ee139c27682fb03de245433584db0cfa230445385f920ea08cc6678513122f49c44ef42778cd6136c27384ed05f607bc13b8535122b01dc5f142778dd209dc58942398b9208e2483c99909be267a482c53313bd1f163398d0b1332137c29a899e85f719cc68584e709da14d462141ef8cd619d43e2871d066e0b1c1a182fb02be07ba480c1d711c123f64fd846d138d0f261e48db091f708ac40e48f397a611b45f148ef9dae16d2476c23520ad23ae66c85191a51239e29f80d891cb336439b8d1e91c718d45b848758a3e21d2292d2a50a49238652c81df153d236646c902d1e16317a36bc5630dad1c3619b870c8aa717cc2a940c38b7e030a23ec5fb1e5d034e23e80d282db04040b640bb8cc202ea360c67d0d8104d63018134910f17cc443449f8cb2127a094c0450251134633e84d084db198c136410b82ce042a3c9c793251511fe23f884c91b3294c49f81df1535234602c92cc91930d0419c8a40918f0cf419c8bb29187230c19f8337125d23161a08930918724c419d897c9183230426684e7130923064c184db17bd0eae1bb83a580b20eaa056c37707490176056805c917f2e8c28b8b8a917b34a428d8a86917702ac1c448b99172147c2888a3291732e0428a8a30916f2e1428b8b9c9157436445548b58aaa022a459c8b321b2097437a48b391560974458cbe10a1e2f8a2ecd0fd0a2e1762456c7b71a4922ae89d8d2884e709cc61f48a986720d0450c44a98d1e197c08a84a8914f19cc19e8d0a914b0ce41a08a3c91470d0419c8a42913f08ac1c647158e2a2c5c28c8b00913b49f4061437d8932212a0a9c03106fa054a44cc5151731225e1568ada81cb08b407248118b6e0f14230417182e2197a407c8110a42203a43ac51d12691d863b08d1509ce27a2403c87509be13b44b647139746137c5c54141900e0504290851519a1050640387130281214e2f98852912714dc310828c91232244544851b1a55224628b851f153d220e2af8ed09103029c0b78ed28ee70cf43b9487b9ea23acc6e68ffc88f3157c207865486c71a0433e8ad083a7183423c8239073a0d8c75492570ace074a43cd0df19aa144c68d487798be145c62242219a86088240cc667103121d64b884e717051cc632d82d105a61c2e1e9870a8da31b443988cee90e70cf41a08a5290df0d0419c8a3e90d70d0419e8a5490cf2e7c26f8b868ec74d3c3b1486186722eda42dc85b16f214745c1485f9742145c5c4485b8a32145c5ba4857805e12946d84851835a0d1a427c65d2085213617382ed02621182424c05f05d51dae3b58b070a36287a422c2e705d204fc9a8484389ce2a0a411c0d704ce16d21c6c2d107191b0e54286c31a491fd63fa8f47162d1e766e3879c8cab0b1c32a48198cd219ac5c7480d814e) (ReplayFast.packedGroup 6 0x240e5f68b8d189a34f42b88b4a8faf306c0df8d7725ea361a395cc6912061cac5d843e3941e28541f189ea870b1bdc00e838481c7183c21280e28f031c9405d8c2f007a2fb45c68c4d0ae21fea159caf7017631a46088d7b1a662ea44818d7f21e219bc1638f6e842b085461182b31779085657b803d042a1f5a159cc2914b5078e0f1859a856331a46368f7318e508563c08c57042a2a2c54884c91541085615882151a8213246ad42b19a2e348c1588d2c84db2bdc6c28d53183634f46c08baf0566125c13642b3955a306c0df8baf05663592441c2c702de220a25cd0f1097131ee05d88b3046e2bdc4368a73152a2a1c63cd2d30f71308630b917496cf08dc3708f0d0f82308438e8b668f6f14ac17487b724d516ee3df87910b761b8262fcc0d18c60d0c5d146518c9e1942282c5051829316660a8aa91a9a357c5d587f11a05315e5fc8c0f09922fb2628c2c707c52ed605d8c2f19f61f043df87970f222ec420991531ee6361c6848d9d1a792ec66bf8d811af62ec4030489598d235fc608889517512ec65d88d7e9207240c5d4492799fe35fc6088aa5175235743f88d488a0b2aa46a68d5f0a0a340a481cd7f1c8a304215ecd370abe0af20e2c1c50065235e33f8681176917be2f7861f1ef902060fc8080919b249c41e888f11ae233448143758fd20dd403a47fb98463b143e046518cfe1a043288ac317aa21ac5f047f78fee1fbc2a387fa987f273450789dd13260e5425d49a9935231342708c6495e7003c1e6844087c3003c24583cd07c116ee2dd81df1ae22bcc6bb46e1972e1b8493981be8b7728542dd8a0e98773af479d800096db199450c89dc94cf2bdc5c68d231a2e34dc6998bed16da1ad4136c2c70e5e09b2399c52b116a1ccc29b8a6688f32bdc5b18c6d187a31345de827318ba31c4337866508f12db65c68d3b1c8a2fb250cc6651a4634ec50c8cdd081e3662209c4131d4e15646c14081810226a2290cb6d14b62d8c61e8c55177a148462e87f118e12d9e0eb8b6698672aac1388aa48103444c4e689470102280250eca1d1a912d9e51b8a9108ea2912409cd871a122ebc6a98aad102635943f88c1a8db31b6445a45b98b722d9a5c2cb85185f1a0433e8c18970b2e5c98980bb231e1a343df92730e5e1e440ef8b851ada35d49a08d2c90e731cc4398c68949f293c9214c2d932628544bd89a90dce284a615c0d10c452036262880c9853317410a8c4c984f303c1a18ba498470cfc19b8a44864f06fc1934c2193260d0c4bd47f3814e1fca0b1c6050bfe34220acc1631e9238940ac8fac8fe705bc3f94c1f8e8e3d6a0f1c37703c5307632e859506ea14cc20e4c0189de33ec21a8861017e2d643b1462f8c5e1db21c2c5751f1507160e28384924719cc46089e70dd2342c491876097ff1ddc3e04bfd844a00cc46985ef17f7187c1324a979a3a144428e8ce6923f247c28f8511152d2d4e5a884cd16a52fde24c839506f1226644c8a3497eb17fc6984bf190ce2a4c83a4a3b8cfe1a042b0925517fd134e34084d3099a137c5f845618d0219fc5598bb5147615845fd48678cce19ac4334bef8cfe1a045f084df17f52f7e2ff8d6a97a719fc340898709b62fba113c6730a6a342c5e0874b118219ac1a18226914f14d44534bd18a2e301a5e7cc0d0a2e2faa5d9cbb70a2e2eca259c4e709652f3628e8be2979717fc3018c669793198c99b4b6993522da452d4a9b83ae0c3a439c27118e121ae1ca900901d11ef633a90750f8e1ef44398a9b10d52f165048d33099e35225e1ca63004205640ab4bc18ec245925dfc21302b224925a5c2ad27051afe5a58a14843f1afc10f8df4977312142aa47d18fa207d42aa4bb184ba30425c2cb8517b92e665cc80d497431e4c3a5866f1b192e6605980cb0d412e5e19c833d17792e4669e85111ac92e3e4b7896d099225c21e1c32f065a069c1e14b85987a2df47228d0696cf1bec6c145719a7609745f6441796ce2e146c0415d8ae2057420b4b6f96de02fa1f0c3e1228a0f6c8a043e187c20f648a4438588360e125c4cd2d1a7a11b466e4b858bf61804684486d90da348c28a8a8a9703053495e4b7f8a1a46d453b4b77821e1824280859483ff11dc30581fe96e3198c33289d496df1d8c30191ea96db0d0419e8a5a96d307640eb8c6496cf17f42fd8cfe96b315645994b4b975e04ec6a946998d3217f43008a06966b29f45ee8b7d19da0bc461e4af1859e11840ae8af09667198c81848c5867a2312582cf911ee6360a2efca13128e27ac4fb89931412177c4e64aff95162fb466e8d231432029c0b78e9e95f716046df83951a012be64f484cd13b52bde33f868118092bce7b98d6c94df29bc5384af18cb6105c2304ac38cfe1a045fe4ab38cfe1a046014a9f9b0e27cc6c04a9d99ea137c66d42bd9516348c5f68cdd057a345a193cd3d175e2ab46b283271835244e489851f0a2224ea20bc41725792a6e3c68f72952b35b450484e11a6516ee7b98a0888070f141bb84030b752a1e5078d3709c235c2542c46d0e9129e62ff86030c0a33f2539cd3d142a13846bb48b38bfe180c6c046458c8a22cc24d88aa94e317fc3018a0694df17fc3018d6b09c234c2263c205098d29ae01783c894ab26d41854a2194422952534c3390682291252aca550cf613a2533c6a121d522b6097813105c2)))) (q (q (ReplayFast.packedGroup 6 0x8dc33a87c70ef60bc483a85e315650bc62ff860519d6336c53d901317b509a628682370cea1f3434f87a30c6a17fc46b9074814f08cc174827702463dc425c84d30c1a1aec0f78b350a420e0c21082f105521dc435e8269014e09741b58a44814f3bb405390ee8ee3442477a80a7881e029a269cf71024614cc15d81ef185e463c11b8b350a42204c1c182af1dea36b4053851316cd12e62b282e904ee0b9c02b87e285d312e404542498d7a0ba4124435f93d628220fbc35f03ee09246a74221846e2a4c11084d2866730545228bdd06662ef2269c81909a641d225cc79f04ee0b9447b8123141e046c2998f710d4a1bdc00e8141048e185c67d842304d6288c2ef8383124e2bfc25c8771143b1e4420944b9899e12e41ca8ce08827088c50e841294471d2c37487931182279c12e84db1103088c11a908689b7220426d84cd12a5029e54c80a719d9249e534880f124d20b611a840f014e3b9a3b3c767105922065918a2316562c0c4408ac8941f09dc3cf8533141e1adc1c2458d943e2b5412e8fd48aa72f043c988c10aa6279a28ac58d0a2a147c58a4a0f84ee1e7c18d85330d4a174451088f71ee21bdc00e83a5048e273450787550e961e4c43182ab046a4c0c8694a1d9be6454a4f5caa51aba304450e89ea8eab287c588875514552bee1f48bb923311e7e3cf808a943729a462c497b855618a43d687af0f421e6c0d792ab16ad1e7e13b82e504660c6c51086f70f7a1e7c3d2c457090617243d2479f803a091c37b8f7111ee341429b87db0a66050421189cd16da29a44d988130c9a251c57f83830d731bf4878894709de0aac1b584cf0f262e54671897a850f1ae43cf828700c231f21c1ca6907051ef62b28a39021d1da62e880bb1bde087453c909914ee1ef431c8c570d021efc3c88bd30ed234f457d8d808f7b29dc53c88191b7a1ef23ebca1b18362ebc69e82c70cca1f5a50dca1b18da2ef45ef8c709437453c01e82bb055e2fe46d687fa8ed3058c53b82af17f20aec3b44335866a296a139c273169d1fc61568a1a8f031e045b980bb03de225431c8bd5181e1fc46ba4bd583b613242058d4c97a72d0459784c916411c2e2bf870a96e7296c281c2a90a051c365d28d710e1a303a5b1c1ef06c62d34575803d0bf2193a240cb41168e2bac5158ad501da12024efc1ef16c631b49558c708ff707bc617914f0dc2195c0ed8c2707810cd66268bbd187a31cc33282ab0d020cd23b4c76902c60abc3fd81db08d22e2423684c919c11fee5d28d7113be33da3f8cd710aba35b21c1cb37145614541c141d39dd617240e94503948a28dc2818aaa87072cdc5a68a2b165e2b0456a87f1162102f6306859b070602f234dc69b183114163fd8def0a091fee306908325fe091c28246fd95ee2a6453e8a91148a2aa451b8aab0d6a103c336897a8a0b0aa43a8836b0ff60b1c34d8e450dfa14123fdcb7309962e5234dcd630d36360a1b5cc1516ae30145ee8c19046a103c05390cf06d63b9a31fc60d0906172431f90ad240603ec20f464f969a2c845608ad504ba19943fd432795ee31746348aeb16c631b462a8bbd18e61274331822318a108863018220842b20640a080e98cea41d43e3867f0c9e1a04561878d17c203a45ea4073864e08542ff8072842b2a4c5e982af0bfe08545fcca8b148a28dc3329118842b17fc3a8866504292f4e5a08b2114562b5407686650bfe373a5cdcc5f245509ce5a68b4915aa03b4004407395ee31746268a5b177a09cc33280728ac329dc11b86750f9e1d142b090750bfe1da24efc235014e3b8a3a8cd23171a34dc5908bed0d3705bc386427784ee126e299808a85d307dc1b2427785d20bac3a8849b04ee1a6c0454797984627da34dc13f032205446f7811b2132185c2ef886d11061e4a27ecb371736357c6028d63046a0974863449b84ee022c40c8661043a046c30b84ef19f61d2c374879313be23044f382c70ab636fc19c825d0f1648d43cb869b065213f424d497b8abe195213bc31b1442115c11688470b9246644bd861704ed25ee18d8a210b92120c20f475181160ba418d8a2105d61d442e8897b0a5211dc45a92a9083d283e60d8d65155a1afc4f5c16f1f4925ee1758751027e06440a880bb1bde087484c8141139a2bdc3a58bc10f26220c4ee899313d628248788c509107308c57f86b5099e35245488ce10ab20494435475185d20c6c1a782eb1bde08cc84c8bd31eea27344908537031e251c6118aff0ea2133c3c98a9111062fe24a3c947141e264c4bd888313ed31f60538d028c9b29a432685050cda19bc5ca4c239846348a4e6c141103227345e04bd384660bac30f8f7d0fd2234c03a49cd8bfe2f4c1fb88c08fe727344a3899312f61fcc4fb4c23966e2e6c6af8d411532010611a813b00812f7e1558008942711542274977985e2fe426582ad001e2f7c8b642f1983225dc5098aab05e2358a5c8cc2314b60cec5de4b35966a273223acc1912ee284c23a8d508dcf240c5c88511173630143738c5c98531a343a2834d1a1645942468bdf88ee075426b4bb18c062f7a5a5c4e118c52c162ff91549487076c5214a9f927e280c1db89e2942b19fc3408986923324642fa8f108b771c943dc8a9f0f1e2c1450a42b1972e22cc3dc878f05622e5c45985ba942b30446bd8d7f055a0022373c6e71ac5) (ReplayFast.packedGroup 6 0x2cda121c66b01d102de13b8a7f093a2a02039c0730c3202da0f9c0e50b7e204205bc08b00e60bc40478a21112614cc26d84b922ea3dd437c8243136602dc310853701b207cc5e2836509ae088c2ef82d9099e338a1b2c6711a2d090e5a68ad51456287c5208b36816f01cc178808f144214cc26d86f91eea158c11980e5113e02dc3f18621048614dc3f980d915fe07cc1b280fb099e3c644178a9089c719843c487c7064a1d2a26dc4b909b635f417880730a02138c45288a911921a2445145018a2a22e448f84fd8cd6178a271c6211afa13bc047853701b207cc1b282a5268a1d8226dc4b900e60bc40478a210ac608cc2df80e51a0a18847ba87e30a6e050406c84db03e6228c1b282a501f627b410f86690cd625ba26dc08f0c4208cc2108d05144203942df856309de45d47ba889f0fc614dc12180d903e60d9415280fb043e4d144fa89cb132225e47e98a10880309947be838c85e301cc30c80730802114c25c82f116c512e630e807288a718740f7440180e614cc200441b83de453c6178b2114562bac28f864e88030aec30e81ef22ea1be41d9840118362ab46c38c731aca09740b782a9205110060f789030cca0ecc436914f185e0aec15591550743296c5de8c71074231721f1c55b07a7088c59943c198e20aac44643b385762d3456a8a2b01da2cdc1d0c25d02de40a21cfc4ed12950e6e2ad855f16850e0e2668b2a833f20840cf92aa86d70c9485d92aa86c32adc1afc4cd15710cd624c8cd2862730645f68c1b0cca17cc189433383de2cbc590849703de2d345a48ac108a62b52141cc15181e306c5ee855905050c4e6178c1518321b245ff92aa85d3091c6f784e285c72e345d582c5812a2df215ecab709be2aea13bc499092e2a32136c343078109a619a8c4c812b0e5404a4221958e1334564415582aa303a10ac1f91de2403a0ddc1db0ddd06660ed8b6882ab31946ad8b41154205bc38640a78c021ab203fcba50cde35c2039c08b02aa023c5108073014e197416982d10a66066435b8477023617440dd8221042a0b8c117807f0eb615ec029840084430b4c0c881510ba20d7c168826b05c20b7c4d2858d128e088c7e2815b1ec1085651082ed145e2344028804b080106ee0cc811b0d6e154a0ccc155011e168c0538533033206ec1c18073124e2bdc396865d01761e9c16982c505c205443cb86b508262e843c541bb8332055404780a70cba14cc03987a70c2e168c2e8886d15ee02ec169819114420b1417081510f2e0d7c35a87930f3a1d54441822307c50666053853302aa023c51080730cba1e9c0dd8199090610842d182d104d62884169819105be08544f386e911821d2c3c9825d1101085626d80490fca02dc1ff801f25b9066640c853300e606620ddc8190a6601cc30b819994f205040cc81bb01d221bc0e9c223216506ee53c88a5158641d20ccc14114f222a4074415580e606640f7815516c600f43c0415582aa046c05382d30a6606440cc807303de1c94168826b02aa08dc32e87a705761744395832709fa198c533826d10da30cc156897702de40e20ccc155046e01cc05382d10cb6185c5c0841901760664549822115ee22cc193915504d9066635b815580e605540cc81ef22261e045b1419982aa08dc03980a70cba1e9c30b82bb0ba20c6c0cc8769215e2f4a0ccc31b14f2174411b881914ee36f483a415580e614cc0aa81ef124e14841c183610552088c189833282ab14cc11b80730c2e0aec2e8831b02aa0c9c13b826c82ab01cc30b8533042901ce0538073011e055416f85a282ab022c05382d300e62884168808f07a6196c2cd86110be209a4398865d0f4e0b14299853709de05540cc82e1139a05044d983830f2e193450d86b50abe0af4332838b046a1d2a0ccc0a705a609a40398a21011e1cc429b81550a66064432e82d107a6196c2cd86110f4e0bb47b886f7084612e2039c0a700e6066410e82df045a08cc0dd81ef03a60ba20ddd34715e1066630882d305a2196c32e85970b360e841cd839d0a0211842eb809b019e142c1d9854080e7029c32e87a705a606641b5821d05be01cc0f7839f108e14bc0dd853d02a906ee1718eeb0e6221f441e888f0376151a1cfc1ef05d31f5c139407386d6066411b80a705a6196c30b93470c1217bc17e841b05d201ca1b5c199014e196c134836b03963baa1b5cb6303de0bc6269856084d30b4c168865b0cba185c6f5810f16ee0e7c2eb41998a660dac34d9099014e0b7c10e82d30a66064432d86170c1217bc348850d0332143440c826910320bc234dc0a70d3614cc1b5469b8cb6182460e810e8c7f1a041fb46398552373a2b0c1ef0c711416115870a8a07453c5b184d318da31cc4bd8c7089a700f448185030cca1fea1a2c609048e08ec1a243678bfe1814587436183de2eb4638869b15550ba640c8560814f029c045421594f208dc10a40a7814e0ba44224277855a442a053c53304ee1a940538a2105d20b9c1b3823306c223dc37b82f908461e9425ccd05139a29a43ac838316da204c4d989470c9a1ae457f42f98aca18242f782f90fd10dae0f78759185e463c11b88cd0a420e0c19a86650dfa0dac409863f084214121b5c2a90f610cd63a88a8a83332bdc1b582bb02c60cd41548bf91dea40cc6d681990dc10dae5908b1101da28fc51542f18812)) (q (ReplayFast.packedGroup 6 0x1db430485d1057600f41938279221500f64538226802301cc29c80110c3200f4047803d14420044039823d0a6a115c30b806d150e2a540fb8df30f161ddc1e5831280db0a1c036833b033209263b188070c06088c05f8dbf1b520f2a0ccc06d15260ca43b1825d09a1055658b84e712b101b60cc8be309ce262201ec01100e609240f782690a6a07e40aa803d03de21b418d86f918422d8c0368b72807b0c6c5de8993148a00f40ed8125048e00747a5428397ba305456a8b57180a306411a840f21a9092630b801083c3088c4f940c58cde08d40628df2833f2e946b88cf71ab635d411a840f04ba43120ccc4ed1316252c4b2827b131d01b60fc81992006418c6d1816f06420c8c7e18d62807b2ef460a8ad516ae29140ed88ec802301cc0088a2100da14d401e853915263fb41a781e10d02067c5398a950bf618744908a6907c607de20d8b2083c301cc29a82a7033f01cc0088a2100da14d401e85391fda18744038d7d09de2a4c335907506820a1a03fc4df23d101b60398535073a00440398535049214e437c806d0ba2067c1cf828703ee17ec3b1406d802201cc29a82490a721be41a7806d09de0a0c49082a7128e2a1c2af838b03c219942708365083601fc91082c710550a0e2778a930506219c143833b123907de3408a93067612e20cfca9301762bdc2048a87152a15642fd841703ee2a645158a3709320b1c337829322f21c7c0cf41f783ee106e5a084e112c507de1b2833b0bf6156411a902721ae05bc6ad89f703b20494599905f1ed608740fb441795162e3459090791a45102660a8ad516ae29146078bed132608d40ec812521ae3dac82f82e503ef0fa40fb439f89662f8c2768982873b1ed4539438b953228ac51b8a8b09320b1c33782350cca0e2a1b2c859174907862f98b8d1642348c11a92ab02de1e646cd81e086532c744af84e116790a0e1418807017e0dac7ff4283931e139c5f4406d8022288401e839d00e6023c2b2810f02ba08b42308804807b01cc29a82830a7229cc1418af7007a01cc008806d0a6a0a9c53c8a770c3a26cc1b1832915322a2c21b8aa4865302ec19d832915290d8e9338cf686530ca423686fb0f0a0e540ec89dc865334b421b8d5a863f0e9479c82ea854f303c5f684e113250a0e03985350f6a01cc29c807300da14d453b803d0a5e1a442f88283100e19ac143833b01d10a1e9a984ed10850a0e29a891b064a1f3434f86af0b3e047c5f184e7267501b6039853500da29cc00880730a6a00f42e8824900da0a9c14185390df22a1c1438313974a21645c64287858e1a0405d8417222619bc11a9027050e2a645458aa517ee29f2143c681050d0a9e05d911316922b545158b4716222c843408328850f105c19d816f1ab633b4236908e85072d5c1418c1080db01cc29a806d0f69074e68086011af101b6039853900e600f429a852f0d2217c4036876303a602fa036c53500d906ee207846d110d067e11a82a7063e409a036c1bf00da2af45578a170cce0cec0cf406d837e19ac03681bb1ffe0cec276892a8377289c19d8acc80db1dac036839f033f1dac463406d80da2cc201ec011144201cc29a889f113a091c01e853904d614bc37c86910be206ec16c819f1b0a361c6b28baf18362ab411a816f217d067e16c819f175625ec5d6419f85b229a4189819f14d230bc889835b12f60aac12e8d3715520a1c33287be86b734ec68382f18cca11b491e419f9aea35c467b8d5b081e067a16ccc2f16922b0456a8b4d16422cdc4fe866f0abe199424c8654837700440398a21113e227429a803d0a7214bc34885f103761b1445182778e261ffc89941bb80e614d401e85390a5e06ec34885f104ee21bc464836b067212aa13bc4ef14ee12e20ddc0730a6a00f41b1885314ee22a42394127962a137c598403d8c121a44016c5390a5d0046008915b00e60d6c5d78c1b155a31cc29a8d77037605bc29c8d6480230044039835b172200b430e8c2f123200f45758c7118d214d488e83e2807b0d6c01680730022187448c8c2f17220d9417880bb007a0b64346872f024e0abc5fc826d07c62ea2093c53904ed00b60088073083600b47f68535219100b61ad84090836296c4578c2f002201cc61e836518ca11b490f8c4d113a16fc0728665005a08ac238812688370d6c204841b06ca134a20dc41b08131874008435b88a600421acc66515090ca619d8094837f17f4356401180e6004429a81ef0a05004611b8365065200440df8d85175e306c5a78c730cae0d62008c329046e01cc2ff853906b62ef452d8c5d02de0044626435b86ca0ca41ad80730a720aac89a85ff17f205541348af703b61994370435b85762d045608ad5145603b457585ff0686146c0ed8daf06b50ca61b2823700e6198426d85010a722acc194850b0f72226428a8a50865301cc29c836509b6140411b852118d62f2c6258b6118b629645dd909d02de0b1c3e387270ef60ca4231825b081201d2290c7130a2b19ac33a87cf0e8a2e6c91592610686290a285c6610f9242746b78c13154e18e46354501846e2ba45698b3f157e1b7c51444db80e614e41b28237147617fc5f844b98cc21ee43e488670ce911ce899873886cb14d403942f195aa291460786c9183630445de81db08e509de560827714550b665558b4d04da2eb213bcaeb0f8a) (q (ReplayFast.packedGroup 6 0x1b62024c02f00220124510807f00de201a03fc07f0022012429691b509de46749688d7d014a039408f827b0cd622ac1fb411f81ca09ec48b40e58cd6198433a87c71ffe03942ad82930f420dcc09384f90c8903964558372814b00bc008804900de288203fc02f002201248ce8a210ec601be0f8881e80d30dec03780d8809301fc30c8049100e01a4024866b0cea1f3434f87b509da137c08f89be80d30124403804900fe11ac034861d14ea10d433584e70c7e2f8a03fc011005e0294047807f047a0adc8c640a5809201a41248fff057a19ac33086750f8e1e343da8763017e11f42ac829302aa12bc122407f8116012603480110eda0124039c61d0c32184a024c011005e288429a852b03e2012424188b480930044017806900e61db429a81f10ba2012409781310e65012629581f124b206cc0248193043e2be2039c069002214d43b685f100e61a0403f87f90672138a03fc07f10320c943e3878d067203a454b8df310f101fe40c833906c2198433a80e90f8e2a5c43c8559074e0a4c2588b010a262c52039c535044214d440c85f10bc501a60178a21002201a42b185bf01ca023c0ae81f30cbe054c03987b5005e288403485630b7e0044072808f03e6197c0a980730c3a0574682807f09fa201a03fc43509de3ffc1fb866b0e7101ce32f876d0a6a12a4256406980d201cc008802f011e01fc0ae80a50672341421a8276814b023c0ae807f014a304a0aeca2108ae18342e487310a4a4a942a58505016607a4097817c814b199c21a8c1717b6300c5f5840f093219d43e3877b09fd01fe27784350c4a341403f815d014a066426f8c0883331894682891b0556199c1b58efd17b2302a052c0a517cd05765688acf158a2b34565855f037501a6039861700d205742ff8605153901a60cc8617033e01a460484df17cd01a630b84b30cce2fac4798068833f18142ff8bda83333ffc30b836702bb10d4340807f867212e2039c66100221db429a85f10c12206403f868b152e1fe4039836b064a31bc3e488e480e713bc988871b00e62c0203fc0110a6a1db430484ef103217c41fb85350eda17c4304807f02ba2fcc2668be682bb1db430480a516a61db4304836b120902965f4836b16a101fe3308221014a01fc55a8b01161a0b1c19a83390de5029659484cd163501fe27788190cc201cc1af8335058e0ce4330884b070501ce58e8ab7162a2c4c2af840f093a1952036cbdd17da30146088437183100f689c8b4915aa2c445a389fd169a198c79e403182c62c445908b4101da0d62017c06d0c3200f400881ef00da4b44017807f00620c6c27782e9135210841418073066e02ec39e87890e3e02941719287150d02965d492871af501fe839883080e70cdc05d873d16922b045888b21166e2d341cd866f058e126427d403180da14d430c802f007a07bc01880730052027400c8099217223d440d887d261e08bc5244031807a00440f7831b00da4b440178d0b0566463c16c82e900621d6c1358413044610843c5909505061c7412e847480e700f400881ef063601b4968802f1a160acc8c782d905d21db442684231e7204fc141807302620d343c98733090615740d4842a80e714ac3db805301a900be008831b00da00f40f7860d0eda440423f8031005e007c38584e880db00f427781ef00e601b403f80bb014a004c48c8c2d172e2254053815d18e20f8c575415d83be1b82053cd7507c62d02052c03d00e601b403f853503de1b9c48c84ef172e02ec614407f802214b418d8fed046618447cc807e80db0044039803d03de0c6c03680a5220213a4045815d109a4c2415d8a73014e2ef41e08aea82bb0f1c42b40a7970a30b2052c03d00da1bac0084095965e2c84267896280db0044039803d03de0c6c036910100ff11fc045829514d501b6008803d03de4c84277876d0a6a3dd42108c2d00da28640978131172e1cf43c4873f1782342c39981d5091901ce01e81ef09de0c6c17480730ba224646dd807f0026025418d85d11b760aec80382b0812b2d245608ad515d62c8459b8b4d058e0cdc1be407f80fe0c6c0398011007a07bc2e88dbb12321db429a8f7510160c9c5cb8fe322161b9c19982af0d7d01fe18d8073007a07bc2e88dbb123213bc04a913913522a5403f8a73187e0abc7d78337212616e43a4834310520b145c4409580e6004401e86ea80e7004401e81ef09de0c6c3738903229e30b45cb866500e614b411981b508fe1e243918799043a09cc4ef86e103be35c46ba92ab174901ce01e831b03de240c3328b97185a453c37382e909de0b64039853522021e2414a8799042e10844ef82830dc2077c0cf40738116004401e876d00da04bc09881ef229e11e448186650dce13bc37081d50e6501b618d801123f208b43db403d8c2e1874008803d0a6a0c6c0398af72202004c03680bb012a0574158821d1099025605d85d100262bdc18d89a9152a29cc03f82af0576442a03fcb4915aa2c445908337012901ce18d82e9007a14d4039806d0ba2201c05280be80e70c6c00882e9007a14d403685d100e614b40da815d109a08744338b6e80e710d40398807120e090c19b807f158d01ce05381bf168901b6008803d063615949a382950c1211fc03689bd0b2900f6008803d0ef214ac045403d8c3a00f4045406d82ba11fa01ec31b0022) (ReplayFast.packedGroup 6 0x2c36988ff02fe45ca00ac17104cd002e00a80110222015c17281330fc6045c005926c8223022c08886190022044400a82cd0a66054c30b838482a7004416680150dee044429b811b0a66467c32f861b0c1a054c099802701b212241a681e30b9216720f1c58501720eb4981841e82a7183402c859d0b920d32053c633014d04460088111002a1bdc1668153011614cc8cf87d482a7004400a82cd011614dc01283108223005400882cd02220b9452a41118022044400a815301160b3429991670c220e120a9c1110c16054a09cc3a50ba2101c09c4111802a007496a801500220b340f181110621078e00a8f710022228415d801d03c617440a6800483c7004416680150266016437b80a5011614dc0dfc14f054502969a382fd021d0056008801522e60294045418381ae188a015c027005612b2052c533014a06fc119821681cb18440728596814b029404581bf0a66085a052c08b0022233c0df80a50cb20b3429985370c42186415d806921320d342df8403095a009c06c828d03060d342df8835080e1a3c95486d8830716fc2c983ed0d22153c08240a5814a022a0a0c863009a060a052c1bf00220b3429980a503fe0baa052c011037e196429b84f103e6029429984ef119e08dc0a0879313ce199c2fc9074814b004416681bf0cb214cc0f881e3045a42643bf861b0a6e13c40f988cd01b2122410c8445236e029210cc011059a02e48f0880c83c718340f1859b039646e20f8c533037e07c410bc06903ff1d6c38241f3859a187c3e182ea83e300440df86590a6e13c42998015059a0a8c03ac38100e9051e0a38310837f00440df81f103e60b3432f856b0ade3704034808b0a6614dc3108425045e0064029805b142507ce0f881bf00220b3432f8069041e1d6c1178575009a014c02d81f30c2e023a0f9c0d303fe04e20f8c08b03e200443108537059a37040df80691e7215bc1178019009a03640f98489042e170c2034217945a003a0f9c011037e07c403482cd0cbe15ac67d88cf046e14cc277821d0aae184c348850d12462ccc5e241f1837e0044166865f00d2083c3ad822f1e7215d402686170ba2218c09c41ef86ee0c7a0f4c0cb0a8106fe0df808a830704f48cc80fd030506fe00882cd0cbe496c00882cd0ace01a42c3858b045a06fc431834c837f04f48cc848503071dfc1fe401580220b3400a86d311fe05fe48883110d2a05c62b58170802b1b3c00882cd234619640348f7d01ae005207dc537002901a600888cf23f1004607d81bf00d200441678535078601da07dc069002206fc167817f06624c1c384831b144214d4196832f0542181c105818311ce168415a918d237a3e8c07d81cf897e0ffa09cc5d715e501a600882cf037e450c0bf854100220b3c03481bf02fe0cb451083310a56492c14c8138837f0afc00841bb8c7a39341268e60833f25842368950830b0aec3af40a78c6204142a540a58b92121c20f4069893601a204ac2a9055631ca047c5d1014d01a6008808f00d20b3c40e83310eb6029402f919f041d01a6008808f00d2183430b883280d3022c00882cf011e207405282e505764a9403488ef0eda18242c781ef065a099c06691991cda02520bec33d050a0864915415d8cca2e246d94153a2ce022a072cf350bad029e4318eea814b004418d9306811f004418d91ad059e4c1c196820b00ae1bc40c485650fc501be107837e809f149c0c2804e80db187c06c406985a223ea017c13b171500460178011009314e4045402f8a660046024802f002201b4968852d233a46d4047806f00d202ec009914f15ee029415392930ab60ce412e86c0814b453c6088b471b020ce40c940698c4207c429b806880df0124008806d0a5a46d4968914f233a2bdc0378013014a029c0a9815d02fa2bdc072417d84e22d3a0aed14f1b062eb46b182c70cde126419c882682a7453c5908d3b01cb0ce41f140a7a29e039456a40a5a29e2d1c6bd8d7f12f63602036c153014a01bc02480a70c32463c57b82d900da02ec949815d1a062df46768cdd19fe21a46f9866f058e12648f9415da526097405d815d081e05f45d48d7b1a660b1c2af866f09323cfa0bec767082505764fb8d2309c2356a053c1f700da29cc89c8af7067202ec8c7811f014e0f8c1ad4153802200bc047804900de0574539802f009201bc008808f014a05748c7913915ee05f415582a70672054c0cc87ad0c562e24270933c83331e843c486650c8634ec2b885dc82a70ce489c8cf71ab634b46ba840f02a505f689c8ad5164227f45a6833902a7199438340e5983630544bd8c18814b185c037804901ca187405d816322722bdc05240e5805e28840cc85bf00de01240b1913915ee07dc0a9817d16fa2e945c68baf08da19940724199839e37ac1cc82f882fb01240378a7300922bdc0379139068a07dc0a9833902fa19940b1819385561ec20bec163171234f469b8127055608d46d28fa31b55055689c8d6519da348c1788d5a82a7012403782a6814b02941538ba906720b8a052c1f7017644e457b82a7014a047c16383390446049c24c8153072a2a1c337837882a72d646814127971248f469e411f9ada360467f846d01cb0ce491e40a5a27235946768d5d1ab611b4155866306721d2203fcd231a6e33743e58d3a80df004401781f10a56288439485352646))))) (q (q (q (ReplayFast.packedGroup 6 0x94044402d80d20dc4016401580220b3400a91730da63f940f191bc802b185c00a403d80261d6c93684a300fd0056008800b0026005401e82cd009100f600592a7007901fe0098011059a0504775403d80160044009803d119e00542e882cd0eb604fc03f852710fe097c18f81810fda023c986822507c21f840fe8101080d01fe008800b0026005453c813f007a233c10e82cd00d21a3c28680bb00fe155c0ce8b9715ee07dc599811f054d01fe32f83810bdd01a612f80d500a62e6200ac2cd254a08ac2b2801525aa197c08e8310807b0b343b686b70c1204fc01e804982620b94195403d8a56202412f40138022002c16682eb002623fc8b986d3034e068c0d2853500ee0cc413184050dd9004e0058011114202f4034801325a2025403f8049007a4c4c6178b97014e2a5201ecb97007901fe00592d100220b341758131025e01fc880857e812b01a4008801300164b4405e88a1012a012467d843510c203a204ac0690022004c00592d1017a0b341758131025e2284306884717261434277807f0afe20dc071407f8c1a072c928859a802702f4024801280630254076401380d200c400888a1017a13bc6be80bb00fe2e5c0098a9510e629cc2dd8271125101fe27780e30f6a241c05f88ab055a1d3a018c011114202f400582cd05d60b9c0188527036a22b4251808a8063004445080bd00d2002c16682eb026204bc27780310afe44040da8fef0a1a038a018c06909de004445080bd059a197c07284951a0a10d40718b9714e610d46828031055601fc33287b081c721840c240698c2e002c00882cd017a01a4175812f0262228429381b5044a4c3404540698022038c05d88a1017a01a45cb88b300262bdc54a87b90f1e2a1c6f981f680d3004407180bd114201a448380bf0f6a199c15689ec81c7004416680bd11420aec17586090aca043c6f580e5015a0fd421a80e3172e2bdc0b18a7306c600c4155815502ba1cdc093876f0dc9038e00880bd11421594072843510c22fbc0f840bd8016004445080bd01c64c3c317800481c7002c05e861b0a6e0c5c16440bd817a004429b800b059a0bac09788a10576174400280e30a6a06fa071c5330a6a0b34175812f0262089432f868325aa03ea05ec5350022002c3b686090c1a14dc16682eb025e06fa053ccfb017628743df4087888218c42624081a4b649b2034c8b31762180c26f8bf4800b027400240158c120052016c57f040500569a38bfc801700b400888ff00160b3400a81131c8614e40c64015802200b400588ff22e60b34384820b00d20c447f2829f002901a647f85391f9500b60168619005a029c034808704fe002c29c8011001600b40538069010e02ec06082bb0d9e08dc09182410c3a35f42778465060a14d454984e9255a0f1c32c87e3147214fc00c804b00a20ffc41c845f07ba038c04040878ac61f8c51c822d0b6249ea034c00b0a720044467817f00d2029c05e92af00b604fc04386cf046e02ec005802d032229bc54984e9078e187427787bf0d3e0ffc22f80e307664b0c53940bd8022233c016800b059a496c251861d09de01a424f80c7019e3fbc0fa883b0a6a2a4c2748fed017a2332053c02d0c32029c005802d020a1874984813f002203040bf85390c3a35f405d8237032213bc54987bf0d3e2a4c277811707664b045394105801600b406184e900220b34053802d001608b435993470ac61f8c06080cf018e07d441d8fef1116496c251823302a6232c05ed1711049029e0168619001614e405e85570cb2002c01680a70c3a13bc03486a5003a09ac6be8011114208dc05d817f152613a41e392ad263a1d34099805907fe117c0718a9507a60eca071c7b5207a241a05ec06900221f8c028804b003200b400580a70c4218742778d7d11420aec11b80bb02fe07e454988e7020a117c847839c800b026400240a7801600b4061853509d100b601680a704124b52053c02d00d2007496a402d80220b3408881710222007437b81f30022002c166802d0aea078c977402d82221bdc0f980111142002c09c860d005a08e48e7885d079a02f40fc80a7060249d498e8800814f1bdc1e6860d0a7e07fc2cd931d0266006402880a6817b1bdc07180bd03ff161451c402d801604e40bf802d108d07ce30b813982220044166813902e30b944da830c8273002c29c813909de002c00880c10a6a2a4c08886a5003a09ac15d823703e2453c1d98a7305560e840b8863483e31ed42ff818483330d44049844e830b113405f41398022030415d811100160b3420287bd003a14d40c2835502710616008800b0222030416687bd0a6a17443528199030a1d34188419994de07e415d8ef1042a120483887dd055a1ed209cc5d11ee200141328311019a12443d4813882e306643d641118022233c005817100d2087429c811102fe185c0ce8725152a13bc549823716b22a1a0f1c4c1062106763b187d9017d05fe29a800a8223002c00881710a7e01a4467822d0222031c98781f5233214d48808099206e13a442085c9033a2152074c0bf0cce03a20b8c011119e08dc00582bb00d208740b885d10a7214d45378c7b15261d8c3da80bf120e0ab42ac8db9166505c60348011001604449a38c2a82230b34088415380220b34466811182220a5a08bc6610f6a4554483411182920c42005c011059a) (ReplayFast.packedGroup 6 0xaec0c491751ee220e4020403d815a288418d8677007a01d42c7876d069501d68ce86770b8e043c009859b0d1e01d41a5408986a24b1c046407585d60b4c3848a2107a214cc32580d503660d448b181d5098a0b5c0a3804122b23f3403a82cb192501d6770873f0e821d0c3bd879b0d3e238c9558c7f1952166464e4041937226dc4d789b1011226aa01ec0ad14420c6c7ba803d05be0d2c01e822d045619dc2c3865f0b1e1a441019167008214243548dd2808300f4115813d11d20f4403a854d098a010203acbfb00e900f633b85c71442043c384803d069503de04680b5819a188a01ec237057623a41e885330c461be427780cd040e02340a08913016a117c0a9803d22b203dc4d689bb0cca2c1207bc17901ee276c26589e881ef0abc6c48748816b023426284d7129e24cc05a8a46815b288418d86770b0a03dc1708059015a04548ce813281ef288418d8f7501ed05560dd90a282a7254c4a7814f899625520a0d1591e3239e40eb87fc81ef19dc2e382f501ee0d2c3b685910e1214cc37c88e907a228840a082070c4608cc931826506e9050698f84d70fca05020a5c979046a28320a4c94d061e25820a3cafd061e2b5a07bc6770b221c2498f85c705ea23a41e88a21069614cc3b686f901ee05b40a0c1470282291c46d414794420aec0ac91591e3220bc1568a6d151e132c5444141929e25544ae83b7125504e6558813b15b901062999099084201044b4894f136e26ac4d88933105a26e2020cbc316ca2bb452e8c7518fe010463b412783b2075c61240b38a5646d4059412185520ab45a2411f92c20ab44a6411d926a26ac08ccc3b1b920f5c08bc19b201a066c7618f40822730ec1ec8dc88223363c1ff41059b6a45da07dc5ff032503b6331841081d308fc92940e581ca2c5c2888b3081cb143c13040e398c6145c62540c595b6145c57040c386123edc18580d7029d030627584dd13310006000874705023db205fc6810cfa263a052d1fb014902f6624851718c102ee28e8c42814f15dc2be85810ab217ec0e940a59882143c62140958c060f4a03fc2db00fd023e2368468811721d43ae8936811312743e54085902e2502040c559018901fe2b9830680e70b344274069a3b2002a029c1750015012616e818e80631a0425d4017859e04640c38017046100b631e81bb1c7900ae28c8748804b129c8e2865e802b19cc00540138cb6159c2b488488023439c84b824d2185002e0058013002a004430e807680230054008800b005614b401280c103690096005801100260b3401281ed005a00c4098805f0ada08fc0248011002608fc2e7890c806300940168011059a191c005802b0a5a00548fc82970a7203540478053029600c201ec7bb0be628c2018d2af062100ae0158539004900ae00986190056221400a80110182440441b8435022d00ae0098025005a1864015402d80220304009800b059a006c09784a7010247e2015c0150022030400982cd004a07b40058435005607ec02f803d14f202ec016861d09de1e243d68117006218a4539403d847e0b340f682fd01860fc492880a522e900b64308b968057004c01280110182002c8fc8297059a07b43248f390c4200ac02981b10a7e15e40268015002610e4274402b8026009400880c123f20a5c166856d255e078a012c08b002b004c0088621002a14d430e82d4802b005400986210a6e002c0158025027e00b429986a0805b14ac0e091c1045e00a406c40258a6614d4008800b0a6e0b341758025025e1db400980150056182c8ba80c11016188432591c104ea036404c8839100500ae039876c802b002c00882cd0eda004c2b18233254a12a492d86210a6a14cc325802b03d61fac16440138022002c00a80130da614d403b4013802600b4172800b026200f400882cd065500b60348011119e002c016803d0a5a005400982cd0eb604fc037808b094614fc04740698a6a004c008803d059a0054016813f001614dc96881be807b00b48ce800a805b00441668013005a186c7db8049002601fc09f800b00d2149c03f8011119e004c00a802d007a186c166875b00de0c7c256853f0112029c042809515e502162ea84870109029e1a8890f052102160e785d480d301fc008800b00260054166825f00d21d6c283806e80ff0044009802d0c363edc166807f004e051c04292b50292161c2c580d9014e04f48db8444814f1b5c04ac487080d0216005801100260054016803d011501fe005802d108e149c0098011119e005401e807f019e022203fc011002600b4005822b059a4a943858297069900f630d8fb7059a14ac423875b027e01bc01e804985ca0c2201ec52b04be141c034402d805a002c03f8011059a0eac09880490ba20054009821d018200f460084350109023e35091cc80ff00444678049002a00b4009821d00fe14340ce8085972e2ed203fc02d002a313a024c02d002a1bac005402d802a004c008800b005a04bc61582e504560b3414b84d906120214024402d802201fc00a800b059a00b4293808f012a05241514095802a00b40c1800b0a4e01fc2a0408f802200540c1800b002603041668089052e06fa044c099018e07f4148402d80160044009822b059a4a9412f802d0242197c2c4869080ff004c115800b00220b34952852b0eda14dc2c4865f095200b417285350093)) (q (ReplayFast.packedGroup 6 0xeac51c91b50ae9004617282e1003617342e28011025e04c4474877f005209d41fc808b018e033431181e9044a07145c986c7043500a600888f705ca0b8400d831900ba01b405c85cb00da2dc42e285cd05761dfc47480290a5a46d46be80cb013a023404c402985762dc43bf86990052050c046809d01970aac15489a6811b25bc4f489e1133626142a292f880db17142e682bb11d201b4017c02f099e135458b406d8b9a172c2e282b9035606a43bf8029236a045202ec01111ee0b94170801b0b96171418c876d0a6617c4036808d16e2285402e895d12b625344a58953129225544ab866d0ab20cdc24b82c708cd017609788090a561db4098805d103e1fac2aa409d82aa12f47df883f1c0101763b688e9025e07540d480d107fe0eac04e880b00ba02664f289e30816266a046c01b0b8a0b84008806d0a6604c447b82e50b960c640658147011a02640d486dd103e0334059c0b3016f02dc06784cf158e2c745808b15066e4a8a067cb0316262c9c5958437164502363b6812f0119032e00d85c505c20044036812f063220243b688e9026223dc17285cb0196207c87582c30571032e3b6812f0352023606883ff075602744058838811714ac57d406d87d6081439a8026805f2c942708b1280530eac08840278efe0ffa008c8f705ca048c00d85cd0b96171418c86f7003a091c87a92dd004e4c0c13a8351249e0fec1fc83e90cf203343ed85570aea09942f485e503321a4453c850d002214cc0148b7100da00bc10984bd011a032c46c82ab072d00be4b7893913ca27a44cd8985045209b2014c0291de2084c02880ff02720ab426a8b2c8053084c0af805100de0aac26a813b17450046328802f16e2022c109801112c22c144a6401196e229e40088029097a032c1558b0521d24d2c81a40cb91e2052c86d408d825a41ac155814a805f00bc109815f027204b4028830f01a60bcc55f402f8426057c028806f0556133c0174051a0de3b2c834804320d5009e00d85c50dee4b7447b82e505c217342e58319004e023402883fe817325644a984c912a901460fc86f725ba007412380cb019e15d44a1826b0fc6014405c40cf83f2007430f827d019e01b40a180b504ca0172065c01d0dee032c2ba894304d61f8c02888388197187c13e80cb019f05ec73191b48197099441c408d8dee00741238387075628e42ba8b7f06aa46d4224808c817301b40a1805d016b24244f0408d8aae07e42a080cb077617ac41c823714e2285403681430d462362036cef1029100462068010804f006c2e286f725ba43d400e82e10b9614cc8cf865f0aea1adc1d583ff090a009a02ec925042612f431e402992de27a44cd826d1309009e29b806c8037288418d801b25c6288418d805d05be3ca433b8a210636006c02e8029004e170409e8a21001e16bc262808d091614b48be844702da06e2046c76d0a5605b40ee87e11cd5017605a8029004e0bac169870900ba208c1d1869108960354299834a80bb006c2d78a210636006c2e08029004e0bac32d865d011216cc046800f098a122c02e917d08762892046ca210052009c17582d301121c24295800f098a20240b681b2804f288418d8677004e0d2a037c2a90556314a013ca210636006c01382df0a6616f409f875b095a16aa020c2a902f9009e510831b0cee0d2c03782d30036288418d85bd00521c248e4802706a2023421f931f0126035c06580f90a1a148c0c5861d001e13bc08c91591cf22dc45828944804f08ec037802905a60544510831b003616f438491c9004e288415d800f0e12188430e84010b5e14dc05c861308aa135c0ea83b5107201040a440b9801e459c8c38a3280df0bac014ca21063619dc510831b003600a4170806f0b7a0d2c0f2812f10ba28843b680b9019e111c04e85b501a320240b690ea813b14ac8da809d22ea390c3d585f6819f1db48e4861d0c2502e610884c4816f2b6c5718ad915ce10dc56f402994420c6c33b801b05c200a2045c08b016e24d449f886b126d01be2de800e80530d2c37b8533233e16aa00dca210636006c01485b305ca4c3c002801b01a201bc510831b00520d2c432876c80df174c9a386228053006c51083310052091c00c91e1004f031c06781f5004e054400c813302821fda01ec4ad00dd006e00d82df007a3ca400d813d017200f40b8800e81a74194137904e808324941ef863c8037057405c803d00364b4404481728037057405c803d1442058c384811b0696023407e80f9087e0d4498f91e10036032c0c580d30082148c30b81191f9a39e454f811d126e10dc49d411b8696057405c803d023605ce1d1817187a2021a0b1c0b902ba00f452b86f7079e217404340d7811a024c32940ad8692035c056408990ba0d4404680890e120bac06580f90a4e481a0aec03d001d0566469841c82a724ac28f8952828f198c3328b1881ff2aec09d8b24817300f42e980b5944219dc18d40ad81fe0b0203ac05905c2467405c40418aaa1f441e88636807b288418d8f750cee171c056803d05ca043c03a919d0026166c347834b008202d424740418a66288415d885d07a20b2426285550f5601040b98115a2ea20e203ac34b007a0b84510831b0cee14cc03a86f7233e197c2c1918680eb288418d83d1007a217405684c504660b9408785330cee171c1708f75003a) (q (ReplayFast.packedGroup 6 0x2f1a0aed2e3180e002c5db8c0d055e17ec3f3815d181a02ec6f6839323be2f1a0aec55b0c3a302a0aacc0d16aa05fc6044045817613944c4403f807e01146e84151948e022c49c414b8ab208d42d384bd05ed052634687490e8a117c27b835c826f0f2c6d48f2e826b42c400540f18cee002a074c315221503962fd83e507ce10ca05dc0090176310c0728d2b0bfe03a40298be30d020ce40788d2d20ea199c30e8d2681d3039469585ff001234a433e80e901e234b409a9133170504d605d8c4311be191a078c0bb1d6e310a074c3410672245454140e5801602ec62180e3a38e288205dc13501762e0c0718be30686002434080e91a4a198c07280f0826b039405d8b8301c62f8c1a18681001234b433080f181a22c5a074c0bb1706038c5f183430d020cf400492c9216234ac786938306ae190412e87411a521c8430e92fd026d03962ff8d2b0bf20392071c00b01c634ac33b8b17055202ec5c185c70b82349469392fd04461f4c88140e381c62c5c05d8b830cfa34a430e82291a4d038e156862501760cf41a78009162e0aec07180fb1706198c69285bd25fa23a46d240e380120cf458b8625069e0aec15680e301d236dc0a440e9843a088c6f58d2481c7002419e85ff0c4a0d3c15d82ad00ee2a0c4e981f9085e075c39f8d9f0f1102ee05d8d2b01c62f8c074867f1a32395c4e98a9b150503a60718be3001602ec6958009062a03a205dc0bb01cb185c69440e380121a040718d2b01ca34b43308b0481cb038c69582ad0bfe1a0419e834f00120c5415d8dad0f61038e340800b162e0cf40048d8b1e2e34946938559012902ee00580bb01c62c5c6c58f171a4a157469340bb81c6002469580e5017634b2072c2ad0bf219f419e934481c7002c0718d2b0bb6245454185f90cfa0cf41a7800901ca274a071c5db122a2a0c2fc867d067a0d3c00480f1162e0aa44e981f903ae038c21740f1801234b483a86190cce349a074c2ad067a0d3c8d682bb043a36b40a440e583f2075c24680e38e7e1e2418a8da2817734ac156825d063a0d3c15d80ba81bf0abc22140c595ea138457740c39c2240441289014817b25347868960812f025c22c84292315029635391f5025502861f785ac812300545004057802a258a009c013060501064e981db126d00260048057030201040a580a50142038a004c0bd0122097402b800927060aa43d980410c1e02f4004809104ba4e0c154814b17260392048c057012201040a588ab014205d205ec0570296024403b804102a22f3c050c60f1725015e0a5809100ee0604020868700ae2ecc0bc82ad02f64674218817080af060404880410296028402b919d018a272443b40a180121a2c156834301e20d5a048c041254e052a004c041029601a430381730186037c45f82ad02c6024445b82231386002442f861d017902460a5919d00810026061806901be22fc156814b0082176430381730d0e1a2c7b9855900121e3409a885f0f5a02843058419012218b206fc14b25a20102061c0690302059205ec069170e145c5cf40bb859a0c543b290e480af060405e404fa19a37ca020c00b030202ec38a82a9086a052c3458041043a088c36882ff10b605741ab873f0e4e060c3048b928083060405d87150552052c020807711d605542d4870f246a060c8ec885a8083060405d8715055210d40a5850d0d0e1a2c02781b500ae216c0ae835700821cfc12d87110e4e0a24050871702aa1c6406f878702d618540db82bb213e0b948834057862a0b3423291db00ae03a411884a30185060e0c080bb029601dc4758e4502a9060675b800a82ff0aac11185e082fb1f4c6f9417b959a145c5634179829601dc5f48517181505d669c85171ae505ce5a8851716a905c65e88be481d30c5416684a101d206820b2cb5d0a2e2d7a0b1cab70a2e2aea0aec14b068649c40aa40bb986202ec61a415582aa2f345eb41558a2e0bea0a8c6f51161052e53b850d02964afc361414b8fea29dc111814b11220aac343863b0c164bac45e414b94ee143496f40fd81fa1a4a0a4c5ff0ef905063c283530c5504ee0058099813219da09ccbbf0003000460f412d825a0f7c1ed8e2e825b41fc1f38e2a824f17fc9604121801619ec18a801b1376324c2708535196d047608c811b862a006a08cc67b001504560908c6705562b8a088cae303be2ce2044c13d011103fe0938a6481fb23840ec890118c5035e4b989a11316391450240d3928a26446e789a6819f002c067867681a30cf488740cf80160bb417580cf0b8a006c34b8072819f0b4c32e800b019e0f2400d40cf8b8a0f142db40b98bf631e204ec665217902662e3800e811b1a0c107408b813a022c046824d037612f46fe408d9c7a12f46fd408b8c7a094c1288ed880db059c22881611e3900a678c802902b605946fc40299e321b6c6ef401780360b84172801123fe00a413a924f07f60334036812f0592005a036c04b0d62374a028c051099e00bc02ec2ab0552312a028c06f005f00bc7ec8fdd1d4a010c7eb402f82be0142014c2e1002247fc47b82e5003617342e585c5063223a43d585090efe00a415d802f025e005e03b80170a8100be3bf8029005e02e40fc81430d2602d404e82af133e13244cc402f8efe00a40fc802e80530a3416483ff075614a4014402f857200ba014c01d0dee) (ReplayFast.packedGroup 6 0x9496740418016476400988e9015219ec18c800500f203f4020806880f3015c002800b0cee004c2e991d911d202a433d831903f201e49b3921b0b2204b4081814280f30014005801323b223a4054867b063207e403c9381079a0b7c00f91e10576050a03cc0570576032c83483d920d501a6034933a8083002c33d83190082137402b40138152002c33d831903f2476433b80050b7a003c009846b017a033c42e8045071a02e4060846f010e040c2498079028502f60fc82df027a3ca405c80bd018313744ed40bd843a11bc04381030182137415789d501ca3892043c0871c5d02e626e80408027002c33b85bd002502a600a80530189021e1f2907a800b002c08c80f1062a173400d8535000a005409a8012800b002c08c831501e217040718005010e173409a800f00a6010426e8090810f002c08c80e3000a07e404380bd062a03c42e088e9015202e40a140bd8016046418a80f10b9a006c09a800f0b820014054888910ba478498f8709003e14e437c83cd0225021e00580f10b9a04d40078053010d02e631980f0810f002c00280f1026a1734007893d09ba24da009c053001d0016054800b01c6021c00985c7261e0012043c08710ca002a04ec5390c91021e054800b02320c54071876d0c32021c384861701e21734007809d00a6005204ec0530056024426e80c113b227542ae89d6810f002c33b92d102320b8400583ab0262173404e91e1010e003a048c09113f502a608c800b01520b7c1bb91c721620ea2054c00b238e02a2020c041133102a608c82df027a0274043813a813b002c10291c90799025623685fd0a32199404e91810d3e050203ec16702d205847bc906f24023f72022c2e103c900ae015800b0cf60c6419e897c805701f402b89830056011429a84cb130901f64c1800b0056011400a91df131a46444c585590a66261c50a8511012900ae005802b125e146c054899100fa02fc4c785f3017a03b43e0877701a2015c8ef9191131a262c00a80b92556087417f8964817b00ac05e800a80fb00ac005807d017b3adc461407d801619dc005807d1316172c06f407d8016037c2e2898d017a260c054899108da0e5403e40bd8016037c00a85c5131a260405e8145142902f62ac802b125e146c04a40a98152002a015c00b005602a68e380de805703b40058991015202f44c0802b1d6e25f2015c5ff067a0ab40158539142902f605e92a7131d02a60548984817b03a405e898c81db19944c140e98016477c06fc05701a313744c140bd81a2261c287800b017a037c858899081bf002c06889870a1e02f48c880570abe11bc443840f233a260205ec98b017a260421b898281a302a429c8984817b09c49688990815313244c140998be6037a048c99f12e208d44fc80778552088c0be404f809e48aa034c09112e23adc030899f055e189411a82bb0bfe36946d3800901a101864cf82af0c4a08d42cf8343008a0b3c34e85b50452188c2f386910576143419e806080af002c02b80990241015e0058a2100ae01a44b440578c4a0aec4ca82ef067a005415780571372043400792e30c1226dc1a28691046a1434030cda501f5015e0308969002a04ec090800b024e1ebc3cd92ab00ae003a030c01502760484155800b001e01844db85bd071e0aec0744061802a04ec09081270f5a1e840d7806125d225fa02bd2e3136d014e275815c802b00544b18eb7029e00544b1811d05fe2524076815302ca02a402b895b0bf6014c331894d017a257c33e868d00ee1cbc722894a817b053c95380bc823b03b405e805712b6053c029821d13e64bea076c0090153054c0b280ed00163adc4a680bd00ae256c0a780a91296257c4a985fb22ce14cc8ba880b12ae047c288825d0bda0474876895d0b8a0312076c6b7017b06044a8805712b6054c0b285fb029e014c331894d023e02f4295817b0a66255c33f8148817b054c08f8951001605944a6805712b617ec0a7866312b214640cf8119062a252488c894b059e02f433f914312ad02f628c8165129a015c4ad85fb00a6198c076816b0179054e005815302f225440bdc51d12a505e6968814e82a7053c0a9852b238e015c4ad877912be156c2fa817902f64b7c4a8417b818a014c02b895b07221a8a0a9c95902f2053c96889510a32054c30c895c82f3053c33f867d12ae0ec44af415380ae256c4a880530772471c062414f8016054c062895309ba256429a814e82a7471c0058eb702ca054c778894d12b2254c495805300ae256c264895502f219fc29c895682f317ec767873f0919054e005817902ca054c495805712b6198c2fd853312ae19fc1df878f069e00544b1895300a6047406291df12ba0a6c4a88529023e052208ec05712b6014c29989570cfe0e4c1258bc912be18744ae4053867a0ce44a580531299015e02b817b232204720bdc53500ae254c4ac919109ba03120bcceb7129905960bc8165167d05e64b08535165a133c58f403fa6ce066201cc039007d038607086f882eb1a143284173894a131a0b8c5fd23b905964b084e1163d03160b280c5129d05ae3d6814082cb002c0b1c67b0a6a046c005402b88da00aa0aac5ff0209047e065811e808b002c0228eb7176d01161a7806902c6301c00a8c0f159a05548e3804482c7011400a9191181d057627280ba82ab05740aa4045808a)))) (q (q (ReplayFast.packedGroup 6 0x13e005867b063200440fc91d90cee003c2e288e92322001402b802913f227fc99d8971133e01840274057801619ec18c801103f2476433b800f0b8a23a400282e50092009415c80688093001415d4047801619ec18c801103f2476433b800f0b8a23a48c8880b008e024401482e50571011e305800b0cf60c6440585f1002207e48ec8677001e17144749191000a012417282df0052011c0048b71118a0cbc06980bf0f6101260fc8143057223642618545118a0782023c09b001619ec18c801103f2004c33b800f0b8a4644014800916e2015c28487ab0e1201241ee875b0a72011a02bc00b0cf60c64462860b0be219dc2e2800501a61be405f87490a72105422f8047a5ba0ffa008c013001619dc00785c5232219ec18c91d9000a45f429686070022490c02b838906a200a400a80cb008e024202bc00b0cee003c2e2867b063207340fe80cd0131011e005867b0632202c8ec86770b8a23a48c88389088e0ffc01982df027e02743bf40338286152485390d1049e3992008c00b0cf60c64953860722ea14b40da800522fa202c00991d90cee003c2e288e923220f5417282e1025e04c40088173013a14e401988d50402086c486803f1ca6028404c83af089e0a2c0d4804702ca0ae44bc8a0701022832023c009008e015c00a80cb005602442a4833902a9015e9268df701d6015c0b4815f1c09015e0de816902be382c6fe8e090a92019404b40478286005402b80471f5a3e9c1378faa808f05847178e25085a38b470780ef008e0db422c853a80af38a40b08fb28027002c8ec8677001e1714474867b06320fac00982e505c24b6402c8057002e0d1c46e8e53026614b430392a7036a45d410d81ac80af002c33d801305c2003c8c883aa8027002c8ec867b063219dc00785c50026015c9b38f75011200a40e681fd019a03cc03c8099000a02b48c88541172607bc2f382df1071026695380788113015c00591d900263dd4007867707ea0fac2e288e9232219ec18c8015011202a44fc8a0313c625cc4d082350132281495389c508da3f3c25e90dc8153022402b8387015217ec3318015001619dc00785c50cf60c648ec89fb12ea268c15780ab11fa271c2198519043a4464384802a8157002c33b800f0b8a19ec18c917d0c0e182c3b980090df6282a054c0890bf600541c3800b0cf60c648ec847d015205dc4b340a981120e1c2fd81370029022600a800b0cee476400785c5232219ec18c800512f2269c50385a51419015e00591d900263dd433b800f07d64d9c2e288e9232219ec18c800503f200a400a80890156015c4f4897901522832055ca0313c625cc054c2351f5212f482d405780ae0874005867726ce47640098f750cf60c640fc8029002a003c1c385c50bf616043c587950e3a1ddc38180ab0152275c4b68753133102ae4f2896f0ea6266a044c00b0cf6015c10e867726ce47640098f75063207e4014800f070e464400280fd11b202d42fd85810f161e3438e87770f5a17ec04485490c4d022600a800b23b219dc00785c511d219ec18c80888153005400591d90cee003c2e288e90cf60c642648089a67625c4030866f0295015e005867726ce47640098f750cf60c640fc8029002a003c1f585c511d2015c0a1808b0169015e005867726ce47640098f750cf60c640fc80290e1200ac00a8387001e17144749191000a0bac14e82d31f6a002407a8a47008a25144a080311261004e007800b0cee0fac039801305d500960fc816501fa050a009c00b001e464433b83eb00e614e40098057004901d6300813680af002c33d853923b21424198805711ba063410681e680af04fc96740258016003c8c8813f0049014e1578718808b280c49f8a3d12e50096005867b0cee003c1f58073232207bc004821d063214e400981f923b24d9c1c385c5000a4b3c0148e53002a2dc450a80450d2210f4461821d14e2032c2f780250121011646185f10c160244065802581a646ac3e0923501ad004e17581ef22fa14b4303844b027e0352007c00b23b219ec33b80050036004c00785d3004a01d40028013001619dc00785d3233a122c029805723b219ec00d8025063214e404484c52702196c17082d3059e02bc527400f8016476433d8013011219dc00285bd001e011406782df1e5216bc262848b1f8222ec2494045801619dc2de800f23b219ec00d80130a720224002812f008a16bc262848b1f82124c8be8607015602bc87540538016476433d801b00260c6433b80050ba64674245802500a607340fe80cd00f2043c03ad21b00ea021e03982ea80f3001431140538016476433d801b000a19dc2e9802511d2022402082e100ea02e49c084c50189010600591d900520bac16992ce804b002c33d867705ca0b7c2c385b31009004e00591d90cf6006c18c8677000a07e4054801311d2174c02080b900a60b7c09e858727020092029c00b0cf60c6400281f90026010405480790cee174c8ec88e90576021c08780f70286014c27081d914bd02e600591d90cf60c6400282e525b2217415d82b8810f021c0208005001619dc00985d323b223a4054867b063207e405d807900a604846598c2514ca2dac0928099046a32d47a282e5021d021e020800b0cf60c6402980fe80f3001400586770ba6476433d801b2436002c8ec867726ce16140ff80258052) (q (ReplayFast.packedGroup 6 0xc5416992cf0a6a053408d83d510120b8400e83190a860014339800107d600842ed8037004a00b2010c00b0012046433b801705a20b3c18a82d3259e14d40a6811b2322202417080cf003a00143118613019a1db48c2804102a200b2000c1190016002433b8017062a0b4c967853502360f5416782e105a2007418c8005029a00b40008bc302ae298c010811f021200e406e807b014a011a000c0010272047c4df84b7008d005e00485350232002c18a801705d500b641c8014804b00b4045845d06de0ef403787570eea13cc011c06d1d7100760058119062a08ea009c005053a21c2008c2cf01c20cba007c39513ad0026008800b23b2003c8c8867b0632001415d801d043a0b9409f92cf0046004c01282ab0012012423681710f5a1ebc3c687011ee6095412c8235007e25ca024c049132e25ac2d289c480930aac0248c3702fe2d6a024c1df24be102c3a0853116f500260098005001619dc8ec867b0632003c8c885c50022007410e82e5027e4b3c0118025055629e415d8049138e30e467c833d24be1cfc004900a80930aac28c846d02e21eb43d7870104b200fc50189a3067a402a01fc071009201f2012c005001619dc33d8319001e46442e280110046004c53c8015004a2b9458582ad067a077c0474025802a0014005867b0632003c8c88011003a0874011801314f2009401f8f7315c62c24088833d011d00fe3ca878d0e8a1eb492f86e315b1009600a8013001619ec18c80248027008c00591d90cf6003c8c8801d027e4b3c172821d0022001453c80130cee171418c8165007e319c5b08c6b134e08d40408257075e01c41ff80499b1e00a201fc2a9007e281c6bc8ba70daa497a01fc33d055200fc6808a0d0a32497c805873e807f01dc205823503be25e2011c01d043a0044005800f2322001453c86770b8a19ec18c91d9004600fc6b58d6f17461694631403f801619dc33d8319001e46442e28011000a29e400e821d00460aac00586770cf60c6400791910b8a00440028a79003a087401191d9027e4b3c17282bb11d2012400287e7007d01265ce89f91ace08d47b2815b1f8d00fe7b980a719e20e5405d4023800a059493f8b3916761f9c7b9401d803a0044005800f2322001453c867b06320aec00991d90cee17144748023007e01240268047009e23c437187ad0f1a015c1ca8a0312e6268411a833d1b4e025202bc9d51be6275a027c4e1009e497c6258c45188e05fc5ae404f8e7e1d0c3c6869f0dc634c46f98d34809b059400a846d09c22b6c0ef889a809301340278049256e0052027c9c509c23352026c9c709c2335a024c049132e16944b5404989c2336c0bf8b74807f00440058677001e17148c891d9000a00fc6778b0719ea2de40bf8cf0807f02ec011801d0022002c0079191000a29e433d83190576004c8ec86770b8a23a401f8047096e0e545ce89f91ace08d47b28e4725b205847e340479cbe432c12790a0807f00140b28b3916761f9c14d4023801619ec18c8005004500ce1568ad8803b002c002867b06320074011c11f004a0594023805c803b002c33d8319004609d406691d90cee003c2e280c707e6007403c88e9002e215c02f807f024614e4008919102ea4b64024835107f6001453c82bb002600bc0158339001200545b887b111e225e450381371419008e005867b06320124007867707e60d441fd8011002617148c891d9000a1c2402582370066008c7ba803e8067002c33d831906a201240258023001647647ba867b06320014007811f0cee0fcc1a883fb0576004c027803280971c240dc81b105d6149c0e88e5880930734487403f801229e415d81f9005e2dc40158b8f00b21a0408287bf223223f43c889a1132e0a6c4cc4023801e002c33b83f3010d0046005800f2322476400892d9259e0b4c924401180920054005800f232219ec0118b71000a0c640048071002229c446280cb007e0874026804b04b21bc429c86ff0b6a28543c4403f801619ec18c8049002a0014065800f232229c433b8023007e2dc48ec801107e6027c00e870900561a0402b805981a627fa02bc8c516e2002407d40498016001433d831900460aec33b8011001e0fcc009835107f607e401780330092002c33d8319009f001403784cf00b9012e005800f0cee17148c8804d23320334002822f011a05143114049801619dc33d91d90022008c00783f3007e027c009801d06a20fec18c81f9000a01cc17591b7006600bc02e82ab008f0aa45a5403383f200bc0b28025806649fa00ec04b003a214400b4023801619ec18c801103f2009400a8ef1000a0594024802324fe002c33d8319000a059400a803389c24b9a012c00b0cf60c6400881f9004a00cc014800b0cf60c6400280ca80670094152800b0cf60c6400881f923b219dc00785c511d2001417282b901950096005867b063200440fc91d90cee003c2e288e923220014023804f00ae0b94348850d21ea005c02480250572050c01988d908be11ec2fd862d11ce1eb43d583730055015e005867b063200440fc801323b219dc00785c511d20014014805701fa25e450689db046a3d1425b905880af0044027800b001e464433d831903f200a45b880090026001415d8a71118a015c46c822320161eb42a4862c80af00a47a490691c4a3eb46d0810902561d2436586ab2669) (ReplayFast.packedGroup 5 0x2c00481190cee007418c8315000a005c17082d3059e033c96788090a6a046c8c8800107f60d449b383f30026008400180c7019a03e41648237000e01440158045005a088c051400782ca00540178897022a00cc1ca8c3b0fe1000e08c800b001219dc00b82e1059e0c5406782d31012197429a811b00020fec1a880210632464432d85332332007c00385550d1e10742ca80390232002c004867700020d4400b82e1059e0b4c4048007062a4b3c29a83190026046c1f9936707f600140288002800f002c08c8319001207340fa854f036d000e0058119062a002433b801705a64b3c29a811b00020fcc18c801306a2001408f8107059e00ac8cc8035003e006417080cf10120fec01093670a66012c29b841d11860364016828b022e3afc6e4800d08b6055c7528f631f3900060058119001219dc00b831505a64b3c29a811b23220b3c170801d06320014000855108ee12141f78041002a00ac34c8b71000600dc04589e9139e266c4b784b525f1000e00581190cee0c641dd40018016046418c80050576046400580090cee005c18a82d3259e14d408d83d5059e202417080cf05a2007418c8543000a19cc0008003000e109c29484d722ce1adc0a680f30896188c3e8828b032a00940b28015004607240b0921d1e563c6c78e84590075008e0b3815b1d72381425b8896800f002c08c80090cee005c18a82d3259e14d408d919105c2033c167801d06320014003838707d600fc0458037004600ac4f489e5139e266c4f184b50061008e01b806d0046056c064403f801604640048677002e0c5416992cf0a6a046c8c880070002015417082cf063214cc00a8147005203cc0598368800f046400580090cee005c169831505c2033c29a811b00020b3c40483ff25ba007c003852b24d500e600a8147016d009601b8025008e008c25b812909ea1cec36640258072009402480651c4609347208e3b1bf603bc01f40499ca2393c6fe8e4b01de018c01fc1c3012d00e6129825101ce030c085908a806f01ac530825304a23d62003c00b0232002433b8017062a0b4c29a811b23220f54167880905c2033c00e83190a66150c00286730162036c0798041002a00ac34c88c3028600b4003803702de27d44f789c113e226744e88177053500de7998ddd04a23cda003c007032e0092016c931125a25140298940804b030c70b824d1c25001e71c87df0d56001c3ba84b709e9000e485800307fd000608c800b001219dc00b831505a614d408d82cf10120b8406785330042000448588f907fd008608c800b00120c64002852909ae1adc0db82070c4500060058009023219dc00b82d1059e))) (q (ReplayFast.packedGroup 4 0x14cc00880050016002408c8677001a031c00f85d30a66000416f815905ca005c01180db002a00742a186f90a6a1dfc01283d507fe0d449548021038e006200ac11900020b7c0058677002a1644012c3771e71005608c8001043a002c00483190a66001400a8913126e251449d87ef126a19fc00f893f072a23148d54015802e046400082e5001619dc0068023002a0d4407980288047024c080802880434aa48db813d07e600ba00fc11900020b7c0058677062a46442c388050035005600481190002002c33b8003002e0b7c18c8315000a14d408d91910b8a1dfc00383ff0a9e46dc0178015003e0abc53d8aa7151228d41ca8074803f29342678a4a802b2a8c1578a528007005c08c800105ca002c0048533002a00340018029027a020c8c88535011a08ba00ccdc910f630ec08b806700860a3c04b925d1d81005e08c800b00120c5429a8f748007002429a8009002a0034080800102324aa4005867705be14cc08d91910b8a1dfc1ff808d0005003608c800105be0b9400580090cee0c54299800d0d1e14ac009811b1eea02348c885c500061dfc909802907fe07343c140138a6a0022006c0090a6a00040058009023219dc348858f05be0b9418a853302363dd404685c50006001c04985510051001e2aa92a9004d000e02d822e8003) (q (ReplayFast.packedGroup 3 0x14ac0f7808d000e474c0b681dc8007002c08c80090cee00648c880110006005c00082df043a007418c83150a66001400a800d0d32004c00d800f003e15646df878b0eee00844b3899b132e08d433781ef1332169c1ca84bd1f9100866df878f0cc60cfc1578814803f26841578a0680370014008800d0012002c08c801923221a6400a80030002087418c83150a66003c00d8dbf134227bc4b9880f067e19fc8a686ff16e21e2200dc003000208740058119062a00143ca870304aa08d43f38978801f1a6450189a313e202144e3833f0cfe003c8d440198016058c00440118232002c004831523be14d400d400d8012) (ReplayFast.packedGroup 1 0x160024299811900020b7c00880192322000c35b813f0eb614d401e40038016046400480192322004400082df05ca0c6429980030a6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35613 : (runProg 6 (evenMask 217) (s35613,get4 s35613 0) p35613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h22 h28 h44 h52 h64 h76 h84 h90 h94 h95 h106 h108 h123 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s35613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4010 u76 76) u106 106),Z7296,(R u1 Z4 1)⟩,⟨Z811,(R Z4887 u76 76),Z811,Z811⟩,⟨Z1867,Z5562,Z1867,Z1867⟩,⟨(R u62 Z2789 62),Z6753,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z166,Z4380,(R Z7472 u52 52),Z166⟩,⟨(R u22 Z1088 22),(R Z5013 u106 106),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2072,Z5659,Z2072,Z2072⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6872 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4642,Z7673,(R u71 Z369 71)⟩,⟨Z1369,(R (R Z5138 u84 84) u106 106),Z1369,Z1369⟩,⟨(R Z2318 u47 47),Z5744,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3510,(R Z6993 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z629,(R Z4815 u76 76),Z629,Z629⟩,⟨(R u65 Z1703 65),(R Z5465 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u52 52),Z5860,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3739,(R (R Z7143 u52 52) u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4064,Z7324,(R u65 Z25 65)⟩,⟨(R u22 Z871 22),(R (R Z4911 u84 84) u106 106),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R Z1921 u103 103),Z5589,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6780,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z247,Z4442,Z7514,Z247⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5040,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2102 57),Z5677,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,Z6903,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R Z7743 u28 28),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5155 u84 84) u106 106),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z5765 u106 106),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩,⟨⟨Z678,(R Z4832 u76 76),Z678,Z678⟩,⟨Z1757,Z5490,Z1757,Z1757⟩,⟨Z2629,Z6307,Z2629,Z2629⟩,⟨Z3803,Z7181,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u84 84),Z7377,(R u1 Z41 1)⟩,⟨Z961,Z4975,Z961,Z961⟩,⟨Z1962,(R Z5609 u106 106),Z1962,Z1962⟩,⟨(R u57 Z2933 57),Z6801,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4490,Z7567,(R u7 Z315 7)⟩,⟨(R Z1233 u84 84),(R Z5100 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u111 Z2228 111),Z5696,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨Z517,(R Z4746 u76 76),(R Z7801 u52 52),Z517⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5176 u84 84),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z5794,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,⟨Z3616,Z7063,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R Z4851 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1789,(R Z5522 u106 106),Z1789,Z1789⟩,⟨Z2697,(R Z6579 u95 95),Z2697,Z2697⟩,⟨Z3841,Z7208,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),Z7423,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,Z4993,Z1060,Z1060⟩,⟨Z2031,Z5634,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6832,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4570 u106 106),Z7618,(R u7 Z337 7)⟩,⟨(R u90 Z1317 90),(R Z5120 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2255 44),Z5723,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3446,Z6959,Z3446,Z3446⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4765 u76 76) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5440,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2521 57),Z5832,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,(R Z7093 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z779,(R Z4869 u76 76),Z779,Z779⟩,⟨(R u44 Z1829 44),(R Z5543 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2743 u55 55),Z6734,(R Z2743 u55 55),(R Z2743 u55 55)⟩,⟨Z3879,(R Z7251 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u76 76),Z7300,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4892 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z6758,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z190 u84 84),Z4396,(R Z7491 u28 28),(R Z190 u84 84)⟩,⟨(R u22 Z1102 22),(R Z5018 u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2076,(R Z5664 u106 106),Z2076,Z2076⟩,⟨(R u62 Z3192 62),Z6887,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4654,(R Z7691 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5142 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u111 Z2336 111),Z5750,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3521,(R (R Z7007 u52 52) u95 95),Z3521,Z3521⟩⟩,⟨⟨Z644,(R Z4819 u76 76),Z644,Z644⟩,⟨Z1714,(R Z5469 u106 106),Z1714,Z1714⟩,⟨Z2593,Z5985,Z2593,Z2593⟩,⟨Z3763,Z7152,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4082 u106 106),Z7332,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4918 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1925,Z5593,Z1925,Z1925⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z6785,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z269,Z4456,(R Z7520 u52 52),Z269⟩,⟨(R u22 Z1193 22),Z5049,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u121 Z2126 121),Z5682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z6910,Z3353,Z3353⟩⟩,⟨⟨Z462,Z4724,(R Z7754 u28 28),Z462⟩,⟨Z1472,(R Z5160 u84 84),Z1472,Z1472⟩,⟨(R u126 Z2388 126),(R Z5770 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3593,Z7047,Z3593,Z3593⟩⟩,⟨⟨Z689,(R Z4836 u76 76),Z689,Z689⟩,⟨(R Z1762 u106 106),Z5497,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6427,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3823,Z7189,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4150 u84 84) u106 106),Z7398,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),Z4980,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1968,(R Z5613 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R Z6808 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4508,(R Z7578 u28 28),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),(R Z5106 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2243 44),Z5702,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩,⟨⟨Z535,(R (R Z4753 u76 76) u84 84),(R Z7825 u52 52),Z535⟩,⟨(R Z1577 u63 63),(R Z5185 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u44 Z2472 44),Z5805,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3627,Z7071,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z733 71),(R Z4855 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z5526,Z1805,Z1805⟩,⟨Z2704,Z6717,Z2704,Z2704⟩,⟨Z3860,Z7219,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4328,Z7436,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u86 86),Z4997,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨(R u57 Z3021 57),(R Z6841 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4594,Z7636,(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5124 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2259 44),Z5728,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3469,(R Z6969 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u44 Z564 44),(R Z4801 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5839,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7101,Z3691,Z3691⟩⟩,⟨⟨Z787,(R Z4873 u76 76),Z787,Z787⟩,⟨Z1845,(R Z5547 u106 106),Z1845,Z1845⟩,⟨(R u119 Z2757 119),(R Z6738 u28 28),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨(R Z3903 u84 84),Z7265,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),Z7307,(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R Z4898 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5575,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6765,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4422,(R Z7499 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5027,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u103 103),(R Z5668 u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6891 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,Z7712,(R u65 Z415 65)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5146 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u62 Z2354 62),(R Z5756 u106 106),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,Z7017,Z3528,Z3528⟩⟩,⟨⟨Z650,(R Z4823 u76 76),Z650,Z650⟩,⟨Z1724,Z5477,Z1724,Z1724⟩,⟨Z2602,Z6029,Z2602,Z2602⟩,⟨Z3780,(R Z7161 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4094,(R Z7341 u52 52),(R u65 Z33 65)⟩,⟨Z917,(R Z4956 u106 106),Z917,Z917⟩,⟨Z1937,(R Z5598 u106 106),Z1937,Z1937⟩,⟨(R u119 Z2910 119),(R Z6791 u52 52),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z295,Z4469,(R Z7533 u95 95),Z295⟩,⟨Z1201,(R Z5089 u84 84),Z1201,Z1201⟩,⟨Z2141,Z5687,Z2141,Z2141⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z483 90),(R Z4738 u76 76),(R (R Z7774 u52 52) u95 95),(R u90 Z483 90)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5165 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2428 111),(R Z5776 u106 106),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3606,Z7054,Z3606,Z3606⟩⟩,⟨⟨(R Z699 u94 94),(R Z4841 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1768,Z5509,Z1768,Z1768⟩,⟨(R u119 Z2646 119),Z6509,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3829,(R Z7193 u95 95),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u84 84),Z7405,(R u65 Z66 65)⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨Z1973,Z5621,Z1973,Z1973⟩,⟨(R u57 Z2943 57),Z6813,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,Z7583,(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5111 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2247 44),(R Z5709 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3424,Z6939,Z3424,Z3424⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4757 u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1608,(R Z5421 u106 106),Z1608,Z1608⟩,⟨(R u111 Z2489 111),Z5812,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3642,Z7075,Z3642,Z3642⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4860 u76 76) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1816 u103 103),Z5530,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2714 u84 84),Z6723,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3866,Z7227,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4340,(R Z7442 u52 52),Z141⟩,⟨(R u22 Z1078 22),(R Z5002 u106 106),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2052,Z5648,Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4612,(R Z7647 u28 28),(R u71 Z361 71)⟩,⟨Z1352,(R Z5129 u84 84),Z1352,Z1352⟩,⟨(R u44 Z2264 44),Z5733,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨Z611,(R Z4806 u76 76),Z611,Z611⟩,⟨Z1680,Z5451,Z1680,Z1680⟩,⟨(R u121 Z2550 121),Z5845,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,(R Z7109 u95 95),Z3712,Z3712⟩⟩,⟨⟨Z800,(R Z4878 u76 76),Z800,Z800⟩,⟨Z1851,Z5552,Z1851,Z1851⟩,⟨Z2772,Z6742,Z2772,Z2772⟩,⟨(R (R Z3978 u76 76) u84 84),Z7273,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u76 76),Z7312,(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4907 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z5582,Z1905,Z1905⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6771,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4430 u106 106),Z7506,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5673,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4682,(R Z7721 u52 52),(R u65 Z424 65)⟩,⟨(R u90 Z1433 90),(R (R Z5151 u84 84) u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),(R Z5761 u106 106),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3548,Z7038,Z3548,Z3548⟩⟩,⟨⟨Z654,(R (R Z4828 u76 76) u106 106),Z654,Z654⟩,⟨Z1741,Z5485,Z1741,Z1741⟩,⟨(R Z2610 u122 122),Z6209,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3786,Z7175,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4108,(R Z7351 u52 52),(R u1 Z37 1)⟩,⟨Z940,Z4966,Z940,Z940⟩,⟨Z1951,Z5603,Z1951,Z1951⟩,⟨Z2917,(R Z6796 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z302 7),(R Z4476 u106 106),Z7546,(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5093 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2161,Z5691,Z2161,Z2161⟩,⟨Z3382,(R Z6922 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z499,(R Z4742 u76 76),(R Z7782 u95 95),Z499⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5172 u84 84),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z5783 u106 106),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3611,(R Z7059 u95 95),Z3611,Z3611⟩⟩,⟨⟨(R Z704 u94 94),(R Z4845 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1776,Z5516,Z1776,Z1776⟩,⟨(R u119 Z2658 119),(R Z6527 u52 52),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3833,(R Z7200 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u84 84),Z7415,(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4988,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5626,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4554 u106 106),(R Z7599 u95 95),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1277 121),(R Z5116 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2251 44),(R Z5713 u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3430,Z6948,Z3430,Z3430⟩⟩,⟨⟨Z548,(R (R Z4761 u76 76) u84 84),Z548,Z548⟩,⟨(R (R Z1629 u28 28) u64 64),Z5431,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z5820,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7082,Z3649,Z3649⟩⟩,⟨⟨Z771,(R (R Z4864 u76 76) u106 106),Z771,Z771⟩,⟨(R u44 Z1820 44),Z5538,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2718 u84 84),(R Z6729 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3875,Z7241,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z162,Z4356,(R Z7455 u95 95),Z162⟩,⟨(R u22 Z1082 22),Z5006,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2068,Z5655,Z2068,Z2068⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z6863,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4624,Z7661,(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5133 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2300,Z5738,Z2300,Z2300⟩,⟨Z3503,Z6985,Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z4810 u76 76),Z623,Z623⟩,⟨(R u65 Z1695 65),Z5457,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z5854,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3733,Z7123,Z3733,Z3733⟩⟩,⟨⟨(R Z807 u76 76),(R Z4883 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1860,Z5557,Z1860,Z1860⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6749,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,⟨(R Z3994 u76 76),(R Z7285 u52 52),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4012 u76 76) u106 106),(R Z7297 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4889 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),Z5563,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6754 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨Z180,(R Z4384 u106 106),Z7474,Z180⟩,⟨(R u22 Z1093 22),(R Z5014 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2073,Z5660,Z2073,Z2073⟩,⟨(R u62 Z3181 62),Z6884,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4644,(R Z7676 u52 52),(R u71 Z370 71)⟩,⟨Z1370,(R Z5139 u84 84),Z1370,Z1370⟩,⟨(R Z2319 u47 47),Z5745,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3515,(R Z6995 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z631,(R (R Z4816 u76 76) u106 106),Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z5466 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2587,Z5864,Z2587,Z2587⟩,⟨Z3756,Z7145,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4068,Z7325,(R u65 Z26 65)⟩,⟨(R u22 Z877 22),(R Z4912 u84 84),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1922,Z5590,Z1922,Z1922⟩,⟨(R u119 (R Z2874 u103 103) 119),Z6781,(R u119 (R Z2874 u103 103) 119),(R u119 (R Z2874 u103 103) 119)⟩⟩,⟨⟨(R u22 Z263 22),Z4446,Z7515,(R u22 Z263 22)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5044,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2121 121),Z5678,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨Z440,Z4710,(R Z7748 u28 28),Z440⟩,⟨Z1464,(R Z5157 u84 84),Z1464,Z1464⟩,⟨(R u126 Z2377 126),(R Z5766 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,(R Z7043 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z679,(R Z4833 u76 76),Z679,Z679⟩,⟨(R Z1759 u106 106),Z5491,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6309 u28 28),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3805,Z7182,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4138 u84 84),Z7383,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4976,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,(R Z5610 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z6804 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R Z7569 u95 95),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5102 u84 84),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2230,Z5698,Z2230,Z2230⟩,⟨Z3390,Z6927,Z3390,Z3390⟩⟩,⟨⟨Z518,(R Z4747 u76 76),Z7803,Z518⟩,⟨Z1554,(R Z5178 u84 84),Z1554,Z1554⟩,⟨Z2454,Z5796,Z2454,Z2454⟩,⟨Z3617,Z7068,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),(R Z4852 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z5523,Z1790,Z1790⟩,⟨Z2698,Z6713,Z2698,Z2698⟩,⟨Z3854,Z7209,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R Z7424 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z4994,Z1067,Z1067⟩,⟨Z2032,Z5635,Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6833,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4576 u106 106),(R Z7621 u52 52),(R u7 Z338 7)⟩,⟨(R u90 Z1322 90),(R Z5121 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2256 44),Z5725,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3447,Z6960,Z3447,Z3447⟩⟩,⟨⟨Z557,(R (R Z4766 u76 76) u84 84),Z557,Z557⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5441,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z5833,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7095,Z3677,Z3677⟩⟩,⟨⟨Z780,(R Z4870 u76 76),Z780,Z780⟩,⟨Z1831,(R Z5544 u106 106),Z1831,Z1831⟩,⟨Z2744,Z6735,Z2744,Z2744⟩,⟨Z3881,(R (R Z7255 u28 28) u52 52),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4022 u76 76),Z7301,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4894 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,Z5568,Z1874,Z1874⟩,⟨(R u126 Z2806 126),Z6759,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4408,Z7493,(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z5019 u106 106),Z1129,Z1129⟩,⟨(R Z2077 u103 103),(R Z5665 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u62 Z3193 62),Z6888,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4658,(R (R Z7695 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5143 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2346 u125 125),(R Z5753 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3522,Z7009,Z3522,Z3522⟩⟩,⟨⟨Z646,(R Z4820 u76 76),Z646,Z646⟩,⟨Z1717,(R Z5470 u106 106),Z1717,Z1717⟩,⟨Z2596,Z6005,Z2596,Z2596⟩,⟨Z3775,Z7153,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4084 u106 106),(R Z7334 u95 95),(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z4919 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z5594,Z1928,Z1928⟩,⟨(R (R Z2902 u55 55) u64 64),Z6786,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨Z288,Z4458,(R Z7523 u28 28),Z288⟩,⟨(R u22 Z1195 22),Z5052,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u121 Z2128 121),Z5683,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,Z6911,Z3355,Z3355⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4733 u76 76) u84 84),(R (R Z7761 u28 28) u52 52),(R Z464 u26 26)⟩,⟨Z1490,(R Z5161 u84 84),Z1490,Z1490⟩,⟨(R u126 Z2390 126),(R Z5771 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3594,Z7048,Z3594,Z3594⟩⟩,⟨⟨Z691,(R Z4838 u76 76),Z691,Z691⟩,⟨(R Z1763 u106 106),Z5501,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u119 Z2640 119),Z6429,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3826,Z7190,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u84 84) u106 106),Z7399,(R u65 Z63 65)⟩,⟨Z969,(R Z4981 u106 106),Z969,Z969⟩,⟨Z1969,(R Z5614 u106 106),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z6810,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4516 u106 106),Z7580,(R u71 Z320 71)⟩,⟨(R u57 Z1254 57),(R Z5107 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2244 44),Z5703,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3417,Z6935,Z3417,Z3417⟩⟩,⟨⟨Z538,(R (R Z4754 u76 76) u84 84),(R Z7835 u52 52),Z538⟩,⟨(R Z1578 u63 63),(R Z5187 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2478 u47 47) u64 64),Z5808,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3632,(R Z7072 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z736 71),(R Z4856 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1813 u103 103),Z5527,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2706,Z6718,Z2706,Z2706⟩,⟨Z3861,Z7220,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4330 u106 106),Z7437,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u86 86),Z4998,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2042,Z5644,Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4598,Z7637,(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5125 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2260 44),Z5729,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3470,Z6971,Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z4802 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5447,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z5840,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3696,(R Z7105 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z788,(R Z4874 u76 76),Z788,Z788⟩,⟨Z1847,(R Z5548 u106 106),Z1847,Z1847⟩,⟨(R u119 Z2758 119),(R Z6739 u95 95),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3947,Z7266,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4034 u76 76),Z7308,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4899 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5578,Z1894,Z1894⟩,⟨(R Z2821 u86 86),Z6766,(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4426,Z7501,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u103 103),(R Z5669 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z3317,(R Z6892 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4668,Z7713,(R u65 Z418 65)⟩,⟨(R u90 Z1421 90),(R (R Z5148 u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2356 62),(R Z5757 u106 106),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3531,(R Z7020 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z651,(R Z4824 u76 76),Z651,Z651⟩,⟨Z1726,Z5478,Z1726,Z1726⟩,⟨Z2605,Z6031,Z2605,Z2605⟩,⟨Z3782,(R Z7165 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R Z7343 u28 28),(R u65 Z34 65)⟩,⟨Z919,Z4958,Z919,Z919⟩,⟨Z1945,Z5600,Z1945,Z1945⟩,⟨(R u119 Z2911 119),Z6793,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R Z296 u86 86),Z4471,(R (R Z7537 u52 52) u95 95),(R Z296 u86 86)⟩,⟨Z1207,(R Z5090 u84 84),Z1207,Z1207⟩,⟨(R u44 Z2147 44),Z5688,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3373,Z6919,Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4739 u76 76),(R Z7776 u95 95),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5166 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z5777 u106 106),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3608,Z7055,Z3608,Z3608⟩⟩,⟨⟨(R Z701 u94 94),(R Z4842 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1770,(R Z5511 u106 106),Z1770,Z1770⟩,⟨Z2649,Z6513,Z2649,Z2649⟩,⟨Z3830,Z7194,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),Z7411,(R u65 Z67 65)⟩,⟨Z982,Z4985,Z982,Z982⟩,⟨Z1974,Z5622,Z1974,Z1974⟩,⟨(R u57 Z2945 57),(R Z6816 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4532,(R Z7586 u52 52),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5112 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2248 44),(R Z5710 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3425,Z6940,Z3425,Z3425⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1614,Z5422,Z1614,Z1614⟩,⟨Z2495,Z5814,Z2495,Z2495⟩,⟨Z3644,Z7076,Z3644,Z3644⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4861 u76 76) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1817 u103 103),(R Z5532 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2715 u84 84),Z6724,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3868,Z7232,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z156,Z4342,(R Z7446 u28 28),Z156⟩,⟨(R u22 Z1079 22),Z5003,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2055,Z5650,Z2055,Z2055⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),Z4614,(R (R Z7650 u28 28) u52 52),(R u71 Z362 71)⟩,⟨Z1358,(R Z5130 u84 84),Z1358,Z1358⟩,⟨(R u44 Z2267 44),Z5734,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3498,(R Z6980 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4807 u76 76),Z615,Z615⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z5847,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7112,Z3713,Z3713⟩⟩,⟨⟨Z804,(R Z4879 u76 76),Z804,Z804⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨(R u62 Z2774 62),Z6743,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7276 u52 52),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u76 76),Z7314,(R u65 Z21 65)⟩,⟨Z859,(R Z4908 u84 84),Z859,Z859⟩,⟨Z1914,Z5584,Z1914,Z1914⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6772,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4431 u106 106),(R Z7510 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),Z5674,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,Z6896,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),Z4686,(R Z7725 u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5152 u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),(R Z5762 u106 106),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,Z7039,Z3550,Z3550⟩⟩,⟨⟨Z657,(R Z4829 u76 76),Z657,Z657⟩,⟨Z1744,Z5486,Z1744,Z1744⟩,⟨(R Z2611 u122 122),Z6241,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3787,Z7176,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4112,(R Z7356 u28 28),(R u1 Z38 1)⟩,⟨Z942,Z4971,Z942,Z942⟩,⟨Z1953,Z5604,Z1953,Z1953⟩,⟨Z2920,Z6798,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),Z4478,Z7547,(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5095 u84 84),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨Z3384,(R Z6923 u95 95),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4743 u76 76),(R (R Z7785 u52 52) u95 95),Z503⟩,⟨(R u62 Z1510 62),(R Z5173 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u111 Z2440 111),(R Z5784 u106 106),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3613,Z7060,Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z4846 u76 76),Z705,Z705⟩,⟨Z1777,Z5518,Z1777,Z1777⟩,⟨(R Z2663 u123 123),(R (R Z6561 u28 28) u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3835,Z7202,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u84 84),Z7416,(R u65 Z71 65)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5629,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z6829 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4560 u106 106),Z7605,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5117 u84 84) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2252 44),(R Z5714 u106 106),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3441,(R Z6950 u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4762 u76 76) u84 84),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1630 u64 64),Z5432,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2512 57),Z5821,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7083,Z3651,Z3651⟩⟩,⟨⟨Z774,(R (R Z4865 u76 76) u106 106),Z774,Z774⟩,⟨(R u44 Z1823 44),Z5539,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2719,Z6731,Z2719,Z2719⟩,⟨Z3876,Z7242,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z163,Z4362,Z7463,Z163⟩,⟨(R u22 Z1084 22),Z5009,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2069,Z5656,Z2069,Z2069⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z6864,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4628,(R Z7665 u52 52),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5134 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z5739,Z2304,Z2304⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4811 u76 76),Z625,Z625⟩,⟨(R u65 Z1698 65),Z5458,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z5855,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3735,(R Z7126 u52 52),Z3735,Z3735⟩⟩,⟨⟨Z808,(R Z4884 u76 76),Z808,Z808⟩,⟨Z1863,Z5559,Z1863,Z1863⟩,⟨(R u62 Z2783 62),Z6750,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z3996 u76 76),Z7293,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4014 u76 76),(R Z7298 u95 95),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4890 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),Z5564,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6756,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4392,(R Z7481 u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1098 22),(R Z5015 u106 106),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2074,Z5661,Z2074,Z2074⟩,⟨(R u62 Z3182 62),Z6885,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z386,Z4650,(R Z7680 u52 52),Z386⟩,⟨Z1375,(R Z5140 u84 84),Z1375,Z1375⟩,⟨Z2320,Z5747,Z2320,Z2320⟩,⟨Z3517,(R Z6996 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z632,(R Z4817 u76 76),Z632,Z632⟩,⟨Z1706,(R Z5467 u106 106),Z1706,Z1706⟩,⟨Z2589,Z5866,Z2589,Z2589⟩,⟨Z3759,Z7146,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4072,Z7326,(R u65 Z27 65)⟩,⟨Z880,(R Z4913 u84 84),Z880,Z880⟩,⟨(R Z1923 u103 103),Z5591,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2878,Z6782,Z2878,Z2878⟩⟩,⟨⟨(R u22 Z266 22),Z4450,Z7516,(R u22 Z266 22)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5680,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨Z453,Z4712,(R Z7749 u28 28),Z453⟩,⟨Z1469,(R Z5158 u84 84),Z1469,Z1469⟩,⟨(R u126 Z2382 126),(R Z5768 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,(R Z7044 u95 95),Z3589,Z3589⟩⟩,⟨⟨Z683,(R Z4834 u76 76),Z683,Z683⟩,⟨(R Z1760 u106 106),Z5492,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6405,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3806,(R Z7186 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4142 u84 84),(R Z7386 u52 52),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4977,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,(R Z5611 u106 106),Z1965,Z1965⟩,⟨(R u57 Z2936 57),Z6806,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4504,Z7572,(R u7 Z317 7)⟩,⟨Z1235,(R Z5104 u84 84),Z1235,Z1235⟩,⟨(R u111 Z2233 111),Z5699,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3412,Z6932,Z3412,Z3412⟩⟩,⟨⟨Z519,(R Z4748 u76 76),(R Z7810 u52 52),Z519⟩,⟨Z1565,(R Z5180 u84 84),Z1565,Z1565⟩,⟨(R u44 Z2467 44),Z5799,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3619,Z7069,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R Z4853 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,Z5524,Z1794,Z1794⟩,⟨Z2700,Z6715,Z2700,Z2700⟩,⟨Z3858,(R Z7213 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4316,(R Z7425 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u86 86),Z4995,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2035,Z5636,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6834,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4582 u106 106),(R Z7633 u28 28),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R Z5122 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2257 44),Z5726,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3451,Z6964,Z3451,Z3451⟩⟩,⟨⟨(R u44 Z559 44),(R Z4799 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5443,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),Z5835,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,Z7096,Z3689,Z3689⟩⟩,⟨⟨Z782,(R Z4871 u76 76),Z782,Z782⟩,⟨(R u44 Z1833 44),(R Z5545 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u119 Z2746 119),Z6736,(R u119 Z2746 119),(R u119 Z2746 119)⟩,⟨Z3898,(R Z7259 u95 95),Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4024 u76 76),Z7302,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4895 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1877,Z5569,Z1877,Z1877⟩,⟨(R u126 Z2809 126),(R Z6762 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4412,Z7494,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z5021,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u103 103),(R Z5666 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R u62 Z3194 62) u64 64),Z6889,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4660,(R Z7699 u95 95),(R u1 Z398 1)⟩,⟨(R Z1391 u123 123),(R Z5144 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2348,(R Z5754 u106 106),Z2348,Z2348⟩,⟨Z3524,Z7010,Z3524,Z3524⟩⟩,⟨⟨Z647,(R Z4821 u76 76),Z647,Z647⟩,⟨Z1720,(R Z5471 u106 106),Z1720,Z1720⟩,⟨Z2598,Z6007,Z2598,Z2598⟩,⟨Z3776,(R Z7156 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4088,Z7337,(R u65 Z31 65)⟩,⟨(R u90 Z910 90),Z4952,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z5595,Z1931,Z1931⟩,⟨(R (R Z2904 u52 52) u64 64),Z6787,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z291,Z4462,(R Z7525 u28 28),Z291⟩,⟨(R u22 Z1197 22),Z5054,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2131 u106 106),Z5684,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3357,Z6912,Z3357,Z3357⟩⟩,⟨⟨(R Z466 u26 26),(R Z4736 u76 76),(R Z7769 u95 95),(R Z466 u26 26)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5162 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u126 Z2394 126),(R Z5772 u106 106),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3595,(R Z7051 u52 52),Z3595,Z3595⟩⟩,⟨⟨Z693,(R (R Z4839 u76 76) u106 106),Z693,Z693⟩,⟨(R Z1764 u106 106),Z5504,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2642,(R Z6493 u28 28),Z2642,Z2642⟩,⟨Z3827,Z7191,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4154 u84 84),Z7400,(R u65 Z64 65)⟩,⟨Z971,Z4982,Z971,Z971⟩,⟨Z1971,(R Z5615 u106 106),Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4524,Z7581,(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5108 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2245 44),Z5705,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3420,(R Z6937 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4755 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1579 u63 63),(R Z5188 u84 84),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u111 Z2482 111),Z5809,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3633,(R Z7073 u95 95),Z3633,Z3633⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4857 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1814 u103 103),Z5528,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2709,Z6719,Z2709,Z2709⟩,⟨Z3862,Z7221,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4332 u106 106),Z7438,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1075,Z4999,Z1075,Z1075⟩,⟨Z2044,Z5645,Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R (R Z6846 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4606,(R Z7641 u52 52),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5127 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2261 44),Z5730,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3471,(R Z6972 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z602,(R (R Z4803 u76 76) u106 106),Z602,Z602⟩,⟨(R u1 Z1666 1),Z5449,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5841,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7107,Z3707,Z3707⟩⟩,⟨⟨Z798,(R Z4876 u76 76),Z798,Z798⟩,⟨Z1848,(R Z5549 u106 106),Z1848,Z1848⟩,⟨(R u119 Z2761 119),Z6740,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z3974 u76 76),Z7267,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4036 u76 76),Z7309,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R Z4901 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z5579,Z1902,Z1902⟩,⟨(R u119 Z2852 119),Z6767,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4428,(R Z7502 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5670 u106 106),Z2083,Z2083⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4678,(R Z7716 u52 52),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),(R (R Z5149 u84 84) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),(R Z5758 u106 106),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3534,(R Z7029 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z652,(R Z4826 u76 76),Z652,Z652⟩,⟨Z1729,Z5479,Z1729,Z1729⟩,⟨(R Z2607 u122 122),Z6041,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3783,Z7173,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,Z4100,Z7346,Z35⟩,⟨Z926,Z4963,Z926,Z926⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨(R u119 Z2914 119),Z6794,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z297 u86 86),Z4472,Z7539,(R Z297 u86 86)⟩,⟨Z1217,(R Z5091 u84 84),Z1217,Z1217⟩,⟨(R u44 Z2149 44),Z5689,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3375,Z6920,Z3375,Z3375⟩⟩,⟨⟨Z493,(R Z4740 u76 76),(R Z7777 u95 95),Z493⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5169 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z5780 u106 106),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3609,Z7056,Z3609,Z3609⟩⟩,⟨⟨(R Z702 u94 94),(R Z4843 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,Z5513,Z1771,Z1771⟩,⟨(R u119 Z2651 119),Z6515,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3831,Z7195,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u84 84),Z7412,(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4986,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1975,Z5623,Z1975,Z1975⟩,⟨(R u57 Z2946 57),Z6818,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4540,(R Z7591 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R Z5113 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2249 44),(R Z5711 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3427,Z6941,Z3427,Z3427⟩⟩,⟨⟨Z545,(R (R Z4759 u76 76) u84 84),Z545,Z545⟩,⟨Z1620,Z5424,Z1620,Z1620⟩,⟨(R (R Z2506 u108 108) u128 128),Z5817,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3645,Z7077,Z3645,Z3645⟩⟩,⟨⟨Z758,(R (R Z4862 u76 76) u106 106),Z758,Z758⟩,⟨Z1818,Z5534,Z1818,Z1818⟩,⟨(R Z2716 u84 84),Z6725,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3873,(R Z7236 u52 52),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z158,Z4344,(R Z7447 u28 28),Z158⟩,⟨(R u22 Z1080 22),Z5004,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2056,(R Z5653 u106 106),Z2056,Z2056⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6858,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4616,(R Z7654 u95 95),(R u71 Z363 71)⟩,⟨Z1359,(R Z5131 u84 84),Z1359,Z1359⟩,⟨(R u44 Z2268 44),Z5735,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3500,(R Z6982 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4808 u76 76),Z620,Z620⟩,⟨(R u65 Z1692 65),(R Z5454 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z5848,Z2556,Z2556⟩,⟨Z3729,Z7121,Z3729,Z3729⟩⟩,⟨⟨(R Z805 u76 76),(R Z4880 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1856,Z5555,Z1856,Z1856⟩,⟨(R u62 Z2777 62),(R Z6746 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3990 u76 76),Z7278,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4050 u84 84),(R Z7318 u52 52),(R u65 Z22 65)⟩,⟨Z864,(R Z4909 u84 84),Z864,Z864⟩,⟨(R Z1919 u103 103),Z5587,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6773,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4434,(R Z7512 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5038,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z6899 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R (R Z7735 u28 28) u95 95),(R u65 Z428 65)⟩,⟨Z1447,(R (R Z5153 u84 84) u106 106),Z1447,Z1447⟩,⟨(R u62 Z2365 62),(R Z5763 u106 106),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3572,Z7040,Z3572,Z3572⟩⟩,⟨⟨Z663,(R Z4830 u76 76),Z663,Z663⟩,⟨Z1750,Z5488,Z1750,Z1750⟩,⟨(R Z2612 u122 122),Z6245,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3789,Z7177,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R Z7364 u95 95),(R u1 Z39 1)⟩,⟨Z943,Z4973,Z943,Z943⟩,⟨Z1955,Z5606,Z1955,Z1955⟩,⟨Z2923,Z6799,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z305 7),Z4484,Z7552,(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5097 u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u44 Z2198 44),Z5694,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3385,Z6924,Z3385,Z3385⟩⟩,⟨⟨Z514,(R Z4744 u76 76),(R (R Z7789 u52 52) u95 95),Z514⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5174 u84 84),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z5786 u106 106),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3614,Z7061,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R Z4847 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,Z5519,Z1787,Z1787⟩,⟨Z2694,(R (R Z6563 u28 28) u52 52),Z2694,Z2694⟩,⟨Z3837,Z7203,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z87,(R Z4176 u84 84),Z7417,Z87⟩,⟨(R u22 Z1032 22),Z4991,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u7 Z1990 7),Z5630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6830 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4562 u106 106),Z7613,(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5118 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2253 44),(R Z5715 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z551,(R (R Z4763 u76 76) u84 84),Z551,Z551⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5433 u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2515 57),Z5826,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,Z7084,Z3663,Z3663⟩⟩,⟨⟨Z775,(R (R Z4866 u76 76) u106 106),Z775,Z775⟩,⟨Z1825,Z5540,Z1825,Z1825⟩,⟨(R Z2740 u55 55),Z6732,(R Z2740 u55 55),(R Z2740 u55 55)⟩,⟨Z3877,Z7243,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z164,Z4364,Z7468,Z164⟩,⟨(R u22 Z1086 22),Z5010,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2070,Z5657,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4636,Z7667,(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R Z5135 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z5740,Z2313,Z2313⟩,⟨Z3506,Z6987,Z3506,Z3506⟩⟩,⟨⟨Z626,(R Z4813 u76 76),Z626,Z626⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u52 52),Z5857,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3737,(R Z7131 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z809 u76 76),(R Z4885 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1865 u108 108),Z5560,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2786 62),Z6751,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨(R Z3998 u76 76),Z7294,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u76 76),Z7299,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4891 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),Z5566,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2800 126),Z6757,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z189 u76 76),Z4394,Z7489,(R Z189 u76 76)⟩,⟨(R u22 Z1100 22),(R Z5017 u106 106),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2075,(R Z5663 u106 106),Z2075,Z2075⟩,⟨(R u62 Z3191 62),Z6886,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z387,Z4652,(R (R Z7688 u28 28) u95 95),Z387⟩,⟨Z1381,(R Z5141 u84 84),Z1381,Z1381⟩,⟨(R u111 Z2334 111),Z5748,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3519,(R Z7003 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z635,(R Z4818 u76 76),Z635,Z635⟩,⟨Z1712,(R Z5468 u106 106),Z1712,Z1712⟩,⟨Z2590,Z5869,Z2590,Z2590⟩,⟨Z3762,Z7147,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R Z7330 u52 52),(R u65 Z28 65)⟩,⟨(R u22 Z883 22),(R Z4914 u84 84),(R u22 Z883 22),(R u22 Z883 22)⟩,⟨Z1924,Z5592,Z1924,Z1924⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),(R Z6783 u28 28),(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R u22 Z267 22),Z4454,Z7517,(R u22 Z267 22)⟩,⟨Z1189,Z5048,Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5681,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩,⟨⟨(R Z461 u26 26),Z4716,(R (R Z7752 u28 28) u52 52),(R Z461 u26 26)⟩,⟨Z1470,(R Z5159 u84 84),Z1470,Z1470⟩,⟨(R u126 Z2384 126),(R Z5769 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,Z7046,Z3591,Z3591⟩⟩,⟨⟨Z685,(R Z4835 u76 76),Z685,Z685⟩,⟨Z1761,Z5496,Z1761,Z1761⟩,⟨(R Z2637 u52 52),Z6407,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3808,Z7188,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u84 84),(R Z7390 u52 52),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),Z4979,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1966,(R Z5612 u106 106),Z1966,Z1966⟩,⟨(R u57 Z2938 57),Z6807,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R Z7576 u52 52),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z5105 u84 84) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5700,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3413,Z6933,Z3413,Z3413⟩⟩,⟨⟨Z531,(R Z4749 u76 76),(R Z7821 u52 52),Z531⟩,⟨Z1574,(R Z5181 u84 84),Z1574,Z1574⟩,⟨Z2469,Z5800,Z2469,Z2469⟩,⟨Z3620,Z7070,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R Z4854 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1799,Z5525,Z1799,Z1799⟩,⟨Z2703,Z6716,Z2703,Z2703⟩,⟨Z3859,Z7216,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4318,Z7428,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u86 86),Z4996,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2038,Z5640,Z2038,Z2038⟩,⟨(R u57 Z3020 57),(R Z6837 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4584 u106 106),(R Z7634 u95 95),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5123 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2258 44),Z5727,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩,⟨⟨(R u44 Z561 44),(R Z4800 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5444 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5838,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7100,Z3690,Z3690⟩⟩,⟨⟨Z783,(R Z4872 u76 76),Z783,Z783⟩,⟨(R u44 Z1836 44),(R Z5546 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u119 Z2749 119),Z6737,(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨Z3899,(R (R Z7263 u52 52) u95 95),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u76 76),(R Z7305 u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4896 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5570,Z1879,Z1879⟩,⟨(R u126 Z2812 126),Z6764,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z194,Z4416,Z7495,Z194⟩,⟨(R u7 Z1135 7),Z5026,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u103 103),(R Z5667 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u126 Z3207 126),Z6890,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4662,Z7705,(R u1 Z405 1)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5145 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u62 Z2351 62),(R Z5755 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3527,Z7016,Z3527,Z3527⟩⟩,⟨⟨Z649,(R Z4822 u76 76),Z649,Z649⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨Z2599,Z6009,Z2599,Z2599⟩,⟨Z3778,Z7158,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4092,Z7338,(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4954,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1933,Z5596,Z1933,Z1933⟩,⟨(R u119 Z2905 119),Z6788,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R Z294 u86 86),Z4464,(R (R Z7529 u28 28) u52 52),(R Z294 u86 86)⟩,⟨Z1200,(R Z5088 u84 84),Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z5685,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3359,(R Z6915 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z472 90),(R Z4737 u76 76),(R Z7770 u95 95),(R u90 Z472 90)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5163 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2396 u106 106),(R Z5775 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3596,Z7053,Z3596,Z3596⟩⟩,⟨⟨Z696,(R Z4840 u76 76),Z696,Z696⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u119 Z2645 119),(R Z6497 u95 95),(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3828,(R Z7192 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u84 84),(R Z7402 u95 95),(R u65 Z65 65)⟩,⟨Z973,Z4983,Z973,Z973⟩,⟨Z1972,Z5617,Z1972,Z1972⟩,⟨(R u57 Z2942 57),Z6812,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4526,Z7582,(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5110 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u44 Z2246 44),(R Z5708 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3422,Z6938,Z3422,Z3422⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4756 u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1606,(R Z5190 u84 84),Z1606,Z1606⟩,⟨(R u111 Z2484 111),Z5811,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3635,Z7074,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4859 u76 76) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨Z2713,Z6720,Z2713,Z2713⟩,⟨Z3864,Z7222,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4334,Z7439,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1077 22),Z5000,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2047,Z5647,Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z6850 u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4610,(R Z7646 u28 28),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5128 u84 84) u106 106),Z1341,Z1341⟩,⟨(R u44 Z2262 44),Z5732,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3472,(R Z6973 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z609,(R Z4804 u76 76),Z609,Z609⟩,⟨(R u1 Z1672 1),Z5450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7108 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z799,(R Z4877 u76 76),Z799,Z799⟩,⟨Z1850,Z5551,Z1850,Z1850⟩,⟨(R Z2770 u125 125),Z6741,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z3976 u76 76),Z7272,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u76 76),(R Z7311 u95 95),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4906 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z5581,Z1903,Z1903⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6768,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4429 u106 106),(R Z7503 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5033,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5672,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4680,Z7718,(R u65 Z422 65)⟩,⟨Z1427,(R (R Z5150 u84 84) u106 106),Z1427,Z1427⟩,⟨(R u62 Z2360 62),(R Z5759 u106 106),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩,⟨⟨Z653,(R Z4827 u76 76),Z653,Z653⟩,⟨Z1734,Z5481,Z1734,Z1734⟩,⟨(R Z2608 u122 122),Z6043,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3784,Z7174,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4104,Z7347,(R u1 Z36 1)⟩,⟨Z938,Z4964,Z938,Z938⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨Z2916,Z6795,Z2916,Z2916⟩⟩,⟨⟨(R Z298 u86 86),(R Z4474 u106 106),Z7540,(R Z298 u86 86)⟩,⟨Z1228,(R (R Z5092 u84 84) u106 106),Z1228,Z1228⟩,⟨(R u44 Z2151 44),Z5690,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3378,Z6921,Z3378,Z3378⟩⟩,⟨⟨Z496,(R (R Z4741 u76 76) u106 106),(R (R Z7780 u52 52) u95 95),Z496⟩,⟨(R u62 Z1504 62),(R Z5170 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z5781 u106 106),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3610,Z7057,Z3610,Z3610⟩⟩,⟨⟨(R Z703 u94 94),(R Z4844 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,Z5514,Z1773,Z1773⟩,⟨(R u119 Z2652 119),(R Z6525 u52 52),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3832,Z7196,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u84 84),(R Z7413 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4987,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1976,Z5625,Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R Z6820 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R (R Z7595 u28 28) u52 52),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5115 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2250 44),(R Z5712 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3428,Z6947,Z3428,Z3428⟩⟩,⟨⟨Z547,(R (R Z4760 u76 76) u84 84),Z547,Z547⟩,⟨(R (R Z1628 u28 28) u64 64),Z5429,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,Z5819,Z2507,Z2507⟩,⟨Z3647,(R Z7080 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z770,(R (R Z4863 u76 76) u106 106),Z770,Z770⟩,⟨Z1819,Z5535,Z1819,Z1819⟩,⟨(R Z2717 u84 84),Z6726,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3874,Z7240,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z161,Z4348,(R Z7454 u95 95),Z161⟩,⟨(R u22 Z1081 22),Z5005,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z6861 u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4622,Z7660,(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z5132 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,Z5736,Z2295,Z2295⟩,⟨Z3501,(R Z6983 u95 95),Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4809 u76 76),Z621,Z621⟩,⟨(R u65 Z1694 65),Z5456,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,⟨Z3732,Z7122,Z3732,Z3732⟩⟩,⟨⟨(R Z806 u76 76),(R Z4881 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1857,Z5556,Z1857,Z1857⟩,⟨(R u62 Z2780 62),Z6748,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z3992 u76 76),(R Z7281 u52 52),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4052 u84 84),Z7320,(R u65 Z23 65)⟩,⟨Z868,(R Z4910 u84 84),Z868,Z868⟩,⟨(R Z1920 u103 103),(R Z5588 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6779,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4440,(R Z7513 u95 95),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5039,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z5676,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3335,Z6901,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R Z7742 u28 28),(R u65 Z430 65)⟩,⟨Z1450,(R (R Z5154 u84 84) u106 106),Z1450,Z1450⟩,⟨(R u62 Z2367 62),(R Z5764 u106 106),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3574,Z7041,Z3574,Z3574⟩⟩,⟨⟨Z675,(R Z4831 u76 76),Z675,Z675⟩,⟨Z1754,Z5489,Z1754,Z1754⟩,⟨Z2613,Z6305,Z2613,Z2613⟩,⟨Z3801,(R Z7179 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4131 u84 84),(R Z7375 u52 52),(R u1 Z40 1)⟩,⟨Z958,Z4974,Z958,Z958⟩,⟨Z1961,(R Z5608 u106 106),Z1961,Z1961⟩,⟨(R Z2930 u128 128),Z6800,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4486,(R Z7555 u52 52),(R u7 Z306 7)⟩,⟨(R Z1232 u86 86),(R Z5099 u84 84),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u111 Z2226 111),Z5695,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨Z515,(R Z4745 u76 76),Z7798,Z515⟩,⟨(R u62 Z1516 62),(R Z5175 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z5793,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3615,Z7062,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4849 u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨Z2695,(R Z6577 u95 95),Z2695,Z2695⟩,⟨Z3839,Z7204,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z88,(R Z4178 u84 84),(R Z7421 u52 52),Z88⟩,⟨Z1049,(R Z4992 u106 106),Z1049,Z1049⟩,⟨Z2030,Z5632,Z2030,Z2030⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6831,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4564 u106 106),(R Z7616 u52 52),(R u7 Z336 7)⟩,⟨(R u90 Z1316 90),(R Z5119 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2254 44),Z5722,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3445,(R Z6957 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4764 u76 76) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1649,Z5436,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z5830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,Z7089,Z3665,Z3665⟩⟩,⟨⟨Z777,(R Z4868 u76 76),Z777,Z777⟩,⟨(R u44 Z1827 44),(R Z5542 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2741 u55 55),Z6733,(R Z2741 u55 55),(R Z2741 u55 55)⟩,⟨Z3878,(R Z7246 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z165,Z4372,Z7469,Z165⟩,⟨(R u22 Z1087 22),(R Z5012 u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2071,Z5658,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6869,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4640,(R Z7671 u52 52),(R u71 Z368 71)⟩,⟨(R Z1366 u28 28),(R Z5136 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2316 u47 47),Z5741,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3509,(R Z6990 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z628,(R Z4814 u76 76),Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z5464 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z5858,Z2585,Z2585⟩,⟨Z3738,(R Z7139 u95 95),Z3738,Z3738⟩⟩,⟨⟨(R Z810 u76 76),(R Z4886 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1866 u108 108),Z5561,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6752,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,⟨(R Z4002 u76 76),Z7295,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35613 ok35613)
